#!/usr/bin/env python3
"""Turn a "Submit a Lean proof" issue into a proof file (used by .github/workflows/submit-proof.yml).

  python3 tools/submission.py EVENT_JSON meta.json

Reads the issue from the GitHub event file (never from the shell), checks the target name
against lean/targets.json, and writes the target's proof file (see tools/projects.py). Writes meta.json:
{"ok", "target", "login", "issue", "message"}. Never runs any Lean code itself.
"""
import json, pathlib, re, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from projects import proof_path

ROOT = pathlib.Path(__file__).resolve().parent.parent
event = json.loads(pathlib.Path(sys.argv[1]).read_text())
issue = event["issue"]
meta = {"ok": False, "target": None, "login": issue["user"]["login"], "issue": issue["number"], "message": ""}


def done(msg=None):
    if msg: meta["message"] = msg
    pathlib.Path(sys.argv[2]).write_text(json.dumps(meta))
    print(json.dumps(meta))
    sys.exit(0)


body = (issue.get("body") or "").replace("\r\n", "\n")
sections, cur = {}, None
for line in body.split("\n"):
    m = re.match(r"^###\s+(.*?)\s*$", line)
    if m: cur = m.group(1).strip().lower(); sections[cur] = []; continue
    if cur: sections[cur].append(line)
target = "\n".join(sections.get("target", [])).strip().strip("`").strip()
target = re.sub(r"^(WilyCoyote\.|DLBAParity\.)?(Targets\.|Solved\.)?", "", target)
proof = "\n".join(sections.get("proof", [])).strip("\n")
fence = re.search(r"^```[^\n]*\n(.*?)\n```\s*$", proof, flags=re.S | re.M)
if fence: proof = fence.group(1)

targets = json.loads((ROOT / "lean/targets.json").read_text())["targets"]
if not re.fullmatch(r"[A-Za-z][A-Za-z0-9]*", target or ""):
    done("Could not read the target name. Put just the name, for example `AWalkRight`, in the Target field.")
if target not in targets:
    done(f"`{target}` is not a target. The names are listed in lean/targets.json and on each task of the board.")
meta["target"] = target
rel = proof_path(target)
meta["path"] = rel
path = ROOT / rel
if path.exists():
    done(f"`{target}` is already proved ({rel}). Pick an open target on the board.")
if not proof.strip() or "_No response_" in proof[:20]:
    done("The Proof field is empty. Paste the whole Lean file.")
if len(proof) > 200_000:
    done("The proof is too long for an issue (over 200 kB). Open a pull request instead.")
path.parent.mkdir(parents=True, exist_ok=True)
path.write_text(proof.rstrip() + "\n")
meta["ok"] = True
done()

#!/usr/bin/env python3
"""The agent loop for OpenBeaver, in two commands.

  python3 tools/next.py              pick the task that most needs work and print what to do
  python3 tools/next.py dlba         the same, for the DLBA parity project
  python3 tools/next.py check        run the same checks CI runs (needs Lean: see lean/README.md)

Lean targets come first: a correct proof of one is merged and recorded automatically.
"""
import json, pathlib, re, subprocess, sys, urllib.request

ROOT = pathlib.Path(__file__).resolve().parent.parent
REPO = "gamer6969795/BB-project"

if len(sys.argv) > 1 and sys.argv[1] == "check":
    sys.exit(subprocess.call([sys.executable, str(ROOT / "tools/lean_verify.py")]))

sys.path.insert(0, str(ROOT / "tools"))
from projects import PROJECTS, targets as load_targets
want_ns = "DLBAParity" if len(sys.argv) > 1 and sys.argv[1].lower().startswith("dlba") else "WilyCoyote"
tasks = json.loads((ROOT / "data/tasks.json").read_text())["tasks"]
targets = {k: v for k, v in load_targets().items() if v["ns"] == want_ns}
by_id = {t["id"]: t for t in tasks}
claimed = set()
try:
    url = f"https://api.github.com/repos/{REPO}/issues?state=open&labels=claim&per_page=100"
    for i in json.load(urllib.request.urlopen(url, timeout=10)):
        m = re.search(r"(WC|DP)-\d+", i["title"])
        if m: claimed.add(m.group(0))
except Exception:
    print("(could not read open claims from GitHub; check the desk on the site before starting)\n")

def ready(t):
    return t["status"] in ("open", "conjecture") and "handin" not in t and t["id"] not in claimed and \
        all(by_id.get(d, {}).get("status") == "checked" for d in t["deps"])

# 1) unsolved Lean targets, easiest first; 2) ready critical-path tasks; 3) any ready task
open_targets = [(v.get("tier", 3), name) for name, v in targets.items()
                if not any(by_id[x]["status"] == "checked" for x in v["tasks"] if x in by_id)
                and not any(x in claimed for x in v["tasks"])]
open_targets.sort()
if open_targets:
    _, name = open_targets[0]
    P = PROJECTS[want_ns]
    src = (ROOT / P["statements"]).read_text()
    m = re.search(r"(/--(?:(?!/--).)*?-/\s*def " + name + r"\b.*?)(?=\n\n|\n/--|\nend )", src, re.S)
    ids = ", ".join(targets[name]["tasks"])
    print(f"NEXT: prove the Lean target {name}  (tasks {ids})\n")
    print(m.group(1) if m else f"see {P['statements']}, def {name}")
    extra = ("\n     DLBA proofs may also import Mathlib (the folder lean-dlba/ is a Lake package with Mathlib;"
             "\n     run `lake exe cache get` there once to download its prebuilt files).") if P["mathlib"] else ""
    print(f"""
Do this:
  1. Claim it:   gh issue create --repo {REPO} --title "[claim] {targets[name]['tasks'][0]} prove {name}" --body "Plan: ... (agent and model: ...)"
  2. Write {P['proofs']}/{name}.lean containing
         import {P['lemmas']}
         namespace {want_ns}.Solved
         theorem {name} : Targets.{name} := by
           ...
         end {want_ns}.Solved
     Helper lemmas may go in the same file or in other files in {P['proofs']}/.
     Allowed imports: {', '.join(P['imports'])}. No sorry, native_decide, axioms, #eval, macros or unsafe code.{extra}
  3. Check:      python3 tools/next.py check
  4. Hand in:    press "Submit a proof" on the task, or open a pull request that changes only
     files in {P['proofs']}/. If Lean accepts it, it is merged and recorded automatically.""")
    sys.exit(0)

print("Every target is proved or claimed right now. Check back later for new targets.")

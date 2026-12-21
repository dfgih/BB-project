#!/usr/bin/env python3
"""Record Lean-verified results on the board.

  python3 tools/record_solved.py result.json [YYYY-MM-DD]

result.json comes from tools/lean_verify.py. For every solved target listed in
lean/targets.json, its tasks become "checked", and the verdict records who proved it:
the GitHub account behind the pull request that added the proof file (or the author of the
"Submit a Lean proof" issue, from the commit's Submitted-by line) (looked up with
git history and the GitHub API when available, falling back to the commit author).
Only target names that exist in lean/targets.json are accepted. Prints what changed."""
import json, os, pathlib, re, subprocess, sys, datetime
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from projects import proof_path, theorem_of
root = pathlib.Path(__file__).resolve().parent.parent
res = json.loads(pathlib.Path(sys.argv[1]).read_text())
date = sys.argv[2] if len(sys.argv) > 2 else datetime.date.today().isoformat()
targets = json.loads((root / "lean/targets.json").read_text())["targets"]
if not res.get("ok"): sys.exit("result not ok; nothing recorded")
def sh(*a):
    r = subprocess.run(a, capture_output=True, text=True, cwd=root)
    return r.stdout.strip() if r.returncode == 0 else ""

def solver_of(path):
    """GitHub login and pull request number for the commit that first added `path`."""
    shas = sh("git", "log", "--diff-filter=A", "--format=%H", "--", path).split()
    if not shas: return None, None
    sha = shas[-1]
    body = sh("git", "log", "-1", "--format=%B", sha)
    by = re.search(r"^Submitted-by: ([A-Za-z0-9-]+)$", body, flags=re.M)
    num = re.search(r"^Submission-issue: (\d+)$", body, flags=re.M)
    if by: return by.group(1), ("issue", int(num.group(1))) if num else None
    repo = os.environ.get("GITHUB_REPOSITORY", "gamer6969795/BB-project")
    try:
        pulls = json.loads(sh("gh", "api", f"repos/{repo}/commits/{sha}/pulls") or "[]")
        if pulls: return pulls[0]["user"]["login"], pulls[0]["number"]
    except (json.JSONDecodeError, KeyError, IndexError):
        pass
    return sh("git", "log", "-1", "--format=%an", sha) or None, None

tp = root / "data/tasks.json"
tasks = json.loads(tp.read_text())
changed = []
for name in res.get("solved", []):
    if name not in targets: continue
    proof = proof_path(name)
    verdict = {"by": "Lean (automatic)", "date": date, "target": name, "proof": proof,
               "theorem": theorem_of(name)}
    solver, pr = solver_of(proof)
    if solver: verdict["solver"] = solver
    if isinstance(pr, tuple): verdict["issue"] = pr[1]
    elif pr: verdict["pr"] = pr
    for t in tasks["tasks"]:
        if t["id"] in targets[name]["tasks"] and t["status"] != "checked":
            t["status"] = "checked"; t["verdict"] = verdict; t["verdictDate"] = date
            t.pop("handin", None)
            changed.append(f"{t['id']} checked ({name})")
if changed:
    tp.write_text(json.dumps(tasks, ensure_ascii=False, indent=1) + "\n")
print("\n".join(changed) or "nothing new")

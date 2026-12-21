#!/usr/bin/env python3
"""Write data/statements.json: the exact Lean text of every target (docstring and definition),
so the board can build a self-contained "Copy AI prompt" for each task.

  python3 tools/make_statements.py > data/statements.json
"""
import json, pathlib, re

ROOT = pathlib.Path(__file__).resolve().parent.parent
import sys
sys.path.insert(0, str(ROOT / "tools"))
from projects import PROJECTS, targets as load_targets
targets = load_targets()
out = {}
for name, v in targets.items():
    src = (ROOT / PROJECTS[v["ns"]]["statements"]).read_text()
    m = re.search(r"(/--(?:(?!/--).)*?-/\n)?def " + re.escape(name) + r" : Prop :=.*?(?=\n\s*\n|\nend )", src, flags=re.S)
    if m: out[name] = m.group(0).strip()
print(json.dumps(out, ensure_ascii=False, indent=1))

"""The Lean projects on the board, in one place (used by every tool).

Each target in lean/targets.json names its project with "ns" (default WilyCoyote).
A proof of target T is the theorem <ns>.Solved.T, of exactly type <ns>.Targets.T,
in the file proof_path(T).
"""
import json, pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent

PROJECTS = {
    "WilyCoyote": {
        "id": "wily-coyote",
        "package": ROOT / "lean",                       # Lake package that builds the proofs
        "proofs": "lean/WilyCoyote/Proofs",             # proof folder, relative to ROOT
        "module": "WilyCoyote.Proofs",                  # module prefix of proof files
        "imports": ["WilyCoyote"],                      # allowed import roots in proof files
        "statements": "lean/WilyCoyote/Targets.lean",
        "lemmas": "WilyCoyote.Lemmas",
        "mathlib": False,
    },
    "DLBAParity": {
        "id": "dlba-parity",
        "package": ROOT / "lean-dlba",
        "proofs": "lean-dlba/DLBAProofs",
        "module": "DLBAProofs",
        "imports": ["DLBAParity", "DLBAProofs", "Mathlib", "Batteries", "Aesop", "Qq", "Plausible"],
        "statements": "lean/DLBAParity/Targets.lean",
        "lemmas": "DLBAParity.Lemmas",
        "mathlib": True,
    },
}


def targets():
    """{target name: {"tasks": [...], "tier": n, "ns": namespace}}"""
    t = json.loads((ROOT / "lean/targets.json").read_text())["targets"]
    for v in t.values():
        v.setdefault("ns", "WilyCoyote")
    return t


def ns_of(target):
    return targets().get(target, {}).get("ns", "WilyCoyote")


def proof_path(target):
    """Path of the proof file for `target`, relative to ROOT."""
    return f"{PROJECTS[ns_of(target)]['proofs']}/{target}.lean"


def theorem_of(target):
    return f"{ns_of(target)}.Solved.{target}"

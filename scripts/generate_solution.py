"""Write Solution.lean from Challenge.lean.

Solution.lean keeps every definition and every theorem statement of
Challenge.lean character for character. It replaces each `sorry` by a
reference to the theorem of the same name proved in the library
`HeredityCostProofs`. Two statements mention the inductive type `Edge`
declared in the statement file itself, so their short proofs are given in place.

    python scripts/generate_solution.py
"""
from __future__ import annotations
import re
from pathlib import Path

PKG = Path(__file__).resolve().parents[1]
MODULES = ["LedgerBalance", "CompositionalFloor", "ReversibleCopolymer", "AssortmentEntropy",
           "CrossoverPhase", "Counterexamples", "ProofreadingDuality", "BalancedStage",
           "LedgerExtensions", "WorkMinimizer", "ModelSteps", "ClockedMission"]

INLINE = {
    "path_mass": """  induction L with
  | nil => rfl
  | cons e L ih =>
    have he : e.dF = e.dB + e.dW := by cases e <;> rfl
    simp only [List.map_cons, List.sum_cons, ih, he]
    ring
""",
    "comp_waste_is_pairs": """  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with h | h | h | h | h | h <;> subst h <;> decide
""",
}

OPEN, CLOSE = "([{", ")]}"


def binder_names(signature: str) -> list[str]:
    """Names bound by explicit and implicit binders before the top-level colon."""
    names, depth, start, kind, i = [], 0, None, None, 0
    while i < len(signature):
        ch = signature[i]
        if ch in OPEN:
            if depth == 0:
                start, kind = i, ch
            depth += 1
        elif ch in CLOSE:
            depth -= 1
            if depth == 0 and kind in "({":
                group = signature[start + 1:i]
                head = group.split(":", 1)[0]
                names += head.split()
        elif ch == ":" and depth == 0:
            break
        i += 1
    return names


def main() -> None:
    src = (PKG / "Challenge.lean").read_text(encoding="utf-8")
    pattern = re.compile(r"^(theorem\s+(\w+)(.*?):= by\n)  sorry\n", re.S | re.M)

    def fill(m: re.Match) -> str:
        head, name, signature = m.group(1), m.group(2), m.group(3)
        if name in INLINE:
            return head + INLINE[name]
        args = "".join(f" ({n} := {n})" for n in binder_names(signature))
        if name in {"clocked_mission_budget", "clocked_neutral_comparison"}:
            return (head + f"  have result := HeredityCostProofs.{name}{args}\n"
                    + "  unfold HeredityCostProofs.missionSurvival at result\n"
                    + "  unfold missionSurvival\n"
                    + "  exact result\n")
        return head + f"  exact HeredityCostProofs.{name}{args}\n"

    out, count = pattern.subn(fill, src)
    header_end = out.index("/-!")
    imports = out[:header_end].rstrip("\n") + "\n\n" + "".join(
        f"public import HeredityCostProofs.{m}\n" for m in MODULES) + "\n"
    body = out[header_end:]
    body = body.replace(
        "It contains definitions and theorem statements and no proofs:\n"
        "every theorem body is `sorry` here and is proved, with the identical\n"
        "statement, in `Solution.lean`.",
        "This is the solution file: the definitions and statements are those of\n"
        "`Challenge.lean`, character for character, and every theorem is proved.\n"
        "The proofs live in the library `HeredityCostProofs`.")
    assert "sorry" not in body.replace("`sorry`", ""), "a sorry survived"
    (PKG / "Solution.lean").write_text(imports + body, encoding="utf-8", newline="\n")
    print(f"Solution.lean written: {count} theorems")


if __name__ == "__main__":
    main()

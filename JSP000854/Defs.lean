/-
JSP-000854 (Erdős Problem 1027): definitions.

The definitions `groundSet` and `goodSets` are those of
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/1027.lean`).
-/
import Mathlib

namespace JSP000854

variable {α : Type*} [DecidableEq α]

/-- The ground set `X = ⋃_{A ∈ F} A` of a finite family of finite sets. -/
def groundSet (F : Finset (Finset α)) : Finset α := F.biUnion id

open scoped Classical in
/-- The sets `B ⊆ X` which intersect every set in `F`, yet contain none of them. -/
def goodSets (F : Finset (Finset α)) : Finset (Finset α) :=
  (groundSet F).powerset.filter fun B ↦ ∀ A ∈ F, (A ∩ B).Nonempty ∧ ¬ A ⊆ B

end JSP000854

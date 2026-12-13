/-
JSP-000854 (Erdős Problem 1027): statement bridge.

The statement of Erdős Problem 1027 written against Mathlib only, with `groundSet` and `goodSets`
unfolded, together with a version in which "for all sufficiently large `n`" is spelled out as an
explicit threshold.
-/
import JSP000854.Main

namespace JSP000854.Bridge

open Filter Finset

open scoped Classical in
/-- Erdős Problem 1027, stated with Mathlib notions only. -/
theorem erdos_1027_statement : ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ n : ℕ in atTop, ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
      (∀ A ∈ F, A.card = n) → (F.card : ℝ) ≤ c * 2 ^ n →
        δ * 2 ^ (F.biUnion id).card ≤
          (((F.biUnion id).powerset.filter
            fun B ↦ ∀ A ∈ F, (A ∩ B).Nonempty ∧ ¬ A ⊆ B).card : ℝ) :=
  JSP000854.erdos_1027

open scoped Classical in
/-- Erdős Problem 1027 with an explicit threshold: for every `c > 0` there are `δ > 0` and `n₀`
such that for every `n ≥ n₀` and every family `F` of at most `c * 2 ^ n` sets of size `n`, at
least `δ * 2 ^ |⋃ F|` subsets `B` of `⋃ F` meet every member of `F` and contain none. -/
theorem erdos_1027_threshold : ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
      (∀ A ∈ F, A.card = n) → (F.card : ℝ) ≤ c * 2 ^ n →
        δ * 2 ^ (F.biUnion id).card ≤
          (((F.biUnion id).powerset.filter
            fun B ↦ ∀ A ∈ F, (A ∩ B).Nonempty ∧ ¬ A ⊆ B).card : ℝ) := by
  intro c hc
  obtain ⟨δ, hδ, h⟩ := JSP000854.erdos_1027 c hc
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 h
  exact ⟨δ, hδ, n₀, fun n hn α _ F hF hcard => hn₀ n hn α F hF hcard⟩

end JSP000854.Bridge

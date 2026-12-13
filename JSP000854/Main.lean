/-
JSP-000854 (Erdős Problem 1027): main theorem.

Let `c > 0` and let `n` be sufficiently large depending on `c`. If `F` is a family of at most
`c * 2 ^ n` finite sets of size `n` and `X = ⋃ F`, then there are `≫_c 2 ^ |X|` sets `B ⊆ X`
which intersect every set in `F` yet contain none of them.

The statement is the one recorded in `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/1027.lean`).
-/
import JSP000854.Defs
import JSP000854.Proportion

namespace JSP000854

open Filter Finset

/-- **Erdős Problem 1027.** For every `c > 0` there is `δ > 0` such that for all sufficiently
large `n`, every family `F` of at most `c * 2 ^ n` sets of size `n` has at least
`δ * 2 ^ |X|` subsets `B` of its ground set `X = ⋃ F` which intersect every member of `F` and
contain none of them. -/
theorem erdos_1027 : ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ n : ℕ in atTop, ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
      (∀ A ∈ F, A.card = n) → (F.card : ℝ) ≤ c * 2 ^ n →
        δ * 2 ^ (groundSet F).card ≤ (goodSets F).card := by
  intro c hc
  obtain ⟨δ, hδ, n₀, h⟩ := proper_proportion c hc
  refine ⟨δ, hδ, eventually_atTop.2 ⟨n₀, fun n hn α _ F hF hcard => ?_⟩⟩
  classical
  -- work on the subtype of the ground set
  have hsub : ∀ A ∈ F, A ⊆ groundSet F := fun A hA =>
    Finset.subset_biUnion_of_mem id hA
  let F' : Finset (Finset (groundSet F)) := F.image fun A => A.subtype (· ∈ groundSet F)
  have hF' : ∀ A' ∈ F', #A' = n := by
    intro A' hA'
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hA'
    rw [card_subtype, filter_true_of_mem (fun x hx => hsub A hA hx)]
    exact hF A hA
  have hcard' : (#F' : ℝ) ≤ c * 2 ^ n :=
    le_trans (by exact_mod_cast card_image_le) hcard
  have key := h n hn (groundSet F) F' hF' hcard'
  rw [Fintype.card_coe] at key
  refine key.trans ?_
  rw [Nat.cast_le]
  refine card_le_card_of_injOn
    (fun χ => (univ.filter fun v => χ v = true).map (Function.Embedding.subtype _)) ?_ ?_
  · intro χ hχ
    have hχ' : Proper F' χ := (mem_filter.1 (mem_coe.1 hχ)).2
    rw [mem_coe]
    unfold goodSets
    rw [mem_filter, mem_powerset]
    refine ⟨?_, fun A hA => ?_⟩
    · intro x hx
      obtain ⟨v, -, rfl⟩ := mem_map.1 hx
      exact v.2
    · obtain ⟨⟨v, hv, hvt⟩, ⟨w, hw, hwf⟩⟩ := hχ' _ (mem_image_of_mem _ hA)
      rw [mem_subtype] at hv hw
      refine ⟨⟨v, mem_inter.2 ⟨hv, mem_map.2 ⟨v, mem_filter.2 ⟨mem_univ _, hvt⟩, rfl⟩⟩⟩, ?_⟩
      intro hAB
      obtain ⟨u, hu, huw⟩ := mem_map.1 (hAB hw)
      have huw' : u = w := Subtype.ext huw
      rw [huw'] at hu
      have := (mem_filter.1 hu).2
      rw [hwf] at this
      exact Bool.noConfusion this
  · intro χ _ χ' _ heq
    have heq' := Finset.map_injective _ heq
    funext v
    have hv := Finset.ext_iff.1 heq' v
    simp only [mem_filter, mem_univ, true_and] at hv
    cases h1 : χ v <;> cases h2 : χ' v <;> simp_all

end JSP000854

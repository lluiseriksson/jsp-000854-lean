/-
JSP-000854 (Erdős Problem 1027): the sample space and its counting lemmas.

A sample point assigns to every vertex a colour (`Bool`) and a label in `Fin n`. A vertex is
*undecided* when its label is below a threshold `s`, so a uniformly random sample point leaves
each vertex undecided with probability `s / n` and otherwise colours it uniformly at random.
All probabilities are expressed as cardinalities of subsets of `V → Bool × Fin n`.
-/
import Mathlib

namespace JSP000854

open Finset

noncomputable section

open Classical

variable {V : Type*} [Fintype V] {n : ℕ}

/-- A sample point: a colour and a label for every vertex. -/
abbrev Sample (V : Type*) (n : ℕ) := V → Bool × Fin n

/-! ### Counting at a single vertex -/

lemma pt_univ_le (P : Bool × Fin n → Prop) :
    (#{x : Bool × Fin n | P x} : ℝ) ≤ 2 * n := by
  have h : #{x : Bool × Fin n | P x} ≤ 2 * n := by
    refine (card_filter_le _ _).trans ?_
    simp
  exact_mod_cast h

lemma card_mid_le (s : ℕ) : #{x : Bool × Fin n | (x.2 : ℕ) < s} ≤ 2 * s := by
  have h : #{x : Bool × Fin n | (x.2 : ℕ) < s} ≤ #((univ : Finset Bool) ×ˢ range s) := by
    refine card_le_card_of_injOn (fun x => (x.1, (x.2 : ℕ))) ?_ ?_
    · intro x hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
      simp [hx]
    · rintro ⟨a, i⟩ - ⟨b, j⟩ - h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Fin.ext h.2)
  simpa using h

lemma card_lo_le (s : ℕ) (b : Bool) :
    #{x : Bool × Fin n | ¬ (x.2 : ℕ) < s ∧ x.1 = b} ≤ n - s := by
  have h : #{x : Bool × Fin n | ¬ (x.2 : ℕ) < s ∧ x.1 = b} ≤ #(Ico s n) := by
    refine card_le_card_of_injOn (fun x => (x.2 : ℕ)) ?_ ?_
    · intro x hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, not_lt] at hx
      simp [hx.1]
    · rintro ⟨a, i⟩ hx ⟨a', j⟩ hy h
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
      simp only at h
      exact Prod.ext (hx.2.trans hy.2.symm) (Fin.ext h)
  simpa using h

lemma card_lm_le (s : ℕ) (hs : s ≤ n) (b : Bool) :
    #{x : Bool × Fin n | ¬ (x.2 : ℕ) < s → x.1 = b} ≤ n + s := by
  have hsub : ({x : Bool × Fin n | ¬ (x.2 : ℕ) < s → x.1 = b} : Finset _) ⊆
      (univ.filter fun x : Bool × Fin n => (x.2 : ℕ) < s) ∪
        (univ.filter fun x : Bool × Fin n => ¬ (x.2 : ℕ) < s ∧ x.1 = b) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and, mem_union] at hx ⊢
    by_cases h : (x.2 : ℕ) < s
    · exact Or.inl h
    · exact Or.inr ⟨h, hx h⟩
  have := (card_le_card hsub).trans (card_union_le _ _)
  have h1 := card_mid_le (n := n) s
  have h2 := card_lo_le (n := n) s b
  omega

lemma card_snd_le (j : Fin n) : #{x : Bool × Fin n | x.2 = j} ≤ 2 := by
  have h : #{x : Bool × Fin n | x.2 = j} ≤ #(univ : Finset Bool) := by
    refine card_le_card_of_injOn (fun x => x.1) (fun _ _ => by simp) ?_
    rintro ⟨a, i⟩ hx ⟨a', i'⟩ hy h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    simp only at h
    exact Prod.ext h (hx.trans hy.symm)
  simpa using h

lemma card_fst_le (b : Bool) : #{x : Bool × Fin n | x.1 = b} ≤ n := by
  have h : #{x : Bool × Fin n | x.1 = b} ≤ #(univ : Finset (Fin n)) := by
    refine card_le_card_of_injOn (fun x => x.2) (fun _ _ => by simp) ?_
    rintro ⟨a, i⟩ hx ⟨a', i'⟩ hy h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    simp only at h
    exact Prod.ext (hx.trans hy.symm) h
  simpa using h

section Real

variable {s : ℕ}

lemma pt_mid_le (hn : 0 < n) (P : Bool × Fin n → Prop) (hP : ∀ x, P x → (x.2 : ℕ) < s) :
    (#{x : Bool × Fin n | P x} : ℝ) ≤ (s : ℝ) / n * (2 * n) := by
  have h : #{x : Bool × Fin n | P x} ≤ 2 * s :=
    (card_le_card (fun x hx => by
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact hP x hx)).trans (card_mid_le s)
  have h' : (#{x : Bool × Fin n | P x} : ℝ) ≤ 2 * s := by exact_mod_cast h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : (s : ℝ) / n * (2 * n) = 2 * s := by field_simp
  rw [this]
  exact h'

lemma pt_lo_le (hn : 0 < n) (hs : s ≤ n) (b : Bool) (P : Bool × Fin n → Prop)
    (hP : ∀ x, P x → ¬ (x.2 : ℕ) < s ∧ x.1 = b) :
    (#{x : Bool × Fin n | P x} : ℝ) ≤ (1 - (s : ℝ) / n) / 2 * (2 * n) := by
  have h : #{x : Bool × Fin n | P x} ≤ n - s :=
    (card_le_card (fun x hx => by
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact hP x hx)).trans (card_lo_le s b)
  have h' : (#{x : Bool × Fin n | P x} : ℝ) ≤ ((n - s : ℕ) : ℝ) := by exact_mod_cast h
  rw [Nat.cast_sub hs] at h'
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : (1 - (s : ℝ) / n) / 2 * (2 * n) = n - s := by field_simp
  rw [this]
  exact h'

lemma pt_lm_le (hn : 0 < n) (hs : s ≤ n) (b : Bool) (P : Bool × Fin n → Prop)
    (hP : ∀ x, P x → ¬ (x.2 : ℕ) < s → x.1 = b) :
    (#{x : Bool × Fin n | P x} : ℝ) ≤ (1 + (s : ℝ) / n) / 2 * (2 * n) := by
  have h : #{x : Bool × Fin n | P x} ≤ n + s :=
    (card_le_card (fun x hx => by
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact hP x hx)).trans (card_lm_le s hs b)
  have h' : (#{x : Bool × Fin n | P x} : ℝ) ≤ n + s := by exact_mod_cast h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : (1 + (s : ℝ) / n) / 2 * (2 * n) = n + s := by field_simp
  rw [this]
  exact h'

end Real

/-! ### Counting product events -/

/-- The number of functions with prescribed pointwise constraints is a product. -/
lemma card_pi_eq {β : Type*} [Fintype β] (S : V → Finset β)
    [DecidablePred fun ω : V → β => ∀ v, ω v ∈ S v] :
    #(univ.filter fun ω : V → β => ∀ v, ω v ∈ S v) = ∏ v, #(S v) := by
  rw [← Fintype.card_piFinset]
  congr 1
  ext ω
  simp [Fintype.mem_piFinset]

/-- Product events, with pointwise densities `ρ v`. -/
lemma card_pred_le (Q : V → Bool × Fin n → Prop) (ρ : V → ℝ)
    (h : ∀ v, (#{x : Bool × Fin n | Q v x} : ℝ) ≤ ρ v * (2 * n)) :
    (#{ω : Sample V n | ∀ v, Q v (ω v)} : ℝ) ≤ (∏ v, ρ v) * (2 * (n : ℝ)) ^ Fintype.card V := by
  have h1 : #{ω : Sample V n | ∀ v, Q v (ω v)} = ∏ v, #{x : Bool × Fin n | Q v x} := by
    rw [← card_pi_eq]
    congr 1
    ext ω
    simp
  rw [h1, Nat.cast_prod]
  calc ∏ v, (#{x : Bool × Fin n | Q v x} : ℝ) ≤ ∏ v, ρ v * (2 * n) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun v _ => h v)
    _ = (∏ v, ρ v) * (2 * (n : ℝ)) ^ Fintype.card V := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

lemma prod_ite_mem_const {R : Type*} [CommMonoid R] (e : Finset V) (x : R) :
    ∏ v, (if v ∈ e then x else 1) = x ^ #e := by
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- Monotonicity of counts, for arbitrary decidability instances. -/
lemma card_mono_real {A B : Sample V n → Prop} {dA : DecidablePred A} {dB : DecidablePred B}
    (h : ∀ ω, A ω → B ω) : (#(univ.filter A) : ℝ) ≤ #(univ.filter B) := by
  exact_mod_cast card_le_card (fun ω hω => by
    simp only [mem_filter, mem_univ, true_and] at hω ⊢
    exact h ω hω)

/-- Union bound. -/
lemma card_exists_le {ι : Type*} (I : Finset ι) (P : ι → Sample V n → Prop) (B : ℝ)
    (h : ∀ i ∈ I, (#{ω : Sample V n | P i ω} : ℝ) ≤ B) :
    (#{ω : Sample V n | ∃ i ∈ I, P i ω} : ℝ) ≤ #I * B := by
  have hsub : ({ω : Sample V n | ∃ i ∈ I, P i ω} : Finset _) ⊆
      I.biUnion (fun i => ({ω : Sample V n | P i ω} : Finset _)) := by
    intro ω
    simp
  have h1 : #{ω : Sample V n | ∃ i ∈ I, P i ω} ≤ ∑ i ∈ I, #{ω : Sample V n | P i ω} :=
    (card_le_card hsub).trans card_biUnion_le
  calc (#{ω : Sample V n | ∃ i ∈ I, P i ω} : ℝ)
      ≤ ∑ i ∈ I, (#{ω : Sample V n | P i ω} : ℝ) := by exact_mod_cast h1
    _ ≤ ∑ _i ∈ I, B := Finset.sum_le_sum h
    _ = #I * B := by simp

end

end JSP000854

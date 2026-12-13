/-
JSP-000854 (Erdős Problem 1027): the counting bounds and the core theorem.

For a family `F` of at most `c * 2 ^ n` sets of size `n` on a finite vertex type `V`, at least a
fixed positive proportion of all colourings `V → Bool` are proper, once `n` is large in terms of
`c`.
-/
import JSP000854.Events

namespace JSP000854

open Finset

noncomputable section

open Classical

variable {V : Type*} [Fintype V] {n : ℕ} {s : ℕ}

/-! ### Probabilities of the elementary events -/

/-- A fixed edge is fully decided and monochromatic of a fixed colour. -/
lemma card_bad1_pt (hn : 0 < n) (hs : s ≤ n) (e : Finset V) (he : #e = n) (b : Bool) :
    (#{ω : Sample V n | ∀ v ∈ e, ¬ ((ω v).2 : ℕ) < s ∧ (ω v).1 = b} : ℝ) ≤
      ((1 - (s : ℝ) / n) / 2) ^ n * (2 * (n : ℝ)) ^ Fintype.card V := by
  have h := card_pred_le (V := V) (n := n)
    (fun v x => v ∈ e → (¬ (x.2 : ℕ) < s ∧ x.1 = b))
    (fun v => if v ∈ e then (1 - (s : ℝ) / n) / 2 else 1) ?_
  · rw [prod_ite_mem_const, he] at h
    convert h
  · intro v
    by_cases hv : v ∈ e
    · rw [ite_eq_left hv]
      exact pt_lo_le hn hs b _ (fun x hx => hx hv)
    · rw [ite_eq_right hv, one_mul]
      exact pt_univ_le _

/-- A fixed edge survives in colour `true`, another one in colour `false`, and they meet. -/
lemma card_bad2_pt (hn : 0 < n) (h4 : 4 * s ≤ n) (e g : Finset V) (he : #e = n) (hg : #g = n)
    (hne : (e ∩ g).Nonempty) :
    (#{ω : Sample V n | Surv s ω true e ∧ Surv s ω false g} : ℝ) ≤
      ((1 + (s : ℝ) / n) / 2) ^ n * ((1 + (s : ℝ) / n) / 2) ^ n * (4 * ((s : ℝ) / n)) *
        (2 * (n : ℝ)) ^ Fintype.card V := by
  have hs : s ≤ n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : (0 : ℝ) ≤ (s : ℝ) / n := by positivity
  have hp1 : 4 * ((s : ℝ) / n) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hn']
    exact_mod_cast h4
  have h := card_pred_le (V := V) (n := n)
    (fun v x => (v ∈ e → ¬ (x.2 : ℕ) < s → x.1 = true) ∧ (v ∈ g → ¬ (x.2 : ℕ) < s → x.1 = false))
    (fun v => (if v ∈ e then (1 + (s : ℝ) / n) / 2 else 1) *
      (if v ∈ g then (1 + (s : ℝ) / n) / 2 else 1) *
      (if v ∈ e ∩ g then 4 * ((s : ℝ) / n) else 1)) ?_
  · rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, prod_ite_mem_const, prod_ite_mem_const,
      prod_ite_mem_const, he, hg] at h
    refine (card_mono_real (fun ω hω v => ⟨hω.1 v, hω.2 v⟩)).trans (h.trans ?_)
    have hpow : (4 * ((s : ℝ) / n)) ^ #(e ∩ g) ≤ 4 * ((s : ℝ) / n) :=
      pow_le_of_le_one (by positivity) hp1 (Finset.card_ne_zero.2 hne)
    gcongr
  · intro v
    by_cases hve : v ∈ e
    · by_cases hvg : v ∈ g
      · rw [ite_eq_left hve, ite_eq_left hvg, ite_eq_left (mem_inter.2 ⟨hve, hvg⟩)]
        have h1 := pt_mid_le (n := n) (s := s) hn
          (fun x => (v ∈ e → ¬ (x.2 : ℕ) < s → x.1 = true) ∧
            (v ∈ g → ¬ (x.2 : ℕ) < s → x.1 = false)) (fun x hx => by
              by_contra hm
              have h1 := hx.1 hve hm
              have h2 := hx.2 hvg hm
              rw [h1] at h2
              exact Bool.noConfusion h2)
        refine h1.trans ?_
        have : (s : ℝ) / n ≤ (1 + (s : ℝ) / n) / 2 * ((1 + (s : ℝ) / n) / 2) *
            (4 * ((s : ℝ) / n)) := by nlinarith [mul_nonneg hp0 hp0, mul_nonneg hp0 (mul_nonneg hp0 hp0)]
        exact mul_le_mul_of_nonneg_right this (by positivity)
      · rw [ite_eq_left hve, ite_eq_right hvg,
          ite_eq_right (fun h => hvg (mem_inter.1 h).2), mul_one, mul_one]
        exact pt_lm_le hn hs true _ (fun x hx => hx.1 hve)
    · by_cases hvg : v ∈ g
      · rw [ite_eq_right hve, ite_eq_left hvg,
          ite_eq_right (fun h => hve (mem_inter.1 h).1), one_mul, mul_one]
        exact pt_lm_le hn hs false _ (fun x hx => hx.2 hvg)
      · rw [ite_eq_right hve, ite_eq_right hvg,
          ite_eq_right (fun h => hve (mem_inter.1 h).1), one_mul, mul_one, one_mul]
        exact pt_univ_le _

/-- A fixed edge survives in a fixed colour and a fixed vertex of it is undecided. -/
lemma card_bad3_pt (hn : 0 < n) (hs : s ≤ n) (e : Finset V) (he : #e = n) (b : Bool) (v₀ : V)
    (hv₀ : v₀ ∈ e) :
    (#{ω : Sample V n | Surv s ω b e ∧ ((ω v₀).2 : ℕ) < s} : ℝ) ≤
      ((1 + (s : ℝ) / n) / 2) ^ n * (2 * ((s : ℝ) / n)) * (2 * (n : ℝ)) ^ Fintype.card V := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : (0 : ℝ) ≤ (s : ℝ) / n := by positivity
  have h := card_pred_le (V := V) (n := n)
    (fun v x => (v ∈ e → ¬ (x.2 : ℕ) < s → x.1 = b) ∧ (v = v₀ → (x.2 : ℕ) < s))
    (fun v => (if v ∈ e then (1 + (s : ℝ) / n) / 2 else 1) *
      (if v = v₀ then 2 * ((s : ℝ) / n) else 1)) ?_
  · rw [Finset.prod_mul_distrib, prod_ite_mem_const, he, Finset.prod_ite_eq' univ v₀,
      ite_eq_left (mem_univ _)] at h
    exact (card_mono_real (fun ω hω v => ⟨hω.1 v, fun hv => hv ▸ hω.2⟩)).trans h
  · intro v
    by_cases hv : v = v₀
    · rw [ite_eq_left (hv ▸ hv₀), ite_eq_left hv]
      have h1 := pt_mid_le (n := n) (s := s) hn
        (fun x => (v ∈ e → ¬ (x.2 : ℕ) < s → x.1 = b) ∧ (v = v₀ → (x.2 : ℕ) < s))
        (fun x hx => hx.2 hv)
      refine h1.trans ?_
      have : (s : ℝ) / n ≤ (1 + (s : ℝ) / n) / 2 * (2 * ((s : ℝ) / n)) := by
        nlinarith [mul_nonneg hp0 hp0]
      exact mul_le_mul_of_nonneg_right this (by positivity)
    · rw [ite_eq_right hv, mul_one]
      by_cases hve : v ∈ e
      · rw [ite_eq_left hve]
        exact pt_lm_le hn hs b _ (fun x hx => hx.1 hve)
      · rw [ite_eq_right hve, one_mul]
        exact pt_univ_le _

/-! ### Union bounds -/

variable {F : Finset (Finset V)}

lemma card_bad1_le (hn : 0 < n) (hs : s ≤ n) (hF : ∀ A ∈ F, #A = n) :
    (#{ω : Sample V n | Bad1 F s ω} : ℝ) ≤
      (#F * 2 : ℕ) * (((1 - (s : ℝ) / n) / 2) ^ n * (2 * (n : ℝ)) ^ Fintype.card V) := by
  have h := card_exists_le (V := V) (n := n) (F ×ˢ (univ : Finset Bool))
    (fun i ω => ∀ v ∈ i.1, ¬ ((ω v).2 : ℕ) < s ∧ (ω v).1 = i.2)
    (((1 - (s : ℝ) / n) / 2) ^ n * (2 * (n : ℝ)) ^ Fintype.card V)
    (fun i hi => by convert card_bad1_pt hn hs i.1 (hF _ (mem_product.1 hi).1) i.2)
  simpa [Bad1] using h

lemma card_bad2_le (hn : 0 < n) (h4 : 4 * s ≤ n) (hF : ∀ A ∈ F, #A = n) :
    (#{ω : Sample V n | Bad2 F s ω} : ℝ) ≤
      (#F * #F : ℕ) * (((1 + (s : ℝ) / n) / 2) ^ n * ((1 + (s : ℝ) / n) / 2) ^ n *
        (4 * ((s : ℝ) / n)) * (2 * (n : ℝ)) ^ Fintype.card V) := by
  have h := card_exists_le (V := V) (n := n) (F ×ˢ F)
    (fun i ω => (i.1 ∩ i.2).Nonempty ∧ Surv s ω true i.1 ∧ Surv s ω false i.2)
    (((1 + (s : ℝ) / n) / 2) ^ n * ((1 + (s : ℝ) / n) / 2) ^ n *
        (4 * ((s : ℝ) / n)) * (2 * (n : ℝ)) ^ Fintype.card V) ?_
  · simpa [Bad2] using h
  · intro i hi
    obtain ⟨h1, h2⟩ := mem_product.1 hi
    by_cases hne : (i.1 ∩ i.2).Nonempty
    · exact (card_mono_real (fun ω hω => hω.2)).trans
        (card_bad2_pt hn h4 i.1 i.2 (hF _ h1) (hF _ h2) hne)
    · refine (card_mono_real (B := fun _ => False) (dB := fun _ => instDecidableFalse)
        (fun ω hω => hne hω.1)).trans ?_
      simp only [filter_false, card_empty, Nat.cast_zero]
      positivity

lemma sum_Zc_le (hn : 0 < n) (hs : s ≤ n) (hF : ∀ A ∈ F, #A = n) :
    (∑ ω : Sample V n, (Zc F s ω : ℝ)) ≤
      (#F * 2 : ℕ) * (n * (((1 + (s : ℝ) / n) / 2) ^ n * (2 * ((s : ℝ) / n)) *
        (2 * (n : ℝ)) ^ Fintype.card V)) := by
  have hswap : (∑ ω : Sample V n, (Zc F s ω : ℝ)) =
      ∑ i ∈ F ×ˢ (univ : Finset Bool), ∑ v ∈ i.1,
        (#{ω : Sample V n | Surv s ω i.2 i.1 ∧ ((ω v).2 : ℕ) < s} : ℝ) := by
    unfold Zc
    push_cast
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_boole]
  rw [hswap]
  calc ∑ i ∈ F ×ˢ (univ : Finset Bool), ∑ v ∈ i.1,
        (#{ω : Sample V n | Surv s ω i.2 i.1 ∧ ((ω v).2 : ℕ) < s} : ℝ)
      ≤ ∑ i ∈ F ×ˢ (univ : Finset Bool), ∑ _v ∈ i.1,
        (((1 + (s : ℝ) / n) / 2) ^ n * (2 * ((s : ℝ) / n)) *
          (2 * (n : ℝ)) ^ Fintype.card V) := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun v hv => ?_
        convert card_bad3_pt hn hs i.1 (hF _ (mem_product.1 hi).1) i.2 v hv
    _ = ∑ _i ∈ F ×ˢ (univ : Finset Bool), (n * (((1 + (s : ℝ) / n) / 2) ^ n *
          (2 * ((s : ℝ) / n)) * (2 * (n : ℝ)) ^ Fintype.card V)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.sum_const, hF _ (mem_product.1 hi).1, nsmul_eq_mul]
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp

/-- Markov's inequality for `Zc`. -/
lemma card_bad3_mul_le (D : ℕ) :
    ((D : ℝ) + 1) * (#{ω : Sample V n | D < Zc F s ω} : ℝ) ≤ ∑ ω : Sample V n, (Zc F s ω : ℝ) := by
  have h : (D + 1) * #{ω : Sample V n | D < Zc F s ω} ≤ ∑ ω : Sample V n, Zc F s ω := by
    calc (D + 1) * #{ω : Sample V n | D < Zc F s ω}
        = ∑ _ω ∈ ({ω : Sample V n | D < Zc F s ω} : Finset _), (D + 1) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ ω ∈ ({ω : Sample V n | D < Zc F s ω} : Finset _), Zc F s ω := by
          refine Finset.sum_le_sum fun ω hω => ?_
          simp only [mem_filter, mem_univ, true_and] at hω
          omega
      _ ≤ ∑ ω : Sample V n, Zc F s ω :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  exact_mod_cast h

end

end JSP000854

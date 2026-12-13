/-
JSP-000854 (Erdős Problem 1027): a positive proportion of all colourings is proper.
-/
import JSP000854.Core

namespace JSP000854

open Finset

noncomputable section

open Classical

/-- At least half of the sample points are good, for suitable parameters. -/
lemma half_le_card_good {V : Type*} [Fintype V] {n s D : ℕ} {c E : ℝ} {F : Finset (Finset V)}
    (hc : 0 < c) (hn : 0 < n) (h4 : 4 * s ≤ n) (hs1 : 1 ≤ s) (hs8 : 8 * c ≤ s)
    (hE : Real.exp s ≤ E) (hnE : 32 * c ^ 2 * E ^ 2 * s ≤ n) (hD : 32 * c * s * E ≤ D)
    (hF : ∀ A ∈ F, #A = n) (hcard : (#F : ℝ) ≤ c * 2 ^ n) :
    (2 * (n : ℝ)) ^ Fintype.card V / 2 ≤
      (#{ω : Sample V n | ¬ Bad1 F s ω ∧ ¬ Bad2 F s ω ∧ Zc F s ω ≤ D} : ℝ) := by
  have hs : s ≤ n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  set p : ℝ := (s : ℝ) / n with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one hn']
    exact_mod_cast hs
  have hnp : (n : ℝ) * p = s := by rw [hp]; field_simp
  set T : ℝ := (2 * (n : ℝ)) ^ Fintype.card V with hT
  have hT0 : 0 ≤ T := by positivity
  have hE0 : 0 < E := lt_of_lt_of_le (Real.exp_pos _) hE
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hF0 : (0 : ℝ) ≤ #F := Nat.cast_nonneg _
  -- `(1 + p) ^ n ≤ E` and `(1 - p) ^ n * (1 + s) ≤ 1`
  have hup : (1 + p) ^ n ≤ E := by
    have h1 : (1 + p) ^ n ≤ Real.exp p ^ n :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp p]) n
    rw [← Real.exp_nat_mul, hnp] at h1
    exact h1.trans hE
  have hlow : (1 - p) ^ n * (1 + s) ≤ 1 := by
    have h1 : 1 + (s : ℝ) ≤ (1 + p) ^ n := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ p by linarith) n
      rwa [hnp] at this
    have h2 : (1 - p) ^ n * (1 + p) ^ n ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by nlinarith) (by nlinarith)
    exact le_trans (mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) n)) h2
  -- `#F * x ^ n ≤ c * E` where `x = (1 + p) / 2`
  have hFx : (#F : ℝ) * ((1 + p) / 2) ^ n ≤ c * E := by
    rw [div_pow]
    calc (#F : ℝ) * ((1 + p) ^ n / 2 ^ n) ≤ c * 2 ^ n * (E / 2 ^ n) := by
          gcongr
      _ = c * E := by field_simp
  have hFx0 : 0 ≤ (#F : ℝ) * ((1 + p) / 2) ^ n := by positivity
  -- first bad event
  have b1 : (#{ω : Sample V n | Bad1 F s ω} : ℝ) ≤ T / 4 := by
    refine (card_bad1_le hn hs hF).trans ?_
    have h1 : (#F : ℝ) * ((1 - p) / 2) ^ n ≤ c * (1 - p) ^ n := by
      rw [div_pow]
      calc (#F : ℝ) * ((1 - p) ^ n / 2 ^ n) ≤ c * 2 ^ n * ((1 - p) ^ n / 2 ^ n) := by
            gcongr
        _ = c * (1 - p) ^ n := by field_simp
    have h2 : 8 * (c * (1 - p) ^ n) ≤ 1 := by
      have h3 : (0 : ℝ) ≤ (1 - p) ^ n := pow_nonneg (by linarith) n
      nlinarith
    push_cast
    nlinarith
  -- second bad event
  have b2 : (#{ω : Sample V n | Bad2 F s ω} : ℝ) ≤ T / 8 := by
    refine (card_bad2_le hn h4 hF).trans ?_
    have h1 : ((#F : ℝ) * ((1 + p) / 2) ^ n) * ((#F : ℝ) * ((1 + p) / 2) ^ n) ≤
        (c * E) * (c * E) := mul_le_mul hFx hFx hFx0 (by positivity)
    have h2 : (c * E) * (c * E) * (4 * p) ≤ 1 / 8 := by
      rw [hp]
      rw [show c * E * (c * E) * (4 * ((s : ℝ) / n)) = (4 * c ^ 2 * E ^ 2 * s) / n by ring]
      rw [div_le_iff₀ hn']
      linarith
    have h3 : ((#F : ℝ) * ((1 + p) / 2) ^ n) * ((#F : ℝ) * ((1 + p) / 2) ^ n) * (4 * p) ≤
        1 / 8 := le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) h2
    push_cast
    calc (#F : ℝ) * #F * (((1 + p) / 2) ^ n * ((1 + p) / 2) ^ n * (4 * p) * T)
        = ((#F : ℝ) * ((1 + p) / 2) ^ n) * ((#F : ℝ) * ((1 + p) / 2) ^ n) * (4 * p) * T := by
          ring
      _ ≤ 1 / 8 * T := mul_le_mul_of_nonneg_right h3 hT0
      _ = T / 8 := by ring
  -- third bad event
  have b3 : (#{ω : Sample V n | D < Zc F s ω} : ℝ) ≤ T / 8 := by
    have h1 := (card_bad3_mul_le (F := F) (s := s) (n := n) D).trans (sum_Zc_le hn hs hF)
    have h2 : ((#F * 2 : ℕ) : ℝ) * (n * (((1 + p) / 2) ^ n * (2 * p) * T)) ≤
        4 * c * s * E * T := by
      push_cast
      calc (#F : ℝ) * 2 * (n * (((1 + p) / 2) ^ n * (2 * p) * T))
          = 4 * ((#F : ℝ) * ((1 + p) / 2) ^ n) * (n * p) * T := by ring
        _ ≤ 4 * (c * E) * (n * p) * T := by
            have : (0 : ℝ) ≤ n * p := by positivity
            gcongr
        _ = 4 * c * s * E * T := by rw [hnp]; ring
    have h3 := h1.trans h2
    have hK : 0 < c * s * E := by positivity
    have hX : (0 : ℝ) ≤ (#{ω : Sample V n | D < Zc F s ω} : ℝ) := Nat.cast_nonneg _
    have h4' : 32 * (c * s * E) * (#{ω : Sample V n | D < Zc F s ω} : ℝ) ≤
        4 * (c * s * E) * T := by
      calc 32 * (c * s * E) * (#{ω : Sample V n | D < Zc F s ω} : ℝ)
          ≤ ((D : ℝ) + 1) * (#{ω : Sample V n | D < Zc F s ω} : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ hX
            linarith
        _ ≤ 4 * (c * s * E) * T := by linarith
    have h5 : 8 * (#{ω : Sample V n | D < Zc F s ω} : ℝ) ≤ T := by
      by_contra hcon
      push Not at hcon
      nlinarith
    linarith
  -- the good set covers the rest
  have hcover : (univ : Finset (Sample V n)) ⊆
      ({ω : Sample V n | ¬ Bad1 F s ω ∧ ¬ Bad2 F s ω ∧ Zc F s ω ≤ D} : Finset _) ∪
        (({ω : Sample V n | Bad1 F s ω} : Finset _) ∪
          (({ω : Sample V n | Bad2 F s ω} : Finset _) ∪
            ({ω : Sample V n | D < Zc F s ω} : Finset _))) := by
    intro ω _
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_cases h1 : Bad1 F s ω
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : Bad2 F s ω
      · exact Or.inr (Or.inr (Or.inl h2))
      · by_cases h3 : D < Zc F s ω
        · exact Or.inr (Or.inr (Or.inr h3))
        · exact Or.inl ⟨h1, h2, not_lt.1 h3⟩
  have hcount : #(univ : Finset (Sample V n)) ≤
      #{ω : Sample V n | ¬ Bad1 F s ω ∧ ¬ Bad2 F s ω ∧ Zc F s ω ≤ D} +
        (#{ω : Sample V n | Bad1 F s ω} + (#{ω : Sample V n | Bad2 F s ω} +
          #{ω : Sample V n | D < Zc F s ω})) := by
    refine (card_le_card hcover).trans ((card_union_le _ _).trans ?_)
    refine Nat.add_le_add_left ((card_union_le _ _).trans ?_) _
    exact Nat.add_le_add_left (card_union_le _ _) _
  have huniv : (#(univ : Finset (Sample V n)) : ℝ) = T := by
    rw [hT, Finset.card_univ]
    simp
  have hcount' : T ≤
      (#{ω : Sample V n | ¬ Bad1 F s ω ∧ ¬ Bad2 F s ω ∧ Zc F s ω ≤ D} : ℝ) +
        ((#{ω : Sample V n | Bad1 F s ω} : ℝ) + ((#{ω : Sample V n | Bad2 F s ω} : ℝ) +
          (#{ω : Sample V n | D < Zc F s ω} : ℝ))) := by
    rw [← huniv]
    exact_mod_cast hcount
  linarith

/-- **Core theorem.** For every `c > 0` there are `δ > 0` and `n₀` such that for all `n ≥ n₀`
and every family `F` of at most `c * 2 ^ n` sets of size `n` on a finite type `V`, at least
`δ * 2 ^ |V|` of the colourings `V → Bool` give both colours to every member of `F`. -/
theorem proper_proportion (c : ℝ) (hc : 0 < c) : ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V : Type) [Fintype V] (F : Finset (Finset V)), (∀ A ∈ F, #A = n) →
      (#F : ℝ) ≤ c * 2 ^ n →
        δ * 2 ^ Fintype.card V ≤ (#{χ : V → Bool | Proper F χ} : ℝ) := by
  set s : ℕ := ⌈8 * c⌉₊ with hs
  set E : ℝ := Real.exp s with hE
  set D : ℕ := ⌈32 * c * s * E⌉₊ with hD
  refine ⟨1 / 2 ^ (D + 1), by positivity, max (4 * s) ⌈32 * c ^ 2 * E ^ 2 * s⌉₊ + 1, ?_⟩
  intro n hn V _ F hF hcard
  have hn0 : 0 < n := by omega
  have h4 : 4 * s ≤ n := by
    have := le_max_left (4 * s) ⌈32 * c ^ 2 * E ^ 2 * s⌉₊
    omega
  have hnE : 32 * c ^ 2 * E ^ 2 * s ≤ n := by
    have h1 : ⌈32 * c ^ 2 * E ^ 2 * s⌉₊ ≤ n := by
      have := le_max_right (4 * s) ⌈32 * c ^ 2 * E ^ 2 * s⌉₊
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hs8 : 8 * c ≤ s := Nat.le_ceil _
  have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.2 (by
    rw [hs]
    exact (Nat.ceil_pos.2 (by positivity)).ne')
  have hDle : 32 * c * s * E ≤ D := Nat.le_ceil _
  have hne : ∀ A ∈ F, A.Nonempty := fun A hA =>
    Finset.card_pos.1 (by rw [hF A hA]; exact hn0)
  have hhalf := half_le_card_good hc hn0 h4 hs1 hs8 le_rfl hnE hDle hF hcard
  have hgood : (#{ω : Sample V n | ¬ Bad1 F s ω ∧ ¬ Bad2 F s ω ∧ Zc F s ω ≤ D} : ℝ) ≤
      2 ^ D * ((n : ℝ) ^ Fintype.card V * (#{χ : V → Bool | Proper F χ} : ℝ)) := by
    have h1 := (card_good_le (F := F) (s := s) (n := n) hne D).trans
      (Nat.mul_le_mul_left _ (card_proper_le (F := F) (n := n)))
    exact_mod_cast h1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hpow : (0 : ℝ) < (n : ℝ) ^ Fintype.card V := by positivity
  have h3 := hhalf.trans hgood
  rw [mul_pow] at h3
  have h4' : (2 : ℝ) ^ Fintype.card V / 2 ≤
      2 ^ D * (#{χ : V → Bool | Proper F χ} : ℝ) := by
    have h5 : (n : ℝ) ^ Fintype.card V * ((2 : ℝ) ^ Fintype.card V / 2) ≤
        (n : ℝ) ^ Fintype.card V * (2 ^ D * (#{χ : V → Bool | Proper F χ} : ℝ)) := by
      calc (n : ℝ) ^ Fintype.card V * ((2 : ℝ) ^ Fintype.card V / 2)
          = (2 : ℝ) ^ Fintype.card V * (n : ℝ) ^ Fintype.card V / 2 := by ring
        _ ≤ 2 ^ D * ((n : ℝ) ^ Fintype.card V * (#{χ : V → Bool | Proper F χ} : ℝ)) := h3
        _ = _ := by ring
    exact le_of_mul_le_mul_left h5 hpow
  rw [pow_succ, one_div, inv_mul_le_iff₀ (by positivity)]
  calc (2 : ℝ) ^ Fintype.card V = 2 * ((2 : ℝ) ^ Fintype.card V / 2) := by ring
    _ ≤ 2 * (2 ^ D * (#{χ : V → Bool | Proper F χ} : ℝ)) := by linarith
    _ = 2 ^ D * 2 * (#{χ : V → Bool | Proper F χ} : ℝ) := by ring

end

end JSP000854

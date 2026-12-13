/-
JSP-000854 (Erdős Problem 1027): the events of the two stage colouring and the repair map.

Fix a family `F` of subsets of `V` and a threshold `s`. For a sample point `ω`:

* an edge `e` *survives in colour `b`* when all its decided vertices have colour `b`;
* `Bad1`: some edge has no undecided vertex and is monochromatic;
* `Bad2`: an edge surviving in colour `true` meets an edge surviving in colour `false`;
* `Zc`: the total number of undecided vertices in surviving edges, counted with multiplicity.

Outside `Bad1` and `Bad2` the map `fix` recolours only undecided vertices of surviving edges and
produces a proper colouring.
-/
import JSP000854.Sample

namespace JSP000854

open Finset

noncomputable section

open Classical

variable {V : Type*} [Fintype V] {n : ℕ}

/-- The edge `e` survives in colour `b`: all its decided vertices have colour `b`. -/
def Surv (s : ℕ) (ω : Sample V n) (b : Bool) (e : Finset V) : Prop :=
  ∀ v ∈ e, ¬ ((ω v).2 : ℕ) < s → (ω v).1 = b

/-- Some edge is fully decided and monochromatic. -/
def Bad1 (F : Finset (Finset V)) (s : ℕ) (ω : Sample V n) : Prop :=
  ∃ i ∈ F ×ˢ (univ : Finset Bool), ∀ v ∈ i.1, ¬ ((ω v).2 : ℕ) < s ∧ (ω v).1 = i.2

/-- An edge surviving in colour `true` meets an edge surviving in colour `false`. -/
def Bad2 (F : Finset (Finset V)) (s : ℕ) (ω : Sample V n) : Prop :=
  ∃ i ∈ F ×ˢ F, (i.1 ∩ i.2).Nonempty ∧ Surv s ω true i.1 ∧ Surv s ω false i.2

/-- Number of triples (edge, colour, undecided vertex of the edge) with the edge surviving. -/
def Zc (F : Finset (Finset V)) (s : ℕ) (ω : Sample V n) : ℕ :=
  ∑ i ∈ F ×ˢ (univ : Finset Bool), ∑ v ∈ i.1,
    if Surv s ω i.2 i.1 ∧ ((ω v).2 : ℕ) < s then 1 else 0

/-- The undecided vertices lying in some surviving edge. -/
def Act (F : Finset (Finset V)) (s : ℕ) (ω : Sample V n) : Finset V :=
  univ.filter fun v => ((ω v).2 : ℕ) < s ∧ ∃ e ∈ F, v ∈ e ∧ ∃ b, Surv s ω b e

/-- The repair map: undecided vertices of edges surviving in colour `true` become `false`,
undecided vertices of edges surviving in colour `false` become `true`. -/
def fix (F : Finset (Finset V)) (s : ℕ) (ω : Sample V n) : Sample V n := fun v =>
  (if ((ω v).2 : ℕ) < s ∧ ∃ e ∈ F, v ∈ e ∧ Surv s ω true e then false
   else if ((ω v).2 : ℕ) < s ∧ ∃ e ∈ F, v ∈ e ∧ Surv s ω false e then true
   else (ω v).1, (ω v).2)

/-- A colouring is proper when every edge receives both colours. -/
def Proper (F : Finset (Finset V)) (χ : V → Bool) : Prop :=
  ∀ A ∈ F, (∃ v ∈ A, χ v = true) ∧ ∃ v ∈ A, χ v = false

variable {F : Finset (Finset V)} {s : ℕ} {ω : Sample V n}

/-! ### The repair map -/

omit [Fintype V] in
@[simp] lemma fix_snd (v : V) : (fix F s ω v).2 = (ω v).2 := rfl

omit [Fintype V] in
lemma fix_of_not_mid {v : V} (h : ¬ ((ω v).2 : ℕ) < s) : fix F s ω v = ω v := by
  simp [fix, h]

omit [Fintype V] in
lemma surv_fix {b : Bool} {e : Finset V} : Surv s (fix F s ω) b e ↔ Surv s ω b e := by
  unfold Surv
  refine forall₂_congr fun v _ => ?_
  constructor
  · intro h hm
    have h' := h hm
    rwa [fix_of_not_mid hm] at h'
  · intro h hm
    have hm' : ¬ ((ω v).2 : ℕ) < s := hm
    rw [fix_of_not_mid hm']
    exact h hm'

omit [Fintype V] in
lemma Zc_fix : Zc F s (fix F s ω) = Zc F s ω := by
  unfold Zc
  simp only [surv_fix, fix_snd]

lemma Act_fix : Act F s (fix F s ω) = Act F s ω := by
  unfold Act
  simp only [surv_fix, fix_snd]

lemma fix_of_not_mem_act {v : V} (h : v ∉ Act F s ω) : fix F s ω v = ω v := by
  simp only [Act, mem_filter, mem_univ, true_and, not_and] at h
  by_cases hm : ((ω v).2 : ℕ) < s
  · have h' := h hm
    have h1 : ¬ (((ω v).2 : ℕ) < s ∧ ∃ e ∈ F, v ∈ e ∧ Surv s ω true e) :=
      fun ⟨_, e, he, hv, hs⟩ => h' ⟨e, he, hv, true, hs⟩
    have h2 : ¬ (((ω v).2 : ℕ) < s ∧ ∃ e ∈ F, v ∈ e ∧ Surv s ω false e) :=
      fun ⟨_, e, he, hv, hs⟩ => h' ⟨e, he, hv, false, hs⟩
    unfold fix
    rw [ite_eq_right h1, ite_eq_right h2]
  · exact fix_of_not_mid hm

lemma card_act_le : #(Act F s ω) ≤ Zc F s ω := by
  have hsub : Act F s ω ⊆ (F ×ˢ (univ : Finset Bool)).biUnion
      (fun i => i.1.filter fun v => Surv s ω i.2 i.1 ∧ ((ω v).2 : ℕ) < s) := by
    intro v hv
    simp only [Act, mem_filter, mem_univ, true_and] at hv
    obtain ⟨hm, e, he, hve, b, hb⟩ := hv
    refine mem_biUnion.2 ⟨(e, b), by simp [he], ?_⟩
    simp [hve, hb, hm]
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  unfold Zc
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.card_filter]

omit [Fintype V] in
/-- Outside the bad events the repaired colouring is proper. -/
lemma proper_fix (hne : ∀ A ∈ F, A.Nonempty) (h1 : ¬ Bad1 F s ω) (h2 : ¬ Bad2 F s ω) :
    Proper F (fun v => (fix F s ω v).1) := by
  intro A hA
  -- a surviving edge has an undecided vertex
  have hmid : ∀ b, Surv s ω b A → ∃ v ∈ A, ((ω v).2 : ℕ) < s := by
    intro b hb
    by_contra hcon
    push Not at hcon
    exact h1 ⟨(A, b), by simp [hA],
      fun v hv => ⟨not_lt.mpr (hcon v hv), hb v hv (not_lt.mpr (hcon v hv))⟩⟩
  -- an edge failing to survive in colour `b` has a decided vertex of the other colour
  have hdec : ∀ b, ¬ Surv s ω b A → ∃ w ∈ A, ¬ ((ω w).2 : ℕ) < s ∧ (ω w).1 = !b := by
    intro b hb
    unfold Surv at hb
    push Not at hb
    obtain ⟨w, hw, hwm, hwc⟩ := hb
    refine ⟨w, hw, not_lt.mpr hwm, ?_⟩
    cases b <;> cases h : (ω w).1 <;> simp_all
  -- an edge cannot survive in both colours
  have hboth : Surv s ω true A → Surv s ω false A → False := fun hT hB =>
    h2 ⟨(A, A), by simp [hA], by simpa using hne A hA, hT, hB⟩
  by_cases hT : Surv s ω true A
  · obtain ⟨v, hv, hvm⟩ := hmid true hT
    obtain ⟨w, hw, hwm, hwc⟩ := hdec false (fun hB => hboth hT hB)
    refine ⟨⟨w, hw, ?_⟩, ⟨v, hv, ?_⟩⟩
    · show (fix F s ω w).1 = true
      rw [fix_of_not_mid hwm]
      simpa using hwc
    · show (fix F s ω v).1 = false
      simp only [fix]
      rw [ite_eq_left ⟨hvm, A, hA, hv, hT⟩]
  · obtain ⟨w, hw, hwm, hwc⟩ := hdec true hT
    by_cases hB : Surv s ω false A
    · obtain ⟨v, hv, hvm⟩ := hmid false hB
      refine ⟨⟨v, hv, ?_⟩, ⟨w, hw, ?_⟩⟩
      · have hno : ¬ (((ω v).2 : ℕ) < s ∧ ∃ e ∈ F, v ∈ e ∧ Surv s ω true e) := by
          rintro ⟨-, e, he, hve, hse⟩
          exact h2 ⟨(e, A), by simp [he, hA], ⟨v, by simp [hve, hv]⟩, hse, hB⟩
        show (fix F s ω v).1 = true
        simp only [fix]
        rw [ite_eq_right hno, ite_eq_left ⟨hvm, A, hA, hv, hB⟩]
      · show (fix F s ω w).1 = false
        rw [fix_of_not_mid hwm]
        simpa using hwc
    · obtain ⟨w', hw', hwm', hwc'⟩ := hdec false hB
      refine ⟨⟨w', hw', ?_⟩, ⟨w, hw, ?_⟩⟩
      · show (fix F s ω w').1 = true
        rw [fix_of_not_mid hwm']
        simpa using hwc'
      · show (fix F s ω w).1 = false
        rw [fix_of_not_mid hwm]
        simpa using hwc

/-! ### From good sample points to proper colourings -/

/-- Each proper colouring is the repair of at most `2 ^ D` good sample points. -/
lemma card_good_le (hne : ∀ A ∈ F, A.Nonempty) (D : ℕ) :
    #{ω : Sample V n | ¬ Bad1 F s ω ∧ ¬ Bad2 F s ω ∧ Zc F s ω ≤ D} ≤
      2 ^ D * #{ω : Sample V n | Proper F (fun v => (ω v).1)} := by
  set G : Finset (Sample V n) := {ω : Sample V n | ¬ Bad1 F s ω ∧ ¬ Bad2 F s ω ∧ Zc F s ω ≤ D}
    with hG
  have himg : G.image (fix F s) ⊆ univ.filter fun ω : Sample V n => Proper F (fun v => (ω v).1) := by
    intro a ha
    obtain ⟨ω, hω, rfl⟩ := mem_image.1 ha
    simp only [hG, mem_filter, mem_univ, true_and] at hω
    simp only [mem_filter, mem_univ, true_and]
    exact proper_fix hne hω.1 hω.2.1
  refine (card_le_mul_card_image (f := fix F s) G (2 ^ D) ?_).trans
    (Nat.mul_le_mul_left _ (card_le_card himg))
  intro a ha
  obtain ⟨ω₀, hω₀, rfl⟩ := mem_image.1 ha
  simp only [hG, mem_filter, mem_univ, true_and] at hω₀
  set a := fix F s ω₀ with haa
  have hsub : ({ω ∈ G | fix F s ω = a} : Finset (Sample V n)) ⊆
      univ.filter fun ω : Sample V n => ∀ v, ω v ∈
        (if v ∈ Act F s a then (univ.filter fun x : Bool × Fin n => x.2 = (a v).2)
          else {a v}) := by
    intro ω hω
    obtain ⟨-, hfix⟩ := mem_filter.1 hω
    simp only [mem_filter, mem_univ, true_and]
    intro v
    have hact : Act F s a = Act F s ω := by rw [← hfix, Act_fix]
    by_cases hv : v ∈ Act F s a
    · rw [ite_eq_left hv]
      simp only [mem_filter, mem_univ, true_and]
      rw [← hfix]
      rfl
    · rw [ite_eq_right hv, mem_singleton, ← hfix]
      rw [hact] at hv
      exact (fix_of_not_mem_act hv).symm
  refine (card_le_card hsub).trans ?_
  rw [card_pi_eq]
  calc ∏ v, #(if v ∈ Act F s a then (univ.filter fun x : Bool × Fin n => x.2 = (a v).2)
          else {a v})
      ≤ ∏ v, (if v ∈ Act F s a then 2 else 1) := by
        refine Finset.prod_le_prod fun v _ => ?_
        split_ifs
        · exact card_snd_le _
        · simp
    _ = 2 ^ #(Act F s a) := prod_ite_mem_const _ _
    _ ≤ 2 ^ D := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        refine card_act_le.trans ?_
        rw [haa, Zc_fix]
        exact hω₀.2.2

/-- Forgetting the labels: each colouring comes from at most `n ^ |V|` sample points. -/
lemma card_proper_le :
    #{ω : Sample V n | Proper F (fun v => (ω v).1)} ≤
      n ^ Fintype.card V * #{χ : V → Bool | Proper F χ} := by
  set P : Finset (Sample V n) := {ω : Sample V n | Proper F (fun v => (ω v).1)} with hP
  have himg : P.image (fun ω v => (ω v).1) ⊆ univ.filter fun χ : V → Bool => Proper F χ := by
    intro χ hχ
    obtain ⟨ω, hω, rfl⟩ := mem_image.1 hχ
    simp only [hP, mem_filter, mem_univ, true_and] at hω
    simpa using hω
  refine (card_le_mul_card_image (f := fun ω v => (ω v).1) P (n ^ Fintype.card V) ?_).trans
    (Nat.mul_le_mul_left _ (card_le_card himg))
  intro χ _
  have hsub : ({ω ∈ P | (fun v => (ω v).1) = χ} : Finset (Sample V n)) ⊆
      univ.filter fun ω : Sample V n => ∀ v, ω v ∈ (univ.filter fun x : Bool × Fin n => x.1 = χ v) := by
    intro ω hω
    obtain ⟨-, hχ⟩ := mem_filter.1 hω
    simp only [mem_filter, mem_univ, true_and]
    intro v
    rw [← hχ]
  refine (card_le_card hsub).trans ?_
  rw [card_pi_eq]
  calc ∏ v, #(univ.filter fun x : Bool × Fin n => x.1 = χ v)
      ≤ ∏ _v : V, n := Finset.prod_le_prod fun v _ => card_fst_le _
    _ = n ^ Fintype.card V := by rw [Finset.prod_const, Finset.card_univ]

end

end JSP000854

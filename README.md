# JSP-000854: Lean 4 formalization of Erdős Problem 1027

A complete Lean 4 (`v4.34.1`, Mathlib `v4.34.1`) formalization of **Erdős Problem 1027**
(Justin Sun Prize catalog entry **JSP-000854**, *How many vertex subsets meet every hyperedge
while containing none of them in full?*).

Let `c > 0` and let `n` be sufficiently large depending on `c`. Suppose that `F` is a family of
at most `c 2^n` finite sets of size `n`, and let `X` be the union of the members of `F`. Then
there are `≫_c 2^|X|` sets `B ⊆ X` which intersect every set in `F`, yet contain none of them.

The question goes back to Erdős (1964, 1971). It was answered affirmatively by Koishi Chan in the
comment section of [erdosproblems.com/1027](https://www.erdosproblems.com/1027).

## Main theorem

`JSP000854/Main.lean`, with the statement and the two definitions taken from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/1027.lean`):

```lean
def groundSet (F : Finset (Finset α)) : Finset α := F.biUnion id

def goodSets (F : Finset (Finset α)) : Finset (Finset α) :=
  (groundSet F).powerset.filter fun B ↦ ∀ A ∈ F, (A ∩ B).Nonempty ∧ ¬ A ⊆ B

theorem erdos_1027 : ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ n : ℕ in atTop, ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
      (∀ A ∈ F, A.card = n) → (F.card : ℝ) ≤ c * 2 ^ n →
        δ * 2 ^ (groundSet F).card ≤ (goodSets F).card
```

`JSP000854/Bridge.lean` restates the theorem against Mathlib only (definitions unfolded), and
also with "for all sufficiently large `n`" spelled out as an explicit threshold `n₀`.

The core is `JSP000854.proper_proportion`: for every `c > 0` there are `δ > 0` and `n₀` such that
for `n ≥ n₀` and every family `F` of at most `c 2^n` sets of size `n` on a finite type `V`, at
least `δ 2^|V|` of the colourings `V → Bool` give both colours to every member of `F`.

## Proof overview

The proof is elementary, self-contained and unconditional. It is a two stage random colouring
with a first moment count; all probabilities are cardinalities of subsets of the finite space
`V → Bool × Fin n`.

Fix `s = ⌈8c⌉`. A sample point gives every vertex a colour and a label in `Fin n`. A vertex is
*undecided* when its label is below `s` (probability `p = s/n`) and otherwise keeps its uniformly
random colour. An edge *survives in colour b* when all its decided vertices have colour `b`.

1. **Counting (`Sample.lean`).** Product events have product cardinalities
   (`card_pred_le`), plus the union bound (`card_exists_le`).
2. **Events and repair (`Events.lean`).**
   * `Bad1`: some edge is fully decided and monochromatic.
   * `Bad2`: an edge surviving in colour `true` meets an edge surviving in colour `false`.
   * `Zc`: the number of undecided vertices in surviving edges, with multiplicity.
   * Outside `Bad1` and `Bad2` the map `fix` recolours only the undecided vertices of surviving
     edges (the active set `Act`) and yields a proper colouring (`proper_fix`). Each proper
     colouring has at most `2^D` preimages among sample points with `Zc ≤ D`
     (`card_good_le`), because `fix` does not change the active set.
3. **Bounds (`Core.lean`).** With `T` the size of the sample space:
   `|Bad1| ≤ 2|F| ((1-p)/2)^n T`, `|Bad2| ≤ |F|² ((1+p)/2)^(2n) 4p T`, and
   `∑ Zc ≤ 2|F| n ((1+p)/2)^n 2p T`, hence Markov for `Zc`.
4. **Parameters (`Proportion.lean`).** Using `(1-p)^n ≤ 1/(1+s)` and `(1+p)^n ≤ e^s`, the three
   bad events have total density at most `1/4 + 1/8 + 1/8` once `n ≥ 32 c² e^(2s) s` and
   `D ≥ 32 c s e^s`. So half of the sample points are good, and at least `2^|V| / 2^(D+1)`
   colourings are proper.
5. **Transfer (`Main.lean`).** Apply the core theorem to the subtype of the ground set `X`; proper
   colourings inject into `goodSets F`.

This route differs from the argument in the comment thread, which runs an adaptive colouring
process and invokes Beck's theorem on non uniform hypergraphs. Here no external theorem is used:
after the first stage the surviving edges are, with probability at least `1/2`, pairwise
compatible and supported on a bounded number of undecided vertices.

## Verification

```bash
lake exe cache get
lake build
lake env lean Check.lean
lake env leanchecker JSP000854
```

Expected axiom output of `Check.lean`:

```
'JSP000854.erdos_1027' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP000854.proper_proportion' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP000854.Bridge.erdos_1027_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP000854.Bridge.erdos_1027_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The sources contain no `sorry`, `admit`, `native_decide`, custom axioms or `set_option`.

## Attribution

* **Problem.** P. Erdős, *On a combinatorial problem. II*, Acta Math. Acad. Sci. Hungar. 15
  (1964), 445 to 447, and P. Erdős, *Some unsolved problems in graph theory and combinatorial
  analysis*, Combinatorial Mathematics and its Applications (Oxford, 1969), 1971, p. 107;
  [erdosproblems.com/1027](https://www.erdosproblems.com/1027).
* **Mathematical solution.** Koishi Chan, proof in the comment section of
  erdosproblems.com/1027 (September 2025), as recorded in the catalog.
* **Lean formalization.** Lluis Eriksson ([lluiseriksson](https://github.com/lluiseriksson)).
  The formal proof follows an independent elementary argument and was developed with AI
  assistance (Anthropic Claude).
* **Formal statement.** The theorem statement and the definitions `groundSet` and `goodSets`
  follow `google-deepmind/formal-conjectures` (Apache 2.0). No proof code from any other
  repository was used or consulted.

/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FiniteInformation.RelativeEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Entropy, conditional entropy and mutual information

All logarithms are natural, so the unit is the nat; divide by `log 2` for bits.

* `entropy p`: the entropy of a distribution. The entropy of a random variable `X` is
  `entropy (p.map X)`, and the joint entropy of two is `entropy (p.map (pair X Y))`.
* `entropy_nonneg`, `entropy_eq_zero_iff`: entropy is 0 only for a point mass.
* `entropy_le_log_card`, `entropy_eq_log_card_iff`: it is at most `log |A|`, which only the uniform
  distribution reaches.
* `condEntropy p X Y`: the mean over the values of `Y` of the entropy of `X` given that value.
* `entropy_pair`, `entropy_pi`: the chain rule for two and for `n` variables.
* `condEntropy_le_entropy`, `condEntropy_eq_entropy_iff`: conditioning reduces entropy, strictly
  unless the variables are independent.
* `condEntropy_eq_zero_iff`: `Y` determines `X` almost surely iff the conditional entropy is 0.
* `mutualInfo p X Y`: the relative entropy of the joint law with respect to the product of the laws.
* `mutualInfo_eq`: it is `H(X) + H(Y) - H(X, Y)`.
* `mutualInfo_nonneg`, `mutualInfo_eq_zero_iff`: it is 0 only for independent variables.

The proofs write each quantity as an expectation over the space on which the variables are defined.

## References

* C. E. Shannon, *A mathematical theory of communication*, Bell System Technical Journal 27 (1948)
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd edition, Wiley, 2006, chapter
  2
-/

@[expose] public section

namespace FiniteInformation

open Convexity Real

variable {Ω A B C : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]

/-! ### Entropy -/

/-- The entropy `-∑ p log p` of a distribution, in nats. -/
noncomputable def entropy (p : StdSimplex ℝ A) : ℝ := ∑ a, negMulLog (p.weights a)

/-- Entropy is not negative. -/
theorem entropy_nonneg (p : StdSimplex ℝ A) : 0 ≤ entropy p :=
  Finset.sum_nonneg fun a _ => negMulLog_nonneg (p.weights_nonneg a) (p.weights_apply_le_one a)

/-- Entropy is 0 iff the outcome is certain. -/
theorem entropy_eq_zero_iff {p : StdSimplex ℝ A} : entropy p = 0 ↔ ∃ a, p = .single a := by
  constructor
  · intro h
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      negMulLog_nonneg (p.weights_nonneg a) (p.weights_apply_le_one a)).mp h
    obtain ⟨a, ha⟩ := p.support_weights_nonempty
    have ha : p.weights a ≠ 0 := Finsupp.mem_support_iff.mp ha
    have h2 : p.weights a = 1 := by
      have := h1 a (Finset.mem_univ a)
      rw [negMulLog, mul_eq_zero, neg_eq_zero, log_eq_zero] at this
      have h3 := p.weights_nonneg a
      rcases this with h | h | h | h
      · exact absurd h ha
      · exact absurd h ha
      · exact h
      · linarith
    refine ⟨a, StdSimplex.support_weights_eq_singleton.mp ?_⟩
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨Finsupp.mem_support_iff.mpr ha, fun b hb => ?_⟩
    by_contra hne
    have h4 := Finset.add_le_sum (f := p.weights) (fun i _ => p.weights_nonneg i)
      (Finset.mem_univ a) (Finset.mem_univ b) (Ne.symm hne)
    rw [p.total_of_fintype, h2] at h4
    exact Finsupp.mem_support_iff.mp hb (le_antisymm (by linarith) (p.weights_nonneg b))
  · rintro ⟨a, rfl⟩
    refine Finset.sum_eq_zero fun b _ => ?_
    classical
    rw [StdSimplex.weights_single, Finsupp.single_apply]
    split <;> simp

/-- Entropy and relative entropy add up to the mean of `-log q`. -/
theorem entropy_add_relEntropy {p q : StdSimplex ℝ A}
    (h : ∀ a, q.weights a = 0 → p.weights a = 0) :
    entropy p + relEntropy p q = -∑ a, p.weights a * log (q.weights a) := by
  rw [entropy, relEntropy, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h0 : p.weights a = 0
  · simp [h0]
  · rw [negMulLog, log_div h0 (mt (h a) h0)]
    ring

/-- The uniform distribution. -/
noncomputable def uniform (A : Type*) [Fintype A] [Nonempty A] : StdSimplex ℝ A where
  weights := Finsupp.equivFunOnFinite.symm fun _ => (Fintype.card A : ℝ)⁻¹
  nonneg _ := by simp
  total := by simp [Finsupp.sum_fintype]

/-- In the uniform distribution every outcome has the same weight. -/
@[simp]
theorem weights_uniform [Nonempty A] (a : A) :
    (uniform A).weights a = (Fintype.card A : ℝ)⁻¹ := rfl

/-- What is missing to the largest entropy is the relative entropy with respect to the uniform
distribution. -/
theorem relEntropy_uniform [Nonempty A] (p : StdSimplex ℝ A) :
    relEntropy p (uniform A) = log (Fintype.card A) - entropy p := by
  have h := entropy_add_relEntropy (p := p) (q := uniform A) fun a ha => by simp at ha
  simp only [weights_uniform, ← Finset.sum_mul, p.total_of_fintype, one_mul, log_inv, neg_neg] at h
  linarith

/-- Entropy is at most the logarithm of the number of outcomes. -/
theorem entropy_le_log_card (p : StdSimplex ℝ A) : entropy p ≤ log (Fintype.card A) := by
  have := p.nonempty
  have h := relEntropy_nonneg (p := p) (q := uniform A) fun a ha => by simp at ha
  rw [relEntropy_uniform] at h
  linarith

/-- The uniform distribution, and no other, has the largest entropy. -/
theorem entropy_eq_log_card_iff [Nonempty A] {p : StdSimplex ℝ A} :
    entropy p = log (Fintype.card A) ↔ p = uniform A := by
  rw [← relEntropy_eq_zero_iff fun a ha => by simp at ha, relEntropy_uniform, sub_eq_zero, eq_comm]

variable (p : StdSimplex ℝ Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C)

/-- The entropy of a random variable is the mean of `-log P(X)`. -/
theorem entropy_map : entropy (p.map X) = ∑ ω, p.weights ω * -log (prob p X (X ω)) := by
  rw [← sum_prob_mul p X fun a => -log (prob p X a)]
  exact Finset.sum_congr rfl fun a _ => by rw [weights_map, negMulLog, neg_mul, mul_neg]

variable {X} in
/-- An injective change of the values keeps the entropy. -/
theorem entropy_map_comp_of_injective {g : A → B} (hg : g.Injective) :
    entropy (p.map (g ∘ X)) = entropy (p.map X) := by
  simp only [entropy_map, Function.comp_apply, prob_comp_of_injective p hg]

/-- The entropy of a pair of variables does not depend on their order. -/
theorem entropy_pair_comm : entropy (p.map (pair Y X)) = entropy (p.map (pair X Y)) := by
  rw [← entropy_map_comp_of_injective p (X := pair X Y) (g := Prod.swap) Prod.swap_injective]
  rfl

/-! ### Conditional entropy -/

/-- The conditional entropy `H(X | Y)`: the entropy of `X` given that `Y = b`, averaged over `b`. -/
noncomputable def condEntropy : ℝ :=
  ∑ b, prob p Y b * ∑ a, negMulLog (prob p (pair X Y) (a, b) / prob p Y b)

/-- Conditional entropy as a mean over the probability space. -/
theorem condEntropy_eq : condEntropy p X Y =
    ∑ ω, p.weights ω * log (prob p Y (Y ω) / prob p (pair X Y) (X ω, Y ω)) := by
  refine Eq.trans ?_
    (sum_prob_mul p (pair X Y) fun z => log (prob p Y z.2 / prob p (pair X Y) z))
  rw [Fintype.sum_prod_type_right, condEntropy]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : prob p Y b = 0
  · have := prob_pair_le_right p X Y a b
    rw [h] at this ⊢
    simp [le_antisymm this (prob_nonneg ..)]
  · rw [negMulLog, ← inv_div (prob p Y b), log_inv]
    field_simp

/-- **Chain rule**: the entropy of a pair is that of one variable plus the conditional entropy of
the other. -/
theorem entropy_pair : entropy (p.map (pair X Y)) = entropy (p.map Y) + condEntropy p X Y := by
  rw [entropy_map, entropy_map, condEntropy_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : p.weights ω = 0
  · simp [h]
  · rw [pair_apply, log_div (prob_pos Y h).ne' (prob_pair_pos X Y h).ne']
    ring

/-- **Chain rule** for `n` variables: each one is taken given all earlier ones. -/
theorem entropy_pi {A : ℕ → Type*} [∀ i, Fintype (A i)] (X : ∀ i, Ω → A i) (n : ℕ) :
    entropy (p.map fun ω (i : Fin n) => X i ω) =
      ∑ i ∈ Finset.range n, condEntropy p (X i) fun ω (j : Fin i) => X j ω := by
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, entropy_eq_zero_iff]
    exact ⟨default, Subsingleton.elim _ _⟩
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, ← entropy_pair]
    refine (entropy_map_comp_of_injective p (X := fun ω (i : Fin (n + 1)) => X i ω)
      (g := fun x => (x (Fin.last n), fun i : Fin n => x i.castSucc)) fun x y h => ?_).symm
    simp only [Prod.mk.injEq] at h
    exact funext fun i => i.lastCases h.1 fun i => congrFun h.2 i

/-- Conditional entropy is not negative. -/
theorem condEntropy_nonneg : 0 ≤ condEntropy p X Y :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (prob_nonneg ..) <| Finset.sum_nonneg fun _ _ =>
    negMulLog_nonneg (div_nonneg (prob_nonneg ..) (prob_nonneg ..))
      (div_le_one_of_le₀ (prob_pair_le_right ..) (prob_nonneg ..))

variable {p X Y Z}

/-- The conditional entropy `H(X | Y)` is 0 iff `Y` determines `X` almost surely: some function of
`Y` is equal to `X` at all points of positive weight. -/
theorem condEntropy_eq_zero_iff :
    condEntropy p X Y = 0 ↔ ∃ f : B → A, ∀ ω, p.weights ω ≠ 0 → X ω = f (Y ω) := by
  classical
  have hterm (ω : Ω) (h : p.weights ω ≠ 0) :
      0 ≤ log (prob p Y (Y ω) / prob p (pair X Y) (X ω, Y ω)) :=
    log_nonneg ((one_le_div (prob_pair_pos X Y h)).mpr (prob_pair_le_right ..))
  have hnn (ω : Ω) : 0 ≤ p.weights ω * log (prob p Y (Y ω) / prob p (pair X Y) (X ω, Y ω)) := by
    by_cases h : p.weights ω = 0
    · simp [h]
    · exact mul_nonneg (p.weights_nonneg ω) (hterm ω h)
  rw [condEntropy_eq, Finset.sum_eq_zero_iff_of_nonneg fun ω _ => hnn ω]
  constructor
  · intro h
    have key (ω ω' : Ω) (h1 : p.weights ω ≠ 0) (h2 : p.weights ω' ≠ 0) (h3 : Y ω = Y ω') :
        X ω = X ω' := by
      by_contra hne
      have h4 := (mul_eq_zero.mp (h ω (Finset.mem_univ ω))).resolve_left h1
      have h5 : prob p (pair X Y) (X ω, Y ω) < prob p Y (Y ω) := by
        rw [← sum_prob_pair p X Y (Y ω)]
        refine Finset.single_lt_sum (f := fun a => prob p (pair X Y) (a, Y ω)) (i := X ω)
          (j := X ω') (Ne.symm hne) (Finset.mem_univ _) (Finset.mem_univ _) ?_
          fun a _ _ => prob_nonneg ..
        rw [h3]
        exact prob_pair_pos X Y h2
      exact (log_pos ((one_lt_div (prob_pair_pos X Y h1)).mpr h5)).ne' h4
    have ⟨ω₀⟩ := p.nonempty
    refine ⟨fun b => if hb : ∃ ω, p.weights ω ≠ 0 ∧ Y ω = b then X hb.choose else X ω₀,
      fun ω hω => ?_⟩
    have hb : ∃ ω', p.weights ω' ≠ 0 ∧ Y ω' = Y ω := ⟨ω, hω, rfl⟩
    refine .trans ?_ (dite_eq_left hb).symm
    exact key ω _ hω hb.choose_spec.1 hb.choose_spec.2.symm
  · rintro ⟨f, hf⟩ ω -
    by_cases h : p.weights ω = 0
    · simp [h]
    · have h1 : prob p (pair X Y) (X ω, Y ω) = prob p Y (Y ω) := by
        rw [prob_eq_sum, prob_eq_sum]
        refine Finset.sum_congr rfl fun ω' _ => ?_
        by_cases h' : p.weights ω' = 0
        · simp [h']
        · have : (pair X Y ω' = (X ω, Y ω)) ↔ Y ω' = Y ω := by
            rw [pair_apply, Prod.mk.injEq, hf ω' h', hf ω h]
            exact ⟨And.right, fun h => ⟨by rw [h], h⟩⟩
          simp only [this]
      rw [h1, div_self (prob_pos Y h).ne', log_one, mul_zero]

variable (p X) in
/-- A function of a random variable has no more entropy than the variable. -/
theorem entropy_map_comp_le (g : A → B) : entropy (p.map (g ∘ X)) ≤ entropy (p.map X) := by
  have h1 := entropy_pair p (g ∘ X) X
  have h2 := entropy_pair p X (g ∘ X)
  have h3 : condEntropy p (g ∘ X) X = 0 := condEntropy_eq_zero_iff.mpr ⟨g, fun _ _ => rfl⟩
  rw [h3, add_zero, entropy_pair_comm] at h1
  have := condEntropy_nonneg p X (g ∘ X)
  linarith

/-! ### Mutual information -/

variable (p X Y) in
/-- The mutual information `I(X; Y)`: how far the joint law of the two variables is from the product
of their laws, measured by relative entropy. -/
noncomputable def mutualInfo : ℝ := relEntropy (p.map (pair X Y)) (prod (p.map X) (p.map Y))

variable (p X Y) in
/-- The product of the laws of `X` and `Y` vanishes only where the joint law does. -/
theorem prob_pair_eq_zero_of_prod (x : A × B)
    (h : (prod (p.map X) (p.map Y)).weights x = 0) : (p.map (pair X Y)).weights x = 0 := by
  rcases mul_eq_zero.mp h with h | h
  · exact le_antisymm ((prob_pair_le_left p X Y x.1 x.2).trans_eq h) (prob_nonneg ..)
  · exact le_antisymm ((prob_pair_le_right p X Y x.1 x.2).trans_eq h) (prob_nonneg ..)

/-- Mutual information is not negative. -/
theorem mutualInfo_nonneg : 0 ≤ mutualInfo p X Y :=
  relEntropy_nonneg (prob_pair_eq_zero_of_prod p X Y)

/-- Mutual information is 0 iff the variables are independent. -/
theorem mutualInfo_eq_zero_iff : mutualInfo p X Y = 0 ↔ Indep p X Y := by
  rw [mutualInfo, relEntropy_eq_zero_iff (prob_pair_eq_zero_of_prod p X Y), indep_iff_map_eq]

variable (p X Y)

/-- Mutual information through entropies: `I(X; Y) = H(X) + H(Y) - H(X, Y)`. -/
theorem mutualInfo_eq :
    mutualInfo p X Y = entropy (p.map X) + entropy (p.map Y) - entropy (p.map (pair X Y)) := by
  have h : mutualInfo p X Y = ∑ ω, p.weights ω *
      log (prob p (pair X Y) (X ω, Y ω) / (prob p X (X ω) * prob p Y (Y ω))) :=
    sum_prob_mul p (pair X Y) fun x => log (prob p (pair X Y) x / (prob p X x.1 * prob p Y x.2))
  rw [h, entropy_map, entropy_map, entropy_map, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : p.weights ω = 0
  · simp [h]
  · have h1 := (prob_pos X h).ne'
    have h2 := (prob_pos Y h).ne'
    rw [pair_apply, log_div (prob_pair_pos X Y h).ne' (mul_ne_zero h1 h2), log_mul h1 h2]
    ring

/-- `I(X; Y) = H(X) - H(X | Y)`: how much `Y` reduces the entropy of `X`. -/
theorem mutualInfo_eq_sub_condEntropy :
    mutualInfo p X Y = entropy (p.map X) - condEntropy p X Y := by
  rw [mutualInfo_eq, entropy_pair]
  ring

/-- Mutual information is symmetric. -/
theorem mutualInfo_comm : mutualInfo p Y X = mutualInfo p X Y := by
  rw [mutualInfo_eq, mutualInfo_eq, entropy_pair_comm]
  ring

/-- A variable has as much information about itself as it has entropy. -/
theorem mutualInfo_self : mutualInfo p X X = entropy (p.map X) := by
  have h : condEntropy p X X = 0 := condEntropy_eq_zero_iff.mpr ⟨id, fun _ _ => rfl⟩
  rw [mutualInfo_eq_sub_condEntropy, h, sub_zero]

/-- Mutual information is at most the entropy of each of the variables. -/
theorem mutualInfo_le_entropy : mutualInfo p X Y ≤ entropy (p.map X) := by
  rw [mutualInfo_eq_sub_condEntropy]
  exact sub_le_self _ (condEntropy_nonneg ..)

/-- **Conditioning reduces entropy**, on average. -/
theorem condEntropy_le_entropy : condEntropy p X Y ≤ entropy (p.map X) := by
  have := mutualInfo_nonneg (p := p) (X := X) (Y := Y)
  rw [mutualInfo_eq_sub_condEntropy] at this
  linarith

/-- Conditioning on `Y` leaves the entropy of `X` as it is iff the two are independent. -/
theorem condEntropy_eq_entropy_iff : condEntropy p X Y = entropy (p.map X) ↔ Indep p X Y := by
  rw [← mutualInfo_eq_zero_iff, mutualInfo_eq_sub_condEntropy, sub_eq_zero, eq_comm]

/-- The entropy of a pair is at most the sum of the entropies. -/
theorem entropy_pair_le : entropy (p.map (pair X Y)) ≤ entropy (p.map X) + entropy (p.map Y) := by
  rw [entropy_pair, add_comm]
  exact add_le_add_left (condEntropy_le_entropy p X Y) _

/-- Entropies of two variables add up iff the variables are independent. -/
theorem entropy_pair_eq_add_iff :
    entropy (p.map (pair X Y)) = entropy (p.map X) + entropy (p.map Y) ↔ Indep p X Y := by
  rw [← mutualInfo_eq_zero_iff, mutualInfo_eq, sub_eq_zero, eq_comm]

/-- The entropy of `n` variables is at most the sum of their entropies. -/
theorem entropy_pi_le {A : ℕ → Type*} [∀ i, Fintype (A i)] (X : ∀ i, Ω → A i) (n : ℕ) :
    entropy (p.map fun ω (i : Fin n) => X i ω) ≤ ∑ i ∈ Finset.range n, entropy (p.map (X i)) := by
  rw [entropy_pi]
  exact Finset.sum_le_sum fun i _ => condEntropy_le_entropy ..

end FiniteInformation

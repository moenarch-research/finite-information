/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FiniteInformation.Entropy
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Data processing and Fano's inequality

* `condMutualInfo p X Y Z`: the mutual information of `X` and `Y` given `Z`.
* `condMutualInfo_nonneg`, `condMutualInfo_eq_zero_iff`: it is 0 only if `X` and `Y` are independent
  given `Z`.
* `condEntropy_pair_le`: more conditions, less entropy.
* `mutualInfo_pair`: the chain rule for mutual information.
* `mutualInfo_le_of_condIndep`: the data processing inequality for a Markov chain `X → Y → Z`, and
  `mutualInfo_eq_iff_of_condIndep` for the case of equality.
* `mutualInfo_comp_le`: the same for a function of `Y`, with `mutualInfo_comp_eq_iff` for the
  statistics that lose no information.
* `condEntropy_le_errorProb`, `fano`: Fano's inequality. If `X` can be guessed from `Y` with a small
  probability of error then `H(X | Y)` is small.
* `le_errorProb`: the same as a lower bound for the probability of error.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd edition, Wiley, 2006, chapter
  2
-/

@[expose] public section

namespace FiniteInformation

open Convexity Real

variable {Ω A B C : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
variable (p : StdSimplex ℝ Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C)

/-! ### Conditional mutual information -/

/-- The conditional mutual information `I(X; Y | Z) = H(X | Z) - H(X | Y, Z)`. -/
noncomputable def condMutualInfo : ℝ := condEntropy p X Z - condEntropy p X (pair Y Z)

/-- Conditional mutual information as a mean over the probability space. -/
theorem condMutualInfo_eq : condMutualInfo p X Y Z = ∑ ω, p.weights ω *
    log (prob p (pair X (pair Y Z)) (X ω, Y ω, Z ω) /
      (prob p (pair X Z) (X ω, Z ω) * prob p (pair Y Z) (Y ω, Z ω) / prob p Z (Z ω))) := by
  rw [condMutualInfo, condEntropy_eq, condEntropy_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : p.weights ω = 0
  · simp [h]
  have h1 := (prob_pos Z h).ne'
  have h2 := (prob_pair_pos X Z h).ne'
  have h3 := (prob_pair_pos Y Z h).ne'
  have h4 : prob p (pair X (pair Y Z)) (X ω, Y ω, Z ω) ≠ 0 :=
    (prob_pos (pair X (pair Y Z)) h).ne'
  rw [pair_apply, log_div h1 h2, log_div h3 h4, log_div h4 (div_ne_zero (mul_ne_zero h2 h3) h1),
    log_div (mul_ne_zero h2 h3) h1, log_mul h2 h3]
  ring

/-- The law that three variables would have if the first two were independent given the third. -/
private noncomputable def condProd (x : A × B × C) : ℝ :=
  prob p (pair X Z) (x.1, x.2.2) * prob p (pair Y Z) x.2 / prob p Z x.2.2

omit [Fintype Ω] [Fintype A] [Fintype B] [Fintype C] in
private theorem condProd_nonneg (x : A × B × C) : 0 ≤ condProd p X Y Z x :=
  div_nonneg (mul_nonneg (prob_nonneg ..) (prob_nonneg ..)) (prob_nonneg ..)

omit [Fintype A] [Fintype B] [Fintype C] in
private theorem prob_le_left (a : A) (b : B) (c : C) :
    prob p (pair X (pair Y Z)) (a, b, c) ≤ prob p (pair X Z) (a, c) :=
  prob_le_prob_comp p (X := pair X (pair Y Z)) (fun x => (x.1, x.2.2)) (a, b, c)

omit [Fintype A] [Fintype B] [Fintype C] in
private theorem prob_eq_zero_of_condProd (x : A × B × C) (h : condProd p X Y Z x = 0) :
    prob p (pair X (pair Y Z)) x = 0 := by
  obtain ⟨a, b, c⟩ := x
  have h1 := prob_le_left p X Y Z a b c
  have h2 := prob_pair_le_right p X (pair Y Z) a (b, c)
  have h3 := prob_pair_le_right p Y Z b c
  have h0 := prob_nonneg p (pair X (pair Y Z)) (a, b, c)
  rcases div_eq_zero_iff.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h <;> dsimp only at h <;> linarith
  · dsimp only at h
    linarith

private theorem sum_condProd_le :
    ∑ x, condProd p X Y Z x ≤ ∑ x, prob p (pair X (pair Y Z)) x := by
  rw [sum_prob, ← sum_prob p (pair Y Z), Fintype.sum_prod_type_right]
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [condProd, ← Finset.sum_div, ← Finset.sum_mul, sum_prob_pair]
  by_cases h : prob p Z x.2 = 0
  · simpa [h] using prob_nonneg p (pair Y Z) x
  · rw [mul_div_cancel_left₀ _ h]

private theorem condMutualInfo_eq_sum : condMutualInfo p X Y Z =
    ∑ x, prob p (pair X (pair Y Z)) x *
      log (prob p (pair X (pair Y Z)) x / condProd p X Y Z x) :=
  (condMutualInfo_eq p X Y Z).trans (sum_prob_mul p (pair X (pair Y Z)) fun x =>
    log (prob p (pair X (pair Y Z)) x / condProd p X Y Z x)).symm

/-- Conditional mutual information is not negative. -/
theorem condMutualInfo_nonneg : 0 ≤ condMutualInfo p X Y Z := by
  rw [condMutualInfo_eq_sum]
  exact sum_mul_log_div_nonneg (prob_nonneg _ _) (condProd_nonneg p X Y Z)
    (prob_eq_zero_of_condProd p X Y Z) (sum_condProd_le p X Y Z)

variable {p X Y Z} in
/-- Conditional mutual information is 0 iff `X` and `Y` are independent given `Z`. -/
theorem condMutualInfo_eq_zero_iff : condMutualInfo p X Y Z = 0 ↔ CondIndep p X Y Z := by
  rw [condMutualInfo_eq_sum, sum_mul_log_div_eq_zero_iff (prob_nonneg _ _)
    (condProd_nonneg p X Y Z) (prob_eq_zero_of_condProd p X Y Z) (sum_condProd_le p X Y Z)]
  have key (a : A) (b : B) (c : C) :
      prob p (pair X (pair Y Z)) (a, b, c) = condProd p X Y Z (a, b, c) ↔
        prob p (pair X (pair Y Z)) (a, b, c) * prob p Z c =
          prob p (pair X Z) (a, c) * prob p (pair Y Z) (b, c) := by
    by_cases h : prob p Z c = 0
    · have h1 : prob p (pair X Z) (a, c) = 0 :=
        le_antisymm (h ▸ prob_pair_le_right p X Z a c) (prob_nonneg ..)
      have h2 : prob p (pair X (pair Y Z)) (a, b, c) = 0 :=
        le_antisymm (h1 ▸ prob_le_left p X Y Z a b c) (prob_nonneg ..)
      simp [condProd, h, h1, h2]
    · exact eq_div_iff h
  exact ⟨fun h a b c => (key a b c).mp (h (a, b, c)), fun h x => (key ..).mpr (h x.1 x.2.1 x.2.2)⟩

/-- **More conditions, less entropy**: `H(X | Y, Z) ≤ H(X | Z)`. -/
theorem condEntropy_pair_le : condEntropy p X (pair Y Z) ≤ condEntropy p X Z :=
  sub_nonneg.mp (condMutualInfo_nonneg p X Y Z)

variable {Y} in
/-- An injective change of the condition keeps the conditional entropy. -/
theorem condEntropy_comp_of_injective {g : B → C} (hg : g.Injective) :
    condEntropy p X (g ∘ Y) = condEntropy p X Y := by
  have h (ω : Ω) : prob p (pair X (g ∘ Y)) (X ω, g (Y ω)) = prob p (pair X Y) (X ω, Y ω) :=
    prob_comp_of_injective p (X := pair X Y) (g := Prod.map id g)
      (Function.injective_id.prodMap hg) (X ω, Y ω)
  simp only [condEntropy_eq, Function.comp_apply, prob_comp_of_injective p hg, h]

/-- The chain rule for mutual information: `I(X; Y, Z) = I(X; Z) + I(X; Y | Z)`. -/
theorem mutualInfo_pair :
    mutualInfo p X (pair Y Z) = mutualInfo p X Z + condMutualInfo p X Y Z := by
  rw [mutualInfo_eq_sub_condEntropy, mutualInfo_eq_sub_condEntropy, condMutualInfo]
  ring

/-- The information in a pair of variables does not depend on their order. -/
theorem mutualInfo_pair_comm : mutualInfo p X (pair Z Y) = mutualInfo p X (pair Y Z) := by
  rw [mutualInfo_eq_sub_condEntropy, mutualInfo_eq_sub_condEntropy,
    ← condEntropy_comp_of_injective p X (Y := pair Y Z) (g := Prod.swap) Prod.swap_injective]
  rfl

/-! ### Data processing -/

variable {p X Y Z}

/-- In a Markov chain `X → Y → Z` the information about `X` that `Z` does not have is
`I(X; Y | Z)`. -/
theorem mutualInfo_eq_add_of_condIndep (h : CondIndep p X Z Y) :
    mutualInfo p X Y = mutualInfo p X Z + condMutualInfo p X Y Z := by
  rw [← mutualInfo_pair, ← mutualInfo_pair_comm, mutualInfo_pair, condMutualInfo_eq_zero_iff.mpr h,
    add_zero]

/-- **Data processing inequality**: in a Markov chain `X → Y → Z`, where `X` and `Z` are independent
given `Y`, the last variable has at most as much information about the first as the middle one. -/
theorem mutualInfo_le_of_condIndep (h : CondIndep p X Z Y) :
    mutualInfo p X Z ≤ mutualInfo p X Y := by
  rw [mutualInfo_eq_add_of_condIndep h]
  exact le_add_of_nonneg_right (condMutualInfo_nonneg ..)

/-- No information is lost in the last step of a Markov chain `X → Y → Z` iff `X → Z → Y` is a
Markov chain too. -/
theorem mutualInfo_eq_iff_of_condIndep (h : CondIndep p X Z Y) :
    mutualInfo p X Z = mutualInfo p X Y ↔ CondIndep p X Y Z := by
  rw [mutualInfo_eq_add_of_condIndep h, left_eq_add, condMutualInfo_eq_zero_iff]

/-- In a Markov chain `X → Y → Z` the last variable leaves at least as much uncertainty about the
first as the middle one. -/
theorem condEntropy_le_of_condIndep (h : CondIndep p X Z Y) :
    condEntropy p X Y ≤ condEntropy p X Z := by
  have := mutualInfo_le_of_condIndep h
  rw [mutualInfo_eq_sub_condEntropy, mutualInfo_eq_sub_condEntropy] at this
  linarith

variable (p X Y) in
/-- **Data processing inequality** for functions: nothing computed from `Y` has more information
about `X` than `Y`. -/
theorem mutualInfo_comp_le (g : B → C) : mutualInfo p X (g ∘ Y) ≤ mutualInfo p X Y :=
  mutualInfo_le_of_condIndep (condIndep_comp g)

/-- A function of `Y` keeps all information about `X` iff `X` and `Y` are independent given its
value. Such a function is called a sufficient statistic. -/
theorem mutualInfo_comp_eq_iff (g : B → C) :
    mutualInfo p X (g ∘ Y) = mutualInfo p X Y ↔ CondIndep p X Y (g ∘ Y) :=
  mutualInfo_eq_iff_of_condIndep (condIndep_comp g)

/-! ### Fano's inequality -/

section Fano
variable [DecidableEq A]

/-- The probability that the guess `X'` is not `X`. -/
noncomputable def errorProb (p : StdSimplex ℝ Ω) (X X' : Ω → A) : ℝ :=
  ∑ ω, if X ω = X' ω then 0 else p.weights ω

variable {X' : Ω → A}

omit [Fintype A] in
/-- The probability of error is not negative. -/
theorem errorProb_nonneg : 0 ≤ errorProb p X X' :=
  Finset.sum_nonneg fun ω _ => by split <;> simp

omit [Fintype A] in
/-- The probability that the guess is right. -/
theorem one_sub_errorProb :
    1 - errorProb p X X' = ∑ ω, if X ω = X' ω then p.weights ω else 0 := by
  rw [← p.total_of_fintype, errorProb, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun ω _ => by split <;> simp

omit [Fintype A] in
/-- The probability of error is at most 1. -/
theorem errorProb_le_one : errorProb p X X' ≤ 1 := by
  rw [← sub_nonneg, one_sub_errorProb]
  exact Finset.sum_nonneg fun ω _ => by split <;> simp

omit [Fintype A] in
/-- The probability of error is 0 iff the guess is almost surely right. -/
theorem errorProb_eq_zero_iff : errorProb p X X' = 0 ↔ ∀ ω, p.weights ω ≠ 0 → X ω = X' ω := by
  rw [errorProb, Finset.sum_eq_zero_iff_of_nonneg fun ω _ => by split <;> simp]
  simp [not_imp_comm]

/-- **Fano's inequality** for a guess `X'` of `X` with probability of error `e`:
`H(X | X') ≤ h(e) + e log (|A| - 1)`, where `h` is the binary entropy. If `A` has only one element
then `e` is 0 and both sides are 0. If it has two then the bound is `h(e)`. -/
theorem condEntropy_le_errorProb :
    condEntropy p X X' ≤ binEntropy (errorProb p X X') +
      errorProb p X X' * log (Fintype.card A - 1) := by
  set e := errorProb p X X' with he
  set n : ℝ := Fintype.card A - 1 with hn
  have he0 : 0 ≤ e := errorProb_nonneg
  have he1 : 0 ≤ 1 - e := sub_nonneg.mpr errorProb_le_one
  have : Nonempty A := p.nonempty.map X
  have hn0 : 0 ≤ n := by
    rw [hn, sub_nonneg]
    exact_mod_cast Fintype.card_pos (α := A)
  -- the conditional law of `X` given the guess to which the true one is compared
  let r (a a' : A) : ℝ := if a = a' then 1 - e else e / n
  have hr0 (a a' : A) : 0 ≤ r a a' := by
    dsimp only [r]
    split
    exacts [he1, div_nonneg he0 hn0]
  have hr (ω : Ω) (h : p.weights ω ≠ 0) : r (X ω) (X' ω) ≠ 0 := by
    have hp := (p.weights_nonneg ω).lt_of_ne' h
    dsimp only [r]
    split_ifs with hX
    · rw [one_sub_errorProb]
      refine (hp.trans_le ?_).ne'
      refine le_of_eq_of_le (ite_eq_left hX).symm (Finset.single_le_sum
        (f := fun ω => if X ω = X' ω then p.weights ω else 0) (fun ω _ => ?_) (Finset.mem_univ ω))
      split <;> simp
    · have h1 : 0 < e := by
        refine hp.trans_le (le_of_eq_of_le (ite_eq_right hX).symm (Finset.single_le_sum
          (f := fun ω => if X ω = X' ω then 0 else p.weights ω) (fun ω _ => ?_)
          (Finset.mem_univ ω)))
        split <;> simp
      have h2 : 0 < n := by
        have : Nontrivial A := ⟨X ω, X' ω, hX⟩
        rw [hn, sub_pos]
        exact_mod_cast Fintype.one_lt_card (α := A)
      exact (div_pos h1 h2).ne'
  have hsum (a' : A) : ∑ a, r a a' ≤ 1 := by
    have h1 : ∑ a, r a a' = (1 - e) + n * (e / n) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a')]
      congr 1
      · simp [r]
      · rw [Finset.sum_congr rfl fun a ha => ite_eq_right (Finset.ne_of_mem_erase ha),
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a'), nsmul_eq_mul,
          Finset.card_univ, Nat.cast_pred Fintype.card_pos]
    rw [h1]
    by_cases h : n = 0
    · simpa [h] using he0
    · rw [mul_div_cancel₀ _ h]
      linarith
  -- Gibbs' inequality for the joint law and the comparison
  have key := sum_mul_log_div_nonneg (x := prob p (pair X X'))
    (y := fun x => prob p X' x.2 * r x.1 x.2) (prob_nonneg _ _)
    (fun x => mul_nonneg (prob_nonneg ..) (hr0 ..))
    (fun x h => by
      refine (prob_eq_zero_iff p).mpr fun ω hω => ?_
      by_contra h0
      subst hω
      exact mul_ne_zero (prob_pos X' h0).ne' (hr ω h0) h)
    (by
      rw [sum_prob, Fintype.sum_prod_type_right, ← sum_prob p X']
      refine Finset.sum_le_sum fun a' _ => ?_
      dsimp only
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (prob_nonneg ..) (hsum a'))
  rw [sum_prob_mul p (pair X X') fun x => log (prob p (pair X X') x / (prob p X' x.2 * r x.1 x.2))]
    at key
  -- the mean of `-log r` is the bound
  have hmean : ∑ ω, p.weights ω * -log (r (X ω) (X' ω)) = binEntropy e + e * log n := by
    have h1 (ω : Ω) : p.weights ω * -log (r (X ω) (X' ω)) =
        (if X ω = X' ω then p.weights ω else 0) * -log (1 - e) +
          (if X ω = X' ω then 0 else p.weights ω) * -log (e / n) := by
      dsimp only [r]
      split <;> simp
    simp only [h1]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← one_sub_errorProb,
      ← errorProb, ← he,
      binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog]
    by_cases h3 : e = 0
    · simp [h3]
    · have h4 : n ≠ 0 := by
        intro h4
        obtain ⟨ω, -, hω⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
        have hX : X ω ≠ X' ω := fun h => hω (ite_eq_left h)
        have : Nontrivial A := ⟨X ω, X' ω, hX⟩
        rw [hn, sub_eq_zero] at h4
        exact (Fintype.one_lt_card (α := A)).ne' (by exact_mod_cast h4)
      rw [log_div h3 h4]
      ring
  rw [← hmean, condEntropy_eq, ← sub_nonneg, ← Finset.sum_sub_distrib]
  refine key.trans_eq (Finset.sum_congr rfl fun ω _ => ?_)
  by_cases h : p.weights ω = 0
  · simp [h]
  have h1 := (prob_pos X' h).ne'
  have h2 := (prob_pair_pos X X' h).ne'
  rw [pair_apply, log_div h2 (mul_ne_zero h1 (hr ω h)), log_mul h1 (hr ω h), log_div h1 h2]
  ring

/-- **Fano's inequality**: let `X'` be a guess of `X` from an observation `Y`, so that `X → Y → X'`
is a Markov chain, with probability of error `e`. Then `H(X | Y) ≤ h(e) + e log (|A| - 1)`. -/
theorem fano (h : CondIndep p X X' Y) :
    condEntropy p X Y ≤ binEntropy (errorProb p X X') +
      errorProb p X X' * log (Fintype.card A - 1) :=
  (condEntropy_le_of_condIndep h).trans condEntropy_le_errorProb

/-- Fano's inequality as a lower bound for the probability of error: it is at least
`(H(X | Y) - log 2) / log |A|`. -/
theorem le_errorProb (h : CondIndep p X X' Y) (hA : 1 < Fintype.card A) :
    (condEntropy p X Y - log 2) / log (Fintype.card A) ≤ errorProb p X X' := by
  have hc : (1 : ℝ) < Fintype.card A := by exact_mod_cast hA
  rw [div_le_iff₀ (log_pos hc)]
  have h1 := fano h
  have h2 := binEntropy_le_log_two (p := errorProb p X X')
  have h3 : log ((Fintype.card A : ℝ) - 1) ≤ log (Fintype.card A) :=
    log_le_log (by linarith) (by linarith)
  have h4 := mul_le_mul_of_nonneg_left h3 (errorProb_nonneg (p := p) (X := X) (X' := X'))
  linarith

end Fano

end FiniteInformation

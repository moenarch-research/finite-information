/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import FiniteInformationTest.Models

/-! For the central definitions a case where they hold and one where they fail, and counterexamples
that show which hypotheses of the main theorems are needed. -/

namespace FiniteInformationTest

open FiniteInformation Convexity Real InformationTheory

theorem prob_bool {A : Type*} [DecidableEq A] (X : Bool → A) (a : A) :
    prob (uniform Bool) X a = ((Finset.univ.filter fun ω => X ω = a).card : ℝ) / 2 := by
  rw [prob_eq_sum, ← Finset.sum_filter]
  simp [div_eq_mul_inv]

theorem entropy_uniform_bool : entropy (uniform Bool) = log 2 := by
  rw [entropy_eq_log_card_iff.mpr rfl, Fintype.card_bool, Nat.cast_ofNat]

/-- A constant has no information about anything. -/
theorem mutualInfo_const {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    (p : StdSimplex ℝ Ω) (X : Ω → A) (b : B) : mutualInfo p X (fun _ => b) = 0 := by
  rw [mutualInfo_comm]
  refine le_antisymm ((mutualInfo_le_entropy ..).trans_eq ?_) mutualInfo_nonneg
  rw [StdSimplex.map_const, entropy_eq_zero_iff]
  exact ⟨_, rfl⟩

/-! ### Entropy -/

/-- A point mass has entropy 0, a fair coin does not. -/
example : entropy (.single true : StdSimplex ℝ Bool) = 0 ∧ entropy (uniform Bool) ≠ 0 :=
  ⟨entropy_eq_zero_iff.mpr ⟨_, rfl⟩, entropy_uniform_bool ▸ (log_pos one_lt_two).ne'⟩

/-- The point mass is not uniform and does not reach the bound. -/
example : entropy (.single true : StdSimplex ℝ Bool) < log (Fintype.card Bool) := by
  refine (entropy_le_log_card _).lt_of_ne fun h => ?_
  have h1 := DFunLike.congr_fun (congrArg StdSimplex.weights (entropy_eq_log_card_iff.mp h)) false
  simp at h1

/-! ### Relative entropy -/

/-- Gibbs' inequality for `relEntropy` needs its hypothesis. If `q` is 0 at a point where `p` is not
then the real number `relEntropy p q` can be negative. Mathlib's divergence is `∞` there. -/
example : relEntropy (uniform Bool) (.single true) < 0 ∧
    klDiv (measure (uniform Bool)) (measure (.single true)) = ⊤ := by
  classical
  constructor
  · have h : log (2 : ℝ)⁻¹ < 0 := by rw [log_inv]; exact neg_neg_of_pos (log_pos one_lt_two)
    simp only [relEntropy, Fintype.sum_bool, weights_uniform, Fintype.card_bool, Nat.cast_ofNat,
      StdSimplex.weights_single, Finsupp.single_apply, ite_true, Bool.false_eq_true, ite_false,
      div_one, div_zero, log_zero, mul_zero, add_zero]
    linarith
  · rw [klDiv_measure, ite_eq_right]
    intro h
    simpa using h false (by simp)

/-- A pair of distributions that satisfies the hypothesis and is not equal. -/
example : (∀ a, (uniform Bool).weights a = 0 → (.single true : StdSimplex ℝ Bool).weights a = 0) ∧
    0 < relEntropy (.single true) (uniform Bool) := by
  refine ⟨fun a ha => by simp at ha, ?_⟩
  rw [relEntropy_uniform, entropy_eq_zero_iff.mpr ⟨_, rfl⟩, sub_zero, Fintype.card_bool]
  exact log_pos (by norm_num)

/-! ### Independence -/

/-- A coin is not independent of itself. -/
theorem not_indep_self : ¬ Indep (uniform Bool) id id := by
  rw [← mutualInfo_eq_zero_iff, mutualInfo_self, StdSimplex.map_id, entropy_uniform_bool]
  exact (log_pos one_lt_two).ne'

/-- It is independent of a constant, and of itself given itself. -/
example : Indep (uniform Bool) id (fun _ => ()) ∧ CondIndep (uniform Bool) id id id :=
  ⟨mutualInfo_eq_zero_iff.mp (mutualInfo_const ..), condIndep_comp id⟩

/-- It is not independent of itself given a constant. -/
theorem not_condIndep_const : ¬ CondIndep (uniform Bool) id id (fun _ => ()) := by
  intro h
  have := h true false ()
  simp only [prob_bool] at this
  revert this
  have h1 : (Finset.univ.filter fun ω : Bool =>
      pair id (pair id fun _ => ()) ω = (true, false, ())).card = 0 := by decide
  have h2 : (Finset.univ.filter fun ω : Bool => pair id (fun _ => ()) ω = (true, ())).card = 1 := by
    decide
  have h3 : (Finset.univ.filter fun ω : Bool =>
      pair id (fun _ => ()) ω = (false, ())).card = 1 := by
    decide
  rw [h1, h2, h3]
  norm_num

/-- Independence given a third variable does not give independence. For the converse see
`condMutualInfo_xor` in the examples. -/
example : condMutualInfo (uniform Bool) id id id = 0 ∧ mutualInfo (uniform Bool) id id ≠ 0 :=
  ⟨condMutualInfo_eq_zero_iff.mpr (condIndep_comp id),
    fun h => not_indep_self (mutualInfo_eq_zero_iff.mp h)⟩

/-! ### Conditional entropy -/

/-- "Almost surely" cannot be left out: here the conditional entropy is 0, and yet no function of
`Y` is equal to `X` at both points. One of them has weight 0. -/
example : condEntropy (.single true) (id : Bool → Bool) (fun _ => ()) = 0 ∧
    ¬ ∃ f : Unit → Bool, ∀ ω : Bool, id ω = f () := by
  constructor
  · refine condEntropy_eq_zero_iff.mpr ⟨fun _ => true, fun ω h => ?_⟩
    cases ω
    · simp at h
    · rfl
  · rintro ⟨f, h⟩
    exact absurd ((h true).trans (h false).symm) (by decide)

/-! ### Data processing and Fano -/

/-- Without a Markov chain the inequalities fail. The observation is a constant, and the "result" is
`X` itself. -/
example : mutualInfo (uniform Bool) id (fun _ => ()) < mutualInfo (uniform Bool) id id ∧
    binEntropy (errorProb (uniform Bool) id id) +
        errorProb (uniform Bool) id id * log (Fintype.card Bool - 1) <
      condEntropy (uniform Bool) id (fun _ => ()) := by
  have h2 : condEntropy (uniform Bool) id (fun _ => ()) = log 2 := by
    rw [(condEntropy_eq_entropy_iff ..).mpr (mutualInfo_eq_zero_iff.mp (mutualInfo_const ..)),
      StdSimplex.map_id, entropy_uniform_bool]
  rw [mutualInfo_const, mutualInfo_self, StdSimplex.map_id, entropy_uniform_bool, h2,
    errorProb_eq_zero_iff.mpr fun _ _ => rfl]
  simpa using log_pos one_lt_two

/-- Fano's bound for one value is 0, and for two values it is the binary entropy of the probability
of error. -/
example (p : StdSimplex ℝ Bool) (X X' : Bool → Unit) (Y Y' : Bool → Bool) :
    binEntropy (errorProb p X X') + errorProb p X X' * log (Fintype.card Unit - 1) = 0 ∧
      condEntropy p Y Y' ≤ binEntropy (errorProb p Y Y') := by
  constructor
  · have h : errorProb p X X' = 0 := errorProb_eq_zero_iff.mpr fun _ _ => rfl
    simp [h]
  · refine condEntropy_le_errorProb.trans_eq ?_
    norm_num

/-- The probability of error is the probability of the event that the guess is wrong. For two fair
coins, the second as a guess of the first, it is 1/2, and for the opposite guess it is 1. -/
theorem errorProb_eq_prob {Ω A : Type*} [Fintype Ω] [DecidableEq A] (p : StdSimplex ℝ Ω)
    (X X' : Ω → A) : errorProb p X X' = prob p (fun ω => decide (X ω = X' ω)) false := by
  rw [prob_eq_sum]
  exact Finset.sum_congr rfl fun ω _ => by by_cases h : X ω = X' ω <;> simp [h]

example : errorProb coins Prod.fst Prod.snd = 1 / 2 ∧
    errorProb coins Prod.fst (fun ω => !ω.1) = 1 := by
  constructor <;> norm_num [errorProb, coins, Fintype.sum_prod_type]

/-- A Markov chain in which the last step loses information, and one in which it does not. -/
example : (CondIndep coins id Prod.fst id ∧ mutualInfo coins id Prod.fst < mutualInfo coins id id) ∧
    mutualInfo coins id Prod.swap = mutualInfo coins id id := by
  have h1 : entropy coins = log 4 := by
    rw [coins, entropy_eq_log_card_iff.mpr rfl]
    norm_num
  have h2 : entropy (coins.map Prod.fst) ≤ log 2 := by
    simpa using entropy_le_log_card (coins.map Prod.fst)
  refine ⟨⟨condIndep_comp (Y := id) Prod.fst, ?_⟩, ?_⟩
  · rw [mutualInfo_comm, mutualInfo_self, StdSimplex.map_id, h1]
    exact ((mutualInfo_le_entropy ..).trans h2).trans_lt (log_lt_log two_pos (by norm_num))
  · refine le_antisymm (mutualInfo_comp_le coins id id Prod.swap) ?_
    exact mutualInfo_comp_le coins id Prod.swap Prod.swap

/-! ### Codes -/

/-- Words that are different but cannot be told apart in a text: 0, 1 and the empty word. For three
equally probable outcomes they are shorter than the bound for uniquely decodable codes allows. -/
example : let c : Fin 3 → List Bool := ![[], [false], [true]]
    c.Injective ∧ ¬ IsUniquelyDecodable (Set.range c) ∧
      log (Fintype.card Bool) * ∑ a, (uniform (Fin 3)).weights a * (c a).length <
        entropy (uniform (Fin 3)) := by
  intro c
  refine ⟨by decide, fun h => h.epsilon_notMem ⟨0, rfl⟩, ?_⟩
  have h : log 2 < log 3 := log_lt_log two_pos (by norm_num)
  have h0 := log_pos one_lt_two
  rw [entropy_eq_log_card_iff.mpr rfl]
  simp [Fin.sum_univ_three, c]
  linarith

/-- The code has to be injective. If all outcomes have the same word then the set of words is
uniquely decodable, but the mean length is below the bound. -/
example : let c : Fin 3 → List Bool := fun _ => [true]
    IsUniquelyDecodable (Set.range c) ∧
      log (Fintype.card Bool) * ∑ a, (uniform (Fin 3)).weights a * (c a).length <
        entropy (uniform (Fin 3)) := by
  intro c
  constructor
  · refine IsPrefixFree.isUniquelyDecodable ?_ ?_
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
      rfl
    · rintro ⟨a, h⟩
      simp [c] at h
  · have h : log 2 < log 3 := log_lt_log two_pos (by norm_num)
    rw [entropy_eq_log_card_iff.mpr rfl]
    simpa [c] using h

/-- An outcome of probability 0 gets length 0 from Shannon's formula, and the lengths do not satisfy
Kraft's inequality. -/
example : ∑ a, (1 / (2 : ℕ) : ℝ) ^ shannonLength 2 (.single true : StdSimplex ℝ Bool) a = 2 := by
  norm_num [shannonLength]

/-- What Shannon's lengths mean: `shannonLength d p a` is the least `l` for which there are at least
`1 / P(a)` words of `l` letters. -/
theorem shannonLength_le_iff {A : Type*} [Fintype A] {d : ℕ} (hd : 1 < d) (p : StdSimplex ℝ A)
    {a : A} (ha : p.weights a ≠ 0) (l : ℕ) :
    shannonLength d p a ≤ l ↔ 1 ≤ p.weights a * (d : ℝ) ^ l := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast hd
  have hp := (p.weights_nonneg a).lt_of_ne' ha
  have h0 : (0 : ℝ) < (d : ℝ) ^ l := by positivity
  rw [shannonLength, Nat.ceil_le, neg_le, le_logb_iff_rpow_le hd1 hp, rpow_neg (by positivity),
    rpow_natCast, inv_le_iff_one_le_mul₀ h0]

/-- For the probabilities 3/4 and 1/4 the lengths are 1 and 2: the more probable outcome cannot have
the empty word. -/
example : let p : StdSimplex ℝ Bool :=
      .duple true false (s := 3 / 4) (t := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    shannonLength 2 p true = 1 ∧ shannonLength 2 p false = 2 := by
  intro p
  have h1 : p.weights true = 3 / 4 := by simp [p]
  have h2 : p.weights false = 1 / 4 := by simp [p]
  have key {a : Bool} (h : p.weights a ≠ 0) (l : ℕ) := shannonLength_le_iff one_lt_two p h l
  constructor
  · refine le_antisymm ((key (by rw [h1]; norm_num) 1).2 (by rw [h1]; norm_num)) ?_
    by_contra! h
    have := (key (by rw [h1]; norm_num) 0).1 (by omega)
    norm_num [h1] at this
  · refine le_antisymm ((key (by rw [h2]; norm_num) 2).2 (by rw [h2]; norm_num)) ?_
    by_contra! h
    have := (key (by rw [h2]; norm_num) 1).1 (by omega)
    norm_num [h2] at this

/-- Shannon's lengths for `(1/2, 1/2)` are 1 and 1. -/
example (a : Bool) : shannonLength 2 (uniform Bool) a = 1 := by
  simp [shannonLength, logb_inv]

end FiniteInformationTest

/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import FiniteInformationTest.Models

/-! Textbook examples. "Cover and Thomas" is their *Elements of Information Theory*, 2nd edition. -/

namespace FiniteInformationTest

open FiniteInformation Convexity Real InformationTheory

/-! ### Coins and dice -/

/-- A fair coin has an entropy of one bit. -/
example : entropy (uniform Bool) = log 2 := by
  rw [entropy_eq_log_card_iff.mpr rfl, Fintype.card_bool, Nat.cast_ofNat]

/-- A fair die. -/
example : entropy (uniform (Fin 6)) = log 6 := by
  rw [entropy_eq_log_card_iff.mpr rfl, Fintype.card_fin, Nat.cast_ofNat]

/-- The entropy of a coin that shows heads with probability `s` is Mathlib's binary entropy. -/
theorem entropy_coin {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s + t = 1) :
    entropy (.duple true false hs ht h) = binEntropy s := by
  obtain rfl : t = 1 - s := by linarith
  simp [entropy, binEntropy_eq_negMulLog_add_negMulLog_one_sub]

/-- The parity of a die: one bit of its `log 6` nats. -/
example : mutualInfo (uniform (Fin 6)) id (fun i => decide (i.val % 2 = 0)) = log 2 := by
  have h (b : Bool) : prob (uniform (Fin 6)) (fun i => decide (i.val % 2 = 0)) b = 1 / 2 := by
    rw [prob_eq_sum]
    cases b <;> norm_num [Fin.sum_univ_six]
  have h0 : condEntropy (uniform (Fin 6)) (fun i => decide (i.val % 2 = 0)) id = 0 :=
    condEntropy_eq_zero_iff.mpr ⟨fun i => decide (i.val % 2 = 0), fun _ _ => rfl⟩
  rw [mutualInfo_comm, mutualInfo_eq_sub_condEntropy, h0, entropy]
  simp only [weights_map, h, negMulLog_half, Fintype.sum_bool]
  ring

/-! ### Cover and Thomas, examples 2.2.1, 2.3.1 and 2.4.1 -/

/-- The joint weights of `X` (second index) and `Y` (first index). -/
noncomputable def joint : StdSimplex ℝ (Fin 4 × Fin 4) :=
  table (fun x => !![1 / 8, 1 / 16, 1 / 32, 1 / 32; 1 / 16, 1 / 8, 1 / 32, 1 / 32;
      1 / 16, 1 / 16, 1 / 16, 1 / 16; 1 / 4, 0, 0, 0] x.1 x.2)
    (fun ⟨i, j⟩ => by fin_cases i <;> fin_cases j <;> norm_num)
    (by norm_num [Fintype.sum_prod_type, Fin.sum_univ_four])

/-- `H(X) = 7/4` bits. -/
theorem entropy_joint_snd : entropy (joint.map Prod.snd) = 7 / 4 * log 2 := by
  have h : ∀ j, prob joint Prod.snd j = ![1 / 2, 1 / 4, 1 / 8, 1 / 8] j := by
    intro j
    rw [prob_eq_sum]
    fin_cases j <;> norm_num [Fintype.sum_prod_type, Fin.sum_univ_four, joint]
  simp only [entropy, weights_map, h, Fin.sum_univ_four, Matrix.cons_val, negMulLog_half,
    negMulLog_quarter, negMulLog_eighth]
  ring

/-- `H(Y) = 2` bits. -/
theorem entropy_joint_fst : entropy (joint.map Prod.fst) = 2 * log 2 := by
  have h : ∀ i, prob joint Prod.fst i = 1 / 4 := by
    intro i
    rw [prob_eq_sum]
    fin_cases i <;> norm_num [Fintype.sum_prod_type, Fin.sum_univ_four, joint]
  simp only [entropy, weights_map, h, Fin.sum_univ_four, negMulLog_quarter]
  ring

/-- `H(X, Y) = 27/8` bits. -/
theorem entropy_joint : entropy (joint.map (pair Prod.snd Prod.fst)) = 27 / 8 * log 2 := by
  rw [entropy_pair_comm]
  change entropy (joint.map id) = _
  rw [StdSimplex.map_id]
  simp only [entropy, joint, weights_table, Fintype.sum_prod_type, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val, negMulLog_quarter, negMulLog_eighth, negMulLog_sixteenth,
    negMulLog_thirtySecond, negMulLog_zero]
  ring

/-- `H(X | Y) = 11/8` bits and `I(X; Y) = 3/8` bits. -/
example : condEntropy joint Prod.snd Prod.fst = 11 / 8 * log 2 ∧
    mutualInfo joint Prod.snd Prod.fst = 3 / 8 * log 2 := by
  have h1 := entropy_pair joint Prod.snd Prod.fst
  have h2 := mutualInfo_eq joint Prod.snd Prod.fst
  rw [entropy_joint, entropy_joint_fst] at h1 h2
  rw [entropy_joint_snd] at h2
  constructor <;> linarith

/-- Relative entropy is not symmetric: `D(p ‖ q) = 1 - (log 3) / 2` bits and
`D(q ‖ p) = (3/4) log 3 - 1` bits for `p = (1/2, 1/2)` and `q = (3/4, 1/4)`. -/
example : let q : StdSimplex ℝ Bool :=
      .duple true false (s := 3 / 4) (t := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    relEntropy (uniform Bool) q = log 2 - 1 / 2 * log 3 ∧
      relEntropy q (uniform Bool) = 3 / 4 * log 3 - log 2 := by
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, Nat.cast_ofNat]
  have h1 : log (2 / 3) = log 2 - log 3 := log_div (by norm_num) (by norm_num)
  have h2 : log (3 / 2) = log 3 - log 2 := log_div (by norm_num) (by norm_num)
  have h3 : log (1 / 2) = -log 2 := by rw [one_div, log_inv]
  have e1 : (2 : ℝ)⁻¹ / (3 / 4) = 2 / 3 := by norm_num
  have e2 : (2 : ℝ)⁻¹ / (1 / 4) = 2 := by norm_num
  have e3 : (3 / 4 : ℝ) / 2⁻¹ = 3 / 2 := by norm_num
  have e4 : (1 / 4 : ℝ) / 2⁻¹ = 1 / 2 := by norm_num
  simp only [relEntropy, Fintype.sum_bool, weights_uniform, Fintype.card_bool, Nat.cast_ofNat,
    StdSimplex.weights_duple, add_apply, Finsupp.single_apply, ite_true,
    Bool.true_eq_false, Bool.false_eq_true, ite_false, add_zero, zero_add, e1, e2, e3, e4, h1, h2,
    h3]
  constructor <;> ring

/-! ### Two coins and their sum modulo 2 -/

theorem prob_coins {A : Type*} [DecidableEq A] (X : Bool × Bool → A) (a : A) :
    prob coins X a = ((Finset.univ.filter fun ω => X ω = a).card : ℝ) / 4 := by
  rw [prob_eq_sum, ← Finset.sum_filter]
  simp [coins, div_eq_mul_inv]

/-- Each coin is independent of the sum. -/
theorem indep_xor : Indep coins Prod.fst fun ω => xor ω.1 ω.2 := by
  intro a b
  simp only [prob_coins]
  have h1 : ∀ a b, (Finset.univ.filter fun ω : Bool × Bool =>
      pair Prod.fst (fun ω => xor ω.1 ω.2) ω = (a, b)).card = 1 := by decide
  have h2 : ∀ a, (Finset.univ.filter fun ω : Bool × Bool => ω.1 = a).card = 2 := by decide
  have h3 : ∀ a, (Finset.univ.filter fun ω : Bool × Bool => xor ω.1 ω.2 = a).card = 2 := by decide
  rw [h1, h2, h3]
  norm_num

theorem indep_coins : Indep coins Prod.fst Prod.snd := by
  intro a b
  simp only [prob_coins]
  have h1 : ∀ a b, (Finset.univ.filter fun ω : Bool × Bool =>
      pair Prod.fst Prod.snd ω = (a, b)).card = 1 := by decide
  have h2 : ∀ a, (Finset.univ.filter fun ω : Bool × Bool => ω.1 = a).card = 2 := by decide
  have h3 : ∀ a, (Finset.univ.filter fun ω : Bool × Bool => ω.2 = a).card = 2 := by decide
  rw [h1, h2, h3]
  norm_num

theorem entropy_fst : entropy (coins.map Prod.fst) = log 2 := by
  have h2 : ∀ a, (Finset.univ.filter fun ω : Bool × Bool => ω.1 = a).card = 2 := by decide
  have h (a : Bool) : prob coins Prod.fst a = 1 / 2 := by rw [prob_coins, h2]; norm_num
  simp only [entropy, weights_map, h, negMulLog_half, Fintype.sum_bool]
  ring

/-- The two coins are independent, but given the sum each one determines the other. So conditioning
can create information: `I(X; Y) = 0` and `I(X; Y | X + Y) = log 2`. -/
theorem condMutualInfo_xor : mutualInfo coins Prod.fst Prod.snd = 0 ∧
    condMutualInfo coins Prod.fst Prod.snd (fun ω => xor ω.1 ω.2) = log 2 := by
  refine ⟨mutualInfo_eq_zero_iff.mpr indep_coins, ?_⟩
  have h : condEntropy coins Prod.fst (pair Prod.snd fun ω => xor ω.1 ω.2) = 0 :=
    condEntropy_eq_zero_iff.mpr ⟨fun x => xor x.1 x.2, fun ω _ => by simp [Bool.xor_comm ω.1]⟩
  rw [condMutualInfo, h, (condEntropy_eq_entropy_iff ..).mpr indep_xor, entropy_fst, sub_zero]

/-! ### Channels -/

/-- The binary symmetric channel: a fair bit `ω.1` is flipped if `ω.2`, which has probability `f`.
The output has `log 2 - h(f)` nats of information about the input. -/
example {f g : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (h : f + g = 1) :
    let p := prod (uniform Bool) (.duple true false hf hg h)
    mutualInfo p Prod.fst (fun ω => xor ω.1 ω.2) = log 2 - binEntropy f := by
  intro p
  have hw (a b : Bool) : p.weights (a, b) = 1 / 2 * if b then f else g := by
    cases b <;> simp [p]
  have h1 (a : Bool) : prob p Prod.fst a = 1 / 2 := by
    rw [prob_eq_sum]
    cases a <;> simp [Fintype.sum_prod_type, hw] <;> linear_combination h / 2
  have h2 (b : Bool) : prob p (fun ω => xor ω.1 ω.2) b = 1 / 2 := by
    rw [prob_eq_sum]
    cases b <;> simp [Fintype.sum_prod_type, hw] <;> linear_combination h / 2
  have h3 : entropy (p.map (pair Prod.fst fun ω => xor ω.1 ω.2)) = log 2 + binEntropy f := by
    have hinj : Function.Injective fun ω : Bool × Bool => (ω.1, xor ω.1 ω.2) := by decide
    refine (entropy_map_comp_of_injective p (X := id) hinj).trans ?_
    rw [StdSimplex.map_id]
    obtain rfl : g = 1 - f := by linarith
    simp only [entropy, Fintype.sum_prod_type, hw, Fintype.sum_bool, ite_true, Bool.false_eq_true,
      ite_false, negMulLog_mul, negMulLog_half, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    ring
  rw [mutualInfo_eq, h3]
  simp only [entropy, weights_map, h1, h2, negMulLog_half, Fintype.sum_bool]
  ring

/-! ### Fano's inequality -/

/-- The distribution `(1/2, 1/4, 1/4)`. -/
noncomputable def three : StdSimplex ℝ (Fin 3) :=
  table ![1 / 2, 1 / 4, 1 / 4] (fun a => by fin_cases a <;> norm_num)
    (by norm_num [Fin.sum_univ_three])

theorem entropy_three : entropy three = 3 / 2 * log 2 := by
  simp only [entropy, three, weights_table, Fin.sum_univ_three, Matrix.cons_val, negMulLog_half,
    negMulLog_quarter]
  ring

/-- Without an observation the best guess for `(1/2, 1/4, 1/4)` is the first value, and it is wrong
with probability 1/2. Fano's inequality is an equality here. -/
example : errorProb three id (fun _ => 0) = 1 / 2 ∧
    condEntropy three id (fun _ => (0 : Fin 3)) = binEntropy (1 / 2) +
      1 / 2 * log (Fintype.card (Fin 3) - 1) := by
  constructor
  · simp only [errorProb, Fin.sum_univ_three, three, weights_table]
    norm_num
  · have h : Indep three id (fun _ => (0 : Fin 3)) := by
      rw [← mutualInfo_eq_zero_iff, mutualInfo_comm]
      refine le_antisymm ((mutualInfo_le_entropy ..).trans_eq ?_) mutualInfo_nonneg
      rw [StdSimplex.map_const, entropy_eq_zero_iff]
      exact ⟨_, rfl⟩
    rw [(condEntropy_eq_entropy_iff ..).mpr h, StdSimplex.map_id, entropy_three, one_div,
      binEntropy_two_inv]
    norm_num
    ring

/-! ### Codes -/

/-- The code words 0, 10 and 11. -/
def code : Fin 3 → List Bool := ![[false], [true, false], [true, true]]

theorem code_injective : code.Injective := by decide

theorem code_isUniquelyDecodable : IsUniquelyDecodable (Set.range code) := by
  refine IsPrefixFree.isUniquelyDecodable ?_ ?_
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    revert h
    revert a b
    decide
  · rintro ⟨a, h⟩
    revert h
    revert a
    decide

/-- For the distribution `(1/2, 1/4, 1/4)` this code reaches the entropy: its mean length is 3/2,
and the entropy is 3/2 bits. -/
example : ∑ a, three.weights a * (code a).length = 3 / 2 ∧
    entropy three = log (Fintype.card Bool) * ∑ a, three.weights a * (code a).length := by
  constructor
  · simp [three, code, Fin.sum_univ_three]
    norm_num
  · rw [entropy_eq_log_mul_length_iff code_injective code_isUniquelyDecodable]
    intro a
    fin_cases a <;> norm_num [three, code]

/-- For the uniform distribution on three outcomes no code over two letters has a mean length below
`log 3 / log 2`, about 1.58; this one has 5/3. -/
example : log 3 / log 2 ≤ 5 / 3 := by
  have h := entropy_le_log_mul_length (p := uniform (Fin 3)) code_injective code_isUniquelyDecodable
  rw [entropy_eq_log_card_iff.mpr rfl] at h
  rw [div_le_iff₀ (log_pos one_lt_two)]
  simp [Fin.sum_univ_three, code] at h
  linarith

end FiniteInformationTest

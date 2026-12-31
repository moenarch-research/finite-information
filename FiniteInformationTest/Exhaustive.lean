/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import FiniteInformationTest.Models

/-! Checks for all small models. Entropies are sums of logarithms, and equations between them cannot
be decided by computation. But independence is a statement about products of probabilities, and for
distributions given by whole numbers it can be decided. By the main theorems it says when mutual
information and conditional mutual information are 0. For codes the decidable part is Kraft's
inequality and the question whether two texts are equal. -/

namespace FiniteInformationTest.Exhaustive

open FiniteInformation Convexity

/-! ### Distributions given by whole numbers -/

section Law

variable {Ω A B C : Type*} [Fintype Ω] [DecidableEq A] [DecidableEq B] [DecidableEq C]
  (w : Ω → ℕ) (h : ∑ ω, w ω ≠ 0)

/-- The distribution in which the point `ω` has `w ω` of all shares. -/
noncomputable def law : StdSimplex ℝ Ω :=
  table (fun ω => (w ω : ℝ) / (∑ ω, w ω : ℕ)) (fun _ => by positivity) (by
    rw [← Finset.sum_div, ← Nat.cast_sum]
    exact div_self (Nat.cast_ne_zero.2 h))

/-- The number of shares of the event `X = a`. -/
def shares (X : Ω → A) (a : A) : ℕ := ∑ ω with X ω = a, w ω

theorem prob_law (X : Ω → A) (a : A) :
    prob (law w h) X a = (shares w X a : ℝ) / (∑ ω, w ω : ℕ) := by
  rw [prob_eq_sum, shares, Finset.sum_filter, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs <;> simp [law]

instance [Fintype A] [Fintype B] (X : Ω → A) (Y : Ω → B) : Decidable (Indep (law w h) X Y) :=
  decidable_of_iff
    (∀ a b, shares w (pair X Y) (a, b) * ∑ ω, w ω = shares w X a * shares w Y b) <| by
    have hn : ((∑ ω, w ω : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h
    refine forall₂_congr fun a b => ?_
    rw [prob_law, prob_law, prob_law, div_mul_div_comm, div_eq_div_iff hn (mul_ne_zero hn hn),
      ← mul_assoc, mul_left_inj' hn]
    exact_mod_cast Iff.rfl

instance [Fintype A] [Fintype B] [Fintype C] (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    Decidable (CondIndep (law w h) X Y Z) :=
  decidable_of_iff
    (∀ a b c, shares w (pair X (pair Y Z)) (a, b, c) * shares w Z c =
      shares w (pair X Z) (a, c) * shares w (pair Y Z) (b, c)) <| by
    have hn : ((∑ ω, w ω : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h
    refine forall₃_congr fun a b c => ?_
    rw [prob_law, prob_law, prob_law, prob_law, div_mul_div_comm, div_mul_div_comm,
      div_left_inj₀ (mul_ne_zero hn hn)]
    exact_mod_cast Iff.rfl

end Law

/-- Two bits are independent iff the determinant of the table of their joint shares is 0. This is
checked for all 255 tables with entries from 0 to 3. -/
example : ∀ w : Bool × Bool → Fin 4, ∀ h : ∑ ω, (w ω).val ≠ 0,
    Indep (law (fun ω => (w ω).val) h) Prod.fst Prod.snd ↔
      (w (false, false)).val * w (true, true) = (w (false, true)).val * w (true, false) := by
  decide +kernel

/-- For three bits and a uniform choice from any nonempty set of outcomes: the first two bits are
independent given the third iff both tables, one for each value of the third bit, have
determinant 0. A value of the third bit that does not occur makes no difference. -/
example : ∀ w : Bool × Bool × Bool → Fin 2, ∀ h : ∑ ω, (w ω).val ≠ 0,
    CondIndep (law (fun ω => (w ω).val) h) Prod.fst (fun ω => ω.2.1) (fun ω => ω.2.2) ↔
      ∀ c, (w (false, false, c)).val * w (true, true, c) =
        (w (false, true, c)).val * w (true, false, c) := by
  decide +kernel

/-- The number of the models in which independence holds: 63 of 255 and 99 of 255. A separate
program found the same numbers. -/
example :
    (Finset.univ.filter fun w : Bool × Bool → Fin 4 => ∃ h : ∑ ω, (w ω).val ≠ 0,
      Indep (law (fun ω => (w ω).val) h) Prod.fst Prod.snd).card = 63 ∧
    (Finset.univ.filter fun w : Bool × Bool × Bool → Fin 2 => ∃ h : ∑ ω, (w ω).val ≠ 0,
      CondIndep (law (fun ω => (w ω).val) h) Prod.fst (fun ω => ω.2.1) fun ω => ω.2.2).card =
        99 := by
  decide +kernel

/-! ### Codes for three outcomes with words of one or two binary letters -/

/-- The six words. -/
def words : List (List Bool) :=
  [[false], [true], [false, false], [false, true], [true, false], [true, true]]

/-- The 216 codes, as lists of three words. -/
def codes : List (List (List Bool)) :=
  words.flatMap fun u => words.flatMap fun v => words.map fun w => [u, v, w]

/-- The texts of all sequences of at most two outcomes. -/
def texts (c : List (List Bool)) : List (List Bool) :=
  [] :: c ++ c.flatMap fun u => c.map fun v => u ++ v

/-- No word is the beginning of another one. -/
def PrefixFree (c : List (List Bool)) : Prop := c.Pairwise fun u v => ¬ u <+: v ∧ ¬ v <+: u

instance (c : List (List Bool)) : Decidable (PrefixFree c) :=
  inferInstanceAs (Decidable (c.Pairwise _))

/-- Kraft's sum, multiplied by four. -/
def kraft (c : List (List Bool)) : ℕ := (c.map fun u => 2 ^ (2 - u.length)).sum

/-- Different sequences of at most two outcomes have different texts iff no word is the beginning of
another one, or no word is the end of another one. These codes satisfy Kraft's inequality, and their
words have together at least five letters: `log 3 / log 2` letters for each word, which is the bound
for equally probable outcomes, are 4.75 letters for all three. -/
example : ∀ c ∈ codes, ((texts c).Nodup ↔ PrefixFree c ∨ PrefixFree (c.map List.reverse)) ∧
    ((texts c).Nodup → kraft c ≤ 4 ∧ 5 ≤ (c.map List.length).sum) := by
  decide +kernel

/-- There are 48 such codes. Kraft's inequality alone is weaker: it holds for 160 codes. -/
example : (codes.countP fun c => (texts c).Nodup) = 48 ∧
    (codes.countP fun c => kraft c ≤ 4) = 160 := by decide +kernel

/-- The words 0, 01 and 10 satisfy Kraft's inequality, but 010 can be read in two ways. -/
example : kraft [[false], [false, true], [true, false]] = 4 ∧
    [false] ++ [true, false] = [false, true] ++ [false] := by decide

end FiniteInformationTest.Exhaustive

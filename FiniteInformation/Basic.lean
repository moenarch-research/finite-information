/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.Linarith

/-!
# Random variables on a finite probability space

A probability distribution on a type is a point of Mathlib's standard simplex
`Convexity.StdSimplex ℝ Ω`. A random variable is a function `X : Ω → A`, and its distribution is the
image `p.map X`.

* `prob p X a`: the probability that `X` takes the value `a`.
* `sum_prob_mul`: the expectation of `f X`, computed on `A` or on `Ω`.
* `prod`: the product of two distributions.
* `Indep`, `CondIndep`: independence, and independence given a third variable, as identities between
  products, so that nothing is divided by 0.

The laws of pairs and triples are written as laws of `pair X Y` and `pair X (pair Y Z)`.
-/

@[expose] public section

namespace FiniteInformation

open Convexity

variable {Ω A B C D : Type*} (p : StdSimplex ℝ Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C)

/-- The probability that the random variable `X` has the value `a`. -/
noncomputable def prob (a : A) : ℝ := (p.map X).weights a

/-- Two random variables as one. -/
def pair (ω : Ω) : A × B := (X ω, Y ω)

/-- The weight of `a` in the law of `X` is the probability that `X` is `a`. -/
@[simp]
theorem weights_map (a : A) : (p.map X).weights a = prob p X a := rfl

@[simp]
theorem pair_apply (ω : Ω) : pair X Y ω = (X ω, Y ω) := rfl

/-- The outcome itself, as a random variable, has the given distribution. -/
theorem prob_id (ω : Ω) : prob p id ω = p.weights ω := by
  rw [prob, StdSimplex.map_id]

/-- Probabilities under the law of `X` are probabilities on the original space. -/
theorem prob_map (g : A → B) (b : B) : prob (p.map X) g b = prob p (g ∘ X) b := by
  rw [prob, prob, StdSimplex.map_comp]

/-- No probability is negative. -/
theorem prob_nonneg (a : A) : 0 ≤ prob p X a := (p.map X).weights_nonneg a

/-- No probability is greater than 1. -/
theorem prob_le_one (a : A) : prob p X a ≤ 1 := (p.map X).weights_apply_le_one a

/-- The probabilities of all values add up to 1. -/
@[simp]
theorem sum_prob [Fintype A] : ∑ a, prob p X a = 1 := (p.map X).total_of_fintype

variable {X} in
/-- An injective change of the values keeps the probabilities. -/
theorem prob_comp_of_injective {g : A → B} (hg : g.Injective) (a : A) :
    prob p (g ∘ X) (g a) = prob p X a := by
  rw [← prob_map]
  exact Finsupp.mapDomain_apply_of_injective hg _ a

section Sums
variable [Fintype Ω]

/-- The probability of `X = a` is the sum of the weights of the points where `X` is `a`. -/
theorem prob_eq_sum [DecidableEq A] (a : A) :
    prob p X a = ∑ ω, if X ω = a then p.weights ω else 0 := by
  rw [prob, StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_fintype _ _ (by simp),
    sum_apply]
  simp only [Finsupp.single_apply, eq_comm]

/-- The expectation of `f X`, over the values of `X` and over the points of the space. -/
theorem sum_prob_mul [Fintype A] (f : A → ℝ) :
    ∑ a, prob p X a * f a = ∑ ω, p.weights ω * f (X ω) := by
  classical
  simp only [prob_eq_sum, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

variable {X} in
/-- A value has probability 0 iff all points where it is taken have weight 0. -/
theorem prob_eq_zero_iff {a : A} : prob p X a = 0 ↔ ∀ ω, X ω = a → p.weights ω = 0 := by
  classical
  rw [prob_eq_sum, Finset.sum_eq_zero_iff_of_nonneg fun ω _ => by split <;> simp]
  simp

/-- A point of positive weight has at most the probability of the value there. -/
theorem weights_le_prob (ω : Ω) : p.weights ω ≤ prob p X (X ω) := by
  classical
  rw [prob_eq_sum]
  calc p.weights ω = if X ω = X ω then p.weights ω else 0 := (ite_eq_left rfl).symm
    _ ≤ _ := Finset.single_le_sum (f := fun ω' => if X ω' = X ω then p.weights ω' else 0)
        (fun ω _ => by split <;> simp) (Finset.mem_univ ω)

variable {p} in
/-- The value at a point of positive weight has positive probability. -/
theorem prob_pos {ω : Ω} (h : p.weights ω ≠ 0) : 0 < prob p X (X ω) :=
  (lt_of_le_of_ne (p.weights_nonneg ω) h.symm).trans_le (weights_le_prob p X ω)

variable {p} in
/-- The pair of values at a point of positive weight has positive probability. -/
theorem prob_pair_pos {ω : Ω} (h : p.weights ω ≠ 0) : 0 < prob p (pair X Y) (X ω, Y ω) :=
  prob_pos (pair X Y) h

end Sums

section Marginals
variable [Fintype Ω]

/-- Summing over the values of the first variable gives the law of the second. -/
theorem sum_prob_pair [Fintype A] (b : B) : ∑ a, prob p (pair X Y) (a, b) = prob p Y b := by
  classical
  simp only [prob_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : Y ω = b <;> simp [h]

omit [Fintype Ω] in
/-- The order of the two variables does not matter. -/
theorem prob_pair_comm (a : A) (b : B) : prob p (pair Y X) (b, a) = prob p (pair X Y) (a, b) :=
  prob_comp_of_injective p (X := pair X Y) Prod.swap_injective (a, b)

/-- Summing over the values of the second variable gives the law of the first. -/
theorem sum_prob_pair_right [Fintype B] (a : A) :
    ∑ b, prob p (pair X Y) (a, b) = prob p X a := by
  simp only [← prob_pair_comm p X Y, sum_prob_pair]

/-- Three variables, with the middle one summed out. -/
theorem sum_prob_pair_middle [Fintype B] (a : A) (c : C) :
    ∑ b, prob p (pair X (pair Y Z)) (a, b, c) = prob p (pair X Z) (a, c) := by
  rw [← sum_prob_pair p Y (pair X Z)]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact prob_comp_of_injective p (X := pair Y (pair X Z)) (g := fun x => (x.2.1, x.1, x.2.2))
    (fun x y h => by simp_all [Prod.ext_iff]) (b, a, c)

variable {X} in
/-- A value of `g X` is at least as probable as a value of `X` that gives it. -/
theorem prob_le_prob_comp (g : A → B) (a : A) : prob p X a ≤ prob p (g ∘ X) (g a) := by
  classical
  rw [prob_eq_sum, prob_eq_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : X ω = a
  · simp [h]
  · rw [ite_eq_right h]
    split <;> simp

/-- A pair of values is at most as probable as the first value. -/
theorem prob_pair_le_left (a : A) (b : B) : prob p (pair X Y) (a, b) ≤ prob p X a :=
  prob_le_prob_comp p Prod.fst (a, b)

/-- A pair of values is at most as probable as the second value. -/
theorem prob_pair_le_right (a : A) (b : B) : prob p (pair X Y) (a, b) ≤ prob p Y b :=
  prob_le_prob_comp p Prod.snd (a, b)

end Marginals

/-- The product of two distributions: two independent draws. -/
noncomputable def prod [Fintype A] [Fintype B] (p : StdSimplex ℝ A) (q : StdSimplex ℝ B) :
    StdSimplex ℝ (A × B) where
  weights := Finsupp.equivFunOnFinite.symm fun x => p.weights x.1 * q.weights x.2
  nonneg x := mul_nonneg (p.weights_nonneg x.1) (q.weights_nonneg x.2)
  total := by
    simp [Finsupp.sum_fintype, Fintype.sum_prod_type, ← Finset.mul_sum]

/-- In two independent draws the weights are multiplied. -/
@[simp]
theorem weights_prod [Fintype A] [Fintype B] (p : StdSimplex ℝ A) (q : StdSimplex ℝ B)
    (x : A × B) : (prod p q).weights x = p.weights x.1 * q.weights x.2 := rfl

/-- The random variables `X` and `Y` are independent. -/
def Indep : Prop := ∀ a b, prob p (pair X Y) (a, b) = prob p X a * prob p Y b

/-- The random variables `X` and `Y` are independent given `Z`: `P(x, y, z) P(z) = P(x, z) P(y, z)`.
In other words `X → Z → Y` is a Markov chain. -/
def CondIndep : Prop := ∀ a b c,
  prob p (pair X (pair Y Z)) (a, b, c) * prob p Z c =
    prob p (pair X Z) (a, c) * prob p (pair Y Z) (b, c)

variable {p X Y Z}

/-- Independence is symmetric. -/
theorem Indep.symm (h : Indep p X Y) : Indep p Y X := fun b a => by
  rw [prob_pair_comm, h, mul_comm]

/-- Conditional independence is symmetric. So a Markov chain can be read backwards. -/
theorem CondIndep.symm (h : CondIndep p X Y Z) : CondIndep p Y X Z := fun b a c => by
  rw [mul_comm (prob p (pair Y Z) _), ← h a b c]
  congr 1
  exact prob_comp_of_injective p (X := pair X (pair Y Z)) (g := fun x => (x.2.1, x.1, x.2.2))
    (fun x y h => by simp_all [Prod.ext_iff]) (a, b, c)

/-- A pair of variables has the product law iff they are independent. -/
theorem indep_iff_map_eq [Fintype A] [Fintype B] :
    Indep p X Y ↔ p.map (pair X Y) = prod (p.map X) (p.map Y) := by
  rw [← StdSimplex.weights_inj]
  refine ⟨fun h => Finsupp.ext fun x => h x.1 x.2, fun h a b => DFunLike.congr_fun h (a, b)⟩

/-- Anything that is computed from `Y` is independent of `X` given `Y`. -/
theorem condIndep_comp [Fintype Ω] (g : B → C) : CondIndep p X (g ∘ Y) Y := fun a c b => by
  classical
  by_cases h : g b = c
  · subst h
    have h1 : prob p (pair X (pair (g ∘ Y) Y)) (a, g b, b) = prob p (pair X Y) (a, b) :=
      prob_comp_of_injective p (X := pair X Y) (g := fun x => (x.1, g x.2, x.2))
        (fun x y h => by simp_all [Prod.ext_iff]) (a, b)
    have h2 : prob p (pair (g ∘ Y) Y) (g b, b) = prob p Y b :=
      prob_comp_of_injective p (g := fun b => (g b, b)) (fun x y h => by simp_all) b
    rw [h1, h2]
  · have h2 : prob p (pair (g ∘ Y) Y) (c, b) = 0 := (prob_eq_zero_iff p).mpr fun ω hω => by
      simp only [pair_apply, Function.comp_apply, Prod.mk.injEq] at hω
      exact absurd (hω.2 ▸ hω.1) h
    have h1 := prob_pair_le_right p X (pair (g ∘ Y) Y) a (c, b)
    rw [h2] at h1 ⊢
    rw [le_antisymm h1 (prob_nonneg ..), zero_mul, mul_zero]

end FiniteInformation

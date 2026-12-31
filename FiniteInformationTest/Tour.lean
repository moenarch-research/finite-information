/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import FiniteInformation
import Mathlib.InformationTheory.Coding.PrefixFree
import Mathlib.Tactic.DeriveFintype

/-!
# How is the weather up there?

A friend lives in a hut on a mountain. Every morning you ask on the phone about the weather, but the
line is bad, and only “yes” and “no” can be understood. From experience you know how the weather
is up there: sun on half of the days, clouds on a quarter, rain on an eighth, snow on an eighth.
How many questions do you need?

Two are always enough: “Is it sun or clouds?”, and then one more. But you can do better. Ask first
“Is it sunny?”. On half of the days you are done. If not, ask “Is it cloudy?”, and if not, “Is it
raining?”. On the average that makes

`1/2 · 1 + 1/4 · 2 + 1/8 · 3 + 1/8 · 3 = 7/4`

questions. Is there an even better way? Claude Shannon’s **information theory** answers such
questions. The answer is no, and the reason is a number that belongs to the weather and not to the
questions.
-/

namespace FiniteInformationTest.Tour

open FiniteInformation Convexity Real InformationTheory

/-!
# Rare news says more

A yes-or-no answer that is equally likely to be “yes” or “no” is worth one **bit**. News of
probability 1/4 is worth two bits, because it takes two halvings to get there, and news of
probability 1/8 is worth three. In general, news of probability `p` is worth `-log₂ p` bits. The
**entropy** is the average worth of the news. For our weather:

| | sun | clouds | rain | snow |
| --- | --- | --- | --- | --- |
| probability | 1/2 | 1/4 | 1/8 | 1/8 |
| worth in bits | 1 | 2 | 3 | 3 |

So the entropy is 7/4 bits, the number that we have already seen. In Lean:
-/

inductive Weather | sun | clouds | rain | snow
  deriving DecidableEq, Fintype

theorem sum_weather (f : Weather → ℝ) :
    ∑ w, f w = f .sun + f .clouds + f .rain + f .snow := by
  rw [show (Finset.univ : Finset Weather) = {.sun, .clouds, .rain, .snow} by decide]
  simp [add_assoc]

/-- The distribution of the weather. The type says that these are weights with sum 1. -/
noncomputable def weather : StdSimplex ℝ Weather where
  weights := Finsupp.equivFunOnFinite.symm fun
    | .sun => 1 / 2 | .clouds => 1 / 4 | .rain => 1 / 8 | .snow => 1 / 8
  nonneg w := by cases w <;> simp
  total := by simp [Finsupp.sum_fintype, sum_weather]; norm_num

/-!
The library uses the natural logarithm. One bit is then `log 2`.
-/

theorem worth (k : ℕ) : negMulLog (1 / 2 ^ k) = k / 2 ^ k * log 2 := by
  rw [negMulLog, one_div, log_inv, log_pow]; ring

theorem entropy_weather : entropy weather = 7 / 4 * log 2 := by
  have h1 := worth 1
  have h2 := worth 2
  have h3 := worth 3
  norm_num at h1 h2 h3
  rw [entropy, sum_weather]
  change negMulLog (1 / 2) + negMulLog (1 / 4) + negMulLog (1 / 8) +
    negMulLog (1 / 8) = _
  rw [h1, h2, h3]; ring

/-!
Entropy measures how uncertain something is. It is 0 if the outcome is certain
(`entropy_eq_zero_iff`). For a coin it is largest if the coin is fair.

![The entropy of a coin: an arch over the probability of heads](docs/coin.svg)

This holds for any finite number of outcomes. The entropy is at most the logarithm of their number,
and only the uniform distribution reaches it.
-/

example {A : Type} [Fintype A] [Nonempty A] (p : StdSimplex ℝ A) :
    entropy p ≤ log (Fintype.card A) ∧
      (entropy p = log (Fintype.card A) ↔ p = uniform A) :=
  ⟨entropy_le_log_card p, entropy_eq_log_card_iff⟩

/-!
# No code can beat the entropy

The questions to your friend are the same thing as a code. Write 1 for “yes” and 0 for “no”. Then
each weather has a code word.

```figure
r (0,0) "sunny?"
s (-0.6,1) "sun" "1" .accent
c (0.6,1) "cloudy?"
k (0,2) "clouds" "01" .accent
q (1.2,2) "raining?"
n (0.6,3) "rain" "001" .accent
m (1.8,3) "snow" "000" .accent
r -> s "1"
r -> c "0"
c -> k "1"
c -> q "0"
q -> n "1"
q -> m "0"
caption: The questions as a tree. The code word of a weather is read along the way to it.
```
-/

def code : Weather → List Bool
  | .sun => [true]
  | .clouds => [false, true]
  | .rain => [false, false, true]
  | .snow => [false, false, false]

/-!
Such a code should be **uniquely decodable**: if you write several words one after the other without
gaps, it must be clear where one ends and the next begins. It suffices that no code word is the
beginning of another one.
-/

theorem code_injective : code.Injective := by decide

theorem code_isUniquelyDecodable : IsUniquelyDecodable (Set.range code) := by
  refine IsPrefixFree.isUniquelyDecodable ?_ ?_
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    revert h; revert a b; decide
  · rintro ⟨a, h⟩
    revert h; revert a; decide

/-!
Now the theorem. It is one half of Shannon’s source coding theorem: for every uniquely decodable
code, the entropy is at most the average length of the code words. If there are more than two code
letters, one has to multiply by the logarithm of their number `D`.
-/

example {A D : Type} [Fintype A] [Fintype D] [Nonempty D] {p : StdSimplex ℝ A}
    {c : A → List D} (hc : c.Injective) (hu : IsUniquelyDecodable (Set.range c)) :
    entropy p ≤ log (Fintype.card D) * ∑ a, p.weights a * (c a).length :=
  entropy_le_log_mul_length hc hu

/-- Our code reaches the bound. So no other code has a smaller average length. -/
example : ∑ w, weather.weights w * (code w).length = 7 / 4 ∧
    entropy weather = log 2 * (7 / 4) := by
  constructor
  · simp [sum_weather, weather, code]; norm_num
  · rw [entropy_weather, mul_comm]

/-!
The other half says that one can come close to the bound: some code needs on the average less than
one letter more. That is not in the library. What is proved, if every probability is positive, is
that there are lengths which would do it (`sum_shannonLength_le`, `length_shannonLength_lt`).

# What an answer leaves open

After the question “Is it sunny?”, how much uncertainty is left? The **conditional entropy**
`condEntropy p X Y` is the entropy of `X` that is left on the average when one knows `Y`. The
difference to the entropy before is the **mutual information**: what `Y` tells about `X`. The first
answer is worth one bit, and 3/4 bits are left.
-/

def sunny (w : Weather) : Bool := decide (w = .sun)

theorem mutualInfo_sunny : mutualInfo weather id sunny = log 2 := by
  have half (b : Bool) : prob weather sunny b = 1 / 2 := by
    rw [prob_eq_sum, sum_weather]
    cases b <;> simp [sunny, weather]; norm_num
  have h0 : condEntropy weather sunny id = 0 :=
    condEntropy_eq_zero_iff.mpr ⟨sunny, fun _ _ => rfl⟩
  have h1 := worth 1
  norm_num at h1
  rw [mutualInfo_comm, mutualInfo_eq_sub_condEntropy, h0, entropy]
  simp only [weights_map, half, h1, Fintype.sum_bool]
  ring

example : condEntropy weather id sunny = 3 / 4 * log 2 := by
  have h := mutualInfo_eq_sub_condEntropy weather id sunny
  rw [mutualInfo_sunny, StdSimplex.map_id, entropy_weather] at h
  linarith

/-!
# Passing on a message adds nothing

You tell your neighbour what your friend said, and the neighbour tells somebody else. At each step
something may be misheard or left out. Can the last person know more about the weather than the
first one? No. If `Z` depends on `X` only through `Y`, then `Z` tells at most as much about `X` as
`Y` does. This is the **data processing inequality**. The hypothesis says that `X` and `Z` are
independent if `Y` is given.
-/

example {Ω A B C : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
    {p : StdSimplex ℝ Ω} {X : Ω → A} {Y : Ω → B} {Z : Ω → C}
    (h : CondIndep p X Z Y) : mutualInfo p X Z ≤ mutualInfo p X Y :=
  mutualInfo_le_of_condIndep h

/-!
In particular, no calculation with your data can bring out more than there is in the data
(`mutualInfo_comp_le`). A related theorem is Fano’s inequality (`fano`). It says how often a guess
about `X` must be wrong, if `Y` leaves some uncertainty about `X`.

# Two messages that say nothing, and together everything

On the average, knowing something more never increases uncertainty: `H(X | Y) ≤ H(X)`
(`condEntropy_le_entropy`). One might think that additional knowledge also never makes a message
more informative. That is wrong, and secret writing depends on it.

Your friend wants to send one secret bit. You have both noted the result of a coin toss, the key. If
the key is 1, the friend sends the opposite of the secret bit, otherwise the bit itself. Whoever
hears the message alone learns nothing. Whoever also has the key learns everything.
-/

/-- A secret bit and a key, all four pairs equally likely. -/
noncomputable def bits : StdSimplex ℝ (Bool × Bool) := uniform _

def secret (ω : Bool × Bool) : Bool := ω.1

def key (ω : Bool × Bool) : Bool := ω.2

def message (ω : Bool × Bool) : Bool := xor ω.1 ω.2

theorem indep_message : Indep bits secret message := by
  intro a b
  simp only [prob_eq_sum, bits, weights_uniform, Fintype.sum_prod_type,
    Fintype.sum_bool]
  cases a <;> cases b <;> simp [pair, secret, message] <;> norm_num

example : mutualInfo bits secret message = 0 :=
  mutualInfo_eq_zero_iff.mpr indep_message

/-- With the key, the message determines the secret bit: no uncertainty is left. -/
example : condEntropy bits secret (pair message key) = 0 :=
  condEntropy_eq_zero_iff.mpr ⟨fun x => xor x.1 x.2, fun ω _ => by
    simp [pair, secret, message, key]⟩

end FiniteInformationTest.Tour

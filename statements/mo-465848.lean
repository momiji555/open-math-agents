import Mathlib.GroupTheory.PresentedGroup

/-!
# Stallings' geodesic braid-word conjecture

Source: https://mathoverflow.net/questions/465848
Question by Amanuel jissa (2024), CC BY-SA 4.0.
Formalization: @momiji555 using Codex (gpt-6.1-sol).

The displayed question omits the sign on the appended generator. The author
clarifies the intended same-sign extension in comment 1318148:
https://mathoverflow.net/questions/465848#comment1318148_465848
This is also Conjecture 1.2(1) of Alekseev and Mamedov,
https://arxiv.org/html/1905.03210v2 . We use that clarified reading, rather
than the trivially false reading that appends a positive generator after
its inverse.

BraidGroup n is the usual Artin presentation of B_n: adjacent generators
satisfy the length-three braid relation and generators at distance at
least two commute. It is a quotient of the free group by the normal closure
of precisely these relators, using Mathlib's PresentedGroup.

Indices in Fin (n-1) represent sigma_1,...,sigma_(n-1), shifted down by one.
A letter is an index with a Boolean sign (true positive, false inverse).
Words are literal finite lists, and length counts letters before any
cancellation. IsGeodesic compares against every word representing the same
braid, not merely against free reductions or a chosen normal form.

The word w ++ [a] has last letter a. The conclusion repeats exactly a,
including its sign. There is no homogeneity, positivity, small-strand,
cyclic-conjugacy, or conjugacy-length restriction. The one-strand case is
included and has no last letter.
-/

namespace OMA.S_mo_465848

/-- The standard Artin relators for the n-strand braid group. -/
def artinRelators (n : ℕ) : Set (FreeGroup (Fin (n - 1))) :=
  {r | (∃ i j : Fin (n - 1), i.val + 1 = j.val ∧
    r = (FreeGroup.of i * FreeGroup.of j * FreeGroup.of i) *
      (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹) ∨
    (∃ i j : Fin (n - 1), (i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) ∧
      r = (FreeGroup.of i * FreeGroup.of j) *
        (FreeGroup.of j * FreeGroup.of i)⁻¹)}

/-- The actual group given by the Artin presentation. -/
abbrev BraidGroup (n : ℕ) := PresentedGroup (artinRelators n)

/-- true denotes sigma_i, and false denotes its inverse. -/
abbrev Letter (n : ℕ) := Fin (n - 1) × Bool

abbrev BraidWord (n : ℕ) := List (Letter n)

/-- Evaluate a signed letter in the presented braid group. -/
def letterValue (n : ℕ) (a : Letter n) : BraidGroup n :=
  if a.2 then PresentedGroup.of a.1 else (PresentedGroup.of a.1)⁻¹

/-- Evaluate a word in its written left-to-right order. -/
def wordValue (n : ℕ) (w : BraidWord n) : BraidGroup n :=
  (w.map (letterValue n)).prod

/-- Minimal length among all words representing the same braid. -/
def IsGeodesic (n : ℕ) (w : BraidWord n) : Prop :=
  ∀ v : BraidWord n, wordValue n v = wordValue n w → w.length ≤ v.length

theorem main :
    ∀ n : ℕ, 0 < n → ∀ (w : BraidWord n) (a : Letter n),
      IsGeodesic n (w ++ [a]) → IsGeodesic n (w ++ [a, a]) := by
  sorry

end OMA.S_mo_465848

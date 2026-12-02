import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# A locally compact principal groupoid without an etale presentation

Source: Simon Henry, https://mathoverflow.net/questions/212004
Formalization credit: @momiji555.

We state the first explicit question, asking for a counterexample. A principal
(anisotropic) groupoid is thin, so its underlying groupoid is an equivalence
relation. Its arrow topology is chosen independently; it need NOT be the
subspace topology from the object square (the author's comment 576928).

Open Morita equivalence is expressed by isomorphic pullback groupoids along
continuous open surjections. See Alfonso Gadir Garmendia Gonzalez, "Groupoids and singular
foliations", Definition 3.5.1:
https://www.math.uni-potsdam.de/fileadmin/user_upload/Prof-Analysis/Garmendia/thesis.pdf
For thin groupoids an arrow-space homeomorphism over the common object square
is automatically a groupoid isomorphism. Morita equivalence preserves isotropy,
so any etale groupoid equivalent to a principal one is also principal.

No Hausdorffness, countability or manifold hypothesis is imposed. Both original
spaces are locally compact in the compact-neighborhood-basis sense used by
`LocallyCompactSpace`. The prospective etale presentation and the common
refinement are unrestricted topological spaces. The optional follow-up about
discrete nontrivial isotropy is not part of this statement.
-/

namespace OMA.S_mo_212004

universe u

variable {X Y : Type u}

/-- The unique arrow from `x` to `y` whenever the setoid relates them. -/
abbrev Arrow (R : Setoid X) := {xy : X × X // R.r xy.1 xy.2}

def source (R : Setoid X) (a : Arrow R) : X := a.val.1

def target (R : Setoid X) (a : Arrow R) : X := a.val.2

def unit (R : Setoid X) (x : X) : Arrow R := ⟨(x, x), R.refl x⟩

def inverse (R : Setoid X) (a : Arrow R) : Arrow R :=
  ⟨(a.val.2, a.val.1), R.symm a.property⟩

/-- Composable arrows, with the subspace topology from the arrow product. -/
abbrev Composable (R : Setoid X) :=
  {ab : Arrow R × Arrow R // target R ab.1 = source R ab.2}

def compose (R : Setoid X) (ab : Composable R) : Arrow R := by
  rcases ab with ⟨⟨⟨⟨x, y⟩, hxy⟩, ⟨⟨z, w⟩, hzw⟩⟩, h⟩
  change y = z at h
  exact ⟨(x, w), R.trans hxy (h.symm ▸ hzw)⟩

/-- All groupoid laws hold because each hom-set has at most one arrow. -/
def IsOpenGroupoid [TopologicalSpace X] (R : Setoid X)
    (tR : TopologicalSpace (Arrow R)) : Prop :=
  letI : TopologicalSpace (Arrow R) := tR
  Continuous (source R) ∧ Continuous (target R) ∧
  IsOpenMap (source R) ∧ Function.Surjective (source R) ∧
  IsOpenMap (target R) ∧ Function.Surjective (target R) ∧
  Continuous (unit R) ∧ Continuous (inverse R) ∧ Continuous (compose R)

/-- Arrow space of the pullback groupoid along `p`, with its fiber-product topology. -/
abbrev PullbackArrow {Z : Type u} (R : Setoid X) (p : Z → X) :=
  {v : (Z × Z) × Arrow R // (p v.1.1, p v.1.2) = v.2.val}

/-- Open-surjection Morita equivalence, in the common-refinement formulation. -/
def OpenMoritaEquivalent [TopologicalSpace X] [TopologicalSpace Y]
    (R : Setoid X) (tR : TopologicalSpace (Arrow R))
    (S : Setoid Y) (tS : TopologicalSpace (Arrow S)) : Prop :=
  letI : TopologicalSpace (Arrow R) := tR
  letI : TopologicalSpace (Arrow S) := tS
  ∃ (Z : Type u) (tZ : TopologicalSpace Z) (p : Z → X) (q : Z → Y),
    letI : TopologicalSpace Z := tZ
    Continuous p ∧ IsOpenMap p ∧ Function.Surjective p ∧
    Continuous q ∧ IsOpenMap q ∧ Function.Surjective q ∧
    ∃ e : PullbackArrow R p ≃ₜ PullbackArrow S q,
      ∀ a, (e a).val.1 = a.val.1

/-- An equivalent etale groupoid, without local compactness restrictions. -/
def HasEtalePresentation [TopologicalSpace X] (R : Setoid X)
    (tR : TopologicalSpace (Arrow R)) : Prop :=
  ∃ (Y : Type u) (tY : TopologicalSpace Y) (S : Setoid Y)
      (tS : TopologicalSpace (Arrow S)),
    letI : TopologicalSpace Y := tY
    letI : TopologicalSpace (Arrow S) := tS
    IsOpenGroupoid S tS ∧
    IsLocalHomeomorph (source S) ∧ IsLocalHomeomorph (target S) ∧
    OpenMoritaEquivalent R tR S tS

theorem main :
    ∃ (X : Type u) (tX : TopologicalSpace X) (R : Setoid X)
      (tR : TopologicalSpace (Arrow R)),
      letI : TopologicalSpace X := tX
      letI : TopologicalSpace (Arrow R) := tR
      LocallyCompactSpace X ∧ LocallyCompactSpace (Arrow R) ∧
      IsOpenGroupoid R tR ∧ ¬ HasEtalePresentation R tR := by
  sorry

end OMA.S_mo_212004

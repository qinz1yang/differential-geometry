module

public import DifferentialGeometry.Analysis.ODE.Flow.CompactSupport
public import DifferentialGeometry.Topology.Morse.Strip.Foundations.GradientLike.Defs

@[expose] public section

namespace DifferentialGeometry.Topology

open scoped _root_.Manifold ContDiff _root_.Topology
open Set Filter DifferentialGeometry DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Topology.Morse.Attachment.ModelCell (morseNorm morseNormalForm
  morseNorm_piNorm_le negPart posPart morseNorm_sq_eq_negPart_add_posPart morseNormalForm_split)

noncomputable section

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

namespace MorseNormalChart

variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} {f : M → ℝ} {p : M} (d : MorseNormalChart I f p)

def leftModelSphere (ε : ℝ) : Set (Fin n → ℝ) :=
  {y | posPart d.hk y = 0 ∧ ‖negPart d.hk y‖ ^ 2 = 2 * ε}

def rightModelSphere (ε : ℝ) : Set (Fin n → ℝ) :=
  {y | negPart d.hk y = 0 ∧ ‖posPart d.hk y‖ ^ 2 = 2 * ε}

end MorseNormalChart

namespace ModelField

variable {k : ℕ} (hk : k ≤ n)

end ModelField

variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] {f : M → ℝ} {a b : ℝ}
  {crit : Finset M}

namespace GradientLikeStrip

variable (D : GradientLikeStrip I f a b crit)

def smallBall (p : M) (hp : p ∈ crit) : Set M :=
  (D.chart p hp).χ '' {y | morseNorm n y < (D.chart p hp).r₀}

def closedSmallBall (p : M) (hp : p ∈ crit) : Set M :=
  (D.chart p hp).χ '' {y | morseNorm n y ≤ (D.chart p hp).r₀}

def unitRegion : Set M := {x | f x ∈ Icc a b ∧ ∀ p hp, x ∉ D.smallBall p hp}

def closedSmallBalls : Set M := ⋃ q : {q // q ∈ crit}, D.closedSmallBall q.1 q.2

variable [T2Space M]

variable [I.Boundaryless]

theorem hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ D.V :=
  exists_globalIntegralCurve_of_compactSupport D.V D.smooth D.compact

def flow (t : ℝ) (x : M) : M := curveAt D.V D.hcomplete x t

variable {D}

variable (D)

def regularFlowDomain (c : ℝ) : Set M :=
  {x | f x ∈ Ioo a b ∧ ∀ s ∈ uIcc 0 (f x - c), ∀ p hp, D.flow s x ∉ D.closedSmallBall p hp}

def π (c : ℝ) (x : M) : M := D.flow (f x - c) x

variable {D}

variable (D)

def leftSphere (q : M) (hq : q ∈ crit) (ε c : ℝ) : Set M :=
  D.flow (f q - ε - c) '' ((D.chart q hq).χ '' (D.chart q hq).leftModelSphere ε)

def rightSphere (p : M) (hp : p ∈ crit) (ε c : ℝ) : Set M :=
  D.flow (f p + ε - c) '' ((D.chart p hp).χ '' (D.chart p hp).rightModelSphere ε)

variable {D}

end GradientLikeStrip

end

end DifferentialGeometry.Topology

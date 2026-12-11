module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.RampDifferenceEquation
import all DifferentialGeometry.Geometry.Flow.CurveShortening.RampDifferenceEquation
public import DifferentialGeometry.Analysis.Calculus.Derivative.Bounds
public import DifferentialGeometry.Analysis.Calculus.LocalExtrema
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.AlongCurveKato
public import DifferentialGeometry.Geometry.Curve.TensorJetBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.IntegralBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.LocalRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.RampUniqueness

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless]

namespace ProductCurve

variable (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M)

end ProductCurve

namespace CurveMap

variable (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M)

end CurveMap

namespace ProductCurve

variable (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M)

section ScalarMaximumPrinciple

end ScalarMaximumPrinciple

end ProductCurve

section Wiring

variable [SigmaCompactSpace M] [T2Space M]
variable {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem rampLocalUniqueness_of_differenceSubsolution
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) (hlambda : 0 < lambda)
    (h : ∀ (s T : ℝ), a ≤ s → s < T → T ≤ b → ∀ c₁ c₂ : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M,
      c₁.IsSolutionOn B.family.metric lambda (Icc s T) →
      c₂.IsSolutionOn B.family.metric lambda (Icc s T) →
      (∀ z, c₁.map z s = c₂.map z s) →
      c₁.DifferenceSubsolution (I := I) B.family.metric lambda s T c₂) :
    RampLocalUniqueness (I := I) (M := M) (D := D) (a := a) (b := b) B lambda := by
  intro s t₁ t₂ has hs₁ hs₂ hb₁ hb₂ c₁ c₂ hc₁ hc₂ h₀ z t ht
  set T : ℝ := min t₁ t₂ with hT
  have hsT : s < T := lt_min hs₁ hs₂
  have hTt₁ : T ≤ t₁ := min_le_left t₁ t₂
  have hTt₂ : T ≤ t₂ := min_le_right t₁ t₂
  have hTb : T ≤ b := hTt₁.trans hb₁
  have hc₁' : c₁.IsSolutionOn B.family.metric lambda (Icc s T) :=
    hc₁.mono_Icc le_rfl hTt₁ hsT
  have hc₂' : c₂.IsSolutionOn B.family.metric lambda (Icc s T) :=
    hc₂.mono_Icc le_rfl hTt₂ hsT
  obtain ⟨ρ, drift, hsmooth, hper, hinit, hnonneg, hineq, hdet⟩ :=
    h s T has hsT hTb c₁ c₂ hc₁' hc₂' h₀
  have hcomp : ∀ x r, r ∈ Icc s T → ρ x r ≤ 0 :=
    c₁.scalar_maximum_principle B.family.metric lambda hsT hc₁'.smooth hc₁'.immersed
      hlambda ρ hper hsmooth drift (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ))
      (fun r _ => by simpa using (hasDerivWithinAt_const (x := r) (s := Icc s T) (c := (0 : ℝ))))
      (fun x r hr => by simpa using hineq x r hr)
      (fun x => by rw [hinit x])
  obtain ⟨x, -, hx⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) z
  rw [← hx]
  have htT : t ∈ Icc s T := by rw [hT]; exact ht
  exact hdet x t htT (le_antisymm (hcomp x t htT) (hnonneg x t htT))

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem rampShortTimeUniqueness_of_differenceSubsolution
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) (hlambda : 0 < lambda)
    (h : ∀ (s T : ℝ), a ≤ s → s < T → T ≤ b → ∀ c₁ c₂ : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M,
      c₁.IsSolutionOn B.family.metric lambda (Icc s T) →
      c₂.IsSolutionOn B.family.metric lambda (Icc s T) →
      (∀ z, c₁.map z s = c₂.map z s) →
      c₁.DifferenceSubsolution (I := I) B.family.metric lambda s T c₂) :
    RampShortTimeUniqueness (I := I) (M := M) (D := D) (a := a) (b := b) B lambda :=
  RampShortTimeUniqueness.of_localUniqueness (I := I) (M := M) (D := D) (a := a) (b := b)
    B lambda (rampLocalUniqueness_of_differenceSubsolution (I := I) (M := M) B lambda hlambda h)

end Wiring

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

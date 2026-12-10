module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.AreaEvolution.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Ramps

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Extinction.Families

open DifferentialGeometry.Topology.Homotopy.LoopModel DifferentialGeometry.Topology.LoopSpace CurveShortening

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [SigmaCompactSpace Q] [hT2 : T2Space Q] [hCompact : CompactSpace Q]
    [hConnected : ConnectedSpace Q] [hBoundary : I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

include hT2 hCompact hConnected hBoundary

def rampThetabar (B₀ C L₀ Θ₀ a b : ℝ) : ℝ :=
  (Θ₀ + L₀) * Real.exp ((C + B₀) * (b - a))

def rampAbar (B₀ C L₀ Θ₀ A a b : ℝ) : ℝ :=
  Real.exp (2 * B₀ * (b - a)) * (A + (b - a) * rampThetabar B₀ C L₀ Θ₀ a b)

def rampCup (B₀ C L₀ Θ₀ A a b : ℝ) : ℝ :=
  Real.exp (2 * B₀ * (b - a)) * (2 * B₀ * rampAbar B₀ C L₀ Θ₀ A a b +
    rampThetabar B₀ C L₀ Θ₀ a b)

omit hCompact hConnected hBoundary in
def RampProductBounds (B : RicciBackground (I := I) (M := Q) D a b) : Prop :=
  ∀ (L Theta : ℝ), 0 ≤ L → 0 ≤ Theta → ∀ (lambda : ℝ), 0 < lambda → lambda ≤ 1 →
    ∀ c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve Q,
      c.IsSolutionOn B.family.metric lambda (Icc a b) →
      c.length B.family.metric lambda a ≤ L →
      c.totalCurvature B.family.metric lambda a ≤ Theta →
      ∀ t ∈ Icc a b,
        c.length B.family.metric lambda t ≤ Real.exp (B.B₀ * (t - a)) * L ∧
        c.length B.family.metric lambda b ≤
          Real.exp (B.B₀ * (b - t)) * c.length B.family.metric lambda t ∧
        (∫ v in a..t, c.energy B.family.metric lambda v) ≤
          Real.exp (B.B₀ * (t - a)) * L ∧
        c.totalCurvature B.family.metric lambda t + c.length B.family.metric lambda t ≤
          Real.exp ((B.C + B.B₀) * (t - a)) * (Theta + L)

omit hCompact hConnected hBoundary in
def RampProjectedLength (B : RicciBackground (I := I) (M := Q) D a b) : Prop :=
  ∀ (lambda : ℝ), 0 < lambda → lambda ≤ 1 → ∀ c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve Q,
    c.IsSolutionOn B.family.metric lambda (Icc a b) →
    ∀ γ : ℝ → ContinuousFreeLoop Q, (∀ z, γ b z = c.projection z b) →
      loopLength (B.family.metric b) (γ b) ≤ c.length B.family.metric lambda b

omit hCompact hConnected hBoundary in
def RampAreaBounds (B : RicciBackground (I := I) (M := Q) D a b) (Ainit : ℝ) : Prop :=
  ∀ (L Theta : ℝ), 0 ≤ L → 0 ≤ Theta → ∀ (lambda : ℝ), 0 < lambda → lambda ≤ 1 →
    ∀ c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve Q,
      c.IsSolutionOn B.family.metric lambda (Icc a b) →
      c.length B.family.metric lambda a ≤ L →
      c.totalCurvature B.family.metric lambda a ≤ Theta →
      ∀ γ : ℝ → ContinuousFreeLoop Q,
        (∀ t ∈ Icc a b, ∀ z, γ t z = c.projection z t) →
        (∀ t ∈ Icc a b, IsContractibleLoop (γ t)) →
        DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ a ≤ Ainit →
        ContinuousOn (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ) (Icc a b) ∧
        (∀ t ∈ Icc a b, 0 ≤ DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t ∧
          DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t ≤
            Real.exp (2 * B.B₀ * (b - a)) *
              (Ainit + (b - a) * ((Theta + L) * Real.exp ((B.C + B.B₀) * (b - a))))) ∧
        (∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
          DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t - DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ s ≤
            Real.exp (2 * B.B₀ * (b - a)) *
              (2 * B.B₀ * (Real.exp (2 * B.B₀ * (b - a)) *
                  (Ainit + (b - a) * ((Theta + L) * Real.exp ((B.C + B.B₀) * (b - a))))) +
                (Theta + L) * Real.exp ((B.C + B.B₀) * (b - a))) * (t - s))

omit [SigmaCompactSpace Q] hCompact hConnected hBoundary in
def RampFamilyFlowSolutions (B : RicciBackground (I := I) (M := Q) D a b) {d : ℕ}
    (e : SmoothLoopEmbedding (I := I) (Q := Q) d)
    (prepared : RegularFamily (I := I) (Q := Q) (Sphere 2)) (lambda : ℝ) : Prop :=
  ∃ solutions : Sphere 2 → DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve Q,
    @Continuous (Sphere 2) (DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve Q) inferInstance
      (DifferentialGeometry.Geometry.Flow.CurveShortening.smoothProductCylinderTopology e (Icc a b)) solutions ∧
    ∀ p, (solutions p).IsSolutionOn B.family.metric lambda (Icc a b) ∧
      (solutions p).IsRampOn B.family.metric lambda (Icc a b) ∧
      (solutions p).degree = 1 ∧
      ∀ z, (solutions p).map z a = ((prepared p).1 z, z)

omit [SigmaCompactSpace Q] hCompact hConnected hBoundary in
def RampFamilyProjectedDeformation (B : RicciBackground (I := I) (M := Q) D a b) {d : ℕ}
    (e : SmoothLoopEmbedding (I := I) (Q := Q) d)
    (prepared : RegularFamily (I := I) (Q := Q) (Sphere 2)) (lambda : ℝ) : Prop :=
  ∀ solutions : Sphere 2 → DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve Q,
    @Continuous (Sphere 2) (DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve Q) inferInstance
      (DifferentialGeometry.Geometry.Flow.CurveShortening.smoothProductCylinderTopology e (Icc a b)) solutions →
    (∀ p, (solutions p).IsSolutionOn B.family.metric lambda (Icc a b) ∧
      (solutions p).IsRampOn B.family.metric lambda (Icc a b) ∧
      (solutions p).degree = 1 ∧
      ∀ z, (solutions p).map z a = ((prepared p).1 z, z)) →
    ∃ projected : C(Icc a b, RegularFamily (I := I) (Q := Q) (Sphere 2)),
      (∀ t : Icc a b, ∀ p z,
        ((projected t) p).1 z = (solutions p).projection z t) ∧
      projected ⟨a, le_rfl, B.lt.le⟩ = prepared ∧
      (∀ t : Icc a b, HasContinuousSmoothLoopJets e (projected t)) ∧
      ∀ t : Icc a b,
        FreeHomotopyClass.mk (contractibleRegularLoopInclusion.comp (projected t)) =
          FreeHomotopyClass.mk (contractibleRegularLoopInclusion.comp prepared)

end

end DifferentialGeometry.RicciFlow.Extinction.Families

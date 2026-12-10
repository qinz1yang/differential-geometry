module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.RampFamilySatisfiability
import all DifferentialGeometry.Geometry.Flow.CurveShortening.RampFamilySatisfiability
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Ramps

@[expose] public section

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
variable {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ} {N : ℕ}

omit [SigmaCompactSpace M] [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem nonempty_rampFamilyInput_of_forall_not_isRampOn
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) {N : ℕ}
    (e : DifferentialGeometry.Topology.LoopSpace.SmoothLoopEmbedding (I := I) (Q := M) N)
    (h : ∀ c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M, ¬ (c.SmoothOn (I := I) {a} ∧
      c.IsRampOn B.family.metric lambda {a})) :
    Nonempty (RampFamilyInput (I := I) (M := M) (D := D) (a := a) (b := b) (N := N)
      B lambda e) :=
  ⟨⟨fun c₀ hs₀ hr₀ => absurd ⟨hs₀, hr₀⟩ (h c₀)⟩⟩

omit [SigmaCompactSpace M] [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem nonempty_rampFamilyInput_zero_lambda
    (B : RicciBackground (I := I) (M := M) D a b) {N : ℕ}
    (e : DifferentialGeometry.Topology.LoopSpace.SmoothLoopEmbedding (I := I) (Q := M) N) :
    Nonempty (RampFamilyInput (I := I) (M := M) (D := D) (a := a) (b := b) (N := N)
      B 0 e) :=
  nonempty_rampFamilyInput_of_forall_not_isRampOn B 0 e fun c =>
    fun h => DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.not_isRampOn_zero c B.family.metric h.2

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

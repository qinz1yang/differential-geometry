module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.SweptAreaEstimates
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.AreaEvolution.Basic
public import DifferentialGeometry.Geometry.Comparison.Toponogov.SquaredDistanceSupport
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.CompactIntegral

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

section

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
variable {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

omit [SigmaCompactSpace M] [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem _root_.DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.continuousOn_sweptIntegrand
    (B : RicciBackground (I := I) (M := M) D a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (hc : c.SmoothOn (I := I) (Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ =>
      Real.sqrt (c.normSq B.family.metric (c.velocity (I := I) (Icc a b)) p.1 p.2) *
        c.speed B.family.metric p.1 p.2) (univ ×ˢ Icc a b) := by
  have hJ : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc B.lt
  have hV : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Field.SmoothOn (I := I)
      (c.velocity (I := I) (Icc a b)) (Icc a b) :=
    DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Field.smoothOn_velocity c hc hJ
  have hnorm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ =>
      (c).normSq B.family.metric
        (c.velocity (I := I) (Icc a b)) p.1 p.2) (univ ×ˢ Icc a b) :=
    DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Field.smoothOn_inner B.family.metric B.smooth B.regular c hc
      _ _ hV hV
  have hX : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Field.SmoothOn (I := I) (c.X) (Icc a b) :=
    DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Field.smoothOn_X c (Icc a b) hc
  have hinnerX : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ =>
      (B.family.metric p.2).inner (c.lift p.1 p.2)
        (c.X (I := I) p.1 p.2)
        (c.X (I := I) p.1 p.2)) (univ ×ˢ Icc a b) :=
    DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Field.smoothOn_inner B.family.metric B.smooth B.regular c hc
      _ _ hX hX
  have hspeed : ContinuousOn (fun p : ℝ × ℝ =>
      c.speed B.family.metric p.1 p.2) (univ ×ˢ Icc a b) :=
    Real.continuous_sqrt.comp_continuousOn hinnerX.continuousOn
  have hsqrt : ContinuousOn (fun p : ℝ × ℝ =>
      Real.sqrt ((c).normSq B.family.metric
        (c.velocity (I := I) (Icc a b)) p.1 p.2)) (univ ×ˢ Icc a b) :=
    Real.continuous_sqrt.comp_continuousOn hnorm.continuousOn
  exact hsqrt.mul hspeed

omit [SigmaCompactSpace M] [CompactSpace M] [Nonempty M] [I.Boundaryless] in
theorem continuousOn_sweptDensity (B : RicciBackground (I := I) (M := M) D a b)
    (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b)) :
    ContinuousOn (fun t => (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) t)
      (Icc a b) := by
  refine (DifferentialGeometry.Analysis.Integration.Measure.Parametric.continuousOn_intervalIntegral_of_continuousOn_compact
    (P := ℝ) (W := ℝ) (K := Icc a b) (a := 0) (b := 1)
    (f := fun t x =>
      Real.sqrt ((DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).normSq B.family.metric
          ((DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).velocity (I := I) (Icc a b)) x t) *
        (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).speed B.family.metric x t)
    isCompact_Icc (by norm_num : (0 : ℝ) ≤ 1)
    (ContinuousOn.comp
      (g := fun p : ℝ × ℝ =>
        Real.sqrt ((DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).normSq B.family.metric
            ((DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).velocity (I := I) (Icc a b)) p.1 p.2) *
          (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).speed B.family.metric p.1 p.2)
      (t := univ ×ˢ Icc a b)
      (f := fun p : ℝ × ℝ => (p.2, p.1))
      (s := Icc a b ×ˢ Icc 0 1)
      ((DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).continuousOn_sweptIntegrand B hγ)
      (continuous_swap.continuousOn.mono (subset_univ _))
      (fun p hp => ⟨mem_univ _, hp.1⟩))).congr ?_
  intro t ht
  simp only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.sweptDensity]

end

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Matrix.Normed
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Geometry.Metric.Family.CurvatureCoordinates
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
public import DifferentialGeometry.Geometry.Metric.Family.Defs
public import DifferentialGeometry.Geometry.Metric.Completeness
public import DifferentialGeometry.Geometry.Operator.Family.Basic
public import DifferentialGeometry.Geometry.Metric.SolutionBasic
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
public import DifferentialGeometry.Analysis.Calculus.MatrixRiccati
public import DifferentialGeometry.Geometry.Bundle.Frame
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Variation.Koszul
public import DifferentialGeometry.Geometry.Connection.Coordinates.ChristoffelDifference
public import DifferentialGeometry.Geometry.Connection.Coordinates.ChristoffelVariation
public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import DifferentialGeometry.Analysis.Matrix.ScalarInverse
public import DifferentialGeometry.Analysis.Normed.FiniteSum
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Geometry.Curvature.Components.Christoffel
public import DifferentialGeometry.Geometry.Curvature.Components.LocalFrame
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Variation.Coordinates
public import DifferentialGeometry.Geometry.Curvature.Riemann.Contractions
public import DifferentialGeometry.Geometry.Connection.Coordinates.ChristoffelCurvature
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.Christoffel
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import DifferentialGeometry.Analysis.Matrix.Inverse
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import Mathlib.Algebra.Order.Chebyshev
public import DifferentialGeometry.Analysis.Matrix.TraceInequalities
public import DifferentialGeometry.Geometry.Connection.Coordinates.CovariantDerivativeRealization
public import DifferentialGeometry.Geometry.Connection.Coordinates.CovariantDerivativeComponents
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import DifferentialGeometry.Analysis.Real.SqrtBounds
public import DifferentialGeometry.Analysis.Heat.NormSquared
public import DifferentialGeometry.Analysis.ODE.MatrixGram
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra.UhlenbeckReaction
public import DifferentialGeometry.Geometry.Curvature.Bounds.Reaction
public import DifferentialGeometry.Geometry.Curvature.Bounds.ComponentNorm
public import DifferentialGeometry.Analysis.Parabolic.Reaction
public import DifferentialGeometry.Analysis.FiniteSum.ProdDelta
public import DifferentialGeometry.Analysis.Parabolic.Bernstein.TowerHeatBound
public import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.Basic
public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.MetricFamilySmoothOn
public import DifferentialGeometry.Geometry.Metric.Family.Continuity
public import DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.Defs
public import DifferentialGeometry.Geometry.Flow.CurveShortening.BoundaryIsotopyFrontier
public import DifferentialGeometry.Geometry.Flow.CurveShortening.Connection
public import DifferentialGeometry.Geometry.Flow.CurveShortening.VelocityExtensionChartReading
public import DifferentialGeometry.Geometry.MinimalSurface.Width.ClassWidth
public import DifferentialGeometry.Analysis.Calculus.DiniComparison
public import DifferentialGeometry.Analysis.ODE.Gronwall.ExponentialComparison
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.CompactIntegral

public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution

open DifferentialGeometry.Topology.Homotopy.LoopModel
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace CurveMap

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.unitTangent_inner_self (c : CurveMap M)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hi : c.ImmersedOn (I := I) J) (x t : ℝ) (ht : t ∈ J) :
    (g t).inner (c.lift x t) (c.unitTangent g x t) (c.unitTangent g x t) = 1 := by
  have hs := c.speed_pos g hi x t ht
  have hsquare : c.speed g x t ^ 2 = (g t).inner (c.lift x t) (c.X x t) (c.X x t) :=
    Real.sq_sqrt ((g t).pos (c.lift x t) (c.X x t) (hi x t ht)).le
  simp only [CurveMap.unitTangent, map_smul, smul_apply, smul_eq_mul]
  rw [← hsquare]
  field_simp [ne_of_gt hs]

omit [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.areaError_nonneg (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (J : Set ℝ) (t : ℝ) : 0 ≤ c.areaError g J t := by
  apply intervalIntegral.integral_nonneg_of_forall (by norm_num : (0 : ℝ) ≤ 1)
  intro x
  exact mul_nonneg (Real.sqrt_nonneg _) (c.speed_nonneg g x t)

omit [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.normalVelocityError_eq_zero (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hc : c.IsSolutionOn g J) (x t : ℝ) (ht : t ∈ J) :
    c.normalVelocityError g J x t = 0 := by
  simp [CurveMap.normalVelocityError, hc.equation x t ht]

omit [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.areaError_eq_zero (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hc : c.IsSolutionOn g J) (t : ℝ) (ht : t ∈ J) :
    c.areaError g J t = 0 := by
  simp [CurveMap.areaError, CurveMap.integral, CurveMap.normSq, c.normalVelocityError_eq_zero g hc _ t ht]

end CurveMap

variable [hBoundary : I.Boundaryless] [hT2 : T2Space M]
    [hCompact : CompactSpace M] [hNonempty : Nonempty M]

omit [FiniteDimensional ℝ E] [CompleteSpace E] hBoundary hT2 hCompact hNonempty in
theorem loopFamilyLeastArea_eq (g : ℝ → SmoothRiemannianMetric I M)
    (γ : ℝ → ContinuousFreeLoop M) (t : ℝ) :
    Basic.loopFamilyLeastArea g γ t = DifferentialGeometry.Geometry.Measure.Area.leastArea (g t) (γ t) := rfl

omit [CompleteSpace E] hNonempty in
theorem loopFamilyLeastArea_nonneg (g : ℝ → SmoothRiemannianMetric I M)
    (γ : ℝ → ContinuousFreeLoop M) {J : Set ℝ}
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) J)
    (hctr : ∀ t ∈ J, IsContractibleLoop (γ t)) (t : ℝ) (ht : t ∈ J) :
    0 ≤ Basic.loopFamilyLeastArea g γ t :=
  DifferentialGeometry.Geometry.Measure.Area.leastArea_nonneg (g t) (γ t) (hctr t ht)
    ((Basic.regularLoopSlice γ hγ t ht).isLipschitz (g t))

omit [FiniteDimensional ℝ E] [CompleteSpace E] hBoundary hT2 hCompact hNonempty in
theorem loopFamilyLeastArea_eq_regularLeastAreaSlice
    (g : ℝ → SmoothRiemannianMetric I M) (γ : ℝ → ContinuousFreeLoop M)
    {J : Set ℝ} (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) J)
    (hctr : ∀ t ∈ J, IsContractibleLoop (γ t)) (t : ℝ) (ht : t ∈ J) :
    Basic.loopFamilyLeastArea g γ t =
      DifferentialGeometry.Geometry.Measure.Area.regularLeastArea (g t) ⟨Basic.regularLoopSlice γ hγ t ht, hctr t ht⟩ := rfl

variable [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

include hBoundary hT2 hCompact hNonempty

omit hNonempty in
theorem rfs_csf_boundary_isotopy (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (γ t))
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc a b) :
    ∃ ε > 0, ∃ Φ : ℝ → Diffeomorph I I M M ∞,
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : M × ℝ => Φ p.2 p.1)
        (univ ×ˢ (Icc a b ∩ Ioo (t₀ - ε) (t₀ + ε))) ∧
      (∀ p, Φ t₀ p = p) ∧
      ∀ t ∈ Icc a b ∩ Ioo (t₀ - ε) (t₀ + ε), ∀ z, Φ t (γ t₀ z) = γ t z := by
  let _ : CompleteSpace E := inferInstance
  exact rfs_csf_boundary_isotopy_of_hasBoundaryIsotopyVelocityExtension (I := I) (M := M)
    (fun _ hγ hi hemb => loopFamilyVelocityExtension_of_smoothOn (I := I) hγ hi hemb)
    γ hγ hi hemb t₀ ht₀

omit [CompleteSpace E] hBoundary hT2 hCompact hNonempty [SigmaCompactSpace M] in
theorem continuousOn_areaError_of_smoothOn_curvatureVector {D : Analysis.TimeInterval.RealTimeInterval}
    (g : ℝ → SmoothRiemannianMetric I M)
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g) {J : Set ℝ} (hJreg : J ⊆ D.regular)
    (hJuniq : UniqueDiffOn ℝ J) (c : CurveMap M) (hc : c.SmoothOn (I := I) J)
    (hi : c.ImmersedOn (I := I) J)
    (hκ : CurveMap.Field.SmoothOn (I := I) (c.curvatureVector g) J)
    (hJab : Icc a b ⊆ J) :
    ContinuousOn (fun t => c.areaError g J t) (Icc a b) := by
  have hv : CurveMap.Field.SmoothOn (I := I) (c.velocity (I := I) J) J :=
    CurveMap.Field.smoothOn_velocity c hc hJuniq
  have hW : CurveMap.Field.SmoothOn (I := I)
      (fun x t => c.velocity (I := I) J x t - c.curvatureVector g x t) J :=
    CurveMap.Field.smoothOn_sub hc _ _ hv hκ
  have hT : CurveMap.Field.SmoothOn (I := I) (c.unitTangent g) J :=
    CurveMap.Field.smoothOn_unitTangent g hG hJreg c hc hi
  have hinner : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (g p.2).inner (c.lift p.1 p.2)
      (c.velocity (I := I) J p.1 p.2 - c.curvatureVector g p.1 p.2)
      (c.unitTangent g p.1 p.2)) (univ ×ˢ J) :=
    CurveMap.Field.smoothOn_inner g hG hJreg c hc _ _ hW hT
  have hsmul : CurveMap.Field.SmoothOn (I := I)
      (fun x t => ((g t).inner (c.lift x t)
        (c.velocity (I := I) J x t - c.curvatureVector g x t)
        (c.unitTangent g x t)) • c.unitTangent g x t) J :=
    CurveMap.Field.smoothOn_const_smul c hc
      (fun x t => (g t).inner (c.lift x t)
        (c.velocity (I := I) J x t - c.curvatureVector g x t)
        (c.unitTangent g x t)) hinner (c.unitTangent g) hT
  have hNVE : CurveMap.Field.SmoothOn (I := I) (c.normalVelocityError g J) J :=
    (CurveMap.Field.smoothOn_sub hc _ _ hW hsmul).congr fun p hp => by
      simp only [CurveMap.normalVelocityError]
  have hnorm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ =>
      c.normSq g (c.normalVelocityError g J) p.1 p.2) (univ ×ˢ J) :=
    CurveMap.Field.smoothOn_inner g hG hJreg c hc (c.normalVelocityError g J)
      (c.normalVelocityError g J) hNVE hNVE
  have hsqrt : ContinuousOn (fun p : ℝ × ℝ =>
      Real.sqrt (c.normSq g (c.normalVelocityError g J) p.1 p.2)) (univ ×ˢ J) :=
    hnorm.continuousOn.sqrt
  have hspeed : ContinuousOn (fun p : ℝ × ℝ => c.speed g p.1 p.2) (univ ×ˢ J) :=
    (CurveMap.Field.smoothOn_speed g hG hJreg c hc hi).continuousOn
  have hint : ContinuousOn (fun p : ℝ × ℝ =>
      Real.sqrt (c.normSq g (c.normalVelocityError g J) p.1 p.2) * c.speed g p.1 p.2)
      (univ ×ˢ J) := hsqrt.mul hspeed
  have hrect : ContinuousOn (fun p : ℝ × ℝ =>
      Real.sqrt (c.normSq g (c.normalVelocityError g J) p.1 p.2) * c.speed g p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc a b) :=
    hint.mono (Set.prod_mono (subset_univ _) hJab)
  refine (DifferentialGeometry.Analysis.Integration.Measure.Parametric.continuousOn_intervalIntegral_of_continuousOn_compact
    (P := ℝ) (W := ℝ) (K := Icc a b) (a := 0) (b := 1)
    (f := fun t x =>
      Real.sqrt (c.normSq g (c.normalVelocityError g J) x t) * c.speed g x t)
    isCompact_Icc (by norm_num : (0 : ℝ) ≤ 1)
    (ContinuousOn.comp
      (g := fun p : ℝ × ℝ =>
        Real.sqrt (c.normSq g (c.normalVelocityError g J) p.1 p.2) * c.speed g p.1 p.2)
      (t := Icc (0 : ℝ) 1 ×ˢ Icc a b)
      (f := fun p : ℝ × ℝ => (p.2, p.1))
      (s := Icc a b ×ˢ Icc 0 1)
      hrect
      (continuous_swap.continuousOn.mono (subset_univ _))
      (fun p hp => ⟨hp.2, hp.1⟩))).congr ?_
  intro t ht
  simp only [CurveMap.areaError, CurveMap.integral]


end DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution

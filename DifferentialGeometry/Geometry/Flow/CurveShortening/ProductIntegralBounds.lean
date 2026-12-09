module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureConcentration
public import DifferentialGeometry.Geometry.Metric.Family.IteratedCovariantDerivativeTrace
public import DifferentialGeometry.Geometry.Flow.CurveShortening.Basic
public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
public import DifferentialGeometry.Geometry.Metric.Family.Defs
public import DifferentialGeometry.Geometry.Metric.Completeness
public import DifferentialGeometry.Geometry.Operator.Family.Basic
public import DifferentialGeometry.Geometry.Metric.SolutionBasic
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
public import DifferentialGeometry.Analysis.Calculus.MatrixRiccati
public import DifferentialGeometry.Analysis.Matrix.ScalarInverse
public import DifferentialGeometry.Analysis.Normed.FiniteSum
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.Basic
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Norm.Product
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Geometry.Connection.Coordinates.CovariantDerivativeRealization
public import DifferentialGeometry.Geometry.Connection.Coordinates.CovariantDerivativeComponents
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import DifferentialGeometry.Analysis.Real.SqrtBounds
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Analysis.Heat.NormSquared
public import DifferentialGeometry.Analysis.ODE.MatrixGram
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra.UhlenbeckReaction
public import DifferentialGeometry.Geometry.Curvature.Bounds.Reaction
public import DifferentialGeometry.Geometry.Curvature.Bounds.ComponentNorm
public import DifferentialGeometry.Analysis.Parabolic.Reaction
public import DifferentialGeometry.Analysis.FiniteSum.ProdDelta
public import DifferentialGeometry.Analysis.Parabolic.Bernstein.TowerHeatBound
public import DifferentialGeometry.Geometry.Curvature.Components.Christoffel
public import DifferentialGeometry.Geometry.Curvature.Components.LocalFrame
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import DifferentialGeometry.Geometry.Curvature.Contractions.CurvatureAction
public import DifferentialGeometry.Geometry.Operator.Gradient.CotangentSharpSmoothness
public import DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.ComponentBounds
public import DifferentialGeometry.Geometry.Metric.Family.IteratedCovariantDerivativeFields
public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.ChartMetricJets
public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.CoordRiemann
public import DifferentialGeometry.Geometry.Metric.Family.ConnectionRegularity
public import DifferentialGeometry.Geometry.Curvature.Coordinates.CurvatureRegularity
public import DifferentialGeometry.Geometry.Curvature.Coordinates.FamilyRegularity
public import DifferentialGeometry.Geometry.Connection.Coordinates.ChristoffelCurvature
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.Christoffel
public import DifferentialGeometry.Geometry.Bundle.Frame
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Variation.Koszul
public import DifferentialGeometry.Geometry.Connection.Coordinates.ChristoffelDifference
public import DifferentialGeometry.Geometry.Connection.Coordinates.ChristoffelVariation
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import DifferentialGeometry.Analysis.Matrix.Inverse
public import DifferentialGeometry.Geometry.Flow.CurveShortening.ProductGeometry
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
public import DifferentialGeometry.Geometry.Curvature.Family.Regularity
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RicciTimeContinuity
public import DifferentialGeometry.Geometry.Metric.Family.ChartGramSmoothness
public import DifferentialGeometry.Geometry.Metric.Family.ChartGramMetricFamilySmoothOn
public import DifferentialGeometry.Geometry.Metric.Family.Continuity
public import Mathlib.Tactic.Linter.Style
public import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Parameter
public import DifferentialGeometry.Analysis.Matrix.SmoothInverse
public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.FirstOrder.DirichletPairing
public import DifferentialGeometry.Analysis.Multilinear.Alternating.Wedge
public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.Scalar
public import DifferentialGeometry.Geometry.Operator.Family.Gram.Smoothness
public import DifferentialGeometry.Geometry.Metric.Family.Descent
public import DifferentialGeometry.Geometry.Metric.Quotient
public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
public import DifferentialGeometry.Geometry.Curvature.Product
public import DifferentialGeometry.Geometry.Metric.Family.Product
public import DifferentialGeometry.Geometry.Curvature.DimensionOne.Flat
public import DifferentialGeometry.Geometry.Metric.Euclidean
public import DifferentialGeometry.Geometry.Metric.Family.Stationary
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Product
public import DifferentialGeometry.Geometry.Flow.CurveShortening.ProductSliceRegularity

public section

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening.ProductCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
    {D : RealTimeInterval} {a b s u : ℝ}

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem exists_centered_arcLength_eq (c : ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (x t : ℝ) (ht : t ∈ J) {r : ℝ} (hr : 0 < r) (hlen : r ≤ c.length g lambda t) :
    ∃ p q : ℝ, p < x ∧ x < q ∧ q ≤ p + 1 ∧
      c.arcLength g lambda p x t = r / 2 ∧ c.arcLength g lambda x q t = r / 2 ∧
        c.arcLength g lambda p q t = r := by
  have hsp := (c.speed_contDiff_of_immersedOn g lambda hlambda hc hi t ht).continuous
  have hperiod := c.speed_periodic g lambda hc t ht
  have hlen' : r ≤ ∫ y in (0 : ℝ)..0 + 1, c.speed g lambda y t := by
    simpa only [ProductCurve.length, ProductCurve.integral, one_mul, zero_add] using hlen
  obtain ⟨p, q, hpx, hxq, hqp, hleft, hright, hall⟩ :=
    hperiod.exists_centered_intervalIntegral_eq hsp zero_le_one hr.le hlen' x
  have hpx' : p < x := by
    by_contra h
    have heq : p = x := le_antisymm hpx (le_of_not_gt h)
    subst p
    rw [intervalIntegral.integral_same] at hleft
    linarith
  have hxq' : x < q := by
    by_contra h
    have heq : q = x := le_antisymm (le_of_not_gt h) hxq
    subst q
    rw [intervalIntegral.integral_same] at hright
    linarith
  exact ⟨p, q, hpx', hxq', hqp, hleft, hright, hall⟩

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem arcLength_le_length (c : ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (p q t : ℝ) (hqp : q ≤ p + 1) (ht : t ∈ J) :
    c.arcLength g lambda p q t ≤ c.length g lambda t := by
  have hspd := (c.speed_contDiff_of_immersedOn g lambda hlambda hc hi t ht).continuous
  have h := (c.speed_periodic g lambda hc t ht).intervalIntegral_le_period
    (a := 0) (by simpa only [zero_add] using hspd.intervalIntegrable (μ := volume) 0 1)
    (fun x => c.speed_nonneg g lambda x t) hqp
  simpa only [zero_add, ProductCurve.arcLength, ProductCurve.length, ProductCurve.integral, one_mul]
    using h

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem arcTotalCurvature_le_totalCurvature (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda) {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (p q t : ℝ) (hqp : q ≤ p + 1) (ht : t ∈ J) :
    c.arcTotalCurvature g lambda p q t ≤ c.totalCurvature g lambda t := by
  let A : QuotientProductAtlas I M := quotientProductAtlas
  let _ := A.charts
  let _ := A.smoothManifold
  let ghat := fun τ => quotientProductMetric A (g τ) lambda hlambda
  have hs := c.smoothOn_map A hc
  have him := (c.map_immersedOn_iff A hc).mpr hi
  have hsq : Continuous (fun x => c.curvatureSq g lambda x t) := by
    simpa only [ghat, c.map_curvatureSq_eq A g lambda hlambda hc hi _ t ht] using
      (c.map.curvatureSq_contDiff ghat J hs him t ht).continuous
  have hsp := (c.speed_contDiff_of_immersedOn g lambda hlambda hc hi t ht).continuous
  have hper : Function.Periodic (fun x => c.curvatureSq g lambda x t) 1 := by
    intro x
    have h := c.map.curvatureSq_speed_periodic ghat J hs him t ht x
    simp only [ghat, c.map_curvatureSq_eq A g lambda hlambda hc hi _ t ht,
      c.map_speed_eq A g lambda hlambda hc _ t ht, c.speed_add_period g lambda hc t ht x] at h
    exact mul_right_cancel₀ (ne_of_gt (c.speed_pos_of_immersedOn g lambda hlambda hi x t ht)) h
  have hper' : Function.Periodic (fun x => c.curvature g lambda x t * c.speed g lambda x t) 1 := by
    intro x
    simp only [ProductCurve.curvature, hper x, c.speed_add_period g lambda hc t ht x]
  have h := hper'.intervalIntegral_le_period (a := 0)
    ((show Continuous (fun x => c.curvature g lambda x t * c.speed g lambda x t) from
      hsq.sqrt.mul hsp).intervalIntegrable 0 (0 + 1))
    (fun x => mul_nonneg (Real.sqrt_nonneg _) (c.speed_nonneg g lambda x t)) hqp
  simpa only [zero_add, ProductCurve.arcTotalCurvature, ProductCurve.totalCurvature,
    ProductCurve.integral] using h

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem projection_sweptDensity_le_totalCurvature
    (c : ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) {J : Set ℝ}
    (hc : c.IsSolutionOn g lambda J) (t : ℝ) (ht : t ∈ J) :
    c.projection.sweptDensity g J t ≤ c.totalCurvature g lambda t := by
  have hpoint : ∀ x, Real.sqrt (c.projection.normSq g
        (c.projection.velocity (I := I) J) x t) *
          c.projection.speed g x t ≤ c.curvature g lambda x t * c.speed g lambda x t := by
    intro x
    have hvel : c.projection.velocity (I := I) J x t =
        (c.curvatureVector g lambda x t).1 := by
      rw [← hc.equation x t ht]
      rfl
    have hnorm : c.projection.normSq g (c.projection.velocity (I := I) J) x t =
        (g t).inner (c.projection.lift x t)
          (c.curvatureVector g lambda x t).1 (c.curvatureVector g lambda x t).1 := by
      simp only [CurveMap.normSq, hvel]
    have hle : c.projection.normSq g (c.projection.velocity (I := I) J) x t ≤
        c.curvatureSq g lambda x t := by
      rw [hnorm, ProductCurve.curvatureSq, ProductCurve.normSq, ProductCurve.inner]
      nlinarith [sq_nonneg (lambda * (c.curvatureVector g lambda x t).2)]
    exact mul_le_mul (Real.sqrt_le_sqrt hle) (c.projection_speed_le g lambda x t)
      (c.projection.speed_nonneg g x t) (c.curvature_nonneg g lambda x t)
  have hr := c.sliceRegularity_of_immersedOn g lambda hlambda hc.smooth hc.immersed t ht
  have hint : IntegrableOn (fun x => c.curvature g lambda x t * c.speed g lambda x t)
      (Ioc (0 : ℝ) 1) volume :=
    ((hr.curvatureSq_continuous.sqrt.mul hr.speed_continuous).intervalIntegrable 0 1).1
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      (fun x => Real.sqrt (c.projection.normSq g (c.projection.velocity (I := I) J) x t) *
        c.projection.speed g x t) :=
    ae_of_all _ (fun x => mul_nonneg (Real.sqrt_nonneg _) (c.projection.speed_nonneg g x t))
  have hle := MeasureTheory.integral_mono_of_nonneg hnn hint (ae_of_all _ hpoint)
  simpa only [CurveMap.sweptDensity, CurveMap.integral, ProductCurve.totalCurvature,
    ProductCurve.integral, intervalIntegral.integral_of_le zero_le_one] using hle

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening.ProductCurve

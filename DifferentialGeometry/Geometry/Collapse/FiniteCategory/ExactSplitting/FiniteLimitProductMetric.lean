module

public import DifferentialGeometry.Geometry.Collapse.FiniteCategory.ExactSplitting.FiniteLimitSplitting
public import DifferentialGeometry.Geometry.Metric.Splitting.ProductDistance
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter WithLp Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse.FiniteCategory.ExactSplitting

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {N W : Type*} [MetricSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [CompleteSpace N]
  [MetricSpace W]

local notation "P" => Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ
local notation "IZ" => 𝓘(ℝ, P)
local notation "IP" => ModelWithCorners.prod (𝓘(ℝ, F)) IZ

theorem finiteLimit_productMetric (K : ℕ) (hK : 4 ≤ K)
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E) ((K - 1 : ℕ) : ℕ∞ω) E
      (TangentSpace 𝓘(ℝ, E) : N → Type _))
    (hRiem : letI : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E) x) :=
        ⟨G.toRiemannianMetric⟩
      IsRiemannianManifold 𝓘(ℝ, E) N)
    (e : N ≃ᵢ WithLp 2 (F × W)) :
    letI : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E) x) := ⟨G.toRiemannianMetric⟩
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace (finiteOrderMetricReindex K hK G)
      (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one (finiteOrderMetricReindex K hK G)
      (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e
    letI : RiemannianBundle (TangentSpace IP : F × {x : N // (e x).fst = 0} → Type _) :=
      ⟨(DifferentialGeometry.Geometry.Metric.Splitting.splittingProductMetric (finiteOrderMetricReindex K hK G) (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK)
        (finiteOrderMetricReindex_enorm K hK G) e).toRiemannianMetric⟩
    (∀ (p : F × {x : N // (e x).fst = 0}) (v w : TangentSpace IP p),
      (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductMetric (finiteOrderMetricReindex K hK G) (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK)
        (finiteOrderMetricReindex_enorm K hK G) e).inner p v w =
        inner ℝ v.1 w.1 + (DifferentialGeometry.Geometry.Metric.Splitting.inducedMetric (finiteOrderMetricReindex K hK G)
          (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e).inner
            p.2 v.2 w.2) ∧
    (∀ (p : F × {x : N // (e x).fst = 0}) (v w : TangentSpace IP p),
      G.inner (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph (finiteOrderMetricReindex K hK G)
          (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e p)
        (mfderiv IP 𝓘(ℝ, E) (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph (finiteOrderMetricReindex K hK G)
          (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e) p v)
        (mfderiv IP 𝓘(ℝ, E) (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph (finiteOrderMetricReindex K hK G)
          (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e) p w) =
      (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductMetric (finiteOrderMetricReindex K hK G) (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK)
        (finiteOrderMetricReindex_enorm K hK G) e).inner p v w) ∧
    (∀ p q : F × {x : N // (e x).fst = 0},
      riemannianEDist IP p q = edist (toLp 2 p) (toLp 2 q)) ∧
    (∀ p q : F × {x : N // (e x).fst = 0},
      dist (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph (finiteOrderMetricReindex K hK G)
          (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e p)
        (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph (finiteOrderMetricReindex K hK G)
          (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e q) =
        dist (toLp 2 p) (toLp 2 q)) := by
  let _ : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E) x) := ⟨G.toRiemannianMetric⟩
  let _ : IsRiemannianManifold 𝓘(ℝ, E) N := hRiem
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace (finiteOrderMetricReindex K hK G)
    (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one (finiteOrderMetricReindex K hK G)
    (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e
  have hinner := DifferentialGeometry.Geometry.Metric.Splitting.splittingProductMetric_inner (finiteOrderMetricReindex K hK G)
    (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e
  have hmetric := DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph_metric (finiteOrderMetricReindex K hK G)
    (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e
  have hdist := DifferentialGeometry.Geometry.Metric.Splitting.splittingProductMetric_riemannianEDist (finiteOrderMetricReindex K hK G)
    (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e
  have happly := DifferentialGeometry.Geometry.Metric.Approximation.splittingProductDiffeomorph_apply (finiteOrderMetricReindex K hK G)
    (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e
  refine ⟨hinner, fun p v w => (hmetric p v w).trans (hinner p v w).symm, hdist,
    fun p q => ?_⟩
  exact (congrArg₂ dist (happly p) (happly q)).trans
    ((DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorProductEquiv e).dist_eq (toLp 2 p) (toLp 2 q))

end DifferentialGeometry.Geometry.Collapse.FiniteCategory.ExactSplitting

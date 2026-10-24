import Mathlib.Geometry.Manifold.Riemannian.PathELength
import DifferentialGeometry.Analysis.Calculus.Seminorm.Radial
import DifferentialGeometry.Geometry.Exponential.GaussLemma.Pullback
import DifferentialGeometry.Geometry.Metric.Distance.Basic
import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.NormDiamond
import DifferentialGeometry.Geometry.Exponential.GaussLemma.RadialMinimizer

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Calculus
  (angular_hasDerivAt_zero image_radialDist_le_intervalIntegral_of_slope_le psd_sqrt_lipschitz)

noncomputable section

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]

section

variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

theorem normalBall_radial_minimizer_equality
    (g : SmoothRiemannianMetric I M) (p : M) {v : E}
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hball : v ∈ (NormalCoordinates.normalChartAt (I := I) g p).target)
    (hsmall_g : Real.sqrt (g.inner p v v) < metricCoerciveExpRadius (I := I) g p)
    {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hγ : CMDiff[Set.Icc a b] 1 γ)
    (hγa : γ a = p)
    (hγb : γ b = expMap (I := I) g p (show TangentSpace I p from v))
    (hγ_inBall : ∀ t ∈ Set.Icc a b,
      γ t ∈ (NormalCoordinates.normalChartAt (I := I) g p).source)
    (hlen : pathELength I γ a b =
      ENNReal.ofReal (Real.sqrt (g.inner p v v))) :
    ∃ φ : ℝ → ℝ, MonotoneOn φ (Set.Icc a b) ∧ φ a = 0 ∧ φ b = 1 ∧
      ∀ t ∈ Set.Icc a b,
        γ t = expMap (I := I) g p (show TangentSpace I p from (φ t • v)) := by
  exact eq_radial_of_pathELength_eq_riemannianEDist (I := I) g p hEnorm hball
    hsmall_g hab hγ hγa hγb hγ_inBall hlen


theorem local_radial_identification_of_minimizer
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {γ : ℝ → M} {a b : ℝ}
    (hγ : CMDiff[Icc a b] 1 γ)
    (hmin : riemannianEDist I (γ a) (γ b) = pathELength I γ a b)
    (hfin : pathELength I γ a b ≠ ⊤)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) :
    ∃ δ : ℝ, 0 < δ ∧ Icc t₀ (t₀ + δ) ⊆ Icc a b ∧
      ∃ (v : TangentSpace I (γ t₀)) (σ : ℝ → ℝ),
        MonotoneOn σ (Icc 0 δ) ∧ σ 0 = 0 ∧
        ∀ s : ℝ, s ∈ Icc 0 δ →
          γ (t₀ + s) = expMap (I := I) g (γ t₀) (σ s • v) := by
  exact exists_radial_reparam_of_minimizer (I := I) g hEnorm hγ hmin hfin ht₀


theorem metricBall_subset_normalBall
    (g : SmoothRiemannianMetric I M) (c : M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {y : M} (hfin : riemannianEDist I c y ≠ ⊤)
    (hy : (riemannianEDist I c y).toReal < metricCoerciveExpRadius (I := I) g c) :
    ∃ v : E, v ∈ (NormalCoordinates.normalChartAt (I := I) g c).target ∧
        (show TangentSpace I c from v) ∈ expDomain (I := I) g c ∧
        Real.sqrt (g.inner c (show TangentSpace I c from v) (show TangentSpace I c from v))
          = (riemannianEDist I c y).toReal ∧
        y = expMap (I := I) g c v := by
  exact metricBall_subset_normalBall_of_exp (I := I) g c hEnorm hfin hy


theorem mem_normalChartAt_source_of_dist
    (g : SmoothRiemannianMetric I M) (c : M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {y : M} (hfin : riemannianEDist I c y ≠ ⊤)
    (hy : (riemannianEDist I c y).toReal < metricCoerciveExpRadius (I := I) g c) :
    y ∈ (NormalCoordinates.normalChartAt (I := I) g c).source := by
  exact (NormalCoordinates.metricBall_subset_normalChartAt_source (I := I) g c
    hEnorm hfin hy).1


end

end Riemannian
end Geometry
end DifferentialGeometry

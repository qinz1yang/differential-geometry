module

public import DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius.Local
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.InjectivityRadius
public import DifferentialGeometry.Geometry.Metric.Convergence.Noncollapsing
public import DifferentialGeometry.Topology.Homotopy.LoopModel
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

universe u

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_uniform_injectivity_of_metricNoncollapsed
    {kappa : ℝ} (hkappa : 0 < kappa) :
    ∃ iota : ℝ, 0 < iota ∧
      ∀ (P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (scales : Set ℝ),
        MetricComplete P → MetricNoncollapsed P kappa scales →
        ∀ (p : P.M) (r : ℝ), r ∈ scales → 0 < r →
          (∀ y ∈ riemannianBallOf P.metric p r,
            r ^ 4 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S P.metric y 4 (metricRm04At P.metric y) ≤ 1) →
          HasInjRadiusAt P p (iota * r) := by
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  obtain ⟨iota, hiota, hinj⟩ := Comparison.CheegerGromovTaylor.InjectivityRadius.local_metric_injectivity (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) hkappa
  refine ⟨iota, hiota, ?_⟩
  intro P scales hcomplete hnc p r hrs hr hcurv
  have hvol := hnc p r hrs hr hcurv
  have hvol' : ENNReal.ofReal (kappa * r ^ Module.finrank ℝ ThreeSpace) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M P.metric (riemannianBallOf P.metric p r) := by
    simpa only [show Module.finrank ℝ ThreeSpace = 3 by simp [ThreeSpace]] using hvol
  exact hasInjRadiusAt_of_expMap_injOn P p (mul_pos hiota hr)
    (hinj P.M P.metric ⟨hcomplete.complete⟩ p r hr hcurv hvol')

theorem exists_uniform_injectivity_of_metricNoncollapsed_curvature_bound
    {kappa K : ℝ} (hkappa : 0 < kappa) (hK : 0 ≤ K) :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel,
        MetricComplete P → MetricNoncollapsed P kappa (Ioc 0 1) →
        (∀ x : P.M, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S P.metric x 4 (metricRm04At P.metric x) ≤ K) →
        ∀ p : P.M, HasInjRadiusAt P p eta := by
  obtain ⟨iota, hiota, hinj⟩ := exists_uniform_injectivity_of_metricNoncollapsed.{u} hkappa
  let r : ℝ := min 1 (1 / (K + 1))
  have hK1 : 0 < K + 1 := add_pos_of_nonneg_of_pos hK one_pos
  have hr : 0 < r := lt_min one_pos (one_div_pos.mpr hK1)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrK : r * (K + 1) ≤ 1 :=
    (le_div_iff₀ hK1).mp (min_le_right _ _)
  have hrpow : r ^ 4 ≤ r := by
    have hr2 : r * r ≤ r := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hr1 hr.le
    calc
      r ^ 4 = (r * r) * (r * r) := by ring
      _ ≤ r * r := mul_le_mul hr2 hr2 (mul_nonneg hr.le hr.le) hr.le
      _ ≤ r := hr2
  have hscale : r ^ 4 * K ≤ 1 := by
    calc
      r ^ 4 * K ≤ r * K := mul_le_mul_of_nonneg_right hrpow hK
      _ ≤ r * (K + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hr.le
      _ ≤ 1 := hrK
  refine ⟨iota * r, mul_pos hiota hr, ?_⟩
  intro P hcomplete hnc hbound p
  exact hinj P (Ioc 0 1) hcomplete hnc p r ⟨hr, hr1⟩ hr (fun y _ =>
    (mul_le_mul_of_nonneg_left (hbound y) (pow_nonneg hr.le 4)).trans hscale)

end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds

end

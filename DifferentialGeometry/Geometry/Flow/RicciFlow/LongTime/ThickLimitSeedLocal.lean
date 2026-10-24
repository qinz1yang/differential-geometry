import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Seed
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitVolumeLimit
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.LongTime Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

attribute [local instance] UnscathedParabolicLimit.topology
  UnscathedParabolicLimit.charts UnscathedParabolicLimit.smooth
  UnscathedParabolicLimit.hausdorff UnscathedParabolicLimit.sigmaCompact

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

theorem hasNormalizedSeed_of_canonical (Q : UnscathedParabolicLimit F) (s : ℝ)
    (hs : s ∈ Q.timeInterval)
    (Φ : PointedRiemannianConvergenceMaps (Q.seqAt s hs) (Q.limitAt s) id)
    (C : MetricConvergenceData Φ)
    (hcan : ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Φ k)
    (x : Q.Carrier) :
    ∃ a v : ℝ, 0 < a ∧ 0 < v ∧
      ∀ᶠ j in atTop, HasNormalizedSeed (Q.slice j s hs) (Φ.map j x) a v := by
  have hs0 : 0 < s := Q.interval_pos hs
  have hc : 0 < s⁻¹ := inv_pos.mpr hs0
  obtain ⟨a, v, ha, hv, hev⟩ := exists_seed_at_limit_point (Φ.scaleMetric s⁻¹ hc)
    (C.scaleMetric s⁻¹ hc) (C.scaleMetric_domain_eq_canonical hcan s⁻¹ hc) x
  refine ⟨a, v, ha, hv, hev.mono fun j hj => ?_⟩
  have hmet : (Q.slice j s hs).normalizedMetric =
      ((Q.seqAt s hs).scaleMetric s⁻¹ hc |>.obj j).metric := by
    apply SmoothRiemannianMetric.ext_inner
    intro p v w
    change (scaleMetric (Q.slice j s hs).time⁻¹ _ (Q.slice j s hs).metric).inner p v w =
      (scaleMetric s⁻¹ hc (scaleMetric (Q.times j)⁻¹ (inv_pos.mpr (Q.times_pos j))
        (Q.slice j s hs).metric)).inner p v w
    rw [scaleMetric_inner, scaleMetric_inner, scaleMetric_inner, Q.slice_time j s hs, mul_inv]
    ring
  unfold HasNormalizedSeed
  rw [hmet]
  exact hj

theorem ricci_of_center_canonical
    (hcenter : ∀ (S : LatePointSequence F) (a v : ℝ), 0 < a → 0 < v →
      (∀ j, HasNormalizedSeed (S.slices j) (S.point j) a v) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, NormalizedRicciDefect (S.slices j) (S.point j) < ε)
    (Q : UnscathedParabolicLimit F) (s : ℝ) (hs : s ∈ Q.timeInterval)
    (Φ : PointedRiemannianConvergenceMaps (Q.seqAt s hs) (Q.limitAt s) id)
    (C : MetricConvergenceData Φ)
    (hcan : ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Φ k) :
    RicciEqualsMetricMultiple (Q.metric s) (-(2 * s)⁻¹) ∧
      hasConstantSectionalCurvature (Q.metric s) (-(4 * s)⁻¹) :=
  ricci_of_center hcenter Q s hs Φ C hcan (hasNormalizedSeed_of_canonical Q s hs Φ C hcan)

end DifferentialGeometry.RicciFlow.LongTime

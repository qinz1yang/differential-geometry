import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Seed
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitVolumeLimit
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Metric.Convergence.EinsteinLimit

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.LongTime Set Filter
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem ricci_of_canonical_defect (S : LatePointSequence F) (σ : ℕ → ℕ)
    (L : PointedRiemannianManifold.{u, 0, 0} ThreeModel)
    (Φ : PointedRiemannianConvergenceMaps S.pointedSeq L σ) (C : MetricConvergenceData Φ)
    (hcan : ∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData Φ n)
    (x : L.M) (hdef : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      NormalizedRicciDefect (S.slices (σ n)) (Φ.map n x) < ε) :
    ∀ v w : TangentSpace ThreeModel x,
      ricciTensor L.metric x v w = -(1 / 2 : ℝ) * L.metric.inner x v w := by
  have h := DifferentialGeometry.CheegerGromovCompactness.ricci_eq_of_ricciDefect_tendsto_zero
    (c := 1) zero_lt_one S.pointedSeq L σ Φ C hcan x (by
      intro ε hε
      filter_upwards [hdef ε hε] with n hn
      simp only [LatePointSequence.pointedSeq, inv_one]
      change sSup (ricciDefectSet (scaleMetric (1 : ℝ) (zero_lt_one)
        ((S.slices (σ n)).normalizedMetric)) (Φ.map n x)) < ε
      have hscale : scaleMetric (1 : ℝ) (zero_lt_one)
          ((S.slices (σ n)).normalizedMetric) = (S.slices (σ n)).normalizedMetric := by
        apply SmoothRiemannianMetric.ext_inner
        intro y v w
        simp
      rw [hscale]
      exact hn)
  simpa only [mul_one, Nat.cast_one] using h


theorem canonical_limit_hyperbolic {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hneg : EventuallyNegativeScalar F)
    (hLTF03 : ∀ (S : LatePointSequence F) (a v R : ℝ),
      SeedHyperbolicOnFixedBallsSeq Hp hdec hneg S a v R)
    (S : LatePointSequence F) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (L : PointedRiemannianManifold.{u, 0, 0} ThreeModel)
    (Φ : PointedRiemannianConvergenceMaps S.pointedSeq L σ) (C : MetricConvergenceData Φ)
    (hcan : ∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData Φ n) :
    RicciEqualsMetricMultiple L.metric (-(1 / 2 : ℝ)) ∧
      hasConstantSectionalCurvature L.metric (-(1 / 4 : ℝ)) := by
  have hric : RicciEqualsMetricMultiple L.metric (-(1 / 2 : ℝ)) := by
    intro x
    apply ricci_of_canonical_defect S σ L Φ C hcan x
    obtain ⟨a, v, ha, hv, hseed⟩ := exists_seed_at_limit_point Φ C hcan x
    obtain ⟨N, hN⟩ := eventually_atTop.mp hseed
    let T : LatePointSequence F :=
      { slices := fun n => S.slices (σ (n + N))
        times_tendsto := (S.times_tendsto.comp hσ.tendsto_atTop).comp (tendsto_add_atTop_nat N)
        point := fun n => Φ.map (n + N) x }
    have hs : ∀ n, HasNormalizedSeed (T.slices n) (T.point n) a v :=
      fun n => hN (n + N) (by omega)
    intro ε hε
    have hd := hLTF03 T a v 1 ha hv zero_lt_one hs ε hε
    have hc : ∀ᶠ n in atTop, NormalizedRicciDefect (T.slices n) (T.point n) < ε :=
      hd.mono fun n hn => hn (T.point n) (by
        change riemannianEDistOf (T.slices n).normalizedMetric (T.point n) (T.point n) < ENNReal.ofReal 1
        rw [riemannianEDistOf_self]; exact ENNReal.ofReal_pos.mpr zero_lt_one)
    obtain ⟨m, hm⟩ := eventually_atTop.mp hc
    refine eventually_atTop.mpr ⟨m + N, fun n hn => ?_⟩
    have h := hm (n - N) (by omega)
    change NormalizedRicciDefect (S.slices (σ (n - N + N))) (Φ.map (n - N + N) x) < ε at h
    rwa [Nat.sub_add_cancel (by omega : N ≤ n)] at h
  refine ⟨hric, ?_⟩
  convert ricciEq_constSec L.metric (-(1 / 2 : ℝ)) hric using 1
  norm_num

end DifferentialGeometry.RicciFlow.LongTime

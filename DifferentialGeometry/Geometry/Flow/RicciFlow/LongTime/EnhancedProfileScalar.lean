module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs
public import DifferentialGeometry.Geometry.Comparison.Volume.LargeTriggerSeed
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileHypotheses
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroGlueLocalKernel

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff Topology NNReal ENNReal
open DifferentialGeometry.Geometry.Metric (exists_riemannianEDistOf_lt_of_mem_Icc)

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_scalar_bound_at_distance_explicit
    (κ C1 C2 : ℝ) (hκ : 0 < κ) (Ctime Cgrad : ℝ≥0) {phi : ℝ → ℝ}
    (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) :
    ∀ ε : ℝ, ε ≤ Surgery.Topology.coneAccuracy → ∀ A : ℝ, 0 < A → ∀ Cq : ℝ,
      ∃ Q Λ : ℝ, 1 ≤ Q ∧ 1 ≤ Λ ∧
      ∀ (H : RetainedCoreHistory.{u})
        (hend : H.time (Fin.last H.eventCount) = H.horizon) {t : ℝ}
        (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) t)
        (hS : S.flow.metric (H.time (Fin.last H.eventCount)) =
          H.initialMetric (Fin.last H.eventCount))
        (y : (H.stage (Fin.last H.eventCount)).Carrier) (q ρ : ℝ),
        0 < q → q ≤ Cq * S.flow.scalar t y → Λ ≤ S.flow.scalar t y →
        H.time (Fin.last H.eventCount) ≤ t - Λ / S.flow.scalar t y →
        (∀ x, q < S.flow.scalar t x →
          ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (S.flow.metric t) ε C1 C2 x,
            W.capTubeHasNeckChart ε) →
        H.EventSlabsDerivative Ctime q (Fin.last H.eventCount) →
        (S.restrictIncoming le_rfl S.lt le_rfl).DerivativeBoundBefore Ctime q t →
        (S.restrictIncoming le_rfl S.lt le_rfl).GradientBoundBefore Cgrad q t →
        H.EventSlabsPinched phi →
        Perelman.PhiAlmostNonnegative (S.restrictIncoming le_rfl S.lt le_rfl).flow
          (Ico (H.time (Fin.last H.eventCount)) t) phi →
        H.TerminalNoncollapsedBefore hend (S.restrictIncoming le_rfl S.lt le_rfl) hS κ ρ t →
        Λ ≤ ρ * Real.sqrt (S.flow.scalar t y) →
        ∀ z ∈ riemannianBallOf (S.flow.metric t) y (A / Real.sqrt (S.flow.scalar t y)),
          S.flow.scalar t z ≤ Q * S.flow.scalar t y := by
  intro ε hεle A hA Cq
  have hεle' : ε ≤ min (Geometry.Neck.neckModelTolerance (1 / 4000000 / 26000)) (1 / 4000000 / 26000 / 64) /
      (13000 * 13000) := hεle
  clear hεle
  have hεle := hεle'
  have heps : 13000 * (13000 * ε) ≤
      min (Geometry.Neck.neckModelTolerance (1 / 4000000 / 26000)) (1 / 4000000 / 26000 / 64) := by
    have h := (le_div_iff₀ (by norm_num : (0 : ℝ) < 13000 * 13000)).mp hεle
    linarith
  let K := max Cq 1
  have hK : 1 ≤ K := le_max_right _ _
  by_contra hcon
  push Not at hcon
  have hn0 (n : ℕ) : (0 : ℝ) ≤ n := n.cast_nonneg
  choose H hend t S hS y q ρ hq hqy hΛ hwin hW hderiv hfinal hgrad hpinch hpinchF hnc hρ z hz
    hbad using fun n : ℕ => hcon ((n : ℝ) + K + 1) ((n : ℝ) + K + 1)
      (by linarith [hn0 n]) (by linarith [hn0 n])
  have hRy (n : ℕ) : (n : ℝ) + K + 1 ≤ (S n).flow.scalar (t n) (y n) := hΛ n
  have hRpos (n : ℕ) : 0 < (S n).flow.scalar (t n) (y n) := by linarith [hRy n, hn0 n]
  have hqK (n : ℕ) : q n ≤ K * (S n).flow.scalar (t n) (y n) :=
    (hqy n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hRpos n).le)
  have hcmem (n : ℕ) : max (q n) ((S n).flow.scalar (t n) (y n)) ∈
      Icc ((S n).flow.scalar (t n) (y n)) ((S n).flow.scalar (t n) (z n)) := by
    refine ⟨le_max_right _ _, max_le ?_ ?_⟩
    · nlinarith [hbad n, hqK n, hRpos n, hn0 n]
    · nlinarith [hbad n, hRpos n, hn0 n]
  have hcontR (n : ℕ) : Continuous ((S n).flow.scalar (t n)) :=
    (metricScalar_smooth ((S n).flow.metric (t n))).continuous
  choose xc hxc hxz using fun n => exists_riemannianEDistOf_lt_of_mem_Icc
    ((S n).flow.metric (t n)) (hcontR n)
      (show riemannianEDistOf ((S n).flow.metric (t n)) (y n) (z n) <
        ENNReal.ofReal (A / Real.sqrt ((S n).flow.scalar (t n) (y n))) from hz n) (hcmem n)
  let x : ∀ n, ((S n).restrictIncoming le_rfl (S n).lt le_rfl).terminalRegularOpen := fun n =>
    ⟨xc n, by
      change xc n ∈ ((S n).restrictIncoming le_rfl (S n).lt le_rfl).terminalRegularRegion
      rw [(S n).terminalRegularRegion_eq_univ _]
      trivial⟩
  have hRx (n : ℕ) : (S n).flow.scalar (t n) (x n).val =
      max (q n) ((S n).flow.scalar (t n) (y n)) := hxc n
  have hyx (n : ℕ) : (S n).flow.scalar (t n) (y n) ≤ (S n).flow.scalar (t n) (x n).val := by
    rw [hRx]
    exact le_max_right _ _
  have hxK (n : ℕ) : (S n).flow.scalar (t n) (x n).val ≤ K * (S n).flow.scalar (t n) (y n) := by
    rw [hRx]
    exact max_le (hqK n) (le_mul_of_one_le_left (hRpos n).le hK)
  have hQ (n : ℕ) : 1 ≤ (S n).flow.scalar (t n) (x n).val := by
    linarith [hyx n, hRy n, hn0 n]
  have hqQ (n : ℕ) : q n ≤ (S n).flow.scalar (t n) (x n).val := by
    rw [hRx]
    exact le_max_left _ _
  have hQlim : Tendsto (fun n => (S n).flow.scalar (t n) (x n).val) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_)
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    linarith [hyx n, hRy n, hK]
  have hwindow (n : ℕ) : (H n).time (Fin.last (H n).eventCount) ≤
      t n - 1 / (S n).flow.scalar (t n) (x n).val := by
    have h1 : 1 / (S n).flow.scalar (t n) (x n).val ≤ 1 / (S n).flow.scalar (t n) (y n) :=
      one_div_le_one_div_of_le (hRpos n) (hyx n)
    have h2 : 1 / (S n).flow.scalar (t n) (y n) ≤
        ((n : ℝ) + K + 1) / (S n).flow.scalar (t n) (y n) :=
      div_le_div_of_nonneg_right (by linarith [hn0 n]) (hRpos n).le
    linarith [hwin n]
  have hσQ (n : ℕ) : 1 ≤ ρ n * Real.sqrt ((S n).flow.scalar (t n) (x n).val) := by
    have h1 : 1 ≤ ρ n * Real.sqrt ((S n).flow.scalar (t n) (y n)) :=
      le_trans (by linarith [hn0 n]) (hρ n)
    have hρpos : 0 ≤ ρ n := by
      by_contra hneg
      have := mul_nonpos_of_nonpos_of_nonneg (not_le.mp hneg).le (Real.sqrt_nonneg
        ((S n).flow.scalar (t n) (y n)))
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hyx n)) hρpos)
  obtain ⟨B, hB⟩ :=
    RetainedCoreHistory.exists_normalized_scalar_bound_of_bounded_threshold
    H t S hS (fun n => by rw [← hend n]; exact (S n).lt) Ctime Cgrad q hq
    (fun n j y' t' ht hqy' => hderiv n j (Fin.castSucc_lt_last j) y' t' ht hqy')
    (fun n y' t' ht hqy' => hfinal n y' t' ht hqy')
    (fun n y' t' ht hqy' => hgrad n y' t' ht hqy') x hQ hqQ hQlim one_pos hwindow hphi
    (fun n => hpinch n) (fun n => hpinchF n) ρ hκ one_pos hσQ
    (fun n T hT hTs => by
      intro _ tm yy b _ hbρ hball
      exact hnc n T (by rw [hend n]; exact hT) hTs hTs.le tm yy b le_rfl hbρ hball)
    heps (fun n => hW n) (A * Real.sqrt K + 1) (by positivity)
  obtain ⟨n, hn, hnB⟩ := (hB.and (eventually_gt_atTop ⌈B * K⌉₊)).exists
  let z' : ((S n).restrictIncoming le_rfl (S n).lt le_rfl).terminalRegularOpen :=
    ⟨z n, by
      change z n ∈ ((S n).restrictIncoming le_rfl (S n).lt le_rfl).terminalRegularRegion
      rw [(S n).terminalRegularRegion_eq_univ _]
      trivial⟩
  have hsx := Real.sqrt_pos.mpr (zero_lt_one.trans_le (hQ n))
  have hsy := Real.sqrt_pos.mpr (hRpos n)
  have hratio : Real.sqrt ((S n).flow.scalar (t n) (x n).val) ≤
      Real.sqrt K * Real.sqrt ((S n).flow.scalar (t n) (y n)) := by
    rw [← Real.sqrt_mul (zero_le_one.trans hK)]
    exact Real.sqrt_le_sqrt (hxK n)
  have hdist : riemannianEDistOf (scaleMetric ((S n).flow.scalar (t n) (x n).val)
      (zero_lt_one.trans_le (hQ n)) ((S n).endpointTerminalLimitMetric _).metric) (x n) z' <
        ENNReal.ofReal (A * Real.sqrt K + 1) := by
    rw [DifferentialGeometry.edistOf_scale, (S n).riemannianEDistOf_endpointTerminalLimitMetric]
    change ENNReal.ofReal (Real.sqrt ((S n).flow.scalar (t n) (x n).val)) *
      riemannianEDistOf ((S n).flow.metric (t n)) (xc n) (z n) < _
    calc ENNReal.ofReal (Real.sqrt ((S n).flow.scalar (t n) (x n).val)) *
          riemannianEDistOf ((S n).flow.metric (t n)) (xc n) (z n) <
        ENNReal.ofReal (Real.sqrt ((S n).flow.scalar (t n) (x n).val)) *
          ENNReal.ofReal (A / Real.sqrt ((S n).flow.scalar (t n) (y n))) :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hsx).ne' ENNReal.ofReal_ne_top (hxz n)
      _ = ENNReal.ofReal (Real.sqrt ((S n).flow.scalar (t n) (x n).val) *
          (A / Real.sqrt ((S n).flow.scalar (t n) (y n)))) :=
          (ENNReal.ofReal_mul hsx.le).symm
      _ ≤ ENNReal.ofReal (A * Real.sqrt K) := by
          apply ENNReal.ofReal_le_ofReal
          rw [mul_div_assoc', div_le_iff₀ hsy]
          nlinarith [hratio]
      _ < ENNReal.ofReal (A * Real.sqrt K + 1) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  have hle := hn z' hdist
  have hscal : metricScalarAt ((S n).endpointTerminalLimitMetric _).metric z' =
      (S n).flow.scalar (t n) (z n) := RicciRestriction.metricScalarAt_restrictOpen _ _ _
  rw [hscal, div_le_iff₀ (zero_lt_one.trans_le (hQ n))] at hle
  have hceil : B * K ≤ (n : ℝ) := (Nat.le_ceil (B * K)).trans (by exact_mod_cast hnB.le)
  have hbig := hbad n
  have hxKn := hxK n
  have hRyn := hRpos n
  have hn1 := hn0 n
  rcases le_or_gt 0 B with hB0 | hB0
  · have h1 : B * (S n).flow.scalar (t n) (x n).val ≤
        B * (K * (S n).flow.scalar (t n) (y n)) := mul_le_mul_of_nonneg_left hxKn hB0
    have h2 : B * K * (S n).flow.scalar (t n) (y n) ≤ n * (S n).flow.scalar (t n) (y n) :=
      mul_le_mul_of_nonneg_right hceil hRyn.le
    nlinarith
  · have h1 : B * (S n).flow.scalar (t n) (x n).val ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hB0.le (zero_le_one.trans (hQ n))
    nlinarith

def scalarBoundAtDistance {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {δ : ℝ → ℝ} (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ) (κ : ℝ) (Ctime Cgrad : ℝ≥0)
    (phi : ℝ → ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∀ Cq : ℝ,
      ∃ Q Λ : ℝ, 1 ≤ Q ∧ 1 ≤ Λ ∧
      ∀ (H : RetainedCoreHistory.{u})
        (hend : H.time (Fin.last H.eventCount) = H.horizon) {t : ℝ}
        (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) t)
        (hS : S.flow.metric (H.time (Fin.last H.eventCount)) =
          H.initialMetric (Fin.last H.eventCount))
        (y : (H.stage (Fin.last H.eventCount)).Carrier) (q ρ : ℝ),
        0 < q → q ≤ Cq * S.flow.scalar t y → Λ ≤ S.flow.scalar t y →
        H.time (Fin.last H.eventCount) ≤ t - Λ / S.flow.scalar t y →
        (∀ x, q < S.flow.scalar t x →
          ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (S.flow.metric t) Hp.epsilon Hp.C1 Hp.C2 x,
            W.capTubeHasNeckChart Hp.epsilon) →
        H.EventSlabsDerivative Ctime q (Fin.last H.eventCount) →
        (S.restrictIncoming le_rfl S.lt le_rfl).DerivativeBoundBefore Ctime q t →
        (S.restrictIncoming le_rfl S.lt le_rfl).GradientBoundBefore Cgrad q t →
        H.EventSlabsPinched phi →
        Perelman.PhiAlmostNonnegative (S.restrictIncoming le_rfl S.lt le_rfl).flow
          (Ico (H.time (Fin.last H.eventCount)) t) phi →
        H.TerminalNoncollapsedBefore hend (S.restrictIncoming le_rfl S.lt le_rfl) hS κ ρ t →
        Λ ≤ ρ * Real.sqrt (S.flow.scalar t y) →
        ∀ z ∈ riemannianBallOf (S.flow.metric t) y (A / Real.sqrt (S.flow.scalar t y)),
          S.flow.scalar t z ≤ Q * S.flow.scalar t y

theorem scalar_bound_at_distance_of_explicit_cone_tolerance {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (hP4 : hasExplicitConeToleranceBound Hp) (κ : ℝ) (hκ : 0 < κ) (Ctime Cgrad : ℝ≥0) {phi : ℝ → ℝ}
    (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) :
    scalarBoundAtDistance Hp κ Ctime Cgrad phi :=
  exists_scalar_bound_at_distance_explicit.{u} κ Hp.C1 Hp.C2 hκ Ctime Cgrad hphi
    Hp.epsilon hP4

end DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry.Geometry.Comparison

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem scalar_bound_at_distance_of_local_volume_test_for_profile {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (hP4 : hasExplicitConeToleranceBound Hp) (κ : ℝ) (hκ : 0 < κ) (Ctime Cgrad : ℝ≥0) {phi : ℝ → ℝ}
    (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) :
    ∀ A : ℝ, 0 < A → ∀ Cq : ℝ,
      ∃ Q Λ : ℝ, 1 ≤ Q ∧ 1 ≤ Λ ∧
      ∀ (H : RetainedCoreHistory.{u})
        (_ : H.time (Fin.last H.eventCount) = H.horizon) {t : ℝ}
        (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) t)
        (_ : S.flow.metric (H.time (Fin.last H.eventCount)) =
          H.initialMetric (Fin.last H.eventCount))
        (y : (H.stage (Fin.last H.eventCount)).Carrier) (q ρ : ℝ),
        0 < q → q ≤ Cq * S.flow.scalar t y → Λ ≤ S.flow.scalar t y →
        H.time (Fin.last H.eventCount) ≤ t - Λ / S.flow.scalar t y →
        (∀ x, q < S.flow.scalar t x →
          ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (S.flow.metric t) Hp.epsilon Hp.C1 Hp.C2 x,
            W.capTubeHasNeckChart Hp.epsilon) →
        H.EventSlabsDerivative Ctime q (Fin.last H.eventCount) →
        (S.restrictIncoming le_rfl S.lt le_rfl).DerivativeBoundBefore Ctime q t →
        (S.restrictIncoming le_rfl S.lt le_rfl).GradientBoundBefore Cgrad q t →
        H.EventSlabsPinched phi →
        Perelman.PhiAlmostNonnegative (S.restrictIncoming le_rfl S.lt le_rfl).flow
          (Ico (H.time (Fin.last H.eventCount)) t) phi →
        (∀ z : (H.stage (Fin.last H.eventCount)).Carrier,
          riemannianEDistOf (S.flow.metric t) y z < ENNReal.ofReal ρ →
          ∀ b : ℝ, 0 < b → b ≤ ρ →
            ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage (Fin.last H.eventCount)).Carrier
                (S.flow.metric t) (riemannianBallOf (S.flow.metric t) z b)) →
        Λ ≤ ρ * Real.sqrt (S.flow.scalar t y) →
        ∀ z ∈ riemannianBallOf (S.flow.metric t) y (A / Real.sqrt (S.flow.scalar t y)),
          S.flow.scalar t z ≤ Q * S.flow.scalar t y :=
  scalar_bound_at_distance_of_local_volume_test.{u} κ Hp.C1 Hp.C2 hκ Ctime Cgrad hphi Hp.epsilon hP4

theorem scalar_bound_of_local_volume_test (w : ℝ) (hw : 0 < w) (C1 C2 : ℝ)
    (Ctime Cgrad : ℝ≥0) {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) :
    ∀ ε : ℝ, ε ≤ Surgery.Topology.coneAccuracy → ∀ A : ℝ, 0 < A → ∀ Cq : ℝ,
      ∃ Q Λ : ℝ, 1 ≤ Q ∧ 1 ≤ Λ ∧
      ∀ (H : RetainedCoreHistory.{u})
        (_ : H.time (Fin.last H.eventCount) = H.horizon) {t : ℝ}
        (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) t)
        (_ : S.flow.metric (H.time (Fin.last H.eventCount)) =
          H.initialMetric (Fin.last H.eventCount))
        (p y : (H.stage (Fin.last H.eventCount)).Carrier) (r q : ℝ), 0 < r →
        (∀ x ∈ riemannianBallOf (S.flow.metric t) p r,
          SectionalBoundedBelowAt (S.flow.metric t) x (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage (Fin.last H.eventCount)).Carrier
            (S.flow.metric t) (riemannianBallOf (S.flow.metric t) p r) →
        y ∈ riemannianBallOf (S.flow.metric t) p (r / 8) →
        0 < q → q ≤ Cq * S.flow.scalar t y → Λ ≤ S.flow.scalar t y →
        H.time (Fin.last H.eventCount) ≤ t - Λ / S.flow.scalar t y →
        (∀ x, q < S.flow.scalar t x →
          ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (S.flow.metric t) ε C1 C2 x,
            W.capTubeHasNeckChart ε) →
        H.EventSlabsDerivative Ctime q (Fin.last H.eventCount) →
        (S.restrictIncoming le_rfl S.lt le_rfl).DerivativeBoundBefore Ctime q t →
        (S.restrictIncoming le_rfl S.lt le_rfl).GradientBoundBefore Cgrad q t →
        H.EventSlabsPinched phi →
        Perelman.PhiAlmostNonnegative (S.restrictIncoming le_rfl S.lt le_rfl).flow
          (Ico (H.time (Fin.last H.eventCount)) t) phi →
        Λ ≤ r / 8 * Real.sqrt (S.flow.scalar t y) →
        ∀ z ∈ riemannianBallOf (S.flow.metric t) y (A / Real.sqrt (S.flow.scalar t y)),
          S.flow.scalar t z ≤ Q * S.flow.scalar t y := by
  obtain ⟨κ, hκ, hvolκ⟩ := exists_local_ball_volume_lower_bound_of_volume_test.{u} w hw
  intro ε hε A hA Cq
  obtain ⟨Q, Λ, hQ, hΛ, hker⟩ :=
    scalar_bound_at_distance_of_local_volume_test.{u} κ C1 C2 hκ Ctime Cgrad hphi ε hε A hA Cq
  refine ⟨Q, Λ, hQ, hΛ, ?_⟩
  intro H hend t S hS p y r q hr hsec hvol hy hq hqy hΛy hwin hW hderiv hfinal hgrad hpinch
    hpinchF hρ
  exact hker H hend S hS y q (r / 8) hq hqy hΛy hwin hW hderiv hfinal hgrad hpinch hpinchF
    (hvolκ (H.stage (Fin.last H.eventCount)).Carrier (S.flow.metric t) p r hr hsec hvol y hy)
    hρ

end DifferentialGeometry.RicciFlow.LongTime

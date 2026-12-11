module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BoundedCurvatureAtDistance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BoundedCurvatureAtDistanceBoundedThreshold
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreHistoryExtendAt
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegion

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature.RicciRestriction DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal ENNReal
open DifferentialGeometry.Geometry.Metric (exists_riemannianEDistOf_lt_of_mem_Icc)

namespace DifferentialGeometry.RicciFlow.Surgery.Topology


universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

def coneAccuracy : ℝ :=
  min (Geometry.Neck.neckModelTolerance (1 / 4000000 / 26000)) (1 / 4000000 / 26000 / 64) / (13000 * 13000)

theorem coneAccuracy_pos : 0 < coneAccuracy := by
  have hmin : 0 < min (Geometry.Neck.neckModelTolerance (1 / 4000000 / 26000)) (1 / 4000000 / 26000 / 64) :=
    lt_min (Geometry.Neck.neckModelTolerance_pos (by norm_num)) (by norm_num)
  unfold coneAccuracy
  positivity

theorem RetainedCoreHistory.exists_scalar_bound_at_distance_of_slab_window_of_le_coneAccuracy
    {ε : ℝ} (hεle : ε ≤ coneAccuracy) (κ C1 C2 : ℝ) (hκ : 0 < κ) (Ctime Cgrad : ℝ≥0)
    {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) :
    ∀ A : ℝ, 0 < A →
      ∃ Q Λ : ℝ, 1 ≤ Q ∧ 1 ≤ Λ ∧
      ∀ (H : RetainedCoreHistory.{u})
        (hend : H.time (Fin.last H.eventCount) = H.horizon) {t : ℝ}
        (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) t)
        (hS : S.flow.metric (H.time (Fin.last H.eventCount)) =
          H.initialMetric (Fin.last H.eventCount))
        (y : (H.stage (Fin.last H.eventCount)).Carrier) (q ρ : ℝ),
        1 ≤ q → Λ * q < S.flow.scalar t y →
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
  intro A hA
  have heps : 13000 * (13000 * ε) ≤
      min (Geometry.Neck.neckModelTolerance (1 / 4000000 / 26000)) (1 / 4000000 / 26000 / 64) := by
    unfold coneAccuracy at hεle
    have h := (le_div_iff₀ (by norm_num : (0 : ℝ) < 13000 * 13000)).mp hεle
    linarith
  by_contra hcon
  push Not at hcon
  choose H hend t S hS y q ρ hq1 hΛq hwin hW hderiv hfinal hgrad hpinch hpinchF hnc hρ z hz
    hbad using fun n : ℕ => hcon ((n : ℝ) + 1) ((n : ℝ) + 1)
      (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have hn0 (n : ℕ) : (0 : ℝ) ≤ n := n.cast_nonneg
  have hR (n : ℕ) : (n : ℝ) + 1 < (S n).flow.scalar (t n) (y n) := by
    have h := hΛq n
    nlinarith [hq1 n, hn0 n]
  have hRpos (n : ℕ) : 0 < (S n).flow.scalar (t n) (y n) := by linarith [hR n, hn0 n]
  let x : ∀ n, ((S n).restrictIncoming le_rfl (S n).lt le_rfl).terminalRegularOpen := fun n =>
    ⟨y n, by
      change y n ∈ ((S n).restrictIncoming le_rfl (S n).lt le_rfl).terminalRegularRegion
      rw [(S n).terminalRegularRegion_eq_univ _]
      trivial⟩
  have hQ (n : ℕ) : 1 ≤ (S n).flow.scalar (t n) (x n).val := by
    change 1 ≤ (S n).flow.scalar (t n) (y n)
    linarith [hR n, hn0 n]
  have hqQ (n : ℕ) : q n ≤ (S n).flow.scalar (t n) (x n).val := by
    change q n ≤ (S n).flow.scalar (t n) (y n)
    nlinarith [hΛq n, hq1 n, hn0 n]
  have hQlim : Tendsto (fun n => (S n).flow.scalar (t n) (x n).val) atTop atTop :=
    tendsto_atTop_mono (fun n => (hR n).le)
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hqlim : Tendsto (fun n => q n / (S n).flow.scalar (t n) (x n).val) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    refine squeeze_zero (fun n => div_nonneg (by linarith [hq1 n]) (hRpos n).le) (fun n => ?_) hlim
    change q n / (S n).flow.scalar (t n) (y n) ≤ 1 / ((n : ℝ) + 1)
    rw [div_le_div_iff₀ (hRpos n) (by linarith [hn0 n])]
    nlinarith [hΛq n]
  have hwindow (n : ℕ) : (H n).time (Fin.last (H n).eventCount) ≤
      t n - 1 / (S n).flow.scalar (t n) (x n).val := by
    change (H n).time (Fin.last (H n).eventCount) ≤ t n - 1 / (S n).flow.scalar (t n) (y n)
    have h := hwin n
    have hdiv : 1 / (S n).flow.scalar (t n) (y n) ≤
        ((n : ℝ) + 1) / (S n).flow.scalar (t n) (y n) :=
      div_le_div_of_nonneg_right (by linarith [hn0 n]) (hRpos n).le
    linarith
  have hσQ (n : ℕ) : 1 ≤ ρ n * Real.sqrt ((S n).flow.scalar (t n) (x n).val) :=
    le_trans (by linarith [hn0 n]) (hρ n)
  obtain ⟨B, hB⟩ := Topology.RetainedCoreHistory.exists_normalized_scalar_bound_of_slab_window
    H t S hS (fun n => by rw [← hend n]; exact (S n).lt) Ctime Cgrad q
    (fun n => by linarith [hq1 n]) (fun n j y' t' ht hqy => hderiv n j (Fin.castSucc_lt_last j)
      y' t' ht hqy) (fun n y' t' ht hqy => hfinal n y' t' ht hqy)
    (fun n y' t' ht hqy => hgrad n y' t' ht hqy) x hQ hqQ hQlim hqlim one_pos hwindow hphi
    (fun n => hpinch n) (fun n => hpinchF n) ρ hκ one_pos hσQ
    (fun n T hT hTs => by
      intro _ tm yy b _ hbρ hball
      exact hnc n T (by rw [hend n]; exact hT) hTs hTs.le tm yy b le_rfl hbρ hball)
    heps (fun n => hW n) (A + 1) (by linarith)
  obtain ⟨n, hn, hnB⟩ := (hB.and (eventually_gt_atTop ⌈B⌉₊)).exists
  let z' : ((S n).restrictIncoming le_rfl (S n).lt le_rfl).terminalRegularOpen :=
    ⟨z n, by
      change z n ∈ ((S n).restrictIncoming le_rfl (S n).lt le_rfl).terminalRegularRegion
      rw [(S n).terminalRegularRegion_eq_univ _]
      trivial⟩
  have hsq := Real.sqrt_pos.mpr (hRpos n)
  have hdist : riemannianEDistOf (scaleMetric ((S n).flow.scalar (t n) (x n).val)
      (zero_lt_one.trans_le (hQ n)) ((S n).endpointTerminalLimitMetric _).metric) (x n) z' <
        ENNReal.ofReal (A + 1) := by
    rw [DifferentialGeometry.edistOf_scale, (S n).riemannianEDistOf_endpointTerminalLimitMetric]
    change ENNReal.ofReal (Real.sqrt ((S n).flow.scalar (t n) (y n))) *
      riemannianEDistOf ((S n).flow.metric (t n)) (y n) (z n) < _
    calc ENNReal.ofReal (Real.sqrt ((S n).flow.scalar (t n) (y n))) *
          riemannianEDistOf ((S n).flow.metric (t n)) (y n) (z n) <
        ENNReal.ofReal (Real.sqrt ((S n).flow.scalar (t n) (y n))) *
          ENNReal.ofReal (A / Real.sqrt ((S n).flow.scalar (t n) (y n))) :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hsq).ne' ENNReal.ofReal_ne_top (hz n)
      _ = ENNReal.ofReal A := by
          rw [← ENNReal.ofReal_mul hsq.le]
          congr 1
          field_simp
      _ < ENNReal.ofReal (A + 1) := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  have hle := hn z' hdist
  have hscal : metricScalarAt ((S n).endpointTerminalLimitMetric _).metric z' =
      (S n).flow.scalar (t n) (z n) := metricScalarAt_restrictOpen _ _ _
  rw [hscal] at hle
  change (S n).flow.scalar (t n) (z n) / (S n).flow.scalar (t n) (y n) ≤ B at hle
  have hbig := (le_div_iff₀ (hRpos n)).mpr (hbad n).le
  have hceil : B ≤ (n : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast hnB.le)
  linarith

theorem RetainedCoreHistory.exists_scalar_bound_at_distance_of_bounded_threshold_of_le_coneAccuracy
    {ε : ℝ} (hεle : ε ≤ coneAccuracy) (κ C1 C2 : ℝ) (hκ : 0 < κ) (Ctime Cgrad : ℝ≥0)
    {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) :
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
  intro A hA Cq
  have heps : 13000 * (13000 * ε) ≤
      min (Geometry.Neck.neckModelTolerance (1 / 4000000 / 26000)) (1 / 4000000 / 26000 / 64) := by
    unfold coneAccuracy at hεle
    have h := (le_div_iff₀ (by norm_num : (0 : ℝ) < 13000 * 13000)).mp hεle
    linarith only [h]
  let K := max Cq 1
  have hK : 1 ≤ K := le_max_right _ _
  by_contra hcon
  push Not at hcon
  have hn0 (n : ℕ) : (0 : ℝ) ≤ n := n.cast_nonneg
  choose H hend t S hS y q ρ hq hqy hΛ hwin hW hderiv hfinal hgrad hpinch hpinchF hnc hρ z hz
    hbad using fun n : ℕ => hcon ((n : ℝ) + K + 1) ((n : ℝ) + K + 1)
      (by linarith only [hn0 n, hK]) (by linarith only [hn0 n, hK])
  have hRy (n : ℕ) : (n : ℝ) + K + 1 ≤ (S n).flow.scalar (t n) (y n) := hΛ n
  have hRpos (n : ℕ) : 0 < (S n).flow.scalar (t n) (y n) := by
    linarith only [hRy n, hn0 n, hK]
  have hqK (n : ℕ) : q n ≤ K * (S n).flow.scalar (t n) (y n) :=
    (hqy n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hRpos n).le)
  have hcmem (n : ℕ) : max (q n) ((S n).flow.scalar (t n) (y n)) ∈
      Icc ((S n).flow.scalar (t n) (y n)) ((S n).flow.scalar (t n) (z n)) := by
    have hfactor : K ≤ (n : ℝ) + K + 1 := by linarith only [hn0 n]
    have hKy : K * (S n).flow.scalar (t n) (y n) < (S n).flow.scalar (t n) (z n) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hfactor (hRpos n).le) (hbad n)
    refine ⟨le_max_right _ _, max_le ?_ ?_⟩
    · exact (hqK n).trans hKy.le
    · exact (le_mul_of_one_le_left (hRpos n).le hK).trans hKy.le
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
    linarith only [hyx n, hRy n, hn0 n, hK]
  have hqQ (n : ℕ) : q n ≤ (S n).flow.scalar (t n) (x n).val := by
    rw [hRx]
    exact le_max_left _ _
  have hQlim : Tendsto (fun n => (S n).flow.scalar (t n) (x n).val) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_)
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    linarith only [hyx n, hRy n, hK]
  have hwindow (n : ℕ) : (H n).time (Fin.last (H n).eventCount) ≤
      t n - 1 / (S n).flow.scalar (t n) (x n).val := by
    have h1 : 1 / (S n).flow.scalar (t n) (x n).val ≤ 1 / (S n).flow.scalar (t n) (y n) :=
      one_div_le_one_div_of_le (hRpos n) (hyx n)
    have h2 : 1 / (S n).flow.scalar (t n) (y n) ≤
        ((n : ℝ) + K + 1) / (S n).flow.scalar (t n) (y n) :=
      div_le_div_of_nonneg_right (by linarith only [hn0 n, hK]) (hRpos n).le
    linarith only [hwin n, h1, h2]
  have hσQ (n : ℕ) : 1 ≤ ρ n * Real.sqrt ((S n).flow.scalar (t n) (x n).val) := by
    have h1 : 1 ≤ ρ n * Real.sqrt ((S n).flow.scalar (t n) (y n)) :=
      le_trans (by linarith only [hn0 n, hK]) (hρ n)
    have hρpos : 0 ≤ ρ n := by
      by_contra hneg
      have := mul_nonpos_of_nonpos_of_nonneg (not_le.mp hneg).le (Real.sqrt_nonneg
        ((S n).flow.scalar (t n) (y n)))
      linarith only [h1, this]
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
          calc
            _ ≤ (Real.sqrt K * Real.sqrt ((S n).flow.scalar (t n) (y n))) * A :=
              mul_le_mul_of_nonneg_right hratio hA.le
            _ = _ := by ring
      _ < ENNReal.ofReal (A * Real.sqrt K + 1) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [])
  have hle := hn z' hdist
  have hscal : metricScalarAt ((S n).endpointTerminalLimitMetric _).metric z' =
      (S n).flow.scalar (t n) (z n) := metricScalarAt_restrictOpen _ _ _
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
    have h3 : (S n).flow.scalar (t n) (z n) ≤ n * (S n).flow.scalar (t n) (y n) :=
      hle.trans (h1.trans (by simpa only [mul_assoc] using h2))
    have h4 : (n : ℝ) < (n : ℝ) + K + 1 := by linarith only [hK]
    exact (not_lt_of_ge h3) ((mul_lt_mul_of_pos_right h4 hRyn).trans hbig)
  · have h1 : B * (S n).flow.scalar (t n) (x n).val ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hB0.le (zero_le_one.trans (hQ n))
    have h2 : 0 < (S n).flow.scalar (t n) (z n) :=
      (mul_pos (by linarith only [hn1, hK]) hRyn).trans hbig
    exact (not_lt_of_ge (hle.trans h1)) h2

end DifferentialGeometry.RicciFlow.Surgery.Topology

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)
open scoped NNReal
open DifferentialGeometry.Geometry.Metric (exists_riemannianEDistOf_lt_of_mem_Icc)

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace RetainedCoreHistory

theorem exists_scalar_bounds_at_distance_of_slab_window_of_le_coneAccuracy
    {ε : ℝ} (hεle : ε ≤ coneAccuracy) (κ C1 C2 : ℝ) (hκ : 0 < κ) (Ctime Cgrad : ℝ≥0)
    {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) :
    ∀ A : ℝ, 0 < A →
      ∃ Q Λ : ℝ, 1 ≤ Q ∧ 1 ≤ Λ ∧
      ∀ (H : RetainedCoreHistory.{u})
        (hend : H.time (Fin.last H.eventCount) = H.horizon) {t : ℝ}
        (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) t)
        (hS : S.flow.metric (H.time (Fin.last H.eventCount)) =
          H.initialMetric (Fin.last H.eventCount))
        (y : (H.stage (Fin.last H.eventCount)).Carrier) (q ρ : ℝ),
        1 ≤ q → Λ * q < S.flow.scalar t y →
        H.time (Fin.last H.eventCount) ≤ t - Λ / S.flow.scalar t y →
        (∀ x, q < S.flow.scalar t x →
          ∃ W : SpatialCanonicalWitness (S.flow.metric t) ε C1 C2 x,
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
          Q⁻¹ * S.flow.scalar t y ≤ S.flow.scalar t z ∧
            S.flow.scalar t z ≤ Q * S.flow.scalar t y := by
  intro A hA
  obtain ⟨Q₁, Λ₁, hQ₁, hΛ₁, hcone⟩ :=
    exists_scalar_bound_at_distance_of_slab_window_of_le_coneAccuracy hεle κ C1 C2 hκ
      Ctime Cgrad hphi A hA
  refine ⟨2 * Q₁, 2 * Q₁ * Λ₁, by linarith only [hQ₁],
    by nlinarith only [hQ₁, hΛ₁], ?_⟩
  intro H hend t S hS y q ρ hq1 hΛq hwin hW hderiv hfinal hgrad hpinch hpinchF hnc hρ z hz
  have hQ0 : 0 < 2 * Q₁ := by linarith only [hQ₁]
  have hΛ0 : 0 < Λ₁ := lt_of_lt_of_le zero_lt_one hΛ₁
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hRy : 0 < S.flow.scalar t y :=
    (mul_pos (mul_pos hQ0 hΛ0) hq0).trans hΛq
  have hΛle : Λ₁ ≤ 2 * Q₁ * Λ₁ := by nlinarith only [hQ₁, hΛ₁]
  have hup := hcone H hend S hS y q ρ hq1
    ((mul_le_mul_of_nonneg_right hΛle hq0.le).trans_lt hΛq)
    (hwin.trans (sub_le_sub_left (div_le_div_of_nonneg_right hΛle hRy.le) _)) hW hderiv hfinal
    hgrad hpinch hpinchF hnc (hΛle.trans hρ) z hz
  refine ⟨?_, hup.trans (by nlinarith only [hQ₁, hRy])⟩
  by_contra hlow
  rw [not_le] at hlow
  set c := (2 * Q₁)⁻¹ * S.flow.scalar t y with hcdef
  have hc0 : 0 < c := by positivity
  have hcle : c ≤ S.flow.scalar t y := by
    rw [hcdef]
    have hinv : (2 * Q₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hQ₁])
    exact (mul_le_mul_of_nonneg_right hinv hRy.le).trans_eq (one_mul _)
  have hcont : Continuous (S.flow.scalar t) :=
    (metricScalar_smooth (S.flow.metric t)).continuous
  have hzy : riemannianEDistOf (S.flow.metric t) z y <
      ENNReal.ofReal (A / Real.sqrt (S.flow.scalar t y)) := by
    rw [riemannianEDistOf_comm]
    exact hz
  obtain ⟨w, hw, hwy⟩ := exists_riemannianEDistOf_lt_of_mem_Icc (S.flow.metric t)
    hcont hzy ⟨hlow.le, hcle⟩
  have hρ0 : 0 < ρ := by
    by_contra hρn
    have hnonpos := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hρn)
      (Real.sqrt_nonneg (S.flow.scalar t y))
    exact (not_le_of_gt (mul_pos hQ0 hΛ0)) (hρ.trans hnonpos)
  have hsq : Real.sqrt (S.flow.scalar t y) / (2 * Q₁) ≤ Real.sqrt c := by
    rw [← Real.sqrt_sq hQ0.le, ← Real.sqrt_div' _ (sq_nonneg _)]
    · apply Real.sqrt_le_sqrt
      rw [hcdef, div_le_iff₀ (by positivity)]
      have : (2 * Q₁)⁻¹ * (2 * Q₁) ^ 2 = 2 * Q₁ := by field_simp
      nlinarith only [hQ₁, hRy, this]
  have hΛw : Λ₁ ≤ ρ * Real.sqrt (S.flow.scalar t w) := by
    rw [hw]
    calc Λ₁ = 2 * Q₁ * Λ₁ / (2 * Q₁) := by field_simp
      _ ≤ ρ * Real.sqrt (S.flow.scalar t y) / (2 * Q₁) :=
          div_le_div_of_nonneg_right hρ hQ0.le
      _ = ρ * (Real.sqrt (S.flow.scalar t y) / (2 * Q₁)) := by ring
      _ ≤ ρ * Real.sqrt c := mul_le_mul_of_nonneg_left hsq hρ0.le
  have hqw : Λ₁ * q < S.flow.scalar t w := by
    rw [hw, hcdef, lt_inv_mul_iff₀ hQ0]
    nlinarith only [hΛq]
  have hwinw : H.time (Fin.last H.eventCount) ≤ t - Λ₁ / S.flow.scalar t w := by
    rw [hw, hcdef]
    have : Λ₁ / ((2 * Q₁)⁻¹ * S.flow.scalar t y) = 2 * Q₁ * Λ₁ / S.flow.scalar t y := by
      field_simp
    rw [this]
    exact hwin
  have hyw : y ∈ riemannianBallOf (S.flow.metric t) w
      (A / Real.sqrt (S.flow.scalar t w)) := by
    change riemannianEDistOf (S.flow.metric t) w y < _
    rw [hw]
    refine hwy.trans_le (ENNReal.ofReal_le_ofReal ?_)
    exact div_le_div_of_nonneg_left hA.le (Real.sqrt_pos.mpr hc0) (Real.sqrt_le_sqrt hcle)
  have hback := hcone H hend S hS w q ρ hq1 hqw hwinw hW hderiv hfinal hgrad hpinch hpinchF
    hnc hΛw y hyw
  rw [hw, hcdef] at hback
  have : Q₁ * ((2 * Q₁)⁻¹ * S.flow.scalar t y) = S.flow.scalar t y / 2 := by
    field_simp
  linarith only [hback, this, hRy]

theorem eventually_scalar_bounds_at_distance_extendAt_of_le_coneAccuracy
    {ε : ℝ} (hεle : ε ≤ coneAccuracy) {κ C1 C2 ρ qcan : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    {Ctime Cgrad : ℝ≥0} {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi)
    (H Hext : ℕ → RetainedCoreHistory.{u})
    (hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon) {s τ : ℕ → ℝ}
    (G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n))
    (hG : ∀ n, (G n).flow.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount))
    (hat : ∀ n, (H n).time (Fin.last (H n).eventCount) < τ n) (hτs : ∀ n, τ n < s n)
    (hext : ∀ n, Hext n = (H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n))
    (t : ∀ n, Icc (0 : ℝ) (Hext n).toHistory.horizon) (ht : ∀ n, (t n : ℝ) = τ n)
    (y : ∀ n, ((Hext n).toHistory.stageAt (t n)).Carrier) (R : ℕ → ℝ)
    (hscal : ∀ n, metricScalarAt
      ((Hext n).toHistory.stageMetric ((Hext n).toHistory.activeStage (t n)) (t n)) (y n) = R n)
    (hRlim : Tendsto R atTop atTop)
    (hage : Tendsto (fun n => R n * (τ n - (H n).time (Fin.last (H n).eventCount))) atTop atTop)
    (hwit : ∀ n, (G n).SpatiallyCanonicalBefore ε C1 C2 qcan (s n))
    (hderiv : ∀ n, (H n).EventSlabsDerivative Ctime qcan (Fin.last (H n).eventCount))
    (hderivG : ∀ n, (G n).DerivativeBoundBefore Ctime qcan (s n))
    (hgradG : ∀ n, (G n).GradientBoundBefore Cgrad qcan (s n))
    (hpinch : ∀ n, (H n).EventSlabsPinched phi)
    (hpinchG : ∀ n, Perelman.PhiAlmostNonnegative (G n).flow
      (Ico ((H n).time (Fin.last (H n).eventCount)) (s n)) phi)
    (hncG : ∀ n, (H n).TerminalNoncollapsedBefore (hend n) (G n) (hG n) κ ρ (τ n)) :
    ∀ A : ℝ, 0 < A → ∃ Qlow Qup : ℝ, 0 < Qlow ∧ ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf
          ((Hext n).toHistory.stageMetric ((Hext n).toHistory.activeStage (t n)) (t n)) (y n)
          (A / Real.sqrt (R n)),
        Qlow * R n ≤ metricScalarAt
            ((Hext n).toHistory.stageMetric ((Hext n).toHistory.activeStage (t n)) (t n)) x ∧
          metricScalarAt
            ((Hext n).toHistory.stageMetric ((Hext n).toHistory.activeStage (t n)) (t n)) x ≤
              Qup * R n := by
  intro A hA
  obtain ⟨Q, Λ, hQ1, hΛ1, hcone⟩ :=
    exists_scalar_bounds_at_distance_of_slab_window_of_le_coneAccuracy hεle κ C1 C2 hκ
      Ctime Cgrad hphi A hA
  refine ⟨Q⁻¹, Q, by positivity, ?_⟩
  obtain rfl : Hext = fun n => (H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n) :=
    funext hext
  have hsqrt : Tendsto (fun n => Real.sqrt (R n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hRlim
  filter_upwards [hRlim.eventually_gt_atTop (Λ * max qcan 1), hage.eventually_ge_atTop Λ,
    hsqrt.eventually_ge_atTop (Λ / ρ)] with n hn1 hn2 hn3
  have hk : ((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage (t n) =
      Fin.last (H n).eventCount :=
    (H n).activeStage_extendHorizon_eq_last _ _ _ (t n) (by rw [ht n]; exact (hat n).le)
  have hsc := hscal n
  revert hsc
  generalize y n = y0
  dsimp only [EventData.ObservedHistory.stageAt] at y0 ⊢
  revert y0
  generalize ((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage (t n) =
    k at hk ⊢
  subst hk
  have hm : ((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
      (Fin.last (H n).eventCount) (t n) = (G n).flow.metric (t n) :=
    (H n).stageMetric_extendHorizon_last _ _ _ (hat n) (t n)
  rw [hm, ht n]
  intro y0 hy0
  rw [← hy0]
  have hR0 : 0 < R n := lt_of_le_of_lt (by positivity) hn1
  have hq1 : (1 : ℝ) ≤ max qcan 1 := le_max_right _ _
  have hy0' : ((G n).closedPrefix (τ n) (hat n) (hτs n)).flow.scalar (τ n) y0 = R n := hy0
  exact hcone (H n) (hend n) ((G n).closedPrefix (τ n) (hat n) (hτs n)) (hG n) y0
    (max qcan 1) ρ hq1 (by rw [hy0']; exact hn1)
    (by
      rw [hy0', le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hR0]
      linarith)
    (fun x hx => hwit n x (τ n) ⟨hat n, hτs n⟩ ((le_max_left _ _).trans_lt hx))
    (fun j hj x v hv hx => hderiv n j hj x v hv ((le_max_left _ _).trans_lt hx))
    (fun x v hv hx => hderivG n x v ⟨hv.1, hv.2.trans (hτs n)⟩ ((le_max_left _ _).trans_lt hx))
    (fun x v hv hx => hgradG n x v ⟨hv.1, hv.2.trans (hτs n)⟩ ((le_max_left _ _).trans_lt hx))
    (hpinch n) (fun v hv x => hpinchG n v ⟨hv.1, hv.2.trans (hτs n)⟩ x)
    (fun T hT hTs hTτ => hncG n T hT (hTs.trans (hτs n)) hTτ)
    (by
      rw [hy0']
      have := (div_le_iff₀' hρ).mp hn3
      linarith)

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
end

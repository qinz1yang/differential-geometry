module

public import Mathlib.Topology.MetricSpace.Equicontinuity
public import DifferentialGeometry.Analysis.Real.SqrtDifference
public import DifferentialGeometry.Analysis.Real.TimeRatio
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.LocalDistanceBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientReducedLengthTimeRatio
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSqrtLipschitz
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointReducedLengthBounds

@[expose] public section

noncomputable section

section AncientReducedLengthSpatialDifference

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations CanonicalNeighborhood

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem abs_redLength_sub_le_of_ancient
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p x y : F.M) {tau U : ℝ} (htau : 0 < tau)
    (hx : redLength F.S 0 p x tau ≤ U) (hy : redLength F.S 0 p y tau ≤ U) :
    |redLength F.S 0 p x tau - redLength F.S 0 p y tau| ≤
      (Real.sqrt 3 / Real.sqrt tau * Real.sqrt U) *
        (riemannianEDistOf (F.S.metric (-tau)) x y).toReal := by
  let _ : NeZero (Module.finrank ℝ E) := by
    obtain ⟨t, _ht, z, hz⟩ := hF.notFlat
    exact ⟨DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.finrank_ne_zero_of_normSq0S_ne_zero
      (F.S.metric t) z (by norm_num : 0 < 4) _ hz⟩
  have hnonneg (z : F.M) : 0 ≤ redLength F.S 0 p z tau := by
    obtain ⟨C, hC⟩ := hF.globalScalarBound
    apply div_nonneg _ (by positivity)
    apply lCost_nonneg_of_scalar_nonneg F.S 0 htau.le
    intro s hs w
    simpa only [zero_sub] using (hC (-s) (by
      rw [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier]
      exact neg_nonpos.mpr hs.1) w).1
  have hcont := continuous_redLength_of_ancient F hF p htau
  have hmin := fun z ↦ exists_lRegularized_minimizer_of_ancient F hF p z htau
  have hxy := sqrt_redLength_sub_le_distance_of_continuous_and_minimizers
    F hF p x y htau hcont hmin
  have hyx := sqrt_redLength_sub_le_distance_of_continuous_and_minimizers
    F hF p y x htau hcont hmin
  rw [riemannianEDistOf_comm (F.S.metric (-tau)) y x] at hyx
  have hdiff :
      |Real.sqrt (redLength F.S 0 p x tau) - Real.sqrt (redLength F.S 0 p y tau)| ≤
        Real.sqrt 3 / (2 * Real.sqrt tau) *
          (riemannianEDistOf (F.S.metric (-tau)) x y).toReal := by
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hU : 0 ≤ U := (hnonneg x).trans hx
  have hmain :=
    DifferentialGeometry.Analysis.Real.abs_sub_le_two_mul_sqrt_mul_of_abs_sqrt_sub_le
      (x := redLength F.S 0 p x tau) (y := redLength F.S 0 p y tau)
      (U := U)
      (C := Real.sqrt 3 / (2 * Real.sqrt tau) *
        (riemannianEDistOf (F.S.metric (-tau)) x y).toReal)
      (hnonneg x) (hnonneg y) hU hx hy hdiff
  calc
    |redLength F.S 0 p x tau - redLength F.S 0 p y tau| ≤
        2 * Real.sqrt U *
          (Real.sqrt 3 / (2 * Real.sqrt tau) *
            (riemannianEDistOf (F.S.metric (-tau)) x y).toReal) := hmain
    _ = (Real.sqrt 3 / Real.sqrt tau * Real.sqrt U) *
        (riemannianEDistOf (F.S.metric (-tau)) x y).toReal := by ring

theorem abs_redLength_sub_le_of_time_lower_bound
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p x y : F.M) {a tau U D : ℝ} (ha : 0 < a) (hat : a ≤ tau)
    (hx : redLength F.S 0 p x tau ≤ U) (hy : redLength F.S 0 p y tau ≤ U)
    (hdist : (riemannianEDistOf (F.S.metric (-tau)) x y).toReal ≤ D) :
    |redLength F.S 0 p x tau - redLength F.S 0 p y tau| ≤
      (Real.sqrt 3 / Real.sqrt a * Real.sqrt U) * D := by
  have hcoefficient : Real.sqrt 3 / Real.sqrt tau ≤ Real.sqrt 3 / Real.sqrt a :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr ha)
      (Real.sqrt_le_sqrt hat)
  calc
    |redLength F.S 0 p x tau - redLength F.S 0 p y tau| ≤
        (Real.sqrt 3 / Real.sqrt tau * Real.sqrt U) *
          (riemannianEDistOf (F.S.metric (-tau)) x y).toReal :=
      abs_redLength_sub_le_of_ancient F hF p x y (ha.trans_le hat) hx hy
    _ ≤ (Real.sqrt 3 / Real.sqrt a * Real.sqrt U) *
          (riemannianEDistOf (F.S.metric (-tau)) x y).toReal :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoefficient (Real.sqrt_nonneg _)) ENNReal.toReal_nonneg
    _ ≤ _ := mul_le_mul_of_nonneg_left hdist (by positivity)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end AncientReducedLengthSpatialDifference

section AncientReducedLengthTimeModulus

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem ancient_abs_redLength_sub_le_mul_abs_sub_of_le
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p q : F.M)
    {a b s t U : ℝ} (ha : 0 < a) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hU : 0 ≤ U) (hsbound : redLength F.S 0 p q s ≤ U)
    (htbound : redLength F.S 0 p q t ≤ U) :
    |redLength F.S 0 p q s - redLength F.S 0 p q t| ≤
      ((2 * max b 0 / a ^ 2) * U) * |s - t| := by
  apply Analysis.Real.abs_sub_le_of_max_sq_div_sq ha hs ht hU hsbound htbound
  · exact ancient_redLength_le_mul_time_ratio F hF p q
      (ha.trans_le ht.1) (ha.trans_le hs.1)
  · have h := ancient_redLength_le_mul_time_ratio F hF p q
      (ha.trans_le hs.1) (ha.trans_le ht.1)
    simpa only [max_comm ((t / s) ^ 2) ((s / t) ^ 2)] using h

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end AncientReducedLengthTimeModulus

section PoleEndpointReducedLengthEquicontinuity

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter _root_.Manifold Set
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

attribute [local instance] Compactness.Foundations.PointedFlowData.topology Compactness.Foundations.PointedFlowData.charted Compactness.Foundations.PointedFlowData.smooth
  Compactness.Foundations.PointedFlowData.t2 Compactness.Foundations.PointedFlowData.sigmaCompact

private local instance : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_eventually_abs_poleEndpoint_redLength_sub_le_distance_on_compact
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (hR : RiemannianMetricComplete R)
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {J : Set P.M} (hJ : IsCompact J) {A a c : ℝ} (ha : 1 ≤ a)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0 p
      (q (phi (co.φ k))) 1 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ x ∈ J, ∀ y ∈ J, ∀ t ∈ Icc a c,
      riemannianEDistOf R x y < ENNReal.ofReal 1 →
      |redLength ((U).term (phi (co.φ k))).S 0 p (Phi.map (co.φ k) x) t -
        redLength ((U).term (phi (co.φ k))).S 0 p (Phi.map (co.φ k) y) t| ≤
          C * (riemannianEDistOf R x y).toReal := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : NeZero (Module.finrank ℝ E) := by
    obtain ⟨s, _hs, z, hz⟩ := (hancient 0).notFlat
    exact ⟨DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.finrank_ne_zero_of_normSq0S_ne_zero
      (((U).term 0).S.metric s) z (by norm_num : 0 < 4) _ hz⟩
  have hapos : 0 < a := zero_lt_one.trans_le ha
  obtain ⟨n, hn⟩ := exists_nat_gt c
  have hsub : Icc (1 - c) (1 - a) ⊆ Icc (-(n : ℝ)) 0 := by
    intro s hs
    constructor
    · exact (calc
        -(n : ℝ) ≤ -c := neg_le_neg hn.le
        _ = 0 - c := (zero_sub c).symm
        _ ≤ 1 - c := sub_le_sub_right zero_le_one c).trans hs.1
    · exact hs.2.trans (sub_nonpos.mpr ha)
  let coW : Compactness.Fields.FlowMetricConvergenceData Phi R bf hsrc (1 - c) (1 - a) :=
    Compactness.Fields.FlowMetricConvergenceData.restrict Phi
      (Compactness.Fields.Open.HalfLineMetricConvergenceData.atWindow Phi co n) hsub
  have hcarrier : Icc (1 - c) (1 - a) ⊆ (Y).D.carrier := by
    intro s hs
    change s ≤ 0
    exact hs.2.trans (sub_nonpos.mpr ha)
  have hG := Compactness.Fields.FlowMetricConvergenceData.metric_cont (htgt := htgt) (Φ := Phi) hcarrier coW
  obtain ⟨B, hB, hdist⟩ :=
    Compactness.Fields.FlowMetricConvergenceData.exists_eventually_local_edist_map_map_le_on_compact
      Phi R hR bf hsrc coW hG hJ
  obtain ⟨V, _hV, hcost⟩ :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_eventually_poleEndpoint_redLength_le_on_compact_time_interval (htgt := htgt)
      F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p hJ
      (c := c) hapos hbase
  refine ⟨(Real.sqrt 3 / Real.sqrt a * Real.sqrt V) * B,
    mul_nonneg (mul_nonneg (div_nonneg (Real.sqrt_nonneg 3) (Real.sqrt_nonneg a))
      (Real.sqrt_nonneg V)) hB, ?_⟩
  filter_upwards [hdist, hcost] with k hdistk hcostk
  intro x hx y hy t ht hxy
  have htime : 1 - t ∈ Icc (1 - c) (1 - a) :=
    ⟨sub_le_sub_left ht.2 1, sub_le_sub_left ht.1 1⟩
  have hmapY : riemannianEDistOf
      (((Y).term (phi (co.φ k))).S.metric (1 - t))
      (Phi.map (co.φ k) x) (Phi.map (co.φ k) y) ≤
        ENNReal.ofReal B * riemannianEDistOf R x y :=
    hdistk (1 - t) htime x hx y hxy
  have hshift : ((Y).term (phi (co.φ k))).S.metric (1 - t) =
      ((U).term (phi (co.φ k))).S.metric (-t) := by
    have heq := poleEndpointRescaledFlowSeq_metric_eq_shift
      F hcar hreg b hbmem tau q hsigma (phi (co.φ k)) (1 - t)
    have htimeEq : 1 - t - 1 = -t := by ring
    exact heq.trans
      (congrArg (((U).term (phi (co.φ k))).S.metric) htimeEq)
  have hmap : riemannianEDistOf (((U).term (phi (co.φ k))).S.metric (-t))
      (Phi.map (co.φ k) x) (Phi.map (co.φ k) y) ≤
        ENNReal.ofReal B * riemannianEDistOf R x y := by
    exact hshift ▸ hmapY
  have hfinite : riemannianEDistOf R x y ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hxy.le
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite) hmap
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] at hreal
  have hbound := abs_redLength_sub_le_of_time_lower_bound
    ((U).term (phi (co.φ k))) (hancient (phi (co.φ k))) p
    (Phi.map (co.φ k) x) (Phi.map (co.φ k) y)
    hapos ht.1 (hcostk x hx t ht) (hcostk y hy t ht) hreal
  simpa only [mul_assoc] using hbound

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_eventually_abs_poleEndpoint_redLength_sub_le_on_compact_time_interval
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (hR : RiemannianMetricComplete R)
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {J : Set P.M} (hJ : IsCompact J) {A a c : ℝ} (ha : 0 < a)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0 p
      (q (phi (co.φ k))) 1 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ y ∈ J, ∀ s ∈ Icc a c, ∀ t ∈ Icc a c,
      |redLength ((U).term (phi (co.φ k))).S 0 p (Phi.map (co.φ k) y) s -
        redLength ((U).term (phi (co.φ k))).S 0 p (Phi.map (co.φ k) y) t| ≤
          C * |s - t| := by
  obtain ⟨V, hV, hcost⟩ :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_eventually_poleEndpoint_redLength_le_on_compact_time_interval (htgt := htgt)
      F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p hJ
      (c := c) ha hbase
  refine ⟨(2 * max c 0 / a ^ 2) * V, by positivity, ?_⟩
  filter_upwards [hcost] with k hk
  intro y hy s hs t ht
  exact ancient_abs_redLength_sub_le_mul_abs_sub_of_le
    ((U).term (phi (co.φ k))) (hancient (phi (co.φ k))) p (Phi.map (co.φ k) y)
    ha hs ht hV (hk y hy s hs) (hk y hy t ht)

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_eventually_abs_poleEndpoint_redLength_sub_le_distance_add_time_on_compact
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (hR : RiemannianMetricComplete R)
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {J : Set P.M} (hJ : IsCompact J) {A a c : ℝ} (ha : 1 ≤ a)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0 p
      (q (phi (co.φ k))) 1 ≤ A) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ᶠ k in atTop,
      ∀ x ∈ J, ∀ y ∈ J, ∀ s ∈ Icc a c, ∀ t ∈ Icc a c,
      riemannianEDistOf R x y < ENNReal.ofReal 1 →
      |redLength ((U).term (phi (co.φ k))).S 0 p (Phi.map (co.φ k) x) s -
        redLength ((U).term (phi (co.φ k))).S 0 p (Phi.map (co.φ k) y) t| ≤
          C * (riemannianEDistOf R x y).toReal + D * |s - t| := by
  obtain ⟨C, hC, hspace⟩ :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_eventually_abs_poleEndpoint_redLength_sub_le_distance_on_compact (htgt := htgt)
      F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p hJ
      (c := c) ha hbase
  obtain ⟨Dt, hDt, htime⟩ :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_eventually_abs_poleEndpoint_redLength_sub_le_on_compact_time_interval (htgt := htgt)
      F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p hJ
      (c := c) (zero_lt_one.trans_le ha) hbase
  refine ⟨C, Dt, hC, hDt, ?_⟩
  filter_upwards [hspace, htime] with k hspacek htimek
  intro x hx y hy s hs t ht hxy
  exact (abs_sub_le _ _ _).trans
    (add_le_add (hspacek x hx y hy s hs hxy) (htimek y hy s hs t ht))

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_equicontinuous_poleEndpoint_redLength_tail_on_compact_time_interval
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (hR : RiemannianMetricComplete R)
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {J : Set P.M} (hJ : IsCompact J) {A a c : ℝ} (ha : 1 ≤ a)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0 p
      (q (phi (co.φ k))) 1 ≤ A) :
    ∃ N : ℕ, Equicontinuous (fun k (z : J ×ˢ Icc a c) ↦
      redLength ((U).term (phi (co.φ (N + k)))).S 0 p
        (Phi.map (co.φ (N + k)) z.val.1) z.val.2) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : NeZero (Module.finrank ℝ E) := by
    obtain ⟨s, _hs, z, hz⟩ := (hancient 0).notFlat
    exact ⟨DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.finrank_ne_zero_of_normSq0S_ne_zero
      (((U).term 0).S.metric s) z (by norm_num : 0 < 4) _ hz⟩
  let : TopologicalSpace.MetrizableSpace P.M := Manifold.metrizableSpace I P.M
  let : T3Space P.M := inferInstance
  let : RiemannianBundle (fun x : P.M ↦ TangentSpace I x) := ⟨R.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : P.M ↦ TangentSpace I x) :=
    ⟨R.inner, R.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let : MetricSpace P.M := DifferentialGeometry.Geometry.Comparison.HopfRinow.riemMetricSpace (I := I) (M := P.M)
  have hedist (x y : P.M) : edist x y = riemannianEDistOf R x y :=
    IsRiemannianManifold.out (I := I) x y
  obtain ⟨C, Dt, _hC, _hDt, hmodulus⟩ :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_eventually_abs_poleEndpoint_redLength_sub_le_distance_add_time_on_compact (htgt := htgt)
      F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p hJ
      (c := c) ha hbase
  obtain ⟨N, hN⟩ := eventually_atTop.mp hmodulus
  refine ⟨N, fun z₀ ↦ ?_⟩
  let modulus : (J ×ˢ Icc a c) → ℝ := fun z ↦
    C * dist z₀.val.1 z.val.1 + Dt * |z₀.val.2 - z.val.2|
  have hmodcont : ContinuousAt modulus z₀ := by
    dsimp [modulus]
    fun_prop
  have hmodzero : modulus z₀ = 0 := by simp [modulus]
  have hmodlim : Tendsto modulus (𝓝 z₀) (𝓝 0) := by
    simpa only [hmodzero] using hmodcont.tendsto
  apply Metric.equicontinuousAt_of_continuity_modulus modulus hmodlim
  have hdistcont : ContinuousAt (fun z : J ×ˢ Icc a c ↦ dist z₀.val.1 z.val.1) z₀ := by
    fun_prop
  have hnear : ∀ᶠ z : J ×ˢ Icc a c in 𝓝 z₀, dist z₀.val.1 z.val.1 < 1 :=
    hdistcont.tendsto (Iio_mem_nhds (by simpa only [dist_self] using zero_lt_one))
  filter_upwards [hnear] with z hz
  intro k
  have hxy : riemannianEDistOf R z₀.val.1 z.val.1 < ENNReal.ofReal 1 := by
    rw [← hedist, edist_dist, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact hz
  have hbound := hN (N + k) (Nat.le_add_right N k)
    z₀.val.1 z₀.property.1 z.val.1 z.property.1
    z₀.val.2 z₀.property.2 z.val.2 z.property.2 hxy
  rw [← hedist, edist_dist, ENNReal.toReal_ofReal dist_nonneg] at hbound
  simpa only [Real.dist_eq] using hbound

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

end PoleEndpointReducedLengthEquicontinuity

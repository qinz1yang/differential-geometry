module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.InverseDistanceControl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.HalfLine
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientTailEstimates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointReducedLengthBounds

@[expose] public section

noncomputable section

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (times : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < times i + b)
  {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

private local instance : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : T2Space F.M := F.t2
private local instance : SigmaCompactSpace F.M := F.sigmaCompact

attribute [local instance] Compactness.Foundations.PointedFlowData.topology Compactness.Foundations.PointedFlowData.charted
  Compactness.Foundations.PointedFlowData.smooth Compactness.Foundations.PointedFlowData.t2 Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem times q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem times q hsigma

omit [I.Boundaryless] in
private theorem metric_inner_at_later_time_le_of_ancient
    (G : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) Neck.ancientTimeInterval)
    {kappa : ℝ} (hG : IsAncientKappaSolution kappa G)
    {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 0) (x : G.M) (v : TangentSpace I x) :
    (G.S.metric t).inner x v v ≤ (G.S.metric s).inner x v v := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : IsManifold I 1 G.M := IsManifold.of_le (n := ∞) (by decide)
  have hRic : ∀ r ∈ Ioo s t, ∀ y : G.M, ∀ w : TangentSpace I y,
      0 ≤ G.S.ricciAt r y (vec2 w w) := by
    intro r hr y w
    apply metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
    apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
      (I := I) (G.S.metric r) y).mpr
    intro n c a b
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04StandardAt_apply, metricRm04_apply] using
      hG.nonnegativeCurvatureOperator r (hr.2.le.trans ht) y n c a b
  exact Estimates.metric_inner_antitoneOn_of_ricci_nonnegative_interior G.S G.isSolution
    (fun _ hr => hr.2.trans ht) (fun _ hr => hr.2.trans_le ht) hRic x v
    ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_compact_eventual_poleEndpoint_minimizer_capture_on_time_interval
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi}
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (hcomplete : MetricComplete
      ({ P with metric := co.gInf 0 } : PointedRiemannianManifold I))
    (kappa : ℕ → ℝ) (hF : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {J : Set P.M} (hJ : IsCompact J)
    {δ T A D : ℝ} (hδ : 1 < δ) (hD : 0 ≤ D)
    (hcost : ∀ᶠ k in atTop, ∀ tau ∈ Icc δ T, ∀ y ∈ J,
      redLength ((U).term (phi (co.φ k))).S 0 p
        (Phi.map (co.φ k) y) tau ≤ A)
    (hdist : ∀ᶠ k in atTop, ∀ y ∈ J,
      riemannianEDistOf (((Y).term (phi (co.φ k))).S.metric 0)
        (q (phi (co.φ k))) (Phi.map (co.φ k) y) ≤ ENNReal.ofReal D) :
    ∃ K : Set P.M, IsCompact K ∧ J ⊆ K ∧
      ∀ᶠ k in atTop, ∀ tau ∈ Icc δ T, ∀ y ∈ J,
        ∀ alpha : ℝ → F.M,
        ContMDiff 𝓘(ℝ, ℝ) I 1 alpha →
        IsLRegularizedGeodesicOn ((U).term (phi (co.φ k))).S (U).D 0 alpha
          (Ioc 0 (Real.sqrt tau)) →
        alpha 0 = p →
        alpha (Real.sqrt tau) = Phi.map (co.φ k) y →
        lRegularizedAction ((U).term (phi (co.φ k))).S 0 alpha 0 (Real.sqrt tau) =
          lCost ((U).term (phi (co.φ k))).S 0 p
            (Phi.map (co.φ k) y) tau →
        alpha '' Icc (max (Real.sqrt ((1 + δ) / 2)) (Real.sqrt tau / 2))
          (Real.sqrt tau) ⊆ Phi.map (co.φ k) '' K := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : NeZero (Module.finrank ℝ E) := ⟨by
    obtain ⟨t, ht, y, hy⟩ := (hF 0).notFlat
    exact DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.finrank_ne_zero_of_normSq0S_ne_zero
      (((U).term 0).S.metric t) y (by norm_num : 0 < 4)
      (((U).term 0).S.rm04 t y) hy⟩
  let L : ℝ := Real.sqrt T * Real.sqrt (2 * Real.exp (24 * A) * A)
  have hL : 0 ≤ L := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  obtain ⟨C, _, hreference⟩ :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_canonicalMetricConvergenceData
      Phi co (t := 0) le_rfl
  obtain ⟨hcompact, k0, hcapture⟩ := Convergence.exists_pointed_inverse_distance_control
    C hreference hcomplete (D + L) (add_nonneg hD hL) 1 zero_lt_one
  let K0 := riemannianClosedBallOf (co.gInf 0) P.basepoint (2 * (D + L))
  have hK0 : IsCompact K0 := by
    simpa only [one_add_one_eq_two] using hcompact
  refine ⟨J ∪ K0, hJ.union hK0, subset_union_left, ?_⟩
  filter_upwards [hcost, hdist, eventually_ge_atTop k0] with k hcostk hdistk hk
  intro tau htau y hy alpha halpha hgeo hstart hend haction
  let i : ℕ := phi (co.φ k)
  let G : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) Neck.ancientTimeInterval := (U).term i
  have hG : IsAncientKappaSolution (kappa i) G := hF i
  have htaupos : 0 < tau := (zero_lt_one.trans hδ).trans_le htau.1
  have haction' : lRegularizedAction G.S 0 alpha 0 (Real.sqrt tau) =
      lCost G.S 0 (alpha 0)
        (alpha (Real.sqrt tau)) tau := by
    simpa only [hstart, hend] using haction
  have hcost' : redLength G.S 0
      (alpha 0) (alpha (Real.sqrt tau)) tau ≤ A := by
    simpa only [hstart, hend] using hcostk tau htau y hy
  have hdist' : riemannianEDistOf (((Y).term i).S.metric 0)
      (q i) (alpha (Real.sqrt tau)) ≤ ENNReal.ofReal D := by
    simpa only [i, hend] using hdistk y hy
  rintro z ⟨s, hs, rfl⟩
  have hsHalf : s ∈ Icc (Real.sqrt tau / 2) (Real.sqrt tau) :=
    ⟨(le_max_right _ _).trans hs.1, hs.2⟩
  have htail := riemannianEDist_endpoint_le_exp_redLength_on_half_tail_of_ancient
    G hG alpha halpha
    (alpha 0) htaupos hsHalf
    (fun r hr ↦ hgeo r ⟨hr.1, hr.2.le⟩) haction' hcost'
  have htail0 : riemannianEDistOf (((Y).term i).S.metric 0)
      (alpha s) (alpha (Real.sqrt tau)) ≤ ENNReal.ofReal L := by
    calc
      _ ≤ riemannianEDistOf (G.S.metric (-tau))
          (alpha s) (alpha (Real.sqrt tau)) := by
          rw [poleEndpointRescaledFlowSeq_metric_eq_shift, zero_sub]
          exact edistOf_mono _ _
            (metric_inner_at_later_time_le_of_ancient G hG
              (neg_le_neg ((le_of_lt hδ).trans htau.1)) (by norm_num)) _ _
      _ ≤ ENNReal.ofReal
          (Real.sqrt tau * Real.sqrt (2 * Real.exp (24 * A) * A)) := htail
      _ ≤ ENNReal.ofReal L := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt htau.2) (Real.sqrt_nonneg _))
  have hball : alpha s ∈ riemannianClosedBallOf
      (((Y).term i).S.metric 0) (q i)
      (D + L) := by
    change riemannianEDistOf _ _ _ ≤ _
    calc
      _ ≤ riemannianEDistOf (((Y).term i).S.metric 0)
          (q i) (alpha (Real.sqrt tau)) +
          riemannianEDistOf (((Y).term i).S.metric 0)
            (alpha (Real.sqrt tau)) (alpha s) := riemannianEDistOf_triangle _ _ _ _
      _ ≤ ENNReal.ofReal D + ENNReal.ofReal L := by
        apply add_le_add hdist'
        exact (riemannianEDistOf_comm
          (((Y).term i).S.metric 0)
          (alpha (Real.sqrt tau)) (alpha s)).trans_le htail0
      _ = ENNReal.ofReal (D + L) := (ENNReal.ofReal_add hD hL).symm
  obtain ⟨htarget, hinverse⟩ := (hcapture k hk).1 (alpha s) hball
  have hinverse' : (Phi.partialDiffeomorph (co.φ k)).symm (alpha s) ∈ K0 := by
    rw [one_add_one_eq_two] at hinverse
    exact hinverse
  exact ⟨(Phi.partialDiffeomorph (co.φ k)).symm (alpha s), Or.inr hinverse',
    (Phi.partialDiffeomorph (co.φ k)).right_inv' htarget⟩

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_compact_eventual_poleEndpoint_minimizer_capture_of_basepoint_bound
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (hR : RiemannianMetricComplete R)
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (hcomplete : MetricComplete
      ({ P with metric := co.gInf 0 } : PointedRiemannianManifold I))
    (kappa : ℕ → ℝ) (hF : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {J : Set P.M} (hJ : IsCompact J)
    {δ T A : ℝ} (hδ : 1 < δ)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0
      p (q (phi (co.φ k))) 1 ≤ A) :
    ∃ K : Set P.M, IsCompact K ∧ J ⊆ K ∧
      ∀ᶠ k in atTop, ∀ tau ∈ Icc δ T, ∀ y ∈ J,
        ∀ alpha : ℝ → F.M,
        ContMDiff 𝓘(ℝ, ℝ) I 1 alpha →
        IsLRegularizedGeodesicOn ((U).term (phi (co.φ k))).S (U).D 0 alpha
          (Ioc 0 (Real.sqrt tau)) →
        alpha 0 = p →
        alpha (Real.sqrt tau) = Phi.map (co.φ k) y →
        lRegularizedAction ((U).term (phi (co.φ k))).S 0 alpha 0 (Real.sqrt tau) =
          lCost ((U).term (phi (co.φ k))).S 0 p
            (Phi.map (co.φ k) y) tau →
        alpha '' Icc (max (Real.sqrt ((1 + δ) / 2)) (Real.sqrt tau / 2))
          (Real.sqrt tau) ⊆ Phi.map (co.φ k) '' K := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : NeZero (Module.finrank ℝ E) := ⟨by
    obtain ⟨t, ht, y, hy⟩ := (hF 0).notFlat
    exact DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.finrank_ne_zero_of_normSq0S_ne_zero
      (((U).term 0).S.metric t) y (by norm_num : 0 < 4)
      (((U).term 0).S.rm04 t y) hy⟩
  let coW := Compactness.Fields.Open.HalfLineMetricConvergenceData.atWindow Phi co 1
  have hcarrier : Icc (-((1 : ℕ) : ℝ)) 0 ⊆ (Y).D.carrier := by
    intro t ht
    exact ht.2
  have hG := Compactness.Fields.FlowMetricConvergenceData.metric_cont (htgt := htgt) (Φ := Phi) hcarrier coW
  obtain ⟨D, hD, N, hdist⟩ :=
    Compactness.Fields.FlowMetricConvergenceData.exists_eventually_edist_map_le_on_compact
      Phi R hR bf hsrc coW hG hJ
  have hdistEv : ∀ᶠ k in atTop, ∀ y ∈ J,
      riemannianEDistOf (((Y).term (phi (co.φ k))).S.metric 0)
        (q (phi (co.φ k))) (Phi.map (co.φ k) y) ≤ ENNReal.ofReal D := by
    filter_upwards [eventually_ge_atTop N] with k hk
    exact hdist k hk 0 (by norm_num)
  obtain ⟨V, _hV, hcost⟩ :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_eventually_poleEndpoint_redLength_le_on_compact_time_interval (htgt := htgt)
      F hcar hreg b hbmem times q hsigma Phi R hR co kappa hF p hJ
        (zero_lt_one.trans hδ) hbase
  exact Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_compact_eventual_poleEndpoint_minimizer_capture_on_time_interval
    F hcar hreg b hbmem times q hsigma Phi co hcomplete kappa hF p hJ hδ hD.le
    (hcost.mono fun _ hk tau htau y hy ↦ hk y hy tau htau) hdistEv

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

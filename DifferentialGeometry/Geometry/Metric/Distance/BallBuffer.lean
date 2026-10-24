import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Metric.Distance.Ball

set_option autoImplicit false
noncomputable section
open Set Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

omit [CompleteSpace E] in
private theorem exists_larger_riemannianClosedBall_subset
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    (p : M) {R : ℝ} (hR : 0 ≤ R) {U : Set M} (hU : IsOpen U)
    (hsub : riemannianClosedBallOf g p R ⊆ U) :
    ∃ delta : ℝ, 0 < delta ∧ riemannianClosedBallOf g p (R + delta) ⊆ U := by
  classical
  let K := riemannianClosedBallOf g p (R + 1) \ U
  have hK : IsCompact K :=
    (RiemannianMetricComplete.closedEBall_isCompact hcomplete p (R + 1)).inter_right
      hU.isClosed_compl
  by_cases hne : K.Nonempty
  · obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne
      (continuous_riemannianEDist g p).continuousOn
    have hfinite : riemannianEDistOf g p z ≠ ⊤ :=
      ne_of_lt (hz.1.trans_lt ENNReal.ofReal_lt_top)
    have hlarge : ENNReal.ofReal R < riemannianEDistOf g p z := by
      by_contra hnot
      exact hz.2 (hsub (le_of_not_gt hnot))
    have hlargeReal : R < (riemannianEDistOf g p z).toReal := by
      by_contra hnot
      have hle := ENNReal.ofReal_le_ofReal (le_of_not_gt hnot)
      rw [ENNReal.ofReal_toReal hfinite] at hle
      exact not_le_of_gt hlarge hle
    let delta := min 1 (((riemannianEDistOf g p z).toReal - R) / 2)
    have hdelta : 0 < delta := lt_min zero_lt_one (by linarith)
    refine ⟨delta, hdelta, ?_⟩
    intro y hy
    by_contra hnot
    have hdelta_le : delta ≤ 1 := min_le_left _ _
    have hyK : y ∈ K := ⟨(riemannianClosedBallOf_mono g p
      (show R + delta ≤ R + 1 by linarith)) hy, hnot⟩
    have hd : (riemannianEDistOf g p z).toReal ≤ R + delta := by
      calc
        _ ≤ (ENNReal.ofReal (R + delta)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top ((hmin hyK).trans hy)
        _ = R + delta := ENNReal.toReal_ofReal (by linarith)
    have hsmall : delta ≤ ((riemannianEDistOf g p z).toReal - R) / 2 := min_le_right _ _
    linarith
  · refine ⟨1, zero_lt_one, ?_⟩
    intro y hy
    by_contra hnot
    exact hne ⟨y, hy, hnot⟩

omit [CompleteSpace E] in
private theorem exists_moving_riemannianClosedBall_subset
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    (p : M) {R : ℝ} (hR : 0 ≤ R) {U : Set M} (hU : IsOpen U)
    (hsub : riemannianClosedBallOf g p R ⊆ U) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ z ∈ riemannianBallOf g p eta,
      ∀ r : ℝ, r ≤ R + eta → riemannianClosedBallOf g z r ⊆ U := by
  obtain ⟨delta, hdelta, hroom⟩ :=
    exists_larger_riemannianClosedBall_subset g hcomplete p hR hU hsub
  let eta := delta / 3
  have heta : 0 < eta := by dsimp only [eta]; positivity
  refine ⟨eta, heta, fun z hz r hr y hy => hroom ?_⟩
  have htriangle : riemannianEDistOf g p y ≤
      riemannianEDistOf g p z + riemannianEDistOf g z y :=
    DifferentialGeometry.riemannianEDistOf_triangle (I := I) g p z y
  have hsum : ENNReal.ofReal eta + ENNReal.ofReal (R + eta) =
      ENNReal.ofReal (R + 2 * eta) := by
    rw [← ENNReal.ofReal_add heta.le (add_nonneg hR heta.le)]
    congr 1
    ring
  exact (htriangle.trans (add_le_add hz.le (hy.trans (ENNReal.ofReal_le_ofReal hr)))).trans
    (hsum.le.trans (ENNReal.ofReal_le_ofReal (by dsimp only [eta]; linarith)))

omit [CompleteSpace E] in
theorem eventually_scaled_closedBall_subset
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    (p : M) {R : ℝ} (hR : 0 ≤ R) {U : Set M} (hU : IsOpen U)
    (hsub : riemannianClosedBallOf g p R ⊆ U)
    (c : M → ℝ) (hc : ContinuousAt c p) (hcone : c p = 1) :
    ∀ᶠ z in 𝓝 p, ∃ hcz : 0 < c z,
      riemannianClosedBallOf (scaleMetric (c z) hcz g) z R ⊆ U := by
  obtain ⟨eta, heta, hroom⟩ :=
    exists_moving_riemannianClosedBall_subset g hcomplete p hR hU hsub
  have hcenter : ∀ᶠ z in 𝓝 p, z ∈ riemannianBallOf g p eta := by
    apply (isOpen_lt (continuous_riemannianEDist g p) continuous_const).mem_nhds
    change riemannianEDistOf g p p < ENNReal.ofReal eta
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr heta
  have hpositive : ∀ᶠ z in 𝓝 p, 0 < c z :=
    hc.eventually (Ioi_mem_nhds (by rw [hcone]; exact zero_lt_one))
  have hcontinuous : ContinuousAt (fun z => R / Real.sqrt (c z)) p :=
    continuousAt_const.div hc.sqrt (by rw [hcone, Real.sqrt_one]; exact one_ne_zero)
  have hradius : ∀ᶠ z in 𝓝 p, R / Real.sqrt (c z) < R + eta :=
    hcontinuous.eventually (Iio_mem_nhds (by
      change R / Real.sqrt (c p) < R + eta
      rw [hcone, Real.sqrt_one, div_one]
      linarith))
  filter_upwards [hcenter, hpositive, hradius] with z hz hcz hr
  refine ⟨hcz, ?_⟩
  have hscale := riemannianClosedBallOf_scaleMetric (c z) hcz g z
    (R / Real.sqrt (c z))
  have hcancel : Real.sqrt (c z) * (R / Real.sqrt (c z)) = R := by
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hcz)]
  rw [hcancel] at hscale
  rw [hscale]
  exact hroom z hz _ hr.le

end DifferentialGeometry.Geometry.Metric

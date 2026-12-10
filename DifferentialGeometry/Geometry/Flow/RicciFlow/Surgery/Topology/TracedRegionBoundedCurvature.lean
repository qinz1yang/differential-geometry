module

public import Batteries.Tactic.OpenPrivate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BoundedCurvatureAtDistanceAfterEvent
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BoundedCurvatureAtDistanceAfterEvent
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CurvatureOperatorStability
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricFamilyShift
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.AncientPointedFlowLimitShiftedTransfer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimitNeckAlternatives
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionLocalLimitDepthSchedule
public import DifferentialGeometry.Geometry.Neck.ScalarBounds
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimit
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

section BoundedCurvatureAtDistanceAfterEventBirthMetricSource

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.Surgery.Topology (sqrt_two_mul_le_of_le_sqrt_exp_mul)

theorem RetainedCoreHistory.exists_scalar_bound_at_distance_of_not_capWindowPoint_of_birth_metric_comparison
    {ε : ℝ} (hεle : ε ≤ coneAccuracy) (κ C1 C2 : ℝ) (hκ : 0 < κ) (Ctime Cgrad : ℝ≥0)
    {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) (A : ℝ) (hA : 0 < A)
    (Cq θ : ℝ) (hθ : 0 < θ) :
    ∃ Q Λ Dcap Rrad ζ₀ : ℝ, 1 ≤ Q ∧ 1 ≤ Λ ∧ DifferentialGeometry.Geometry.Neck.transitionEnd < Dcap ∧ Dcap ≤ Rrad ∧
    0 < ζ₀ ∧
    ∀ (H : RetainedCoreHistory.{u})
      (p₀ : CutoffParameters) (δbound ρbound : ℝ) {p : CutoffParameters}
      (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p),
      H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
      Rrad ≤ p₀.modelRadius → 2 ≤ p₀.modelOrder → p₀.modelAccuracy ≤ ζ₀ →
      ∀ (j : Fin H.eventCount) (g : (H.stage j.succ).Metric)
        (y : (H.stage j.succ).Carrier) (q ρ : ℝ),
      0 < q → q ≤ Cq * metricScalarAt g y → Λ ≤ metricScalarAt g y →
      Λ ≤ metricScalarAt g y * H.time j.succ →
      (∀ x, |metricScalarAt g x - metricScalarAt (H.initialMetric j.succ) x| ≤ metricScalarAt g y / 4) →
      (∀ x (v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
        (H.initialMetric j.succ).inner x v v ≤
          Real.exp 1 * g.inner x v v) →
      H.EventSlabsSpatiallyCanonical ε C1 C2 q j.succ →
      H.EventSlabsDerivative Ctime q j.succ → H.EventSlabsGradient Cgrad q j.succ →
      H.EventSlabsPinched phi → H.NoncollapsedBefore κ ρ (H.time j.succ) →
      Λ ≤ ρ * Real.sqrt (metricScalarAt g y) →
      ¬ H.CapWindowPoint records j.succ y (H.time j.succ) Dcap θ →
      ∀ z ∈ riemannianBallOf g y (A / Real.sqrt (metricScalarAt g y)),
        metricScalarAt g z ≤ Q * metricScalarAt g y := by
  obtain ⟨QB, ΛB, DB, RB, ζB, hQB, hΛB, hDB, hDRB, hζB, hB⟩ :=
    RetainedCoreHistory.exists_scalar_bound_at_distance_of_not_capWindowPoint_event.{u} hεle κ
      C1 C2 hκ Ctime Cgrad hphi (4 * A) (by positivity) (2 * Cq) (θ / 2) (by positivity)
  have hTE := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
  set Kc : ℝ := 2 * QB + 1 with hKc
  set W : ℝ := 2 * DifferentialGeometry.Geometry.Neck.transitionEnd +
    Real.sqrt (8 * Kc) * (Real.sqrt (Real.exp 1) * A) with hW
  set Dcap : ℝ := max DB W + 1 with hDcap
  have hDBle : DB ≤ Dcap := by rw [hDcap]; linarith only [le_max_left DB W]
  have hWlt : W < Dcap := by rw [hDcap]; linarith only [le_max_right DB W]
  have hTEDcap : DifferentialGeometry.Geometry.Neck.transitionEnd < Dcap := hDB.trans_le hDBle
  obtain ⟨ε₀, hε₀, hsc⟩ :=
    exists_presented_cap_scalar_lower_bound_of_canonical_window_core.{u} Dcap hTEDcap
  refine ⟨2 * QB + 2, 4 * ΛB, Dcap, max RB Dcap, min ζB (min (1 / 2) ε₀), by linarith only [hQB],
    by linarith only [hΛB], hTEDcap, le_max_right _ _, lt_min hζB (lt_min (by norm_num) hε₀), ?_⟩
  intro H p₀ δb ρb p records hrec hRrad hord hζ j g y q ρ hq hqy hΛy hΛa
    hclose hmet hspat hder hgrad hpinch hnc hρ hnot z hz
  set R := metricScalarAt g y with hRdef
  have hR1 : 1 ≤ R := by linarith only [hΛy, hΛB]
  have hR0 : 0 < R := by linarith only [hR1]
  have hsR := Real.sqrt_pos.mpr hR0
  have hRay := hclose y
  rw [abs_le] at hRay
  have ha0 : 0 < H.time j.succ := by
    have h := H.time_strictMono (Fin.succ_pos j)
    rwa [H.time_zero] at h
  have hcan := hrec.2.2.2.2.2.1
  have hDmodel : Dcap ≤ p.modelRadius := by
    rw [hrec.2.1]
    exact (le_max_right _ _).trans hRrad
  have hacc : p.modelAccuracy ≤ 1 / 2 := by
    rw [hrec.2.2.2.1]
    exact hζ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hscale (i : Fin H.eventCount) (b : (H.toHistory.event i).RetainedBoundaryIndex)
      (w : Topology.Manifold.ThreeBall) :
      ((records i).static b).neck.scale / 2 ≤
        metricScalarAt ((records i).static b).witness.metric
          (((records i).static b).witness.cap w) :=
    hsc (H.toHistory.event i) hDmodel
      (by rw [hrec.2.2.2.1]; exact hζ.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (by rw [hrec.2.2.1]; exact hord) ((records i).static b) (hcan i b) w
  have hle : j.castSucc ≤ j.succ := j.castSucc_lt_succ.le
  set U := H.toHistory.backwardSurvivorDomain j.castSucc j.succ hle with hU
  have hyU : y ∈ U := by
    by_contra hyU
    exact hnot (H.capWindowPoint_at_event_of_not_regularCrossing records hcan j
      (H.not_regularCrossing_of_not_mem_backwardSurvivorDomain j hyU)
      (by linarith only [hTEDcap]) hθ.le)
  obtain ⟨S, hS, hSb⟩ := H.exists_forall_neck_scale_le records
  set lo : ℝ := max (max (H.time j.castSucc) (H.time j.succ / 2))
    (H.time j.succ - θ / (2 * S)) with hlo
  have hloa : lo < H.time j.succ := by
    have h1 : H.time j.castSucc < H.time j.succ := H.time_strictMono j.castSucc_lt_succ
    have h2 : 0 < θ / (2 * S) := by positivity
    exact max_lt (max_lt h1 (by linarith only [ha0])) (by linarith only [h2])
  obtain ⟨σ, ⟨hsc1, hdist⟩, hσlo, hσa⟩ :=
    ((H.toHistory.eventually_backwardSurvivor_scalar_close_and_edist_le j
      (δ := R / 8) (by positivity)).and (Ioo_mem_nhdsLT hloa)).exists
  have hσj : H.time j.castSucc < σ :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hσlo
  have hσhalf : H.time j.succ / 2 < σ :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hσlo
  have hσθ : H.time j.succ - θ / (2 * S) < σ := (le_max_right _ _).trans_lt hσlo
  have hslack : S * (H.time j.succ - σ) ≤ θ - θ / 2 := by
    have h1 : H.time j.succ - σ ≤ θ / (2 * S) := by linarith only [hσθ]
    have h2 := mul_le_mul_of_nonneg_left h1 hS.le
    have h3 : S * (θ / (2 * S)) = θ / 2 := by field_simp
    linarith only [h2, h3]
  let Φ := H.toHistory.backwardSurvivorMap j.castSucc j.succ hle j.castSucc le_rfl hle
  let y' : U := ⟨y, hyU⟩
  set G := (H.toHistory.event j).incoming with hG
  have hyσ := hsc1 y'
  rw [abs_lt] at hyσ
  change -(R / 8) < metricScalarAt (G.flow.metric σ) (Φ y') -
      metricScalarAt (H.initialMetric j.succ) y ∧ _ at hyσ
  have hRσlo : R / 2 ≤ G.flow.scalar σ (Φ y') := by
    change R / 2 ≤ metricScalarAt (G.flow.metric σ) (Φ y')
    linarith only [hRay.1, hRay.2, hyσ.1, hyσ.2, hR0]
  have hRσhi : G.flow.scalar σ (Φ y') ≤ 2 * R := by
    change metricScalarAt (G.flow.metric σ) (Φ y') ≤ 2 * R
    linarith only [hRay.1, hRay.2, hyσ.1, hyσ.2, hR0]
  have hRσ0 : 0 < G.flow.scalar σ (Φ y') := by linarith only [hRσlo, hR0]
  have hCq : 0 ≤ Cq := by
    by_contra hneg
    have : Cq * R < 0 := mul_neg_of_neg_of_pos (not_le.mp hneg) hR0
    linarith only [this, hqy, hq]
  have hqσ : q ≤ 2 * Cq * G.flow.scalar σ (Φ y') := by
    have h1 : Cq * R ≤ Cq * (2 * G.flow.scalar σ (Φ y')) :=
      mul_le_mul_of_nonneg_left (by linarith only [hRσlo]) hCq
    linarith only [h1, hqy]
  have hΛσ : ΛB ≤ G.flow.scalar σ (Φ y') := by linarith only [hRσlo, hΛy, hΛB]
  have hΛσt : ΛB ≤ G.flow.scalar σ (Φ y') * σ := by
    have h1 : R / 2 * (H.time j.succ / 2) ≤ G.flow.scalar σ (Φ y') * σ :=
      mul_le_mul hRσlo hσhalf.le (by positivity) hRσ0.le
    linarith only [h1, hΛa]
  have hρ0 : 0 ≤ ρ := by
    by_contra hneg
    have : ρ * Real.sqrt R < 0 := mul_neg_of_neg_of_pos (not_le.mp hneg) hsR
    linarith only [this, hρ, hΛB]
  have hsqσ : Real.sqrt R / 2 ≤ Real.sqrt (G.flow.scalar σ (Φ y')) := by
    rw [Real.le_sqrt (by positivity) hRσ0.le, div_pow, Real.sq_sqrt hR0.le]
    linarith only [hRσlo, hR0]
  have hρσ : ΛB ≤ ρ * Real.sqrt (G.flow.scalar σ (Φ y')) := by
    have := mul_le_mul_of_nonneg_left hsqσ hρ0
    linarith only [this, hρ, hΛB]
  have hcross : (H.toHistory.event j).RegularCrossing (Φ y') y := by
    have h := H.toHistory.backwardSurvivorMap_crossing j.castSucc j.succ hle j le_rfl le_rfl y'
    rwa [H.toHistory.backwardSurvivorMap_last] at h
  have hnotσ : ¬ H.CapWindowPoint records j.castSucc (Φ y') σ DB (θ / 2) := by
    rintro ⟨j', hl', A', b, x, hx, hxn, hage⟩
    have hcw : H.CapWindowPoint records j.succ y σ DB (θ / 2) :=
      ⟨j', hl'.trans hle, A'.append y hcross, b, x,
        by rw [BackwardPointTrace.append_point_before]; exact hx, hxn, hage⟩
    exact hnot ((hcw.of_le_time hσa.le hSb hslack).mono hDBle le_rfl)
  have hBσ := hB H p₀ δb ρb records hrec ((le_max_left _ _).trans hRrad) hord
    (hζ.trans (min_le_left _ _)) j hσj hσa (Φ y') q ρ hq hqσ hΛσ hΛσt
    (fun x hx => hspat j j.castSucc_lt_succ x σ ⟨hσj, hσa⟩ hx)
    (fun i hi => hder i (hi.trans j.castSucc_lt_succ))
    (fun x v hv hx => hder j j.castSucc_lt_succ x v ⟨hv.1, hv.2.trans hσa⟩ hx)
    (fun x v hv hx => hgrad j j.castSucc_lt_succ x v ⟨hv.1, hv.2.trans hσa⟩ hx)
    hpinch (H.noncollapsedBefore_mono hσa.le hnc) hρσ hnotσ
  set r : ℝ := Real.sqrt (Real.exp 1) * (A / Real.sqrt R) with hr
  have hbound : ∀ d : ℝ, d ≤ r → riemannianBallOf (H.initialMetric j.succ) y d ⊆ U →
      ∀ w ∈ riemannianBallOf (H.initialMetric j.succ) y d,
        metricScalarAt (H.initialMetric j.succ) w ≤ Kc * R := by
    intro d hdr hsub w hw
    have hd0 : 0 < d := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hw)
    let w' : U := ⟨w, hsub hw⟩
    have h1 : riemannianEDistOf ((H.initialMetric j.succ).restrictOpen U) y' w' <
        ENNReal.ofReal d :=
      Geometry.Metric.riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset _ U y' w'
        hsub hw
    have h3 : riemannianEDistOf (G.flow.metric σ) (Φ y') (Φ w') <
        ENNReal.ofReal (Real.sqrt 2 * d) := by
      have hm := ENNReal.mul_lt_mul_left
        (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < Real.sqrt 2)).ne'
        ENNReal.ofReal_ne_top h1
      rw [mul_comm _ (ENNReal.ofReal (Real.sqrt 2)),
        mul_comm (ENNReal.ofReal d)] at hm
      calc _ ≤ _ := hdist y' w'
        _ < ENNReal.ofReal (Real.sqrt 2) * ENNReal.ofReal d := hm
        _ = _ := (ENNReal.ofReal_mul (Real.sqrt_nonneg 2)).symm
    have h4 := sqrt_two_mul_le_of_le_sqrt_exp_mul hA hR0 hRσ0 hRσhi hd0.le hdr
    have h5 := hBσ (Φ w') (lt_of_lt_of_le h3 (ENNReal.ofReal_le_ofReal h4))
    have h6 := hsc1 w'
    rw [abs_lt] at h6
    change metricScalarAt (G.flow.metric σ) (Φ w') ≤
      QB * metricScalarAt (G.flow.metric σ) (Φ y') at h5
    change metricScalarAt (G.flow.metric σ) (Φ y') ≤ 2 * R at hRσhi
    change -(R / 8) < metricScalarAt (G.flow.metric σ) (Φ w') -
      metricScalarAt (H.initialMetric j.succ) w ∧ _ at h6
    have h7 : QB * metricScalarAt (G.flow.metric σ) (Φ y') ≤ QB * (2 * R) :=
      mul_le_mul_of_nonneg_left hRσhi (by linarith only [hQB])
    change metricScalarAt (H.initialMetric j.succ) w ≤ (2 * QB + 1) * R
    linarith only [h5, h7, h6.1, h6.2, hR0]
  have hsubU : riemannianBallOf (H.initialMetric j.succ) y r ⊆ U := by
    by_contra hns
    obtain ⟨q₀, hq₀U, d₀, hd₀, hd₀r, hdeq, hsub, hcl⟩ :=
      DifferentialGeometry.exists_nearest_complement_point_of_riemannianBall_not_subset
        (H.initialMetric j.succ)
        (DifferentialGeometry.RiemannianMetricComplete.of_compact
          (H.initialMetric j.succ))
        U.isOpen hyU
        ((DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf
          (H.initialMetric j.succ) y r).isCompact)
        hns
    have hRq : metricScalarAt (H.initialMetric j.succ) q₀ ≤ Kc * R :=
      closure_minimal (fun w hw => hbound d₀ hd₀r.le hsub w hw)
        (isClosed_le (metricScalar_smooth (H.initialMetric j.succ)).continuous continuous_const)
        hcl
    have hwin : 2 * DifferentialGeometry.Geometry.Neck.transitionEnd + Real.sqrt (8 * (Kc * R)) * d₀ < Dcap := by
      have hKc0 : 0 < 8 * Kc := by rw [hKc]; linarith only [hQB]
      have hs8 := Real.sqrt_pos.mpr hKc0
      rw [show 8 * (Kc * R) = 8 * Kc * R by ring, Real.sqrt_mul hKc0.le]
      have hdR : d₀ * Real.sqrt R < Real.sqrt (Real.exp 1) * A := by
        have := mul_lt_mul_of_pos_right hd₀r hsR
        rwa [hr, mul_assoc, div_mul_cancel₀ A hsR.ne'] at this
      have : Real.sqrt (8 * Kc) * Real.sqrt R * d₀ <
          Real.sqrt (8 * Kc) * (Real.sqrt (Real.exp 1) * A) := by
        rw [mul_assoc, mul_comm (Real.sqrt R) d₀]
        exact mul_lt_mul_of_pos_left hdR hs8
      linarith only [this, hWlt]
    exact hnot (H.capWindowPoint_at_event_of_edist_le records hcan hscale hacc j
      (H.not_regularCrossing_of_not_mem_backwardSurvivorDomain j hq₀U) hRq
      (by rw [riemannianEDistOf_comm, hdeq]) hd₀.le hwin hDmodel hθ.le)
  have hzr : z ∈ riemannianBallOf (H.initialMetric j.succ) y r := by
    have h := Geometry.Metric.riemannianBallOf_subset_of_inner_le_mul g
      (H.initialMetric j.succ) y (Real.exp_pos 1) (fun x _ v => hmet x v) hz
    exact h
  have hz1 := hbound r le_rfl hsubU z hzr
  have hz2 := hclose z
  rw [abs_le] at hz2
  rw [hKc] at hz1
  linarith only [hz1, hz2.1, hz2.2, hR0]

theorem RetainedCoreHistory.exists_scalar_bound_at_distance_of_not_capWindowPoint_at_birth
    {ε : ℝ} (hεle : ε ≤ coneAccuracy) (κ C1 C2 : ℝ) (hκ : 0 < κ) (Ctime Cgrad : ℝ≥0)
    {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) (A : ℝ) (hA : 0 < A)
    (Cq θ : ℝ) (hθ : 0 < θ) :
    ∃ Q Λ Dcap Rrad ζ₀ : ℝ, 1 ≤ Q ∧ 1 ≤ Λ ∧ DifferentialGeometry.Geometry.Neck.transitionEnd < Dcap ∧ Dcap ≤ Rrad ∧
    0 < ζ₀ ∧
    ∀ (H : RetainedCoreHistory.{u})
      (p₀ : CutoffParameters) (δbound ρbound : ℝ) {p : CutoffParameters}
      (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p),
      H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
      Rrad ≤ p₀.modelRadius → 2 ≤ p₀.modelOrder → p₀.modelAccuracy ≤ ζ₀ →
      ∀ (j : Fin H.eventCount)
        (y : (H.stage j.succ).Carrier) (q ρ : ℝ),
      0 < q → q ≤ Cq * metricScalarAt (H.initialMetric j.succ) y → Λ ≤ metricScalarAt (H.initialMetric j.succ) y →
      Λ ≤ metricScalarAt (H.initialMetric j.succ) y * H.time j.succ →
      H.EventSlabsSpatiallyCanonical ε C1 C2 q j.succ →
      H.EventSlabsDerivative Ctime q j.succ → H.EventSlabsGradient Cgrad q j.succ →
      H.EventSlabsPinched phi → H.NoncollapsedBefore κ ρ (H.time j.succ) →
      Λ ≤ ρ * Real.sqrt (metricScalarAt (H.initialMetric j.succ) y) →
      ¬ H.CapWindowPoint records j.succ y (H.time j.succ) Dcap θ →
      ∀ z ∈ riemannianBallOf (H.initialMetric j.succ) y (A / Real.sqrt (metricScalarAt (H.initialMetric j.succ) y)),
        metricScalarAt (H.initialMetric j.succ) z ≤ Q * metricScalarAt (H.initialMetric j.succ) y := by
  obtain ⟨Q, Λ, Dcap, Rrad, ζ₀, hQ, hΛ, hDcap, hDmodel, hζ₀, hmain⟩ :=
    RetainedCoreHistory.exists_scalar_bound_at_distance_of_not_capWindowPoint_of_birth_metric_comparison.{u}
      hεle κ C1 C2 hκ Ctime Cgrad hphi A hA Cq θ hθ
  refine ⟨Q, Λ, Dcap, Rrad, ζ₀, hQ, hΛ, hDcap, hDmodel, hζ₀, ?_⟩
  intro H p₀ δb ρb p records hrec hRrad hord hζ j y q ρ hq hqy hΛy hΛa
    hspat hder hgrad hpinch hnc hρ hnot
  refine hmain H p₀ δb ρb records hrec hRrad hord hζ j (H.initialMetric j.succ)
    y q ρ hq hqy hΛy hΛa ?_ ?_ hspat hder hgrad hpinch hnc hρ hnot
  · intro x
    rw [sub_self, abs_zero]
    exact div_nonneg (zero_le_one.trans (hΛ.trans hΛy)) (by norm_num)
  · intro x v
    exact le_mul_of_one_le_left (DifferentialGeometry.metric_inner_self_nonneg _ x v)
      (Real.one_le_exp (by norm_num))

end DifferentialGeometry.RicciFlow.Surgery.Topology
end

end BoundedCurvatureAtDistanceAfterEventBirthMetricSource

section TracedRegionTimeZeroScalarBoundSource

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff NNReal Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (scaleMetric_restrictOpen)

universe u

open DifferentialGeometry.Geometry.Neck (neckModelTolerance) in
open DifferentialGeometry.Geometry.Neck (exists_scalar_bound_of_curvatureOperator_nonnegative_of_neck_alternatives) in
def crossingNeckAccuracy : ℝ :=
  neckModelTolerance
    (min ((Geometry.Neck.exists_scalar_bound_of_curvatureOperator_nonnegative_of_neck_alternatives.{u}).choose /
      2) (1 / 44))

open DifferentialGeometry.Geometry.Neck (neckModelTolerance_pos) in
open DifferentialGeometry.Geometry.Neck (exists_scalar_bound_of_curvatureOperator_nonnegative_of_neck_alternatives) in
theorem crossingNeckAccuracy_pos : 0 < crossingNeckAccuracy.{u} :=
  neckModelTolerance_pos (lt_min (half_pos
    (Geometry.Neck.exists_scalar_bound_of_curvatureOperator_nonnegative_of_neck_alternatives.{u}).choose_spec.1)
    (by norm_num))

section LimitPullback

open TopologicalSpace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

end LimitPullback

namespace ObservedHistory

open DifferentialGeometry.Geometry.Neck (SpatialNeck)
open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)
open DifferentialGeometry.Geometry.Neck (neckModelTolerance)
open DifferentialGeometry.Geometry.Neck (neckModelTolerance_le)
open DifferentialGeometry.Geometry.Metric (monotone_and_cover_of_riemannianBallOf_eq)
open DifferentialGeometry.Geometry.Neck (exists_scalar_bound_of_curvatureOperator_nonnegative_of_neck_alternatives)
open DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology (neck_alternatives_of_local_flow_limit_at_shifted_times)
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence (tendsto_metricDerivNormSupOn_localPull_shifted_to_zero_of_time_lipschitz)

attribute [local instance] DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_subseq_scalar_le_on_normalized_balls_of_depth_schedule
    (H : ℕ → EventData.ObservedHistory.{u}) (t : ∀ n, Icc (0 : ℝ) (H n).horizon)
    (y : ∀ n, ((H n).stageAt (t n)).Carrier) (R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hRlim : Tendsto R atTop atTop) (τ : ℕ → ℝ) (hτ : ∀ k, 0 < τ k) (hτ1 : ∀ k, τ k ≤ 1)
    (htraced : ∀ k : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      (H n).isTracedRegion (t n) (y n) (((k + 3 : ℕ) : ℝ) / Real.sqrt (R n)) (τ k / R n)
        (K * R n))
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    {t₀ : ℕ → ℝ} (hsliver : Tendsto (fun n => R n * (t n - t₀ n)) atTop (𝓝 0))
    (hnc : ∀ n (v : Icc (0 : ℝ) (H n).horizon) (p : ((H n).stageAt v).Carrier) (r : ℝ),
      (v : ℝ) < t₀ n → r ≤ ρ → (H n).isParabolicallyRmControlledBall v p r →
      ENNReal.ofReal κ * ENNReal.ofReal r ^ 3 ≤
        Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((H n).stageAt v).Carrier
          ((H n).stageMetric ((H n).activeStage v) v)
          (riemannianBallOf ((H n).stageMetric ((H n).activeStage v) v) p r))
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : ∀ n (v : Icc (0 : ℝ) (H n).horizon), (v : ℝ) ≤ t n →
      ∀ x : ((H n).stageAt v).Carrier,
        curvatureOperatorLowerBoundAt ((H n).stageMetric ((H n).activeStage v) v) x
          (metricAlgebraicCurvatureTensorAt ((H n).stageMetric ((H n).activeStage v) v) x)
          (Phi (metricScalarAt ((H n).stageMetric ((H n).activeStage v) v) x)))
    {eps C1 C2 Cq : ℝ} (heps0 : 0 < eps) (heps : eps ≤ crossingNeckAccuracy.{u}) {qs : ℕ → ℝ}
    (hqs : ∀ n, qs n ≤ R n * Cq)
    (hwit : ∀ n (v : Icc (0 : ℝ) (H n).horizon), (v : ℝ) < t₀ n →
      (H n).time ((H n).activeStage v) < v → ∀ p : ((H n).stageAt v).Carrier,
        qs n < metricScalarAt ((H n).stageMetric ((H n).activeStage v) v) p →
        ∃ Wt : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((H n).stageMetric ((H n).activeStage v) v) eps C1 C2 p,
          Wt.capTubeHasNeckChart eps) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ A : ℝ, 0 < A → ∀ᶠ i in atTop,
      ∀ x ∈ riemannianBallOf ((H (ψ i)).stageMetric ((H (ψ i)).activeStage (t (ψ i)))
          (t (ψ i))) (y (ψ i)) (A / Real.sqrt (R (ψ i))),
        metricScalarAt ((H (ψ i)).stageMetric ((H (ψ i)).activeStage (t (ψ i))) (t (ψ i))) x ≤
          C₀ * R (ψ i) := by
  have pos_of_le_mul {a b c : ℝ} (ha : 0 < a) (hab : a ≤ c * b)
      (hc : 0 ≤ c) : 0 < b := by
    by_contra hb
    exact (ha.trans_le hab).not_ge
      (mul_nonpos_of_nonneg_of_nonpos hc (not_lt.mp hb))
  obtain ⟨W, h, hblock, hlip, -, hlow, hpinchW, -, f, hf, P, F, ⟨Cd, hcan⟩, hPc, hconn,
      -, V, N, hV, hVF, φ, hφ, hφF, Gloc, hG0, -, -, ψ₁, hψ₁, hconv⟩ :=
    EventData.ObservedHistory.exists_local_pointed_flow_limits_with_time_lipschitz_survivor_maps_of_depth_schedule
      H t y R hR hRlim τ hτ htraced hκ hρ hsliver hnc hPhi hpinch
  let _ : ConnectedSpace P.M := hconn
  obtain ⟨hVmono, hVcover⟩ := Geometry.Metric.monotone_and_cover_of_riemannianBallOf_eq hconn hV
  have hβτ : ∀ k : ℕ, 0 < ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) * τ k := fun k =>
    mul_pos (by positivity) (hτ k)
  have hβτle : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) * τ k ≤ τ k := fun k => by
    have h1 : ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      push_cast
      linarith
    nlinarith [hτ k]
  have hconv0 := fun k (K' : Set (V k)) (hK' : IsCompact K') p η (hη : 0 < η) =>
    (hconv k K' hK' p η hη).imp fun _ hj i hi => (hj i hi).imp fun _ hb => by
      have h1 := hb 0 ⟨neg_nonpos.mpr (hβτ k).le, le_rfl⟩
      rw [hG0 k] at h1
      exact h1
  have hcone := DifferentialGeometry.Geometry.Compactness.CheegerGromov.curvatureOperator_nonnegative_of_local_pinching_limit
    (h := fun k n _ => h k n 0) (G := fun _ => P.metric) hf hVmono hVcover hψ₁
    (fun k K' hK' p η hη => (hconv0 k K' hK' p η hη).imp fun _ hj i hi =>
      (hj i hi).imp fun _ hb _ _ => hb) hRlim hPhi
    (fun k => (hpinchW k).mono fun n hn _ _ x => hn 0 ⟨neg_nonpos.mpr (hτ k).le, le_rfl⟩ x)
    0 le_rfl
  have hcompl : RiemannianMetricComplete P.metric :=
    ⟨DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete.complete P hPc⟩
  let E' : ℕ → Set ℝ := fun m => Iic 0 ∩
    ({s | t₀ m ≤ t m + s / R m} ∪ {s | ∃ i, t m + s / R m = (H m).time i})
  have hEs : ∀ m s, s ≤ 0 → s ∉ E' m →
      t m + s / R m < t₀ m ∧ ∀ i, t m + s / R m ≠ (H m).time i := by
    intro m s hs hsE
    simp only [E', mem_inter_iff, mem_Iic, mem_union, mem_ofPred_eq, not_and, not_or,
      not_exists] at hsE
    obtain ⟨h1, h2⟩ := hsE hs
    exact ⟨not_le.mp h1, h2⟩
  have hE' : ∀ m, (E' m \ Icc (-(R m * (t m - t₀ m))) 0).Finite := by
    intro m
    refine (Set.finite_range fun i : Fin ((H m).eventCount + 1) =>
      R m * ((H m).time i - t m)).subset ?_
    rintro s ⟨⟨hs0, hs⟩, hsI⟩
    have hs0 : s ≤ 0 := hs0
    have hRm := hR m
    rcases hs with hs | ⟨i, hi⟩
    · refine absurd ⟨?_, hs0⟩ hsI
      have hs1 : t₀ m ≤ t m + s / R m := hs
      have hs' : (t₀ m - t m) * R m ≤ s :=
        (le_div_iff₀ hRm).mp (by linarith)
      linarith
    · refine ⟨i, ?_⟩
      have : s / R m = (H m).time i - t m := by linarith
      change R m * ((H m).time i - t m) = s
      rw [← this, mul_div_assoc']
      exact mul_div_cancel_left₀ s hRm.ne'
  obtain ⟨σ₀, hσ₀, hσ₀E⟩ := exists_tendsto_forall_notMem_of_finite_diff_Icc hsliver hE' le_rfl
  obtain ⟨D, hD, hB6⟩ := EventData.ObservedHistory.exists_neckAlternatives_of_survivor_maps.{u}
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = max 1 (max (2 * |C1|) C2) := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := hC ▸ le_max_left _ _
  have hC0 : max (2 * |C1|) C2 ≤ C := hC ▸ le_max_right _ _
  have hC00 : 0 ≤ max (2 * |C1|) C2 := le_max_of_le_left (by positivity)
  have hDe : 0 ≤ D + 2 * eps⁻¹ := by have := inv_pos.mpr heps0; linarith
  obtain ⟨qW, hqW⟩ : ∃ qW : ℝ,
      qW = max Cq ((Real.exp 1 * (C + (D + 2 * eps⁻¹) * Real.sqrt C)) ^ 2) := ⟨_, rfl⟩
  have hxnn : 0 ≤ Real.exp 1 * (C + (D + 2 * eps⁻¹) * Real.sqrt C) :=
    mul_nonneg (Real.exp_pos 1).le
      (add_nonneg (by linarith) (mul_nonneg hDe (Real.sqrt_nonneg _)))
  have hqWsq : (Real.exp 1 * (C + (D + 2 * eps⁻¹) * Real.sqrt C)) ^ 2 ≤ qW :=
    hqW ▸ le_max_right _ _
  have hqWs : Cq ≤ qW := hqW ▸ le_max_left _ _
  have hqW0 : 0 ≤ qW := (sq_nonneg _).trans hqWsq
  have he2 : Real.exp 1 ^ 2 = Real.exp 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  obtain ⟨hη₀, hslice⟩ :=
    (Geometry.Neck.exists_scalar_bound_of_curvatureOperator_nonnegative_of_neck_alternatives.{u}).choose_spec
  let η₀ := (Geometry.Neck.exists_scalar_bound_of_curvatureOperator_nonnegative_of_neck_alternatives.{u}).choose
  let alpha := min (η₀ / 2) (1 / 44)
  have halpha : 0 < alpha := lt_min (half_pos hη₀) (by norm_num)
  have h2α : 2 * alpha ≤ η₀ := by
    calc
      2 * alpha ≤ 2 * (η₀ / 2) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      _ = η₀ := by ring
  have hsmall2 : 2 * alpha < 1 / 11 := by
    calc
      2 * alpha ≤ 2 * (1 / 44 : ℝ) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      _ < 1 / 11 := by norm_num
  have hnmt : Geometry.Neck.neckModelTolerance alpha < 1 / 11 :=
    (Geometry.Neck.neckModelTolerance_le alpha).trans_lt (by linarith only [halpha, hsmall2])
  have hεα : eps ≤ Geometry.Neck.neckModelTolerance alpha := heps
  obtain ⟨C', hC'⟩ := hslice P.metric hcompl hcone h2α (by
    refine DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.neck_alternatives_of_local_flow_limit_at_shifted_times halpha hsmall2 hf F Cd hcan
      hPc hconn hV hVF hφF (G := fun _ => P.metric) hψ₁ (σ := fun _ => σ₀)
      (fun _ _ k _ K' hK' p η hη =>
        (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.tendsto_metricDerivNormSupOn_localPull_shifted_to_zero_of_time_lipschitz hf F Cd hcan
          hPc hV hφF hψ₁ hconv0 hβτ hlip hσ₀ (fun m => (hσ₀E m).1) k K' hK' p hη).imp
          fun _ hj i hi => (hj i hi).imp fun _ hb =>
            ⟨⟨le_trans (neg_le_neg (le_trans (hβτle k) ((hτ1 k).trans (by
              push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])))) hb.1.1, hb.1.2⟩,
              hb.2⟩)
      (fun _ _ => hcompl) (E := fun m => {s | s ≠ σ₀ m})
      (fun _ _ => Eventually.of_forall fun m => by simp) (q := qW) hC1 ?_ 0 le_rfl
    intro k
    filter_upwards [hblock k, hlow k, hσ₀.eventually (Ioi_mem_nhds (neg_neg_of_pos (hβτ k)))]
      with m hn hlowm hσm s hs hsE z hz hqz
    have hsσ : s = σ₀ m := by simpa using hsE
    subst hsσ
    obtain ⟨hWset, -, h0eq, ⟨a, -, ha, fs, hfs, hinj, -, -, hp⟩, -⟩ := hn
    obtain ⟨hσ0, hσE'⟩ := hσ₀E m
    obtain ⟨hst₀, hne⟩ := hEs m (σ₀ m) hσ0 hσE'
    have hsτ : σ₀ m ∈ Icc (-τ k) 0 := ⟨(neg_le_neg (hβτle k)).trans hσm.le, hσ0⟩
    have hsIn : σ₀ m ∈ Icc (-(((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) * τ k)) 0 := ⟨hσm.le, hσ0⟩
    have hzpos := hqW0.trans_lt hqz
    have hcpt : IsCompact (riemannianClosedBallOf (h k m 0) z 1) := by
      have hdom : ((t m : ℝ) + 0 / R m) ∈ (H m).stageDomain ((H m).activeStage (t m)) := by
        simpa using (H m).activeStage_mem (t m)
      rw [h0eq 0 ⟨neg_nonpos.mpr (hτ k).le, le_rfl⟩ hdom, zero_div, add_zero,
        EventData.ObservedHistory.scaleMetric_restrictOpen]
      exact FILL910.isCompact_riemannianClosedBallOf_restrictOpen_of_subset _ _ _ _
        (closedBall_one_subset_of_ball_eq _ _ _ k hWset _ hz)
    have hsmall := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left
        (add_le_add hC0 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hC0) hDe))
        (Real.exp_pos 1).le)
      ((Real.lt_sqrt hxnn).mpr (hqWsq.trans_lt hqz))
    have hqs' : qs m ≤ R m * qW :=
      (hqs m).trans (mul_le_mul_of_nonneg_left hqWs (hR m).le)
    have key := hB6 _ _ (hR m) hqs' (Real.exp_pos 1) a ha fs hfs hinj hp (hwit m) hsτ hst₀
      (fun hv => lt_of_le_of_ne (EventData.ObservedHistory.activeStage_time_le _ _)
        fun heq => hne _ heq.symm) z hcpt
      (fun y' _ u => by rw [he2]; exact hlowm (σ₀ m) hsIn y' u) hqz hsmall
    rcases key with nk | ⟨w, nk, h2, h3, h4⟩ | h5
    · exact Or.inl (nk.map fun n => n.mono hεα hnmt)
    · have hw0 := pos_of_le_mul hzpos h2 hC00
      refine Or.inr (Or.inl ⟨w, nk.map fun n => n.mono hεα hnmt,
        h2.trans (mul_le_mul_of_nonneg_right hC0 hw0.le),
        h3.trans (mul_le_mul_of_nonneg_right hC0 hzpos.le), h4.trans_le ?_⟩)
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hC0 (Real.sqrt_nonneg _))
    · exact Or.inr (Or.inr fun y' hy => (h5 y' hy).trans
        (mul_le_mul_of_nonneg_right hC0 hzpos.le)))
  refine ⟨f, hf, max (C' + 1) 1, le_max_right _ _, fun A hA => ?_⟩
  filter_upwards [DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.eventually_scalar_le_on_ball_of_limit_scalar_le F Cd hcan hPc hC' hA]
    with i hi
  intro x hx
  have hR0 := hR (f i)
  have hsR : Real.sqrt (R (f i)) * (A / Real.sqrt (R (f i))) = A := by
    have := Real.sqrt_pos.mpr hR0
    field_simp
  have hxX := riemannianBallOf_scaleMetric (R (f i)) hR0
    ((H (f i)).stageMetric ((H (f i)).activeStage (t (f i))) (t (f i))) (y (f i))
    (A / Real.sqrt (R (f i)))
  rw [hsR] at hxX
  rw [← hxX] at hx
  have hle := hi x hx
  change metricScalarAt (scaleMetric (R (f i)) hR0
    ((H (f i)).stageMetric ((H (f i)).activeStage (t (f i))) (t (f i)))) x ≤ C' + 1 at hle
  rw [metricScalarAt_scaleMetric, inv_mul_le_iff₀ hR0] at hle
  have h1 : C' + 1 ≤ max (C' + 1) 1 := le_max_left _ _
  refine hle.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h1 hR0.le

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
end

end TracedRegionTimeZeroScalarBoundSource

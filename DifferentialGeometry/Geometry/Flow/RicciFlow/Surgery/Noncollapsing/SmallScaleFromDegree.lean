module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.HistoryDegreeBound
public import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromovVolumeRatio
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SmallScaleNoncollapsingThroughSurgery

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Noncollapsing
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {N : ℕ}
open DifferentialGeometry.RicciFlow.Surgery

private local instance (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) : MeasurableSpace P.Carrier :=
  borel P.Carrier

namespace RetainedCoreHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (H : Surgery.Topology.RetainedCoreHistory.{u})















private theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.ball_volume_of_spatialCanonicalWitness {κW ε C1 C2 : ℝ} (hκW : 0 ≤ κW)
    (hW : ∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {x : P.Carrier}
      (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g ε C1 C2 x), W.capTubeHasNeckChart ε →
      StageFiniteDegreeBound P N → ∀ r : ℝ, 0 < r →
      r ^ 4 * normSq0S g x 4 (metricRm04At g x) ≤ 1 →
      ENNReal.ofReal (κW * r ^ 3) ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.Carrier g (riemannianBallOf g x r))
    (t : Icc (0 : ℝ) H.toHistory.horizon) (p : (H.toHistory.stageAt t).Carrier) (r : ℝ)
    (hsc : StageFiniteDegreeBound (H.toHistory.stageAt t) N)
    (hwit : ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.toHistory.stageMetric (H.toHistory.activeStage t) t)
      ε C1 C2 p, W.capTubeHasNeckChart ε)
    (hball : H.toHistory.isParabolicallyRmControlledBall t p r) :
    ENNReal.ofReal κW * ENNReal.ofReal r ^ 3 ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.toHistory.stageAt t).Carrier
        (H.toHistory.stageMetric (H.toHistory.activeStage t) t)
        (riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) p r) := by
  obtain ⟨W, hW'⟩ := hwit
  have hr : 0 < r := hball.1
  have hp : p ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) p r := by
    change riemannianEDistOf _ p p < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  have hv := hW W hW' hsc r hr (hball.terminal_curvature_bound H.toHistory p hp)
  rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul hκW]
  exact hv

private theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.noncollapsedAtRegularTimesBefore_of_slab_supply
    {p : Surgery.Topology.CutoffParameters}
    (records : ∀ i : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H.toHistory i p)
    (hcan : ∀ i b, ((records i).static b).hasCanonicalWindow)
    (hscale : ∀ i b z, ((records i).static b).neck.scale / 2 ≤
      metricScalarAt ((records i).static b).witness.metric (((records i).static b).witness.cap z))
    (hacc : p.modelAccuracy ≤ 1 / 2)
    {Ctime Cgrad : ℝ≥0} {qcan qs M c Dcap Dstar θcap r₀ η ε C1 C2 κ₁ κW κ₀ cBG t₀ : ℝ}
    {phi : ℝ → ℝ}
    (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) (hpinch : H.EventSlabsPinched phi)
    (hwinScale : ∀ (j : Fin H.eventCount) (b : (H.toHistory.event j).RetainedBoundaryIndex)
      (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius), ‖x.val‖ < Dcap + 1 →
      ((records j).static b).neck.scale / 2 ≤
        metricScalarAt (H.initialMetric j.succ) (((records j).static b).window x))
    (hbig : ∀ (j : Fin H.eventCount) (b : (H.toHistory.event j).RetainedBoundaryIndex),
      (2 + Ctime * θcap) * M < ((records j).static b).neck.scale)
    (hqM : qcan ≤ M) (hsM : qs ≤ M) (hM : 1 ≤ 4 * M)
    (hc : 0 < c) (hcgrad : (Cgrad : ℝ) * c ≤ 1 / 4) (hctime : 8 * Ctime * c ^ 2 ≤ 1)
    (hcpinch : 3072 * (1 + phi 1 + phi 0) ^ 2 * c ^ 4 ≤ 1)
    (hDstar : Dcap ≤ Dstar) (hDmodel : Dstar ≤ p.modelRadius) (hθ : 16 * c ^ 2 ≤ θcap)
    (hwin : 2 * DifferentialGeometry.Geometry.Neck.transitionEnd +
      Real.sqrt 32 * c * Real.exp (288 * Real.sqrt 3 * (1 + phi 1 + phi 0) * c ^ 2) < Dcap)
    (hr₀ : 0 < r₀) (hr₀c : r₀ ≤ c / Real.sqrt M) (hr₀ε : r₀ ≤ ε) (hr₀1 : r₀ ≤ 1)
    (hcη : c ^ 2 / M ≤ η) (hcBG : 0 ≤ cBG) (hκ₁ : 0 ≤ κ₁)
    (hBG : ∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (g : P.Metric) (p : P.Carrier) {r R : ℝ},
      0 < r → r ≤ R →
      (∀ x ∈ riemannianBallOf g p R, R ^ 4 * normSq0S g x 4 (metricRm04At g x) ≤ 1) →
      ENNReal.ofReal (cBG * (r / R) ^ 3) *
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier g (riemannianBallOf g p R) ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier g (riemannianBallOf g p r))
    (hκW : 0 ≤ κW)
    (hW : ∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {x : P.Carrier}
      (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g ε C1 C2 x), W.capTubeHasNeckChart ε →
      StageFiniteDegreeBound P N → ∀ r : ℝ, 0 < r →
      r ^ 4 * normSq0S g x 4 (metricRm04At g x) ≤ 1 →
      ENNReal.ofReal (κW * r ^ 3) ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.Carrier g (riemannianBallOf g x r))
    (hdegree : ∀ t : Icc (0 : ℝ) H.toHistory.horizon,
      StageFiniteDegreeBound (H.toHistory.stageAt t) N)
    (habove : H.NoncollapsedAboveBefore κ₁ r₀ ε t₀)
    (hinit : ∀ (t : Icc (0 : ℝ) H.toHistory.horizon) (p : (H.toHistory.stageAt t).Carrier)
      (r : ℝ), (t : ℝ) ≤ η → r ≤ 1 → H.toHistory.isParabolicallyRmControlledBall t p r →
      ENNReal.ofReal κ₀ * ENNReal.ofReal r ^ 3 ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.toHistory.stageAt t).Carrier
          (H.toHistory.stageMetric (H.toHistory.activeStage t) t)
          (riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) p r))
    (hsupply : ∀ t : Icc (0 : ℝ) H.toHistory.horizon, (t : ℝ) < t₀ →
      (∀ i : Fin (H.eventCount + 1), H.time i ≠ t) →
      (∃ i : Fin H.eventCount, H.toHistory.activeStage t = i.castSucc ∧ ∃ t₁ : ℝ,
        (t : ℝ) ∈ Ioo (H.time i.castSucc) t₁ ∧
        H.EventSlabsDerivative Ctime qcan (H.toHistory.activeStage t) ∧
        (H.toHistory.event i).incoming.DerivativeBoundBefore Ctime qcan t₁ ∧
        (H.toHistory.event i).incoming.GradientBoundBefore Cgrad qcan t₁ ∧
        (H.toHistory.event i).incoming.SpatiallyCanonicalBefore ε C1 C2 qs t₁) ∨
      ∃ h : H.time (Fin.last H.eventCount) < H.horizon,
        H.toHistory.activeStage t = Fin.last H.eventCount ∧
        Perelman.PhiAlmostNonnegative (H.finalSlab h).flow
          (Icc (H.time (Fin.last H.eventCount)) H.horizon) phi ∧
        ∃ t₁ : ℝ, (t : ℝ) ∈ Ioo (H.time (Fin.last H.eventCount)) t₁ ∧
        H.EventSlabsDerivative Ctime qcan (H.toHistory.activeStage t) ∧
        ((H.finalSlab h).restrictIncoming le_rfl h le_rfl).DerivativeBoundBefore Ctime qcan t₁ ∧
        ((H.finalSlab h).restrictIncoming le_rfl h le_rfl).GradientBoundBefore Cgrad qcan t₁ ∧
        ((H.finalSlab h).restrictIncoming le_rfl h le_rfl).SpatiallyCanonicalBefore ε C1 C2 qs
          t₁) :
    H.NoncollapsedAtRegularTimesBefore (min (min (cBG * κ₁) κW) κ₀) r₀ t₀ := by
  refine H.noncollapsedAtRegularTimesBefore_of_cases (M := M) hr₀ε hr₀1 hcBG hκ₁ hBG habove ?_ ?_
    hinit
  · intro t y ht hreg hηt hyM
    have htM : c ^ 2 / M ≤ t := hcη.trans hηt.le
    rcases hsupply t ht hreg with ⟨i, hi, t₁, ht₁, hslabs, hder, hgrad, -⟩ |
      ⟨h, hlastA, hfp, t₁, ht₁, hslabs, hder, hgrad, -⟩
    · exact H.isParabolicallyRmControlledBall_of_scalar_le_on_eventSlab records hcan hscale hacc
        hphi hpinch hwinScale hbig hqM hM hc hcgrad hctime hcpinch hDstar hDmodel hθ hwin hr₀
        hr₀c t i hi y hyM htM hslabs
        ((H.toHistory.event i).incoming.derivativeBoundBefore_mono ht₁.2.le hder)
        (fun w hw v => hgrad w t ht₁ hw v)
    · exact H.isParabolicallyRmControlledBall_of_scalar_le_on_terminalSlab records hcan hscale hacc
        hphi hpinch hwinScale hbig hqM hM hc hcgrad hctime hcpinch hDstar hDmodel hθ hwin hr₀
        hr₀c t h hlastA hfp y hyM htM hslabs
        (((H.finalSlab h).restrictIncoming le_rfl h le_rfl).derivativeBoundBefore_mono
          ht₁.2.le hder)
        (fun w hw v => hgrad w t ht₁ hw v)
  · intro t y r ht hreg hyM hball
    have hq : qs < metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y :=
      hsM.trans_lt hyM
    refine H.ball_volume_of_spatialCanonicalWitness hκW hW t y r (hdegree t) ?_ hball
    rcases hsupply t ht hreg with ⟨i, hi, t₁, ht₁, -, -, -, hSC⟩ |
      ⟨h, hlastA, -, t₁, ht₁, -, -, -, hSC⟩
    · exact H.exists_spatialCanonicalWitness_of_spatiallyCanonicalBefore_on_eventSlab t i hi hSC ht₁ y hq
    · exact H.exists_spatialCanonicalWitness_of_spatiallyCanonicalBefore_on_terminalSlab t h hlastA hSC ht₁ y hq

end RetainedCoreHistory

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

end ObservedHistory

theorem smallScaleNoncollapsingThroughSurgery_of_historyDegreeBound
    (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) (N : ℕ) (hN : 0 < N)
    (hdegree : UniformHistoryDegreeBound P₀ g₀ N) :
    SmallScaleNoncollapsingThroughSurgery P₀ g₀ := by
  intro B ε C1 C2 C1s C2s τmin Ctime Cgrad phi κ₁ hB hε hε' hC1 hC2 hC1s hC2s hτ hphi hκ₁
  obtain ⟨cBG, hcBG, hBG⟩ := DifferentialGeometry.Geometry.Comparison.exists_riemannianVolumeMeasure_ball_ge_of_rm_le.{u}
  obtain ⟨κW, hκW, hW⟩ :=
    exists_uniform_ball_volume_lower_of_canonicalWitness_stageDegreeBound.{u} ε C1s C2s N hN
  obtain ⟨κ₀, η, hκ₀, hη, hinit⟩ :=
    Surgery.Topology.exists_initial_layer_noncollapsed_of_initialIdentification P₀ g₀
  obtain ⟨cT, hcT, -, hS0⟩ := Surgery.Topology.exists_noncollapsedBefore_of_regularTimes.{u}
  have hCg : (0 : ℝ) ≤ Cgrad := Cgrad.2
  have hCt : (0 : ℝ) ≤ Ctime := Ctime.2
  set L : ℝ := 1 + (Cgrad : ℝ) + 8 * (Ctime : ℝ) + 3072 * (1 + phi 1 + phi 0) ^ 2 with hLdef
  have hL1 : 1 ≤ L := by
    linarith only [hLdef, hCg, hCt, sq_nonneg (1 + phi 1 + phi 0)]
  set c : ℝ := 1 / (4 * L) with hcdef
  have hc : 0 < c := by positivity
  have hLc : L * c = 1 / 4 := by
    rw [hcdef, ← mul_div_assoc, mul_one, mul_comm (4 : ℝ) L, div_mul_eq_div_div,
      div_self (ne_of_gt (lt_of_lt_of_le zero_lt_one hL1))]
  have hc4 : c ≤ 1 / 4 := by
    calc c = 1 * c := (one_mul c).symm
      _ ≤ L * c := mul_le_mul_of_nonneg_right hL1 hc.le
      _ = 1 / 4 := hLc
  have hcgrad : (Cgrad : ℝ) * c ≤ 1 / 4 := by
    have hgradL : (Cgrad : ℝ) ≤ L := by
      linarith only [hLdef, hCt, sq_nonneg (1 + phi 1 + phi 0)]
    calc (Cgrad : ℝ) * c ≤ L * c := mul_le_mul_of_nonneg_right hgradL hc.le
      _ = 1 / 4 := hLc
  have hctime : 8 * (Ctime : ℝ) * c ^ 2 ≤ 1 := by
    have h1 : 8 * (Ctime : ℝ) * c ^ 2 ≤ L * c ^ 2 :=
      mul_le_mul_of_nonneg_right
        (by linarith only [hLdef, hCg, sq_nonneg (1 + phi 1 + phi 0)]) (sq_nonneg c)
    have h2 : L * c ^ 2 = c / 4 := by
      rw [pow_two, ← mul_assoc, hLc, div_mul_eq_mul_div, one_mul]
    linarith only [h1, h2, hc4]
  have hcpinch : 3072 * (1 + phi 1 + phi 0) ^ 2 * c ^ 4 ≤ 1 := by
    have h1 : 3072 * (1 + phi 1 + phi 0) ^ 2 * c ^ 4 ≤ L * c ^ 4 :=
      mul_le_mul_of_nonneg_right (by linarith only [hLdef, hCg, hCt]) (by positivity)
    have h2 : L * c ^ 4 = c ^ 3 / 4 := by
      rw [pow_succ', ← mul_assoc, hLc, div_mul_eq_mul_div, one_mul]
    have h3 : c ^ 3 ≤ 1 := pow_le_one₀ hc.le (by linarith only [hc4])
    linarith only [h1, h2, h3]
  have hκpos : 0 < min (min (cBG * κ₁) κW) κ₀ := lt_min (lt_min (mul_pos hcBG hκ₁) hκW) hκ₀
  refine ⟨cT * min (min (cBG * κ₁) κW) κ₀, mul_pos hcT hκpos, ?_⟩
  intro qcan qs hqcan hqs
  set M : ℝ := max (max qs (1 / 4)) (c ^ 2 / η) with hMdef
  have hqsM : qs ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM4 : 1 ≤ 4 * M := by
    have := (le_max_right qs (1 / 4)).trans (le_max_left _ (c ^ 2 / η))
    linarith only [this]
  have hMpos : 0 < M := by linarith only [hM4]
  have hqM : qcan ≤ M := hqs.trans hqsM
  have hcη : c ^ 2 / M ≤ η := by
    rw [div_le_iff₀ hMpos]
    have h := le_max_right (max qs (1 / 4)) (c ^ 2 / η)
    calc c ^ 2 = c ^ 2 / η * η := (div_mul_cancel₀ _ (ne_of_gt hη)).symm
      _ ≤ M * η := mul_le_mul_of_nonneg_right h hη.le
      _ = η * M := mul_comm _ _
  set r₀ : ℝ := min (min ε (c / Real.sqrt M)) 1 with hr₀def
  have hr₀ : 0 < r₀ := lt_min (lt_min hε (div_pos hc (Real.sqrt_pos.mpr hMpos))) one_pos
  have hr₀ε : r₀ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀c : r₀ ≤ c / Real.sqrt M := (min_le_left _ _).trans (min_le_right _ _)
  have hr₀1 : r₀ ≤ 1 := min_le_right _ _
  set Dcw : ℝ := 2 * DifferentialGeometry.Geometry.Neck.transitionEnd +
    Real.sqrt 32 * c * Real.exp (288 * Real.sqrt 3 * (1 + phi 1 + phi 0) * c ^ 2) + 1
    with hDcwdef
  have hTE := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
  have hwin : 2 * DifferentialGeometry.Geometry.Neck.transitionEnd +
      Real.sqrt 32 * c * Real.exp (288 * Real.sqrt 3 * (1 + phi 1 + phi 0) * c ^ 2) < Dcw := by
    rw [hDcwdef]
    linarith only
  have hDcw : DifferentialGeometry.Geometry.Neck.transitionEnd < Dcw := by
    have hnonneg : 0 ≤ Real.sqrt 32 * c * Real.exp (288 * Real.sqrt 3 * (1 + phi 1 + phi 0) * c ^ 2) :=
      by positivity
    linarith only [hDcwdef, hTE, hnonneg]
  set K : ℝ := (2 + Ctime * (16 * c ^ 2)) * M with hKdef
  have hK : 0 < K := by positivity
  obtain ⟨ε₀, hε₀, hrecords⟩ := Surgery.Topology.exists_cutoff_records_with_canonical_windows_and_neck_scale_lower_bound.{u} Dcw K hK hDcw
  refine ⟨r₀, 1, (Real.sqrt (4 * K))⁻¹, ε₀, Dcw + 2, 2, hr₀, one_pos, by positivity, hε₀,
    by linarith only [hDcw, hTE], ?_⟩
  intro p₀ δbound ρbound hacc₀ hD₀ hm₀ _ hρ₀ H hH hpinch
  have hstages : ∀ k : Fin (H.eventCount + 1), StageFiniteDegreeBound (H.stage k) N :=
    hdegree H hH
  refine ⟨?_, ?_⟩
  · intro j _ hder hgrad hspat t₀ ht₀ _ hdb hgb hsb habove
    obtain ⟨p, records, hcan, hscale, hacc, hradius, hwinScale, hbig⟩ :=
      hrecords H hH.2.2.2.1 hH.2.2.2.2 hacc₀ hD₀ hm₀ hρ₀
    refine hS0 H hκpos ?_
    refine H.noncollapsedAtRegularTimesBefore_of_slab_supply records hcan hscale hacc hphi hpinch
      hwinScale hbig hqM hqsM hM4 hc hcgrad hctime hcpinch (by linarith only : Dcw ≤ Dcw + 2) hradius
      le_rfl hwin hr₀ hr₀c hr₀ε hr₀1 hcη hcBG.le hκ₁.le hBG hκW.le hW
      (fun t => hstages _) habove (hinit H hH.1 (fun i => (records i).singular)) ?_
    intro t ht hreg
    left
    have hk : H.toHistory.activeStage t ≠ Fin.last H.eventCount := by
      intro hk
      have h1 := H.toHistory.activeStage_time_le t
      rw [hk] at h1
      have h2 : H.time j.succ ≤ H.time (Fin.last H.eventCount) :=
        H.time_strictMono.monotone (Fin.le_last _)
      have h3 : H.time (Fin.last H.eventCount) ≤ (t : ℝ) := h1
      linarith only [h2, h3, ht, ht₀.2]
    obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hk
    have hle := H.toHistory.activeStage_time_le t
    rw [← hi] at hle
    have hle' : H.time i.castSucc ≤ (t : ℝ) := hle
    have hij : i ≤ j := by
      by_contra hji
      have hlt : j < i := lt_of_not_ge hji
      have : H.time j.succ ≤ H.time i.castSucc :=
        H.time_strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
      linarith only [this, hle', ht, ht₀.2]
    refine ⟨i, hi.symm, ?_⟩
    rcases hij.lt_or_eq with hlt | rfl
    · exact H.exists_eventSlab_bounds_of_stage_lt hder hgrad hspat t hreg i hi.symm
        (Fin.castSucc_lt_castSucc_iff.mpr hlt)
    · refine ⟨t₀, ⟨lt_of_le_of_ne hle' (hreg _), ht⟩, fun j' hj' => hder j' ?_, hdb, hgb, hsb⟩
      rw [← hi] at hj'
      exact hj'
  · intro s G hG hpG _ hder hgrad hspat t₀ _ _ hdb hgb hsb habove T hT hTs hTt
    have hHT : H.horizon ≤ T := hH.2.1 ▸ hT.le
    have hrec' :=
      Surgery.Topology.RetainedCoreHistory.hasCanonicalCutoffRecords_extendHorizon hH.2.2.2.1 T hHT
      (G.closedPrefix T hT hTs) hG.2
    obtain ⟨p, records, hcan, hscale, hacc, hradius, hwinScale, hbig⟩ :=
      hrecords _ hrec' hH.2.2.2.2 hacc₀ hD₀ hm₀ hρ₀
    refine hS0 _ hκpos ?_
    refine Surgery.Topology.RetainedCoreHistory.noncollapsedAtRegularTimesBefore_of_slab_supply _ records hcan
      hscale hacc hphi (H.eventSlabsPinched_extendHorizon hpinch hHT _ hG.2) hwinScale hbig hqM
      hqsM hM4 hc hcgrad hctime hcpinch (by linarith only : Dcw ≤ Dcw + 2) hradius le_rfl hwin hr₀
      hr₀c hr₀ε hr₀1 hcη hcBG.le hκ₁.le hBG hκW.le hW (fun t => hstages _)
      (habove T hT hTs hTt)
      (hinit _ (hH.1.elim fun A => ⟨⟨A.map, A.positive, A.metric_eq⟩⟩)
        (fun i => (records i).singular)) ?_
    intro t ht hreg
    by_cases hlastA :
        (H.extendHorizon T hHT (G.closedPrefix T hT hTs) hG.2).toHistory.activeStage t =
          Fin.last H.eventCount
    · right
      obtain ⟨h, hfp⟩ := Surgery.Topology.RetainedCoreHistory.extendHorizon_finalSlab_phiAlmostNonnegative (H := H)
        (G := G) (hG := hG.2) (T := T) (hHT := hHT) (hT := hT) (hTs := hTs) hpG
      have hle :=
        (H.extendHorizon T hHT (G.closedPrefix T hT hTs) hG.2).toHistory.activeStage_time_le t
      rw [hlastA] at hle
      refine ⟨h, hlastA, hfp, T, ⟨lt_of_le_of_ne hle (hreg _), ht⟩, ?_,
        Surgery.Topology.RetainedCoreHistory.extendHorizon_finalSlab_derivativeBoundBefore hdb hTt h,
        Surgery.Topology.RetainedCoreHistory.extendHorizon_finalSlab_gradientBoundBefore hgb hTt h,
        fun y v hv hq => hsb y v ⟨hv.1, hv.2.trans_le hTt⟩ hq⟩
      rw [hlastA]
      exact H.eventSlabsDerivative_extendHorizon hder hHT _ hG.2
    · left
      obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hlastA
      exact ⟨i, hi.symm, Surgery.Topology.RetainedCoreHistory.exists_eventSlab_bounds_of_stage_lt _
        (H.eventSlabsDerivative_extendHorizon hder hHT _ hG.2)
        (H.eventSlabsGradient_extendHorizon hgrad hHT _ hG.2) hspat t hreg i hi.symm
        (Fin.castSucc_lt_last i)⟩

end DifferentialGeometry.RicciFlow.Surgery.Noncollapsing

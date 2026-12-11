module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.GapTopFwd
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutoffRecordsOfVanishingRadius
public import DifferentialGeometry.Analysis.Calculus.ScaleFromVolume

@[expose] public section


set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Bundle Manifold
open DifferentialGeometry
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

private local instance (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) : MeasurableSpace P.Carrier :=
  borel P.Carrier
private local instance (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩

def stageVolume {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (g : P.Metric) : ℝ≥0∞ :=
  riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier g univ

private theorem stageVolume_heq_P6EV {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (h : P = Q)
    {g : P.Metric} {k : Q.Metric} (hk : HEq g k) :
    stageVolume g = stageVolume k := by
  cases h
  cases hk
  rfl

theorem exists_static_scale_volume_lower (q : CutoffParameters)
    (heps : q.modelAccuracy ≤ 1 / 2) :
    ∃ κ r : ℝ, 0 < κ ∧ 0 < r ∧
      ∀ (H : EventData.ObservedHistory.{u}) (i : Fin H.eventCount)
        (R : GeometricCutoffRecord H i q) (b : (H.event i).RetainedBoundaryIndex),
      (R.static b).hasCanonicalWindow →
      κ * (r / Real.sqrt (R.static b).neck.scale) ^ 3 ≤
        (stageVolume (H.initialMetric i.succ)).toReal := by
  obtain ⟨κ, hκ, hvol⟩ :=
    StandardCap.exists_uniform_scaled_window_ball_volume_lower (0 : ℝ)
  let r : ℝ := min (1 / 2) (q.modelRadius / 2)
  have hr : 0 < r := lt_min (by norm_num) (half_pos q.modelRadius_pos)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hrD : r < q.modelRadius :=
    (min_le_right _ _).trans_lt (half_lt_self q.modelRadius_pos)
  refine ⟨κ, r, hκ, hr, ?_⟩
  intro H i R b hcan
  let S := R.static b
  obtain ⟨_, _, _, _, w, _, hmetric, _⟩ := hcan
  let p : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius :=
    ⟨0, by change ‖(0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ < q.modelRadius + 1; simpa using
      (show (0 : ℝ) < q.modelRadius + 1 by linarith [q.modelRadius_pos])⟩
  have hbounds (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius) (hx : ‖x.val‖ < q.modelRadius)
      (v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
      (1 / 4 : ℝ) * DifferentialGeometry.Geometry.Neck.metric.inner x.val v v ≤
        (scaleMetric S.neck.scale S.neck.scale_pos (H.initialMetric i.succ)).inner
          (S.window x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel S.window x v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel S.window x v) ∧
      (scaleMetric S.neck.scale S.neck.scale_pos (H.initialMetric i.succ)).inner
          (S.window x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel S.window x v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel S.window x v) ≤
        4 * DifferentialGeometry.Geometry.Neck.metric.inner x.val v v := by
    have hb := w.window_inner_bounds heps hx v
    simp only [SmoothRiemannianMetric.restrictOpen_inner, DifferentialGeometry.Geometry.Neck.standardCapMetric_eq_metric] at hb
    rw [hmetric x v v, H.event_output i] at hb
    rw [scaleMetric_inner]
    have hn := metric_inner_self_nonneg DifferentialGeometry.Geometry.Neck.metric x.val v
    constructor <;> nlinarith only [hb.1, hb.2, hn]
  have hv := hvol (H.initialMetric i.succ) S.window S.window_smooth
    S.neck.scale S.neck.scale_pos hbounds p (by simp [p]) r hr hr1 (by simpa [p] using hrD)
  have hv' := hv.trans (measure_mono (subset_univ _))
  have ht := ENNReal.toReal_mono
    (show stageVolume (H.initialMetric i.succ) ≠ (⊤ : ℝ≥0∞) from by
      let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (H.initialMetric i.succ)
      exact measure_ne_top _ univ) hv'
  have hfrac : 0 ≤ r / Real.sqrt S.neck.scale :=
    div_nonneg hr.le (Real.sqrt_nonneg _)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hκ.le,
    ENNReal.toReal_ofReal hfrac] using ht

private theorem finite_stage_volumes_P6EV (T : ℕ → EventData.ObservedHistory.{u}) (N : ℕ) :
    ∃ V : ℝ, 0 < V ∧ ∀ n, n ≤ N → ∀ j : Fin ((T n).eventCount + 1),
      (stageVolume ((T n).initialMetric j)).toReal ≤ V := by
  classical
  let v (n : Fin (N + 1)) (j : Fin ((T n).eventCount + 1)) : ℝ :=
    (stageVolume ((T n).initialMetric j)).toReal
  let w (n : Fin (N + 1)) : ℝ := ∑ j, v n j
  have hw (n : Fin (N + 1)) : 0 ≤ w n :=
    Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  refine ⟨1 + ∑ n, w n, by positivity, ?_⟩
  intro n hn j
  let k : Fin (N + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
  have hj : v k j ≤ w k := by
    dsimp only [w]
    exact Finset.single_le_sum (f := v k)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)
  have hk : w k ≤ ∑ n, w n :=
    Finset.single_le_sum (fun n _ => hw n) (Finset.mem_univ k)
  change v k j ≤ 1 + ∑ n, w n
  linarith only [hj, hk]

theorem exists_early_output_volume_bound {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (B : ℝ) :
    ∃ V : ℝ, 0 < V ∧ ∀ n (i : Fin (F.tower.history n).eventCount),
      (F.tower.history n).time i.succ ≤ B →
      (stageVolume ((F.tower.history n).initialMetric i.succ)).toReal ≤ V := by
  let N : ℕ := Nat.ceil (max 0 B) + 1
  have hBN : B ≤ (N : ℝ) := by
    have h := Nat.le_ceil (max 0 B)
    have hB := le_max_right (0 : ℝ) B
    dsimp only [N]
    push_cast
    linarith only [h, hB]
  let T := F.tower.toObservationTower
  obtain ⟨V, hV, hbound⟩ := finite_stage_volumes_P6EV T.history N
  refine ⟨V, hV, ?_⟩
  intro n i hi
  by_cases hn : n ≤ N
  · exact hbound n hn i.succ
  have hNn : N ≤ n := Nat.le_of_lt (Nat.lt_of_not_ge hn)
  let H := (F.tower.history n).toHistory
  let a : Icc (0 : ℝ) H.horizon :=
    ⟨N, Nat.cast_nonneg N, by
      change (N : ℝ) ≤ (F.tower.history n).horizon
      rw [F.tower.horizon_eq]
      exact_mod_cast hNn⟩
  have hia : H.time i.succ ≤ a.val := hi.trans hBN
  have hir := (H.event_reached_iff a i).mp hia
  let j : Fin ((H.restrict a).eventCount + 1) := ⟨i.val + 1, by
    change i.val + 1 < (H.activeStage a).val + 1
    omega⟩
  have hcast : Fin.castLE
      (Nat.add_le_add_right (Nat.le_of_lt_succ (H.activeStage a).isLt) 1) j = i.succ :=
    Fin.ext rfl
  have hstage : (H.restrict a).stage j = H.stage i.succ := by
    rw [H.restrict_stage_apply a j, hcast]
  have hmetric : HEq ((H.restrict a).initialMetric j) (H.initialMetric i.succ) := HEq.rfl
  have hp := T.integer_restrict N n hNn
  change (H.restrict a).SamePresentation (T.history N) at hp
  let j' : Fin ((T.history N).eventCount + 1) :=
    Fin.cast (congrArg (· + 1) hp.count_eq) j
  have hv : stageVolume (H.initialMetric i.succ) =
      stageVolume ((T.history N).initialMetric j') := by
    exact (stageVolume_heq_P6EV hstage hmetric).symm.trans
      (stageVolume_heq_P6EV (hp.stage_eq j) (hp.initialMetric_heq j))
  change (stageVolume (H.initialMetric i.succ)).toReal ≤ V
  rw [hv]
  exact hbound N le_rfl j'

theorem exists_uniform_static_scale_lower {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (records : CutoffRecords F q)
    (hcan : ∀ n i b, ((records n i).static b).hasCanonicalWindow)
    (heps : q.modelAccuracy ≤ 1 / 2) (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hlim : Tendsto q.delta atTop (𝓝 0)) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ n i b, s₀ ≤ ((records n i).static b).neck.scale := by
  have hΛ : 0 < q.recenterConstant :=
    lt_of_lt_of_le (by norm_num) q.recenterConstant_ge_four
  have hε : 0 < (1 / 2 : ℝ) / q.recenterConstant := div_pos (by norm_num) hΛ
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  obtain ⟨V, hV, hvol⟩ := exists_early_output_volume_bound F B
  obtain ⟨κ, r, hκ, hr, hwindow⟩ := exists_static_scale_volume_lower q heps
  let sE : ℝ := (min 1 (κ * r ^ 3 / V)) ^ 2
  let sL : ℝ := (2 * q.neckRadius 0 ^ 2)⁻¹
  have hsE : 0 < sE :=
    sq_pos_of_pos (lt_min zero_lt_one (div_pos (mul_pos hκ (pow_pos hr 3)) hV))
  have hnr : 0 < q.neckRadius 0 := q.neckRadius_pos 0 le_rfl
  have hsL : 0 < sL := inv_pos.mpr (mul_pos (by norm_num) (sq_pos_of_pos hnr))
  refine ⟨min sE sL, lt_min hsE hsL, ?_⟩
  intro n i b
  have ht0 : 0 ≤ (F.tower.history n).time i.succ :=
    (F.tower.history n).toHistory.time_nonneg i.succ
  by_cases hi : (F.tower.history n).time i.succ ≤ B
  · have hv := (hwindow (F.tower.history n).toHistory i (records n i) b (hcan n i b)).trans
      (hvol n i hi)
    have hscale : sE ≤ ((records n i).static b).neck.scale := by
      let S : ℝ := ((records n i).static b).neck.scale
      change sE ≤ S
      have hSpos : 0 < S := ((records n i).static b).neck.scale_pos
      have hvS : κ * (r / Real.sqrt S) ^ 3 ≤ V := hv
      have ha : 0 < min 1 (κ * r ^ 3 / V) :=
        lt_min zero_lt_one (div_pos (mul_pos hκ (pow_pos hr 3)) hV)
      have ha1 : min 1 (κ * r ^ 3 / V) ≤ 1 := min_le_left _ _
      have h1 : V * min 1 (κ * r ^ 3 / V) ≤ κ * r ^ 3 := by
        have hh := (le_div_iff₀ hV).mp (min_le_right 1 (κ * r ^ 3 / V))
        simpa only [mul_comm] using hh
      have hz : 0 < Real.sqrt S := Real.sqrt_pos.mpr hSpos
      have hzsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hSpos.le
      have hmul : κ * r ^ 3 ≤ V * Real.sqrt S ^ 3 := by
        rw [div_pow, ← mul_div_assoc] at hvS
        exact (div_le_iff₀ (pow_pos hz 3)).mp hvS
      have h2 : κ * r ^ 3 ≤ V * (S * Real.sqrt S) := by
        have hsqrt : Real.sqrt S ^ 3 = S * Real.sqrt S := by
          calc Real.sqrt S ^ 3 = Real.sqrt S ^ 2 * Real.sqrt S := by ring
            _ = S * Real.sqrt S := by rw [hzsq]
        rwa [hsqrt] at hmul
      exact DifferentialGeometry.sq_le_of_mul_le_of_le_mul_sqrt hV ha ha1 h1 h2
    exact (min_le_left sE sL).trans hscale
  · have hd := (hB _ (le_of_not_ge hi)).le
    have hΛδ : q.recenterConstant * q.delta ((F.tower.history n).time i.succ) ≤ 1 / 2 := by
      have hh := (le_div_iff₀ hΛ).mp hd
      simpa only [mul_comm] using hh
    have hscale := RetainedCoreHistory.inv_two_mul_sq_lt_static_scale_record
      (records n i) hΛδ le_rfl (hanti (by simp) ht0 ht0) b
    exact (min_le_right sE sL).trans hscale.le

theorem young_cap_birth_late {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (records : CutoffRecords F q)
    (hcan : ∀ n i b, ((records n i).static b).hasCanonicalWindow)
    (heps : q.modelAccuracy ≤ 1 / 2) (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hlim : Tendsto q.delta atTop (𝓝 0)) :
    ∀ θ : ℝ, 0 ≤ θ → ∀ B : ℝ, ∃ T : ℝ, 0 < T ∧
      ∀ n (i : Fin (F.tower.history n).eventCount) (b) (t : ℝ), T ≤ t →
      t - (F.tower.history n).time i.succ ≤ θ * ((records n i).static b).neck.scale⁻¹ →
      B ≤ (F.tower.history n).time i.succ ∧ t ≤ 2 * (F.tower.history n).time i.succ := by
  obtain ⟨s₀, hs₀, hscale⟩ :=
    exists_uniform_static_scale_lower F q records hcan heps hanti hlim
  intro θ hθ B
  let D : ℝ := θ * s₀⁻¹
  refine ⟨max 1 (max (2 * D) (B + D)),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro n i b t ht hage
  have hage' : t - (F.tower.history n).time i.succ ≤ D :=
    hage.trans (mul_le_mul_of_nonneg_left (inv_anti₀ hs₀ (hscale n i b)) hθ)
  have hT1 := (le_max_left (2 * D) (B + D)).trans ((le_max_right _ _).trans ht)
  have hT2 := (le_max_right (2 * D) (B + D)).trans ((le_max_right _ _).trans ht)
  constructor <;> linarith only [hage', hT1, hT2]

theorem young_cap_birth_late_of_scrsPlus {pB : CutoffParameters}
    {Γ : ClosedBirthConstants} {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    {T : BlockTower pB Γ P g Cdist cMax Dstar εReserve}
    (h : SameConstructionRetentionSupplyPlus T) (heps : pB.modelAccuracy ≤ 1 / 2) :
    ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters)
      (records : CutoffRecords F q),
      F.tower = T.toChain.tower ∧
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) ∧
      q.recenterConstant = pB.recenterConstant ∧
      ∀ θ : ℝ, 0 ≤ θ → ∀ B : ℝ, ∃ Tq : ℝ, 0 < Tq ∧
        ∀ n (i : Fin (F.tower.history n).eventCount) (b) (t : ℝ), Tq ≤ t →
        t - (F.tower.history n).time i.succ ≤ θ * ((records n i).static b).neck.scale⁻¹ →
        B ≤ (F.tower.history n).time i.succ ∧ t ≤ 2 * (F.tower.history n).time i.succ := by
  obtain ⟨F, q, _, records, hsame, _, _, hprof, hcaps, _⟩ := h
  have hqeps : q.modelAccuracy ≤ 1 / 2 := by
    rw [hsame.2.2.2.2.2.1]
    exact heps
  exact ⟨F, q, records, hsame.1, hsame.2.1, hsame.2.2.2.2.2.2,
    young_cap_birth_late F q records hcaps.1 hqeps hprof.2.1 hprof.2.2⟩

end DifferentialGeometry.RicciFlow.LongTime

module

public import Mathlib.Basic.ENNReal.Real
public import DifferentialGeometry.Geometry.Exponential.NormalCoordinates.Framed

@[expose] public section


noncomputable section

open Set Function Metric Bundle
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry.Comparison.InjectivityRadius



open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.NormalCoordinates

section RawExpMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

omit [NeZero (Module.finrank ℝ E)] in
lemma exists_metric_ball_subset_expMapDiffeo_source
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      Metric.ball (0 : E) r₀ ⊆ (NormalCoordinates.expMapDiffeo (I := I) g p).source := by
  classical
  have h_open : IsOpen (NormalCoordinates.expMapDiffeo (I := I) g p).source :=
    (NormalCoordinates.expMapDiffeo (I := I) g p).open_source
  have h_mem : (0 : E) ∈ (NormalCoordinates.expMapDiffeo (I := I) g p).source :=
    NormalCoordinates.zero_mem_expMapDiffeo_source (I := I) g p
  exact Metric.isOpen_iff.mp h_open (0 : E) h_mem

omit [NeZero (Module.finrank ℝ E)] in
lemma injOn_expMap_on_expMapDiffeo_source
    (g : SmoothRiemannianMetric I M) (p : M) :
    InjOn (fun v : E =>
      (expMap (I := I) g p (show TangentSpace I p from v) : M))
      (NormalCoordinates.expMapDiffeo (I := I) g p).source := by
  classical
  have h_inj_diffeo : InjOn (NormalCoordinates.expMapDiffeo (I := I) g p)
      (NormalCoordinates.expMapDiffeo (I := I) g p).source :=
    (NormalCoordinates.expMapDiffeo (I := I) g p).toPartialEquiv.injOn
  intro v hv w hw hvw
  apply h_inj_diffeo hv hw
  rw [NormalCoordinates.expMapDiffeo_apply_eq (I := I) g p hv,
      NormalCoordinates.expMapDiffeo_apply_eq (I := I) g p hw]
  exact hvw

end RawExpMap

section GeneralInjectivityRadius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

def injRadiusSet (g : SmoothRiemannianMetric I M) (p : M) : Set ℝ≥0∞ :=
  { r : ℝ≥0∞ |
    InjOn (fun v : TangentSpace I p => (expMap (I := I) g p v : M))
      { v : TangentSpace I p | ENNReal.ofReal (Real.sqrt (g.inner p v v)) < r } }

def injRadius (g : SmoothRiemannianMetric I M) (p : M) : ℝ≥0∞ :=
  sSup (injRadiusSet (I := I) g p)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
  [T2Space (TangentBundle I M)] in
lemma mem_injRadiusSet_iff (g : SmoothRiemannianMetric I M) (p : M)
    {r : ℝ≥0∞} :
    r ∈ injRadiusSet (I := I) g p ↔
      InjOn (fun v : TangentSpace I p => (expMap (I := I) g p v : M))
        { v : TangentSpace I p | ENNReal.ofReal (Real.sqrt (g.inner p v v)) < r } := Iff.rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
  [T2Space (TangentBundle I M)] in
lemma injRadiusSet_downward_closed (g : SmoothRiemannianMetric I M) (p : M)
    {r r' : ℝ≥0∞} (h : r' ≤ r) (hr : r ∈ injRadiusSet (I := I) g p) :
    r' ∈ injRadiusSet (I := I) g p := by
  refine InjOn.mono ?_ hr
  intro _ hv
  exact lt_of_lt_of_le hv h

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
  [T2Space (TangentBundle I M)] in
lemma zero_mem_injRadiusSet (g : SmoothRiemannianMetric I M) (p : M) :
    (0 : ℝ≥0∞) ∈ injRadiusSet (I := I) g p := by
  classical
  have hempty :
      { v : TangentSpace I p | ENNReal.ofReal (Real.sqrt (g.inner p v v)) < (0 : ℝ≥0∞) } = ∅ := by
    ext v
    simp
  change InjOn _
    { v : TangentSpace I p | ENNReal.ofReal (Real.sqrt (g.inner p v v)) < (0 : ℝ≥0∞) }
  rw [hempty]
  exact Set.injOn_empty _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
  [T2Space (TangentBundle I M)] in
lemma injRadiusSet_nonempty (g : SmoothRiemannianMetric I M) (p : M) :
    (injRadiusSet (I := I) g p).Nonempty :=
  ⟨0, zero_mem_injRadiusSet (I := I) g p⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
  [T2Space (TangentBundle I M)] in
lemma le_injRadius_of_mem (g : SmoothRiemannianMetric I M) (p : M)
    {r : ℝ≥0∞} (hr : r ∈ injRadiusSet (I := I) g p) :
    r ≤ injRadius (I := I) g p :=
  le_sSup hr

omit [NeZero (Module.finrank ℝ E)] in
lemma exists_pos_injOn_metric_ball
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      InjOn (fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M))
        (Metric.ball (0 : E) r₀) := by
  classical
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
    exists_metric_ball_subset_expMapDiffeo_source (I := I) g p
  refine ⟨r₀, hr₀_pos, ?_⟩
  exact (injOn_expMap_on_expMapDiffeo_source (I := I) g p).mono hr₀_sub

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
  [T2Space (TangentBundle I M)] in
private lemma exists_pos_quadratic_lower_bound
    [Nontrivial E] (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ c : ℝ, 0 < c ∧
      ∀ x : E, c * ‖x‖ ^ 2 ≤
        g.inner p (show TangentSpace I p from x) (show TangentSpace I p from x) := by
  classical
  let e : E ≃L[ℝ] TangentSpace I p :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) p).symm
  let Q : E → ℝ := fun x => g.inner p (e x) (e x)
  have hQcont : Continuous Q :=
    ((g.inner p).continuous.comp e.continuous).clm_apply e.continuous
  have hsphere : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
  have hsphere_ne : (Metric.sphere (0 : E) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨u₀, hu₀_sphere, hu₀_min⟩ :=
    hsphere.exists_isMinOn hsphere_ne hQcont.continuousOn
  have hu₀_ne : u₀ ≠ 0 := by
    intro h
    rw [h, Metric.mem_sphere, dist_self] at hu₀_sphere
    exact zero_ne_one hu₀_sphere
  have hc_pos : 0 < Q u₀ := by
    apply g.pos p (e u₀)
    intro h
    apply hu₀_ne
    exact e.injective (by simpa using h)
  refine ⟨Q u₀, hc_pos, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    change 0 ≤ g.inner p 0 0
    simp only [map_zero, le_refl]
  · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    set u : E := ‖x‖⁻¹ • x
    have hu_sphere : u ∈ Metric.sphere (0 : E) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      dsimp only [u]
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hnx_pos, inv_mul_cancel₀ hnx_pos.ne']
    have hcu : Q u₀ ≤ Q u := hu₀_min hu_sphere
    have hx_eq : x = ‖x‖ • u := by
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ hnx_pos.ne', one_smul]
    have he_smul : e x = ‖x‖ • e u := by
      conv_lhs => rw [hx_eq]
      exact map_smul e ‖x‖ u
    have hQscale : Q x = ‖x‖ ^ 2 * Q u := by
      dsimp only [Q]
      rw [he_smul, ContinuousLinearMap.map_smul₂, ContinuousLinearMap.map_smul,
        smul_eq_mul, smul_eq_mul]
      ring
    have he_eq : ∀ y : E, e y = (show TangentSpace I p from y) := fun _ => rfl
    rw [← he_eq x]
    change Q u₀ * ‖x‖ ^ 2 ≤ Q x
    rw [hQscale]
    calc Q u₀ * ‖x‖ ^ 2 = ‖x‖ ^ 2 * Q u₀ := by ring
      _ ≤ ‖x‖ ^ 2 * Q u := mul_le_mul_of_nonneg_left hcu (sq_nonneg _)

omit [NeZero (Module.finrank ℝ E)] in
lemma exists_pos_injOn_tangent_ball
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      InjOn (fun v : TangentSpace I p => (expMap (I := I) g p v : M))
        { v : TangentSpace I p | Real.sqrt (g.inner p v v) < r₀ } := by
  classical
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · let : Subsingleton (TangentSpace I p) :=
      (tangentSpaceModelContinuousLinearEquiv (I := I) p).injective.subsingleton
    refine ⟨1, one_pos, fun v _ w _ _ => Subsingleton.elim v w⟩
  · obtain ⟨r₀, hr₀_pos, hr₀_inj⟩ := exists_pos_injOn_metric_ball (I := I) g p
    obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_quadratic_lower_bound (I := I) g p
    refine ⟨Real.sqrt c * r₀, mul_pos (Real.sqrt_pos.mpr hc_pos) hr₀_pos, ?_⟩
    intro v hv w hw hvw
    let vE : E := tangentSpaceModelContinuousLinearEquiv (I := I) p v
    let wE : E := tangentSpaceModelContinuousLinearEquiv (I := I) p w
    have hv_ball : vE ∈ Metric.ball (0 : E) r₀ := by
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : g.inner p v v < (Real.sqrt c * r₀) ^ 2 :=
        Real.lt_sq_of_sqrt_lt hv
      have hsq' : c * ‖vE‖ ^ 2 < c * r₀ ^ 2 := by
        calc c * ‖vE‖ ^ 2
            ≤ g.inner p v v := hc_le vE
          _ < (Real.sqrt c * r₀) ^ 2 := hsq
          _ = c * r₀ ^ 2 := by rw [mul_pow, Real.sq_sqrt hc_pos.le]
      have hnorm_sq : ‖vE‖ ^ 2 < r₀ ^ 2 := lt_of_mul_lt_mul_left hsq' hc_pos.le
      nlinarith [norm_nonneg vE, hr₀_pos]
    have hw_ball : wE ∈ Metric.ball (0 : E) r₀ := by
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : g.inner p w w < (Real.sqrt c * r₀) ^ 2 :=
        Real.lt_sq_of_sqrt_lt hw
      have hsq' : c * ‖wE‖ ^ 2 < c * r₀ ^ 2 := by
        calc c * ‖wE‖ ^ 2
            ≤ g.inner p w w := hc_le wE
          _ < (Real.sqrt c * r₀) ^ 2 := hsq
          _ = c * r₀ ^ 2 := by rw [mul_pow, Real.sq_sqrt hc_pos.le]
      have hnorm_sq : ‖wE‖ ^ 2 < r₀ ^ 2 := lt_of_mul_lt_mul_left hsq' hc_pos.le
      nlinarith [norm_nonneg wE, hr₀_pos]
    have hEq : vE = wE := hr₀_inj hv_ball hw_ball hvw
    exact (tangentSpaceModelContinuousLinearEquiv (I := I) p).injective hEq

omit [NeZero (Module.finrank ℝ E)] in
lemma exists_pos_mem_injRadiusSet (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r : ℝ≥0∞, 0 < r ∧ r ∈ injRadiusSet (I := I) g p := by
  classical
  obtain ⟨r₀, hr₀_pos, hr₀_inj⟩ :=
    exists_pos_injOn_tangent_ball (I := I) g p
  refine ⟨ENNReal.ofReal r₀, ENNReal.ofReal_pos.mpr hr₀_pos, ?_⟩
  rw [mem_injRadiusSet_iff]
  simpa only [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.sqrt_nonneg _)] using hr₀_inj

omit [NeZero (Module.finrank ℝ E)] in
theorem injRadius_pos (g : SmoothRiemannianMetric I M) (p : M) :
    0 < injRadius (I := I) g p := by
  classical
  obtain ⟨r, hr_pos, hr_mem⟩ := exists_pos_mem_injRadiusSet (I := I) g p
  exact lt_of_lt_of_le hr_pos (le_injRadius_of_mem (I := I) g p hr_mem)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
  [T2Space (TangentBundle I M)] in
@[simp] lemma injRadius_eq_sSup (g : SmoothRiemannianMetric I M) (p : M) :
    injRadius (I := I) g p = sSup (injRadiusSet (I := I) g p) := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
  [T2Space (TangentBundle I M)] in
theorem injOn_expMap_gball_of_lt_injRadius
    (g : SmoothRiemannianMetric I M) (p : M) {r : ℝ≥0∞}
    (hr : r < injRadius (I := I) g p) :
    InjOn (fun v : TangentSpace I p => (expMap (I := I) g p v : M))
      { v : TangentSpace I p | ENNReal.ofReal (Real.sqrt (g.inner p v v)) < r } := by
  classical
  rcases lt_sSup_iff.mp hr with ⟨r', hr'_mem, hr_lt_r'⟩
  have hr_le_r' : r ≤ r' := le_of_lt hr_lt_r'
  exact (mem_injRadiusSet_iff (I := I) g p).mp hr'_mem |>.mono
    (fun _ hv => lt_of_lt_of_le hv hr_le_r')

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
  [T2Space (TangentBundle I M)] in
theorem injOn_expMap_gball_of_ofReal_lt_injRadius
    (g : SmoothRiemannianMetric I M) (p : M) {r₀ : ℝ}
    (hr : ENNReal.ofReal r₀ < injRadius (I := I) g p) :
    InjOn (fun v : TangentSpace I p => (expMap (I := I) g p v : M))
      { v : TangentSpace I p | Real.sqrt (g.inner p v v) < r₀ } := by
  classical
  have h := injOn_expMap_gball_of_lt_injRadius (I := I) g p hr
  simpa only [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.sqrt_nonneg _)] using h

omit [NeZero (Module.finrank ℝ E)] in
theorem injRadius_iInf_pos_of_compact_of_lowerSemicontinuous
    (g : SmoothRiemannianMetric I M) [CompactSpace M] [Nonempty M]
    (h_lsc : LowerSemicontinuous (fun p : M => injRadius (I := I) g p)) :
    0 < ⨅ p : M, injRadius (I := I) g p := by
  classical
  have h_lsc_on : LowerSemicontinuousOn (fun p : M => injRadius (I := I) g p)
      Set.univ := lowerSemicontinuousOn_univ_iff.mpr h_lsc
  obtain ⟨p₀, _hp₀_mem, h_min⟩ :=
    LowerSemicontinuousOn.exists_isMinOn (f := fun p : M => injRadius (I := I) g p)
      (s := (Set.univ : Set M)) Set.univ_nonempty isCompact_univ h_lsc_on
  have h_iInf_eq : ⨅ p : M, injRadius (I := I) g p = injRadius (I := I) g p₀ := by
    apply le_antisymm
    · exact iInf_le _ p₀
    · refine le_iInf fun p => ?_
      have := h_min (Set.mem_univ p)
      simpa using this
  rw [h_iInf_eq]
  exact injRadius_pos (I := I) g p₀

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_uniform_injectivity_radius_of_lowerSemicontinuous
    (g : SmoothRiemannianMetric I M) [CompactSpace M] [Nonempty M]
    (h_lsc : LowerSemicontinuous (fun p : M => injRadius (I := I) g p)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ p : M,
      InjOn (fun v : TangentSpace I p => (expMap (I := I) g p v : M))
        { v : TangentSpace I p | Real.sqrt (g.inner p v v) < r₀ } := by
  classical
  have h_inf_pos := injRadius_iInf_pos_of_compact_of_lowerSemicontinuous
    (I := I) g h_lsc
  set R : ℝ≥0∞ := ⨅ p : M, injRadius (I := I) g p with hR_def
  by_cases hRtop : R = (⊤ : ℝ≥0∞)
  · refine ⟨1, one_pos, fun p => ?_⟩
    have h_le_inf : R ≤ injRadius (I := I) g p := by
      rw [hR_def]; exact iInf_le _ p
    have h_lt : ENNReal.ofReal 1 < injRadius (I := I) g p := by
      rw [hRtop] at h_le_inf
      have : ENNReal.ofReal 1 < (⊤ : ℝ≥0∞) := ENNReal.ofReal_lt_top
      exact lt_of_lt_of_le this h_le_inf
    exact injOn_expMap_gball_of_ofReal_lt_injRadius (I := I) g p h_lt
  · have hR_ne_top : R ≠ (⊤ : ℝ≥0∞) := hRtop
    have hR_pos : 0 < R := h_inf_pos
    have hR_toReal_pos : 0 < R.toReal := by
      rw [ENNReal.toReal_pos_iff]
      exact ⟨hR_pos, lt_top_iff_ne_top.mpr hR_ne_top⟩
    refine ⟨R.toReal / 2, by positivity, fun p => ?_⟩
    have h_le_inf : R ≤ injRadius (I := I) g p := by
      rw [hR_def]; exact iInf_le _ p
    have h_ofReal_lt_R : ENNReal.ofReal (R.toReal / 2) < R := by
      have hhalf_lt : R.toReal / 2 < R.toReal := by linarith
      calc ENNReal.ofReal (R.toReal / 2)
          < ENNReal.ofReal R.toReal := by
            exact (ENNReal.ofReal_lt_ofReal_iff hR_toReal_pos).mpr hhalf_lt
        _ = R := ENNReal.ofReal_toReal hR_ne_top
    have h_lt : ENNReal.ofReal (R.toReal / 2) < injRadius (I := I) g p :=
      lt_of_lt_of_le h_ofReal_lt_R h_le_inf
    exact injOn_expMap_gball_of_ofReal_lt_injRadius (I := I) g p h_lt

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
  [T2Space (TangentBundle I M)] in
lemma exists_metricUpperConst (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ C : ℝ, 0 < C ∧
      (∀ x : E,
        g.inner p (show TangentSpace I p from x) (show TangentSpace I p from x) ≤
          C * ‖x‖ ^ 2) ∧
      (Nontrivial E → ∀ {D : ℝ},
        (∀ x : E,
          g.inner p (show TangentSpace I p from x) (show TangentSpace I p from x) ≤
            D * ‖x‖ ^ 2) →
        C ≤ D) := by
  classical
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine ⟨1, one_pos, fun x => ?_, fun hnt' => absurd hnt' (not_nontrivial_iff_subsingleton.mpr hsub)⟩
    have hx : x = 0 := Subsingleton.elim x 0
    subst hx
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    change g.inner p 0 0 ≤ 0
    simp only [map_zero, le_refl]
  · let e : E ≃L[ℝ] TangentSpace I p :=
      (tangentSpaceModelContinuousLinearEquiv (I := I) p).symm
    let Q : E → ℝ := fun x => g.inner p (e x) (e x)
    have hQcont : Continuous Q :=
      ((g.inner p).continuous.comp e.continuous).clm_apply e.continuous
    have hsphere : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
    have hsphere_ne : (Metric.sphere (0 : E) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨u₀, hu₀_sphere, hu₀_max⟩ :=
      hsphere.exists_isMaxOn hsphere_ne hQcont.continuousOn
    have hu₀_ne : u₀ ≠ 0 := by
      intro h
      rw [h, Metric.mem_sphere, dist_self] at hu₀_sphere
      exact zero_ne_one hu₀_sphere
    have hC_pos : 0 < Q u₀ := by
      apply g.pos p (e u₀)
      intro h
      apply hu₀_ne
      exact e.injective (by simpa using h)
    refine ⟨Q u₀, hC_pos, fun x => ?_, fun _ {D} hD => ?_⟩
    · rcases eq_or_ne x 0 with rfl | hx0
      · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
        change g.inner p 0 0 ≤ 0
        simp only [map_zero, le_refl]
      · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        set u : E := ‖x‖⁻¹ • x
        have hu_sphere : u ∈ Metric.sphere (0 : E) 1 := by
          rw [Metric.mem_sphere, dist_zero_right]
          dsimp only [u]
          rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hnx_pos, inv_mul_cancel₀ hnx_pos.ne']
        have hcu : Q u ≤ Q u₀ := hu₀_max hu_sphere
        have hx_eq : x = ‖x‖ • u := by
          dsimp only [u]
          rw [smul_smul, mul_inv_cancel₀ hnx_pos.ne', one_smul]
        have he_smul : e x = ‖x‖ • e u := by
          conv_lhs => rw [hx_eq]
          exact map_smul e ‖x‖ u
        have hQscale : Q x = ‖x‖ ^ 2 * Q u := by
          dsimp only [Q]
          rw [he_smul, ContinuousLinearMap.map_smul₂, ContinuousLinearMap.map_smul,
            smul_eq_mul, smul_eq_mul]
          ring
        have he_eq : ∀ y : E, e y = (show TangentSpace I p from y) := fun _ => rfl
        rw [← he_eq x]
        change Q x ≤ Q u₀ * ‖x‖ ^ 2
        rw [hQscale]
        calc ‖x‖ ^ 2 * Q u ≤ ‖x‖ ^ 2 * Q u₀ := mul_le_mul_of_nonneg_left hcu (sq_nonneg _)
          _ = Q u₀ * ‖x‖ ^ 2 := by ring
    · have hu₀_norm : ‖u₀‖ = 1 := by simpa only [mem_sphere_zero_iff_norm] using hu₀_sphere
      have hDu₀ := hD u₀
      rw [hu₀_norm, one_pow, mul_one] at hDu₀
      exact hDu₀

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
  [T2Space (TangentBundle I M)] in
def metricUpperConst (g : SmoothRiemannianMetric I M) (p : M) : ℝ :=
  Classical.choose (exists_metricUpperConst (I := I) g p)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
  [T2Space (TangentBundle I M)] in
lemma metricUpperConst_pos (g : SmoothRiemannianMetric I M) (p : M) :
    0 < metricUpperConst (I := I) g p :=
  (Classical.choose_spec (exists_metricUpperConst (I := I) g p)).1

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
  [T2Space (TangentBundle I M)] in
lemma inner_le_metricUpperConst (g : SmoothRiemannianMetric I M) (p : M) (x : E) :
    g.inner p (show TangentSpace I p from x) (show TangentSpace I p from x) ≤
      metricUpperConst (I := I) g p * ‖x‖ ^ 2 :=
  (Classical.choose_spec (exists_metricUpperConst (I := I) g p)).2.1 x

omit [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)] in
lemma metricUpperConst_le (g : SmoothRiemannianMetric I M) (p : M) {D : ℝ}
    (hD : ∀ x : E,
      g.inner p (show TangentSpace I p from x) (show TangentSpace I p from x) ≤
        D * ‖x‖ ^ 2) :
    metricUpperConst (I := I) g p ≤ D := by
  have hnt : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E)))
  exact (Classical.choose_spec (exists_metricUpperConst (I := I) g p)).2.2 hnt hD

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
  [T2Space (TangentBundle I M)] in
theorem injOn_expMap_modelBall_of_ofReal_lt_injRadius
    (g : SmoothRiemannianMetric I M) (p : M) {r₀ : ℝ}
    (hr : ENNReal.ofReal (Real.sqrt (metricUpperConst (I := I) g p) * r₀) <
      injRadius (I := I) g p) :
    InjOn (fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M))
      (Metric.ball (0 : E) r₀) := by
  classical
  have hinj := injOn_expMap_gball_of_ofReal_lt_injRadius (I := I) g p hr
  intro v hv w hw hvw
  have hv' : (show TangentSpace I p from v) ∈
      { u : TangentSpace I p | Real.sqrt (g.inner p u u) <
        Real.sqrt (metricUpperConst (I := I) g p) * r₀ } := by
    rw [Metric.mem_ball, dist_zero_right] at hv
    have hCpos : 0 < metricUpperConst (I := I) g p := metricUpperConst_pos (I := I) g p
    have hsq_le : g.inner p (show TangentSpace I p from v) (show TangentSpace I p from v) ≤
        metricUpperConst (I := I) g p * ‖v‖ ^ 2 :=
      inner_le_metricUpperConst (I := I) g p v
    have hsqrt_le : Real.sqrt (g.inner p (show TangentSpace I p from v) (show TangentSpace I p from v)) ≤
        Real.sqrt (metricUpperConst (I := I) g p) * ‖v‖ := by
      calc Real.sqrt (g.inner p (show TangentSpace I p from v) (show TangentSpace I p from v))
          ≤ Real.sqrt (metricUpperConst (I := I) g p * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt (metricUpperConst (I := I) g p) * ‖v‖ := by
          rw [Real.sqrt_mul hCpos.le, Real.sqrt_sq (norm_nonneg v)]
    exact lt_of_le_of_lt hsqrt_le (mul_lt_mul_of_pos_left hv (Real.sqrt_pos.mpr hCpos))
  have hw' : (show TangentSpace I p from w) ∈
      { u : TangentSpace I p | Real.sqrt (g.inner p u u) <
        Real.sqrt (metricUpperConst (I := I) g p) * r₀ } := by
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hCpos : 0 < metricUpperConst (I := I) g p := metricUpperConst_pos (I := I) g p
    have hsq_le : g.inner p (show TangentSpace I p from w) (show TangentSpace I p from w) ≤
        metricUpperConst (I := I) g p * ‖w‖ ^ 2 :=
      inner_le_metricUpperConst (I := I) g p w
    have hsqrt_le : Real.sqrt (g.inner p (show TangentSpace I p from w) (show TangentSpace I p from w)) ≤
        Real.sqrt (metricUpperConst (I := I) g p) * ‖w‖ := by
      calc Real.sqrt (g.inner p (show TangentSpace I p from w) (show TangentSpace I p from w))
          ≤ Real.sqrt (metricUpperConst (I := I) g p * ‖w‖ ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt (metricUpperConst (I := I) g p) * ‖w‖ := by
          rw [Real.sqrt_mul hCpos.le, Real.sqrt_sq (norm_nonneg w)]
    exact lt_of_le_of_lt hsqrt_le (mul_lt_mul_of_pos_left hw (Real.sqrt_pos.mpr hCpos))
  exact hinj hv' hw' hvw

end GeneralInjectivityRadius

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section InjectivityRadius

variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

def framedInjRadiusSet (g : SmoothRiemannianMetric I M) (p : M) : Set ℝ≥0∞ :=
  { r : ℝ≥0∞ |
    InjOn (framedExpMap (I := I) g p) (Metric.eball (0 : E) r) }

def framedInjRadius (g : SmoothRiemannianMetric I M) (p : M) : ℝ≥0∞ :=
  sSup (framedInjRadiusSet (I := I) g p)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
    [T2Space (TangentBundle I M)] in
lemma mem_framedInjRadiusSet_iff (g : SmoothRiemannianMetric I M) (p : M)
    {r : ℝ≥0∞} :
    r ∈ framedInjRadiusSet (I := I) g p ↔
      InjOn (framedExpMap (I := I) g p) (Metric.eball (0 : E) r) := Iff.rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
    [T2Space (TangentBundle I M)] in
lemma framedInjRadiusSet_downward_closed (g : SmoothRiemannianMetric I M) (p : M)
    {r r' : ℝ≥0∞} (h : r' ≤ r) (hr : r ∈ framedInjRadiusSet (I := I) g p) :
    r' ∈ framedInjRadiusSet (I := I) g p := by
  refine InjOn.mono ?_ hr
  exact Metric.eball_subset_eball h

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
    [T2Space (TangentBundle I M)] in
lemma zero_mem_framedInjRadiusSet (g : SmoothRiemannianMetric I M) (p : M) :
    (0 : ℝ≥0∞) ∈ framedInjRadiusSet (I := I) g p := by
  classical
  change InjOn (framedExpMap (I := I) g p)
    (Metric.eball (0 : E) (0 : ℝ≥0∞))
  rw [Metric.eball_zero]
  exact Set.injOn_empty _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
    [T2Space (TangentBundle I M)] in
lemma framedInjRadiusSet_nonempty (g : SmoothRiemannianMetric I M) (p : M) :
    (framedInjRadiusSet (I := I) g p).Nonempty :=
  ⟨0, zero_mem_framedInjRadiusSet (I := I) g p⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
    [T2Space (TangentBundle I M)] in
lemma le_framedInjRadius_of_mem (g : SmoothRiemannianMetric I M) (p : M)
    {r : ℝ≥0∞} (hr : r ∈ framedInjRadiusSet (I := I) g p) :
    r ≤ framedInjRadius (I := I) g p :=
  le_sSup hr

omit [NeZero (Module.finrank ℝ E)] in
lemma exists_framed_ball (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      Metric.ball (0 : E) r₀ ⊆ (framedExpDiffeo (I := I) g p).source := by
  have h_open : IsOpen (framedExpDiffeo (I := I) g p).source :=
    (framedExpDiffeo (I := I) g p).open_source
  have h_mem : (0 : E) ∈ (framedExpDiffeo (I := I) g p).source :=
    zero_mem_framedExp_source (I := I) g p
  exact Metric.isOpen_iff.mp h_open (0 : E) h_mem

omit [NeZero (Module.finrank ℝ E)] in
lemma injOn_framed_source (g : SmoothRiemannianMetric I M) (p : M) :
    InjOn (framedExpMap (I := I) g p)
      (framedExpDiffeo (I := I) g p).source := by
  have h_inj : InjOn (framedExpDiffeo (I := I) g p)
      (framedExpDiffeo (I := I) g p).source :=
    (framedExpDiffeo (I := I) g p).toPartialEquiv.injOn
  intro v hv w hw hvw
  apply h_inj hv hw
  rw [framedExp_eq_expMap (I := I) g p hv,
    framedExp_eq_expMap (I := I) g p hw]
  exact hvw

omit [NeZero (Module.finrank ℝ E)] in
lemma exists_pos_injOn_framedExpMap_metric_ball
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      InjOn (framedExpMap (I := I) g p) (Metric.ball (0 : E) r₀) := by
  classical
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
    exists_framed_ball (I := I) g p
  refine ⟨r₀, hr₀_pos, ?_⟩
  exact (injOn_framed_source (I := I) g p).mono hr₀_sub

omit [NeZero (Module.finrank ℝ E)] in
lemma exists_pos_mem_framedInjRadiusSet (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r : ℝ≥0∞, 0 < r ∧ r ∈ framedInjRadiusSet (I := I) g p := by
  classical
  obtain ⟨r₀, hr₀_pos, hr₀_inj⟩ :=
    exists_pos_injOn_framedExpMap_metric_ball (I := I) g p
  refine ⟨ENNReal.ofReal r₀, ?_, ?_⟩
  · exact ENNReal.ofReal_pos.mpr hr₀_pos
  · change InjOn _ (Metric.eball (0 : E) (ENNReal.ofReal r₀))
    rw [Metric.eball_ofReal]
    exact hr₀_inj

omit [NeZero (Module.finrank ℝ E)] in
theorem framedInjRadius_pos (g : SmoothRiemannianMetric I M) (p : M) :
    0 < framedInjRadius (I := I) g p := by
  classical
  obtain ⟨r, hr_pos, hr_mem⟩ := exists_pos_mem_framedInjRadiusSet (I := I) g p
  exact lt_of_lt_of_le hr_pos (le_framedInjRadius_of_mem (I := I) g p hr_mem)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
  [T2Space (TangentBundle I M)] in
@[simp] lemma framedInjRadius_eq_sSup (g : SmoothRiemannianMetric I M) (p : M) :
    framedInjRadius (I := I) g p = sSup (framedInjRadiusSet (I := I) g p) := rfl
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
    [T2Space (TangentBundle I M)] in
theorem injOn_framedExpMap_eball_of_lt_framedInjRadius
    (g : SmoothRiemannianMetric I M) (p : M) {r : ℝ≥0∞}
    (hr : r < framedInjRadius (I := I) g p) :
    InjOn (framedExpMap (I := I) g p) (Metric.eball (0 : E) r) := by
  classical
  rcases lt_sSup_iff.mp hr with ⟨r', hr'_mem, hr_lt_r'⟩
  have hr_le_r' : r ≤ r' := le_of_lt hr_lt_r'
  exact (mem_framedInjRadiusSet_iff (I := I) g p).mp hr'_mem |>.mono
    (Metric.eball_subset_eball hr_le_r')
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
    [T2Space (TangentBundle I M)] in
theorem injOn_framedExpMap_ball_of_ofReal_lt_framedInjRadius
    (g : SmoothRiemannianMetric I M) (p : M) {r₀ : ℝ}
    (hr : ENNReal.ofReal r₀ < framedInjRadius (I := I) g p) :
    InjOn (framedExpMap (I := I) g p) (Metric.ball (0 : E) r₀) := by
  classical
  have h := injOn_framedExpMap_eball_of_lt_framedInjRadius (I := I) g p hr
  rwa [Metric.eball_ofReal] at h

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] in
theorem exp_dom_of_inj
    (g : SmoothRiemannianMetric I M) (p : M) {r : ℝ}
    (hinj : InjOn (framedExpMap (I := I) g p) (Metric.ball (0 : E) r))
    {z : E} (hz : z ∈ Metric.ball (0 : E) r) :
    normalFrame (I := I) g p z ∈ expDomain (I := I) g p := by
  classical
  by_cases hz0 : z = 0
  · subst z
    simpa using zero_mem_expDomain (I := I) g p
  · by_contra hdom
    have hr : 0 < r :=
      (dist_nonneg.trans_lt (Metric.mem_ball.mp hz))
    have hzero : (0 : E) ∈ Metric.ball (0 : E) r :=
      Metric.mem_ball_self hr
    apply hz0
    apply hinj hz hzero
    rw [framedExpMap_apply, framedExpMap_apply, map_zero,
      expMap_of_not_mem_expDomain (I := I) hdom, expMap_zero (I := I) g p]

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] in
theorem exp_dom_of_framedInjRadius
    (g : SmoothRiemannianMetric I M) (p : M) {r : ℝ}
    (hr : ENNReal.ofReal r < framedInjRadius (I := I) g p)
    {z : E} (hz : z ∈ Metric.ball (0 : E) r) :
    normalFrame (I := I) g p z ∈ expDomain (I := I) g p :=
  exp_dom_of_inj (I := I) g p
    (injOn_framedExpMap_ball_of_ofReal_lt_framedInjRadius (I := I) g p hr) hz

omit [NeZero (Module.finrank ℝ E)] in
theorem framedInjRadius_iInf_pos_of_compact_of_lowerSemicontinuous
    (g : SmoothRiemannianMetric I M) [CompactSpace M] [Nonempty M]
    (h_lsc : LowerSemicontinuous (fun p : M => framedInjRadius (I := I) g p)) :
    0 < ⨅ p : M, framedInjRadius (I := I) g p := by
  classical
  have h_lsc_on : LowerSemicontinuousOn (fun p : M => framedInjRadius (I := I) g p)
      Set.univ := lowerSemicontinuousOn_univ_iff.mpr h_lsc
  obtain ⟨p₀, _hp₀_mem, h_min⟩ :=
    LowerSemicontinuousOn.exists_isMinOn (f := fun p : M => framedInjRadius (I := I) g p)
      (s := (Set.univ : Set M)) Set.univ_nonempty isCompact_univ h_lsc_on
  have h_iInf_eq : ⨅ p : M, framedInjRadius (I := I) g p =
      framedInjRadius (I := I) g p₀ := by
    apply le_antisymm
    · exact iInf_le _ p₀
    · refine le_iInf fun p => ?_
      have := h_min (Set.mem_univ p)
      simpa using this
  rw [h_iInf_eq]
  exact framedInjRadius_pos (I := I) g p₀

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_uniform_framedInjRadius_of_lowerSemicontinuous
    (g : SmoothRiemannianMetric I M) [CompactSpace M] [Nonempty M]
    (h_lsc : LowerSemicontinuous (fun p : M => framedInjRadius (I := I) g p)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ p : M,
      InjOn (framedExpMap (I := I) g p) (Metric.ball (0 : E) r₀) := by
  classical
  have h_inf_pos := framedInjRadius_iInf_pos_of_compact_of_lowerSemicontinuous
    (I := I) g h_lsc
  set R : ℝ≥0∞ := ⨅ p : M, framedInjRadius (I := I) g p with hR_def
  by_cases hRtop : R = (⊤ : ℝ≥0∞)
  · refine ⟨1, one_pos, fun p => ?_⟩
    have h_le_inf : R ≤ framedInjRadius (I := I) g p := by
      rw [hR_def]; exact iInf_le _ p
    have h_lt : ENNReal.ofReal 1 < framedInjRadius (I := I) g p := by
      rw [hRtop] at h_le_inf
      have : ENNReal.ofReal 1 < (⊤ : ℝ≥0∞) := ENNReal.ofReal_lt_top
      exact lt_of_lt_of_le this h_le_inf
    exact injOn_framedExpMap_ball_of_ofReal_lt_framedInjRadius (I := I) g p h_lt
  · have hR_ne_top : R ≠ (⊤ : ℝ≥0∞) := hRtop
    have hR_pos : 0 < R := h_inf_pos
    have hR_toReal_pos : 0 < R.toReal := by
      rw [ENNReal.toReal_pos_iff]
      exact ⟨hR_pos, lt_top_iff_ne_top.mpr hR_ne_top⟩
    refine ⟨R.toReal / 2, by positivity, fun p => ?_⟩
    have h_le_inf : R ≤ framedInjRadius (I := I) g p := by
      rw [hR_def]; exact iInf_le _ p
    have h_ofReal_lt_R : ENNReal.ofReal (R.toReal / 2) < R := by
      have hhalf_lt : R.toReal / 2 < R.toReal := by linarith
      calc ENNReal.ofReal (R.toReal / 2)
          < ENNReal.ofReal R.toReal := by
            exact (ENNReal.ofReal_lt_ofReal_iff hR_toReal_pos).mpr hhalf_lt
        _ = R := ENNReal.ofReal_toReal hR_ne_top
    have h_lt : ENNReal.ofReal (R.toReal / 2) < framedInjRadius (I := I) g p :=
      lt_of_lt_of_le h_ofReal_lt_R h_le_inf
    exact injOn_framedExpMap_ball_of_ofReal_lt_framedInjRadius (I := I) g p h_lt

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
  [T2Space (TangentBundle I M)] in
theorem framedInjRadiusSet_eq_injRadiusSet (g : SmoothRiemannianMetric I M) (p : M) :
    framedInjRadiusSet (I := I) g p = injRadiusSet (I := I) g p := by
  classical
  ext r
  rw [mem_framedInjRadiusSet_iff, mem_injRadiusSet_iff]
  let L := normalFrame (I := I) g p
  have hmem : ∀ z : E,
      z ∈ Metric.eball (0 : E) r ↔
        ENNReal.ofReal (Real.sqrt (g.inner p (L z) (L z))) < r := by
    intro z
    rw [Metric.mem_eball, edist_zero_right, normalFrame_sqrt, ofReal_norm]
  constructor
  · intro h v hv w hw hvw
    rw [Set.mem_ofPred_eq] at hv hw
    have hv' : L.symm v ∈ Metric.eball (0 : E) r := by
      rw [hmem]
      simpa only [L, ContinuousLinearEquiv.apply_symm_apply] using hv
    have hw' : L.symm w ∈ Metric.eball (0 : E) r := by
      rw [hmem]
      simpa only [L, ContinuousLinearEquiv.apply_symm_apply] using hw
    have h_eq : L.symm v = L.symm w := by
      apply h hv' hw'
      simpa only [L, framedExpMap_apply, ContinuousLinearEquiv.apply_symm_apply] using hvw
    exact L.symm.injective h_eq
  · intro h z₁ hz₁ z₂ hz₂ hz
    have h1 : L z₁ ∈ { v : TangentSpace I p | ENNReal.ofReal (Real.sqrt (g.inner p v v)) < r } :=
      (hmem z₁).mp hz₁
    have h2 : L z₂ ∈ { v : TangentSpace I p | ENNReal.ofReal (Real.sqrt (g.inner p v v)) < r } :=
      (hmem z₂).mp hz₂
    have hL : L z₁ = L z₂ := by
      apply h h1 h2
      simpa only [L, framedExpMap_apply] using hz
    exact L.injective hL

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
  [T2Space (TangentBundle I M)] in
theorem framedInjRadius_eq_injRadius (g : SmoothRiemannianMetric I M) (p : M) :
    framedInjRadius (I := I) g p = injRadius (I := I) g p := by
  rw [framedInjRadius, injRadius, framedInjRadiusSet_eq_injRadiusSet]

end InjectivityRadius



end DifferentialGeometry.Geometry.Comparison.InjectivityRadius

end

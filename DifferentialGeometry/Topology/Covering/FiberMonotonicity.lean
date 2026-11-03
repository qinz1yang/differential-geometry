module

public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Lift
public import DifferentialGeometry.Geometry.Metric.Path.Length
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Topology.Covering

theorem exists_embedding_fiber_of_radial_length_lower_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [(x : M) → ENorm (TangentSpace I x)]
    [(x : M) → ENormSMulClass ℝ (TangentSpace I x)]
    {F : E → M} {p q : M} {R r s : ℝ}
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ F (Metric.ball 0 R))
    (h0 : F 0 = p)
    (hrad : ∀ {x : E} {η : ℝ → E} {a b : ℝ}, a ≤ b → ContDiffOn ℝ 1 η (Icc a b) →
      η a = x → (∀ t ∈ Icc a b, η t ∈ Metric.ball 0 R) →
      ENNReal.ofReal (‖η b‖ - ‖η a‖) ≤ Manifold.pathELength I (F ∘ η) a b)
    (hc : ∃ c : Path p q,
      Path.IsContMDiffWithSittingInstants (I := I) 1 c ∧
        Path.riemannianELength (I := I) c < ENNReal.ofReal s)
    (hrs : r + s < R) :
    Nonempty ({u : E | u ∈ Metric.ball 0 r ∧ F u = p} ↪
      {u : E | u ∈ Metric.ball 0 (r + s) ∧ F u = q}) := by
  classical
  by_cases hr : 0 < r
  swap
  · have hempty : IsEmpty {u : E | u ∈ Metric.ball 0 r ∧ F u = p} :=
      ⟨fun u => (not_lt.mpr (le_of_not_gt hr))
        ((norm_nonneg (u : E)).trans_lt (by
          simpa only [Metric.mem_ball, dist_zero_right] using u.2.1))⟩
    exact ⟨Function.Embedding.ofIsEmpty⟩
  obtain ⟨c, hc_flat, hc_len⟩ := hc
  have hs : 0 < s := ENNReal.ofReal_pos.mp (zero_le.trans_lt hc_len)
  have hR : 0 < R := by linarith
  have hrR : r < R := by linarith
  have hsR : s < R := by linarith
  let U : Set E := Metric.ball 0 R
  let K : Set E := Metric.closedBall 0 (r + s)
  let ray (u : E) : ℝ → E := fun t => Real.smoothTransition (3 * t - 1) • u
  have hray_zero (u : E) : ray u 0 = 0 := by
    have hz : Real.smoothTransition (3 * (0 : ℝ) - 1) = 0 := by
      rw [show (3 : ℝ) * 0 - 1 = -1 by norm_num,
        Real.smoothTransition.zero_of_nonpos (by norm_num)]
    simp only [ray, hz, zero_smul]
  have hray_one (u : E) : ray u 1 = u := by
    have ho : Real.smoothTransition (3 * (1 : ℝ) - 1) = 1 := by
      rw [show (3 : ℝ) * 1 - 1 = 2 by norm_num,
        Real.smoothTransition.one_of_one_le (by norm_num)]
    simp only [ray, ho, one_smul]
  have hray_norm (u : E) (t : ℝ) : ‖ray u t‖ ≤ ‖u‖ := by
    have ht : |Real.smoothTransition (3 * t - 1)| ≤ 1 := by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    simpa only [ray, norm_smul, Real.norm_eq_abs, one_mul] using
      mul_le_mul_of_nonneg_right ht (norm_nonneg u)
  have hray_cont (u : E) : Continuous (ray u) := by
    apply Continuous.smul
    · exact Real.smoothTransition.continuous.comp
        ((continuous_const.mul continuous_id).sub continuous_const)
    · exact continuous_const
  have hray_smooth (u : E) : ContDiff ℝ ∞ (ray u) := by
    apply ContDiff.smul
    · exact Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)
    · exact contDiff_const
  have hray_mem (u : E) (hu : ‖u‖ < r) (t : ℝ) : ray u t ∈ U := by
    change ray u t ∈ Metric.ball (0 : E) R
    rw [Metric.mem_ball, dist_zero_right]
    exact (hray_norm u t).trans_lt (hu.trans hrR)
  let loop (u : {u : E | u ∈ Metric.ball 0 r ∧ F u = p}) : Path p p :=
    { toFun := fun t => F (ray (u : E) t)
      continuous_toFun := by
        change Continuous ((F ∘ ray (u : E)) ∘ (fun t : unitInterval => (t : ℝ)))
        exact (hloc.contMDiffOn.continuousOn.comp_continuous (hray_cont (u : E))
          (fun t => hray_mem (u : E) (by
            simpa only [Metric.mem_ball, dist_zero_right] using u.2.1) (t : ℝ))).comp
          continuous_subtype_val
      source' := by
        change F (ray (u : E) 0) = p
        rw [hray_zero, h0]
      target' := by
        change F (ray (u : E) 1) = p
        rw [hray_one, u.2.2] }
  have hloop_extend (u : {u : E | u ∈ Metric.ball 0 r ∧ F u = p}) :
      (loop u).extend = fun t => F (ray (u : E) t) := by
    funext t
    by_cases ht : t ≤ 0
    · rw [Path.extend_of_le_zero _ ht]
      have hz : ray (u : E) t = 0 := by
        simp only [ray]
        rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
        exact zero_smul ℝ _
      rw [hz, h0]
    by_cases ht1 : 1 ≤ t
    · rw [Path.extend_of_one_le _ ht1]
      have ho : ray (u : E) t = u := by
        simp only [ray]
        rw [Real.smoothTransition.one_of_one_le (by linarith)]
        exact one_smul ℝ _
      rw [ho, u.2.2]
    · rw [Path.extend_apply _ ⟨(not_le.mp ht).le, (not_le.mp ht1).le⟩]
      rfl
  have hloop_flat (u : {u : E | u ∈ Metric.ball 0 r ∧ F u = p}) :
      Path.IsContMDiffWithSittingInstants (I := I) 1 (loop u) := by
    refine { contMDiff := ?_, eventuallyEq_zero := ?_, eventuallyEq_one := ?_ }
    · rw [hloop_extend]
      exact (hloc.contMDiffOn.comp_contMDiff (hray_smooth (u : E)).contMDiff
        (fun t => hray_mem (u : E) (by
          simpa only [Metric.mem_ball, dist_zero_right] using u.2.1) t)).of_le (by simp)
    · rw [hloop_extend]
      filter_upwards [eventually_le_nhds (show (0 : ℝ) < 1 / 3 by norm_num)] with t ht
      have hz : ray (u : E) t = 0 := by
        simp only [ray]
        rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
        exact zero_smul ℝ _
      rw [hz, h0]
    · rw [hloop_extend]
      filter_upwards [eventually_ge_nhds (show (2 : ℝ) / 3 < 1 by norm_num)] with t ht
      have ho : ray (u : E) t = u := by
        simp only [ray]
        rw [Real.smoothTransition.one_of_one_le (by linarith)]
        exact one_smul ℝ _
      rw [ho, u.2.2]
  let path (u : {u : E | u ∈ Metric.ball 0 r ∧ F u = p}) : Path p q :=
    (loop u).trans c
  have hpath_flat (u : {u : E | u ∈ Metric.ball 0 r ∧ F u = p}) :
      Path.IsContMDiffWithSittingInstants (I := I) 1 (path u) :=
    (hloop_flat u).trans hc_flat
  have hloop_lift (u : {u : E | u ∈ Metric.ball 0 r ∧ F u = p}) :
      isLiftOn F (loop u).extend U 0 0 1 (ray (u : E)) := by
    refine ⟨(hray_cont (u : E)).continuousOn, hray_zero (u : E), ?_⟩
    intro t ht
    refine ⟨hray_mem (u : E) (by
      simpa only [Metric.mem_ball, dist_zero_right] using u.2.1) t, ?_⟩
    rw [hloop_extend]
  have hfirst (u : {u : E | u ∈ Metric.ball 0 r ∧ F u = p}) {t : ℝ}
      (ht : t ∈ Icc (0 : ℝ) (1 / 2))
      {η : ℝ → E} (hη : isLiftOn F (path u).extend U 0 0 t η) :
      η t = ray (u : E) (2 * t) := by
    have hζ : isLiftOn F (path u).extend U 0 0 t (fun s => ray (u : E) (2 * s)) := by
      refine ⟨((hray_cont (u : E)).comp
        (continuous_const.mul continuous_id)).continuousOn, ?_, ?_⟩
      · simp only [mul_zero, hray_zero]
      · intro s hs
        have hs2 : (2 : ℝ) * s ∈ Icc (0 : ℝ) 1 := by
          constructor <;> linarith [hs.1, hs.2, ht.2]
        refine ⟨hray_mem (u : E) (by
          simpa only [Metric.mem_ball, dist_zero_right] using u.2.1) _, ?_⟩
        rw [Path.extend_trans_of_le_half _ _ (hs.2.trans ht.2), hloop_extend]
    have heq := isLiftOn.eqOn (F := F) (γ := (path u).extend) (U := U) (e₀ := 0)
      (a := 0) (b := t) ht.1 (show IsOpen U from Metric.isOpen_ball) hloc hζ hη
    exact (heq ⟨ht.1, le_rfl⟩).symm
  have hsecond (u : {u : E | u ∈ Metric.ball 0 r ∧ F u = p}) {t : ℝ}
      (ht : (1 / 2 : ℝ) ≤ t) (ht1 : t ≤ 1)
      {η : ℝ → E} (hη : isLiftOn F (path u).extend U 0 0 t η) :
      ‖η t‖ < r + s := by
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, ht1⟩
    have hηhalf : isLiftOn F (path u).extend U 0 0 (1 / 2) η :=
      ⟨hη.continuousOn.mono (Icc_subset_Icc (by norm_num) ht),
        hη.2.1, fun x hx => hη.2.2 x ⟨hx.1, hx.2.trans ht⟩⟩
    have huhalf : η (1 / 2) = (u : E) := by
      have ht' : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := by
        constructor <;> norm_num
      have h := hfirst (t := 1 / 2) u ht' hηhalf
      have h2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
      rw [h2, hray_one] at h
      exact h
    have hγcd : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (path u).extend (Icc (0 : ℝ) t) :=
      (hpath_flat u).contMDiff.contMDiffOn.mono (fun x _ => Set.mem_univ x)
    have hηcd0 : ContDiffOn ℝ 1 η (Icc (0 : ℝ) t) :=
      hη.contDiffOn hloc hγcd
    have hηcd : ContDiffOn ℝ 1 η (Icc (1 / 2 : ℝ) t) :=
      hηcd0.mono (fun x hx => ⟨by linarith [hx.1], hx.2⟩)
    have hradη := hrad (x := η (1 / 2)) (a := (1 / 2 : ℝ)) (b := t) ht hηcd rfl
      (fun x hx => hη.mapsTo ⟨by linarith [hx.1], hx.2⟩)
    have hcmp : Manifold.pathELength I (F ∘ η) (1 / 2) t < ENNReal.ofReal s := by
      have hcongr : Manifold.pathELength I (F ∘ η) (1 / 2) t =
          Manifold.pathELength I (path u).extend (1 / 2) t := by
        apply Manifold.pathELength_congr
        intro x hx
        exact (hη.2.2 x ⟨by linarith [hx.1], hx.2⟩).2
      rw [hcongr]
      have hcomp : Manifold.pathELength I (path u).extend (1 / 2) t =
          Manifold.pathELength I (fun x => c.extend (2 * x - 1)) (1 / 2) t := by
        apply Manifold.pathELength_congr
        intro x hx
        exact Path.extend_trans_of_half_le _ _ hx.1
      rw [hcomp]
      have hscale : Manifold.pathELength I (fun x => c.extend (2 * x - 1)) (1 / 2) t =
          Manifold.pathELength I c.extend 0 (2 * t - 1) := by
        have h := Manifold.pathELength_comp_of_monotoneOn
          (I := I) (γ := c.extend) (f := fun x : ℝ => 2 * x - 1)
          (a := (1 / 2 : ℝ)) (b := t) ht
          (by intro x hx y hy hxy; dsimp; linarith)
          (by fun_prop)
          (by
            have hcd : MDifferentiableOn 𝓘(ℝ, ℝ) I c.extend (Icc (0 : ℝ) 1) :=
              (hc_flat.contMDiff.contMDiffOn).mdifferentiableOn one_ne_zero
            have hsub : Icc (0 : ℝ) (2 * t - 1) ⊆ Icc (0 : ℝ) 1 :=
              fun x hx => ⟨hx.1, hx.2.trans (by linarith)⟩
            simpa only [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num] using hcd.mono hsub)
        simpa only [Function.comp_def, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num] using h
      rw [hscale]
      exact (Manifold.pathELength_mono (I := I) (γ := c.extend) (by norm_num)
        (by linarith : 2 * t - 1 ≤ 1)).trans_lt hc_len
    have hlt : ‖η t‖ - ‖η (1 / 2)‖ < s :=
      (ENNReal.ofReal_lt_ofReal_iff hs).mp (hradη.trans_lt hcmp)
    have huNorm : ‖(u : E)‖ < r := by
      simpa only [Metric.mem_ball, dist_zero_right] using u.2.1
    rw [huhalf] at hlt
    linarith
  have hex (u : {u : E | u ∈ Metric.ball 0 r ∧ F u = p}) :
      ∃ η : ℝ → E, isLiftOn F (path u).extend U 0 0 1 η := by
    refine isLiftOn.exists_of_compact (F := F) (γ := (path u).extend) (a := 0) (b := 1)
      (U := U) (e₀ := 0) zero_le_one Metric.isOpen_ball hloc
      (path u).continuous_extend.continuousOn ?_ ?_ (isCompact_closedBall (0 : E) (r + s)) ?_ ?_
    · change (0 : E) ∈ Metric.ball (0 : E) R
      rw [Metric.mem_ball, dist_zero_right]
      simpa using hR
    · rw [Path.extend_zero, h0]
    · intro x hx
      change x ∈ Metric.ball (0 : E) R
      rw [Metric.mem_ball, dist_zero_right]
      change x ∈ Metric.closedBall (0 : E) (r + s) at hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      linarith
    · intro t ht η hη
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases ht2 : t ≤ 1 / 2
      · have h := hfirst u ⟨ht.1, ht2⟩ hη
        rw [h]
        have huNorm : ‖(u : E)‖ < r := by
          simpa only [Metric.mem_ball, dist_zero_right] using u.2.1
        linarith [hray_norm (u : E) (2 * t)]
      · exact (hsecond u (le_of_not_ge ht2) ht.2 hη).le
  let f (u : {u : E | u ∈ Metric.ball 0 r ∧ F u = p}) :
      {u : E | u ∈ Metric.ball 0 (r + s) ∧ F u = q} :=
    ⟨(Classical.choose (hex u)) 1, by
      have hη := Classical.choose_spec (hex u)
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right]
        exact hsecond u (by norm_num) le_rfl hη
      · have hq := (hη.2.2 1 ⟨zero_le_one, le_rfl⟩).2
        rwa [Path.extend_one] at hq⟩
  refine ⟨⟨f, ?_⟩⟩
  intro u v huv
  apply Subtype.ext
  have hu := Classical.choose_spec (hex u)
  have hv := Classical.choose_spec (hex v)
  have hend : (Classical.choose (hex u)) 1 = (Classical.choose (hex v)) 1 :=
    congrArg Subtype.val huv
  have hA := hloop_lift u
  have hB := hloop_lift v
  have hend' := isLiftOn.end_eq_of_append (F := F) (U := U)
    (p := loop u) (q := loop v) (c := c) (A := ray (u : E)) (B := ray (v : E))
    (P := Classical.choose (hex u)) (Q := Classical.choose (hex v))
    Metric.isOpen_ball hloc hA hB hu hv hend
  rw [hray_one, hray_one] at hend'
  exact hend'

end DifferentialGeometry.Topology.Covering

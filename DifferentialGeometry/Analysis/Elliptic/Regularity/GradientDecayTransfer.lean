module

public import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.PositiveDefinite.Basic
public import DifferentialGeometry.External.DeGiorgi.WeakFormulation.SmoothTests
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace DifferentialGeometry.Analysis

open DeGiorgi Parabolic.Euclidean

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
theorem smoothGradField_eq_gradient (v : E → ℝ) (x : E) :
    smoothGradField v x = gradient v x := by
  ext i
  change fderiv ℝ v x (EuclideanSpace.single i 1) = gradient v x i
  rw [← inner_gradient_left (f := v) (x := x), EuclideanSpace.inner_single_right]
  simp only [conj_trivial, one_mul]

omit [NeZero d] in
theorem smoothGradField_comp_spdSqrt
    (K : Matrix (Fin d) (Fin d) ℝ) (hK : K.PosDef) (v : E → ℝ) (x : E) :
    smoothGradField (v ∘ spdSqrtEquiv K hK) x =
      spdSqrtEquiv K hK (smoothGradField v (spdSqrtEquiv K hK x)) := by
  let L := spdSqrtEquiv K hK
  ext i
  change fderiv ℝ (v ∘ L) x (EuclideanSpace.single i 1) = _
  rw [L.comp_right_fderiv]
  change fderiv ℝ v (L x) (L (EuclideanSpace.single i 1)) = _
  rw [smoothGradField_eq_gradient]
  calc
    _ = inner ℝ (gradient v (L x)) (L (EuclideanSpace.single i 1)) :=
      (inner_gradient_left (f := v) (x := L x)).symm
    _ = inner ℝ (L (gradient v (L x))) (EuclideanSpace.single i 1) :=
      ((spdSqrt_selfAdj K hK).isSymmetric _ _).symm
    _ = _ := by
      change inner ℝ (L (gradient v (L x))) (EuclideanSpace.single i 1) =
        (L (gradient v (L x))) i
      rw [EuclideanSpace.inner_single_right]
      simp only [conj_trivial, one_mul]

omit [NeZero d] in
theorem transformed_gradient_sub_memLp
    (K : Matrix (Fin d) (Fin d) ℝ) (hK : K.PosDef) (hdet : K.det = 1)
    {c : E} {R : ℝ} {v : E → ℝ}
    (hgradLp : MemLp (smoothGradField v) 2 (volume.restrict (Metric.ball c R))) (q : E) :
    MemLp (fun y => smoothGradField (v ∘ spdSqrtEquiv K hK) y - spdSqrtEquiv K hK q) 2
      (volume.restrict (spdSqrtEquiv K hK ⁻¹' Metric.ball c R)) := by
  let L := spdSqrtEquiv K hK
  let : IsFiniteMeasure (volume.restrict (Metric.ball c R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hmp0 : MeasurePreserving L volume volume := by
    have hd : LinearMap.det (L : E →ₗ[ℝ] E) = 1 := by
      simpa only [L, hdet, Real.sqrt_one] using! spdSqrt_det K hK
    refine ⟨L.continuous.measurable, ?_⟩
    have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar
      (volume : Measure E) (show LinearMap.det (L : E →ₗ[ℝ] E) ≠ 0 by
        rw [hd]
        exact one_ne_zero)
    simpa only [hd, abs_one, inv_one, _root_.ENNReal.ofReal_one, one_smul] using! hm
  have hmp := hmp0.restrict_preimage_emb
    L.toHomeomorph.measurableEmbedding (Metric.ball c R)
  have hh := ((hgradLp.sub (memLp_const q)).comp_measurePreserving hmp).continuousLinearMap_comp
    (L : E →L[ℝ] E)
  simpa only [L, Function.comp_apply, Pi.sub_apply, smoothGradField_comp_spdSqrt, map_sub]
    using! hh

omit [NeZero d] in
theorem norm_smoothGradField_sub_sq (v : E → ℝ) (y q : E) :
    ‖smoothGradField v y - q‖ ^ 2 =
      ∑ j : Fin d, (fderiv ℝ v y (EuclideanSpace.single j 1) - q j) ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, smoothGradField]

omit [NeZero d] in
theorem norm_smoothGradField_sq (v : E → ℝ) (y : E) :
    ‖smoothGradField v y‖ ^ 2 =
      ∑ j : Fin d, (fderiv ℝ v y (EuclideanSpace.single j 1)) ^ 2 := by
  simpa only [sub_zero, PiLp.zero_apply] using norm_smoothGradField_sub_sq v y 0

omit [NeZero d] in
theorem norm_sq_le_inverse_norm_sq
    (L : E ≃L[ℝ] E) {N : ℝ} (hN : 0 ≤ N)
    (hLN : ‖(L.symm : E →L[ℝ] E)‖ ≤ N) (z : E) :
    ‖z‖ ^ 2 ≤ N ^ 2 * ‖L z‖ ^ 2 := by
  have hn : ‖z‖ ≤ N * ‖L z‖ := by
    calc
      ‖z‖ = ‖L.symm (L z)‖ := by rw [L.symm_apply_apply]
      _ ≤ ‖(L.symm : E →L[ℝ] E)‖ * ‖L z‖ := (L.symm : E →L[ℝ] E).le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right hLN (norm_nonneg _)
  simpa only [mul_pow] using! (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hN (norm_nonneg _))).2 hn

omit [NeZero d] in
theorem norm_sq_map_le
    (L : E ≃L[ℝ] E) {M : ℝ} (hM : 0 ≤ M)
    (hLM : ‖(L : E →L[ℝ] E)‖ ≤ M) (z : E) :
    ‖L z‖ ^ 2 ≤ M ^ 2 * ‖z‖ ^ 2 := by
  have hn := ((L : E →L[ℝ] E).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right hLM (norm_nonneg z))
  simpa only [mul_pow] using! (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).2 hn

omit [NeZero d] in
theorem transfer_gradient_integral_bound
    (K : Matrix (Fin d) (Fin d) ℝ) (hK : K.PosDef) (hdet : K.det = 1)
    {c : E} {r R M N : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hLM : ‖(spdSqrtEquiv K hK : E →L[ℝ] E)‖ ≤ M)
    (hLN : ‖((spdSqrtEquiv K hK).symm : E →L[ℝ] E)‖ ≤ N)
    (hrR : r ≤ R / (8 * M * N))
    {v : E → ℝ}
    (hgradLp : MemLp (smoothGradField v) 2 (volume.restrict (Metric.ball c R)))
    (q p : E) (D : ℝ) (n : ℕ) (hD : 0 ≤ D)
    (hdecay : ∀ {s t : ℝ}, 0 < s → 0 ≤ t → t ≤ s / 4 →
      Metric.closedBall ((spdSqrtEquiv K hK).symm c) s ⊆
        spdSqrtEquiv K hK ⁻¹' Metric.ball c R →
      (∫ y in Metric.ball ((spdSqrtEquiv K hK).symm c) t,
        ‖smoothGradField (v ∘ spdSqrtEquiv K hK) y - spdSqrtEquiv K hK q‖ ^ 2) ≤
        D * (t / s) ^ n * ∫ y in Metric.ball ((spdSqrtEquiv K hK).symm c) s,
          ‖smoothGradField (v ∘ spdSqrtEquiv K hK) y - spdSqrtEquiv K hK p‖ ^ 2) :
    (∫ x in Metric.ball c r, ‖smoothGradField v x - q‖ ^ 2) ≤
      (N ^ 2 * (D * (N * r / (R / (2 * M))) ^ n * M ^ 2)) *
        ∫ x in Metric.ball c R, ‖smoothGradField v x - p‖ ^ 2 := by
  let L := spdSqrtEquiv K hK
  let b := L.symm c
  let S := R / (2 * M)
  let g := v ∘ L
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hS : 0 < S := div_pos hR (mul_pos (by norm_num) hM0)
  have hrS : N * r ≤ S / 4 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).2
    apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hM0)).2
    have hh := (le_div_iff₀ (by positivity : 0 < 8 * M * N)).1 hrR
    nlinarith
  have hclosed : Metric.closedBall b S ⊆ L ⁻¹' Metric.ball c R := by
    intro y hy
    have hy' : ‖y - b‖ ≤ S := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hy
    have hMS : M * S = R / 2 := by dsimp only [S]; field_simp [ne_of_gt hM0]
    have hn : ‖L (y - b)‖ ≤ M * S :=
      ((L : E →L[ℝ] E).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_right hLM (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hy' hM0.le))
    change dist (L y) c < R
    rw [dist_eq_norm, ← show L (y - b) = L y - c by simp only [map_sub, b, L.apply_symm_apply]]
    rw [hMS] at hn
    linarith
  have hpre : L ⁻¹' Metric.ball c r ⊆ Metric.ball b (N * r) := by
    intro y hy
    have hy' : ‖L y - c‖ < r := by simpa only [mem_preimage, Metric.mem_ball, dist_eq_norm] using hy
    have hn : ‖y - b‖ ≤ N * ‖L y - c‖ := by
      calc
        ‖y - b‖ = ‖L.symm (L y - c)‖ := by simp only [map_sub, L.symm_apply_apply, b]
        _ ≤ ‖(L.symm : E →L[ℝ] E)‖ * ‖L y - c‖ := (L.symm : E →L[ℝ] E).le_opNorm _
        _ ≤ _ := mul_le_mul_of_nonneg_right hLN (norm_nonneg _)
    exact Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hn.trans_lt (mul_lt_mul_of_pos_left hy' hN0))
  have hsmall : Metric.ball b (N * r) ⊆ L ⁻¹' Metric.ball c R :=
    (Metric.ball_subset_closedBall.trans (_root_.Metric.closedBall_subset_closedBall (by linarith))).trans hclosed
  have hmp0 : MeasurePreserving L volume volume := by
    have hd : LinearMap.det (L : E →ₗ[ℝ] E) = 1 := by
      simpa only [L, hdet, Real.sqrt_one] using! spdSqrt_det K hK
    refine ⟨L.continuous.measurable, ?_⟩
    have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar
      (volume : Measure E) (show LinearMap.det (L : E →ₗ[ℝ] E) ≠ 0 by
        rw [hd]
        exact one_ne_zero)
    simpa only [hd, abs_one, inv_one, _root_.ENNReal.ofReal_one, one_smul] using! hm
  have hemb : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  have hmpR := hmp0.restrict_preimage_emb hemb (Metric.ball c R)
  have hmpr := hmp0.restrict_preimage_emb hemb (Metric.ball c r)
  let : IsFiniteMeasure (volume.restrict (Metric.ball c R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hpull (q : E) : MemLp (fun y => smoothGradField v (L y) - q) 2
      (volume.restrict (L ⁻¹' Metric.ball c R)) :=
    (hgradLp.sub (memLp_const q)).comp_measurePreserving hmpR
  have hgdiff (q : E) : MemLp (fun y => smoothGradField g y - L q) 2
      (volume.restrict (L ⁻¹' Metric.ball c R)) := by
    simpa only [g, L, smoothGradField_comp_spdSqrt, map_sub] using!
      (hpull q).continuousLinearMap_comp (L : E →L[ℝ] E)
  have hinner : (∫ x in Metric.ball c r, ‖smoothGradField v x - q‖ ^ 2) ≤
      N ^ 2 * ∫ y in Metric.ball b (N * r), ‖smoothGradField g y - L q‖ ^ 2 := by
    rw [← hmpr.integral_comp hemb (fun x => ‖smoothGradField v x - q‖ ^ 2)]
    have hsubset := hpre.trans hsmall
    have hleft := (hpull q).mono_measure (Measure.restrict_mono_set volume hsubset)
    have hright := (hgdiff q).mono_measure (Measure.restrict_mono_set volume hsubset)
    have hrightSmall := (hgdiff q).mono_measure (Measure.restrict_mono_set volume hsmall)
    calc
      _ ≤ N ^ 2 * ∫ y in L ⁻¹' Metric.ball c r,
          ‖smoothGradField g y - L q‖ ^ 2 := by
        rw [← integral_const_mul]
        apply integral_mono_ae hleft.norm.integrable_sq (hright.norm.integrable_sq.const_mul _)
        filter_upwards with y
        simpa only [g, L, smoothGradField_comp_spdSqrt, ← map_sub] using
          norm_sq_le_inverse_norm_sq L hN0.le hLN (smoothGradField v (L y) - q)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hrightSmall.norm.integrable_sq
          (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hpre)) (sq_nonneg N)
  have houter : (∫ y in Metric.ball b S, ‖smoothGradField g y - L p‖ ^ 2) ≤
      M ^ 2 * ∫ x in Metric.ball c R, ‖smoothGradField v x - p‖ ^ 2 := by
    have hs := Metric.ball_subset_closedBall.trans hclosed
    have hleft := (hgdiff p).mono_measure (Measure.restrict_mono_set volume hs)
    have hright := (hpull p).mono_measure (Measure.restrict_mono_set volume hs)
    rw [← hmpR.integral_comp hemb (fun x => ‖smoothGradField v x - p‖ ^ 2)]
    calc
      _ ≤ M ^ 2 * ∫ y in Metric.ball b S, ‖smoothGradField v (L y) - p‖ ^ 2 := by
        rw [← integral_const_mul]
        apply integral_mono_ae hleft.norm.integrable_sq (hright.norm.integrable_sq.const_mul _)
        filter_upwards with y
        simpa only [g, L, smoothGradField_comp_spdSqrt, ← map_sub] using
          norm_sq_map_le L hM0.le hLM (smoothGradField v (L y) - p)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (setIntegral_mono_set (hpull p).norm.integrable_sq
          (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hs)) (sq_nonneg M)
  have hdecayApply := hdecay hS (mul_pos hN0 hr).le hrS hclosed
  calc
    _ ≤ N ^ 2 * (D * (N * r / S) ^ n *
        ∫ y in Metric.ball b S, ‖smoothGradField g y - L p‖ ^ 2) :=
      hinner.trans (mul_le_mul_of_nonneg_left hdecayApply (sq_nonneg N))
    _ ≤ N ^ 2 * (D * (N * r / S) ^ n *
        (M ^ 2 * ∫ x in Metric.ball c R, ‖smoothGradField v x - p‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left houter (by positivity)) (sq_nonneg N)
    _ = _ := by dsimp only [S]; ring

end DifferentialGeometry.Analysis

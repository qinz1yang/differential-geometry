module

public import Mathlib.Analysis.Normed.Module.Normalize
public import DifferentialGeometry.Geometry.Metric.Radial
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

noncomputable section

open Set NormedSpace
open scoped InnerProductSpace ContDiff

namespace DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ∞ω}

def radialBilinearField (a : ℝ → ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  radialBilinearForm (NormedSpace.normalize x) ((a ‖x‖ / ‖x‖) ^ 2)

theorem radialBilinearField_apply (a : ℝ → ℝ) (x v w : E) :
    radialBilinearField a x v w =
      (a ‖x‖ / ‖x‖) ^ 2 * ⟪v, w⟫_ℝ +
        (1 - (a ‖x‖ / ‖x‖) ^ 2) * (⟪x, v⟫_ℝ / ‖x‖) * (⟪x, w⟫_ℝ / ‖x‖) := by
  simp only [radialBilinearField, radialBilinearForm_apply, NormedSpace.normalize, real_inner_smul_left]
  ring

theorem radialBilinearField_symm (a : ℝ → ℝ) (x v w : E) :
    radialBilinearField a x v w = radialBilinearField a x w v :=
  radialBilinearForm_symm _ _ _ _

@[simp] theorem radialBilinearField_zero (a : ℝ → ℝ) :
    radialBilinearField a (0 : E) = 0 := by
  ext v w
  simp [radialBilinearField_apply]

theorem contDiff_radialBilinearForm :
    ContDiff ℝ n (fun p : E × ℝ => radialBilinearForm p.1 p.2) := by
  let : IsBoundedSMul ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] ℝ)
  let b : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  change ContDiff ℝ n (fun p : E × ℝ =>
    p.2 • b + (1 - p.2) • (b p.1).smulRight (b p.1))
  have hi : ContDiff ℝ n (fun p : E × ℝ => b p.1) :=
    b.contDiff.comp contDiff_fst
  exact (contDiff_snd.smul contDiff_const).add
    ((contDiff_const.sub contDiff_snd).smul (hi.smulRight hi))

theorem contDiffAt_radialBilinearField {a : ℝ → ℝ} {x : E}
    (ha : ContDiffAt ℝ n a ‖x‖) (hx : x ≠ 0) :
    ContDiffAt ℝ n (radialBilinearField a) x := by
  have hn : ContDiffAt ℝ n (fun y : E => ‖y‖) x := contDiffAt_norm ℝ hx
  have he : ContDiffAt ℝ n (NormedSpace.normalize : E → E) x :=
    (hn.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  have hc : ContDiffAt ℝ n (fun y : E => (a ‖y‖ / ‖y‖) ^ 2) x :=
    ((ha.comp x hn).div hn (norm_ne_zero_iff.mpr hx)).pow 2
  exact contDiff_radialBilinearForm.contDiffAt.comp x (he.prodMk hc)

theorem contDiffOn_radialBilinearField {a : ℝ → ℝ}
    (ha : ContDiffOn ℝ n a (Ioi 0)) :
    ContDiffOn ℝ n (radialBilinearField a : E → E →L[ℝ] E →L[ℝ] ℝ) {x | x ≠ 0} := by
  intro x hx
  exact (contDiffAt_radialBilinearField
    (ha.contDiffAt (Ioi_mem_nhds (norm_pos_iff.mpr hx))) hx).contDiffWithinAt

theorem radialBilinearField_pos {a : ℝ → ℝ} {x v : E}
    (hx : x ≠ 0) (ha : a ‖x‖ ≠ 0) (hv : v ≠ 0) :
    0 < radialBilinearField a x v v :=
  radialBilinearForm_pos (norm_normalize hx)
    (sq_pos_of_ne_zero (div_ne_zero ha (norm_ne_zero_iff.mpr hx))) hv

theorem radialBilinearField_radial (a : ℝ → ℝ) (x v : E) :
    radialBilinearField a x x v = ⟪x, v⟫_ℝ := by
  by_cases hx : x = 0
  · simp [hx]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [radialBilinearField_apply, real_inner_self_eq_norm_sq]
  field_simp
  ring

theorem radialBilinearField_radial_self (a : ℝ → ℝ) (x : E) :
    radialBilinearField a x x x = ‖x‖ ^ 2 := by
  rw [radialBilinearField_radial, real_inner_self_eq_norm_sq]

theorem radialBilinearField_unit_radial (a : ℝ → ℝ) {x : E}
    (hx : x ≠ 0) (v : E) :
    radialBilinearField a x (NormedSpace.normalize x) v = ⟪NormedSpace.normalize x, v⟫_ℝ :=
  radialBilinearForm_radial (norm_normalize hx) _ v

theorem radialBilinearField_unit_radial_self (a : ℝ → ℝ) {x : E} (hx : x ≠ 0) :
    radialBilinearField a x (NormedSpace.normalize x) (NormedSpace.normalize x) = 1 := by
  rw [radialBilinearField_unit_radial a hx, real_inner_self_eq_norm_sq, norm_normalize hx]
  norm_num

theorem radialBilinearField_tangential (a : ℝ → ℝ) (x w : E) {v : E}
    (hv : ⟪x, v⟫_ℝ = 0) :
    radialBilinearField a x v w = (a ‖x‖ / ‖x‖) ^ 2 * ⟪v, w⟫_ℝ := by
  simp only [radialBilinearField_apply, hv, zero_div, mul_zero, zero_mul, add_zero]

theorem radialBilinearField_lower_bound (a : ℝ → ℝ) {x : E} (hx : x ≠ 0) (v : E) :
    min ((a ‖x‖ / ‖x‖) ^ 2) 1 * ‖v‖ ^ 2 ≤ radialBilinearField a x v v :=
  radialBilinearForm_lower_bound (norm_normalize hx) _ v

theorem radialBilinearField_upper_bound (a : ℝ → ℝ) {x : E} (hx : x ≠ 0) (v : E) :
    radialBilinearField a x v v ≤ max ((a ‖x‖ / ‖x‖) ^ 2) 1 * ‖v‖ ^ 2 :=
  radialBilinearForm_upper_bound (norm_normalize hx) _ v

theorem inner_sq_le_radialBilinearField (a : ℝ → ℝ) {x : E} (hx : x ≠ 0) (v : E) :
    ⟪NormedSpace.normalize x, v⟫_ℝ ^ 2 ≤ radialBilinearField a x v v := by
  rw [radialBilinearField, radialBilinearForm_apply, real_inner_self_eq_norm_sq]
  have hinner : ⟪NormedSpace.normalize x, v⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 := by
    simpa [real_inner_self_eq_norm_sq, norm_normalize hx, pow_two] using
      real_inner_mul_inner_self_le (NormedSpace.normalize x) v
  nlinarith [mul_nonneg (sq_nonneg (a ‖x‖ / ‖x‖)) (sub_nonneg.mpr hinner)]

theorem radialBilinearField_linearIsometry
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : E →ₗᵢ[ℝ] F) (a : ℝ → ℝ) (x v w : E) :
    radialBilinearField a (f x) (f v) (f w) = radialBilinearField a x v w := by
  simp only [radialBilinearField, NormedSpace.normalize, f.norm_map, ← f.map_smul]
  exact radialBilinearForm_linearIsometry f _ _ _ _

theorem radialBilinearField_polar (a : ℝ → ℝ) {e : E} (he : ‖e‖ = 1)
    {v w : E} (hv : ⟪e, v⟫_ℝ = 0) (hw : ⟪e, w⟫_ℝ = 0)
    {r : ℝ} (hr : 0 < r) (s t : ℝ) :
    radialBilinearField a (r • e) (s • e + r • v) (t • e + r • w) =
      s * t + a r ^ 2 * ⟪v, w⟫_ℝ := by
  have hnorm : ‖r • e‖ = r := by simp [norm_smul, abs_of_pos hr, he]
  rw [radialBilinearField, hnorm, normalize_smul_of_pos hr,
    normalize_eq_self_of_norm_eq_one he]
  exact radialBilinearForm_polar he hv hw hr.ne' (a r) s t

end DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Metric

theorem norm_sq_le_radial_metric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (a : ℝ → ℝ) {K : ℝ}
    (hK : Real.pi / 2 ≤ K) (h0 : ∀ v w : E, g 0 v w = ⟪v, w⟫_ℝ)
    (hne : ∀ x, x ≠ 0 → ∀ v w : E,
      g x v w = DifferentialGeometry.Geometry.Riemannian.radialBilinearField a x v w)
    (ha : ∀ r, 0 < r → r ≤ K → r / K ≤ a r) {x v : E} (hx : ‖x‖ ≤ K) :
    ‖v‖ ^ 2 ≤ K ^ 2 * g x v v := by
  have hKpos : 0 < K := lt_of_lt_of_le (by positivity : (0 : ℝ) < Real.pi / 2) hK
  have hK1 : 1 ≤ K := by
    have hpi := Real.pi_gt_three
    linarith
  by_cases hx0 : x = 0
  · subst x
    rw [h0 v v, real_inner_self_eq_norm_sq]
    have h1 : 1 ≤ K ^ 2 := by nlinarith
    nlinarith [sq_nonneg ‖v‖]
  · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hlow := DifferentialGeometry.Geometry.Riemannian.radialBilinearField_lower_bound a hx0 v
    have hw := ha ‖x‖ hr hx
    have hq0 : 1 / K ≤ a ‖x‖ / ‖x‖ := by
      rw [le_div_iff₀ hr, one_div_mul_eq_div]
      exact hw
    have hq : (1 / K) ^ 2 ≤ (a ‖x‖ / ‖x‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hq0 2
    have hK1' : (1 / K) ^ 2 ≤ 1 := by
      rw [div_pow, one_pow]
      exact div_le_one_of_le₀ (by nlinarith) (by positivity)
    have hmin : (1 / K) ^ 2 ≤ min ((a ‖x‖ / ‖x‖) ^ 2) 1 := le_min hq hK1'
    have h1 : (1 / K) ^ 2 * ‖v‖ ^ 2 ≤ g x v v := by
      rw [hne x hx0 v v]
      exact (mul_le_mul_of_nonneg_right hmin (sq_nonneg _)).trans hlow
    calc ‖v‖ ^ 2 = K ^ 2 * ((1 / K) ^ 2 * ‖v‖ ^ 2) := by field_simp
      _ ≤ K ^ 2 * g x v v := mul_le_mul_of_nonneg_left h1 (sq_nonneg K)

end DifferentialGeometry.Geometry.Metric

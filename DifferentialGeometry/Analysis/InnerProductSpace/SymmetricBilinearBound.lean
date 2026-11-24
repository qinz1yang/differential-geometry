module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Module.RCLike.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace DifferentialGeometry.Analysis.InnerProductSpace

theorem abs_bilin_apply_le_of_abs_apply_self_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (D : V →L[ℝ] V →L[ℝ] ℝ)
    (hD : ∀ v w, D v w = D w v) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u, |D u u| ≤ c * ‖u‖ ^ 2) :
    ∀ v w, |D v w| ≤ c * ‖v‖ * ‖w‖ := by
  have hc0 : 0 ≤ c := hc
  have hAM : ∀ v w, |D v w| ≤ c / 2 * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
    intro v w
    have hpol : (4 : ℝ) * D v w = D (v + w) (v + w) - D (v - w) (v - w) := by
      simp only [map_add, map_sub, add_apply, sub_apply, hD w v]
      ring
    have hpar : ‖v + w‖ ^ 2 + ‖v - w‖ ^ 2 = 2 * ‖v‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real]
      ring
    have h1 := h (v + w)
    have h2 := h (v - w)
    have h4 : (4 : ℝ) * |D v w| ≤ c * (2 * ‖v‖ ^ 2 + 2 * ‖w‖ ^ 2) := by
      have hstep : |(4 : ℝ) * D v w| ≤ c * ‖v + w‖ ^ 2 + c * ‖v - w‖ ^ 2 := by
        rw [hpol, abs_le]
        constructor <;> linarith [abs_le.mp h1, abs_le.mp h2]
      rw [abs_mul, show |(4 : ℝ)| = 4 from by norm_num, ← mul_add] at hstep
      calc
        (4 : ℝ) * |D v w| ≤ c * (‖v + w‖ ^ 2 + ‖v - w‖ ^ 2) := hstep
        _ = c * (2 * ‖v‖ ^ 2 + 2 * ‖w‖ ^ 2) := by rw [hpar]
    linarith
  intro v w
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set a := ‖v‖ with ha
  set b := ‖w‖ with hb
  have ha0 : 0 < a := by simpa [ha] using hv0
  have hb0 : 0 < b := by simpa [hb] using hw0
  have hna : ‖(a⁻¹ : ℝ) • v‖ = 1 := by
    simpa [a] using norm_smul_inv_norm (𝕜 := ℝ) hv
  have hnb : ‖(b⁻¹ : ℝ) • w‖ = 1 := by
    simpa [b] using norm_smul_inv_norm (𝕜 := ℝ) hw
  have hDscale : D ((a⁻¹ : ℝ) • v) ((b⁻¹ : ℝ) • w) =
      a⁻¹ * b⁻¹ * D v w := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have hAMs := hAM ((a⁻¹ : ℝ) • v) ((b⁻¹ : ℝ) • w)
  rw [hna, hnb, hDscale, abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < a⁻¹),
    abs_of_pos (by positivity : (0 : ℝ) < b⁻¹)] at hAMs
  have hAMs' : a⁻¹ * b⁻¹ * |D v w| ≤ c := by
    have hcc : c / 2 * (1 ^ 2 + 1 ^ 2) = c := by ring
    rw [hcc] at hAMs
    exact hAMs
  have hid : a * b * (a⁻¹ * b⁻¹) = 1 := by
    rw [mul_mul_mul_comm, mul_inv_cancel₀ ha0.ne', mul_inv_cancel₀ hb0.ne', one_mul]
  calc
    |D v w| = a * b * (a⁻¹ * b⁻¹) * |D v w| := by rw [hid, one_mul]
    _ = a * b * (a⁻¹ * b⁻¹ * |D v w|) := by ring
    _ ≤ a * b * c := mul_le_mul_of_nonneg_left hAMs' (by positivity)
    _ = c * ‖v‖ * ‖w‖ := by rw [ha, hb]; ring

end DifferentialGeometry.Analysis.InnerProductSpace

noncomputable section

open scoped BigOperators RealInnerProductSpace

namespace ContinuousLinearEquiv

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem quadraticForm_bounds_comp_symm
    (g : E →L[ℝ] E →L[ℝ] ℝ) (h : F →L[ℝ] F →L[ℝ] ℝ)
    (s : G →L[ℝ] G →L[ℝ] ℝ) (A : E ≃L[ℝ] G) (B : F ≃L[ℝ] G)
    {α β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hA : ∀ v, (1 - α) * g v v ≤ s (A v) (A v) ∧
      s (A v) (A v) ≤ (1 + α) * g v v)
    (hB : ∀ v, (1 - β) * h v v ≤ s (B v) (B v) ∧
      s (B v) (B v) ≤ (1 + β) * h v v) :
    ∀ v, (1 - α) / (1 + β) * g v v ≤ h (B.symm (A v)) (B.symm (A v)) ∧
      h (B.symm (A v)) (B.symm (A v)) ≤ (1 + α) / (1 - β) * g v v := by
  intro v
  have hβ1pos : 0 < 1 + β := by linarith
  have hβ2pos : 0 < 1 - β := by linarith
  have hBv := hB (B.symm (A v))
  rw [ContinuousLinearEquiv.apply_symm_apply] at hBv
  constructor
  · calc
      (1 - α) / (1 + β) * g v v = ((1 - α) * g v v) / (1 + β) := by ring
      _ ≤ s (A v) (A v) / (1 + β) :=
        div_le_div_of_nonneg_right (hA v).1 hβ1pos.le
      _ ≤ h (B.symm (A v)) (B.symm (A v)) :=
        (div_le_iff₀ hβ1pos).2 (by simpa [mul_comm] using hBv.2)
  · calc
      h (B.symm (A v)) (B.symm (A v)) ≤ s (A v) (A v) / (1 - β) :=
        (le_div_iff₀ hβ2pos).2 (by simpa [mul_comm] using hBv.1)
      _ ≤ ((1 + α) * g v v) / (1 - β) :=
        div_le_div_of_nonneg_right (hA v).2 hβ2pos.le
      _ = (1 + α) / (1 - β) * g v v := by ring

end ContinuousLinearEquiv

namespace DifferentialGeometry.Analysis.InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem quadraticForm_uniformEquivalent_of_abs_sub_le
    (g h : V →L[ℝ] V →L[ℝ] ℝ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hg : ∀ v, 0 ≤ g v v)
    (hdiff : ∀ v, |h v v - g v v| ≤ δ * g v v) :
    ∀ v, (1 - δ) * g v v ≤ h v v ∧ h v v ≤ (1 - δ)⁻¹ * g v v := by
  intro v
  have h1δ : 0 < 1 - δ := by linarith
  have hd := hdiff v
  rw [abs_le] at hd
  have hgv := hg v
  constructor
  · nlinarith [hd.1]
  · have hub : h v v ≤ (1 + δ) * g v v := by nlinarith [hd.2]
    have hfac : (1 + δ) ≤ (1 - δ)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ h1δ]
      nlinarith
    exact hub.trans (mul_le_mul_of_nonneg_right hfac hgv)

theorem eq_smul_of_quadratic_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A B : W →L[ℝ] W →L[ℝ] ℝ) (c : ℝ) (hA : ∀ v w, A v w = A w v) (hB : ∀ v w, B v w = B w v)
    (h : ∀ v, A v v = c * B v v) (v w : W) : A v w = c * B v w := by
  have h1 := h (v + w)
  have h2 := h v
  have h3 := h w
  simp only [map_add, add_apply] at h1
  rw [hA w v, hB w v] at h1
  linarith

theorem abs_bilinear_form_apply_le_of_unit_bound
    (A : V →L[ℝ] V →L[ℝ] ℝ) (hsymm : ∀ v w, A v w = A w v)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hunit : ∀ u, ‖u‖ = 1 → |A u u| ≤ δ) :
    ∀ v w, |A v w| ≤ δ * ‖v‖ * ‖w‖ := by
  have h : ∀ u, |A u u| ≤ δ * ‖u‖ ^ 2 := by
    intro u
    by_cases hu : u = 0
    · subst u
      simp
    · have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hunitvec : ‖(‖u‖⁻¹ : ℝ) • u‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hupos.ne']
      have hb := hunit ((‖u‖⁻¹ : ℝ) • u) hunitvec
      have hscale : A ((‖u‖⁻¹ : ℝ) • u) ((‖u‖⁻¹ : ℝ) • u) =
          (‖u‖⁻¹ : ℝ) ^ 2 * A u u := by
        simp only [ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul]
        ring
      rw [hscale, abs_mul, abs_of_nonneg (sq_nonneg (‖u‖⁻¹ : ℝ))] at hb
      have hsq : (‖u‖⁻¹ : ℝ) ^ 2 * ‖u‖ ^ 2 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hupos.ne', one_pow]
      calc
        |A u u| = ((‖u‖⁻¹ : ℝ) ^ 2 * ‖u‖ ^ 2) * |A u u| := by rw [hsq, one_mul]
        _ = ‖u‖ ^ 2 * ((‖u‖⁻¹ : ℝ) ^ 2 * |A u u|) := by ring
        _ ≤ ‖u‖ ^ 2 * δ := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
        _ = δ * ‖u‖ ^ 2 := by ring
  exact abs_bilin_apply_le_of_abs_apply_self_le A hsymm hδ h

theorem abs_bilinear_form_apply_le_card_mul_of_component_bound
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (A : V →L[ℝ] V →L[ℝ] ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hcomp : ∀ i j, |A (b i) (b j)| ≤ R) :
    ∀ v w, |A v w| ≤ (Fintype.card ι : ℝ) * R * ‖v‖ * ‖w‖ := by
  classical
  intro v w
  set a : ι → ℝ := fun i => b.repr v i with ha
  set c : ι → ℝ := fun j => b.repr w j with hc
  have hv : v = ∑ i, a i • b i := (b.sum_repr v).symm
  have hw : w = ∑ j, c j • b j := (b.sum_repr w).symm
  have hexp : A v w = ∑ i, ∑ j, a i * c j * A (b i) (b j) := by
    calc
      A v w = A (∑ i, a i • b i) w := by rw [hv]
      _ = (∑ i, a i • A (b i)) w := by rw [map_sum]; simp [map_smul]
      _ = ∑ i, a i * A (b i) w := by
        change ((ContinuousLinearMap.apply ℝ ℝ w)
          (∑ i ∈ (Finset.univ : Finset ι), a i • A (b i))) = _
        rw [map_sum]
        simp [smul_eq_mul]
      _ = ∑ i, a i * (A (b i) (∑ j, c j • b j)) := by rw [hw]
      _ = ∑ i, a i * (∑ j, c j * A (b i) (b j)) := by
        simp only [map_sum, ContinuousLinearMap.map_smul, smul_eq_mul]
      _ = ∑ i, ∑ j, a i * c j * A (b i) (b j) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
  have hbound : |A v w| ≤
      ∑ i, ∑ j, |a i| * |c j| * R := by
    rw [hexp]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hcomp i j)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hsum : (∑ i, ∑ j, |a i| * |c j| * R) =
      R * (∑ i, |a i|) * (∑ j, |c j|) := by
    calc
      (∑ i, ∑ j, |a i| * |c j| * R)
          = ∑ i, |a i| * (∑ j, |c j|) * R := by
            apply Finset.sum_congr rfl
            intro i _
            rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = R * (∑ i, |a i|) * (∑ j, |c j|) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
            ring
  have ha_sq : (∑ i, a i ^ 2) = ‖v‖ ^ 2 := by
    have h := b.sum_sq_norm_inner_left v
    simpa [ha, b.repr_apply_apply, real_inner_comm, sq_abs] using h
  have hc_sq : (∑ j, c j ^ 2) = ‖w‖ ^ 2 := by
    have h := b.sum_sq_norm_inner_left w
    simpa [hc, b.repr_apply_apply, real_inner_comm, sq_abs] using h
  have ha_le : (∑ i, |a i|) ≤ Real.sqrt (Fintype.card ι : ℝ) * ‖v‖ := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt (s := (Finset.univ : Finset ι))
      (f := fun _ : ι => (1 : ℝ)) (g := fun i => |a i|)
    have h1 : (∑ i : ι, (1 : ℝ) ^ 2) = (Fintype.card ι : ℝ) := by simp
    calc
      (∑ i, |a i|) = ∑ i, 1 * |a i| := by simp
      _ ≤ Real.sqrt (∑ i : ι, (1 : ℝ) ^ 2) * Real.sqrt (∑ i, |a i| ^ 2) := by
        simpa using h
      _ = Real.sqrt (Fintype.card ι : ℝ) * ‖v‖ := by
        rw [show (∑ i : ι, |a i| ^ 2) = ∑ i : ι, a i ^ 2 by simp [sq_abs],
          h1, ha_sq, Real.sqrt_sq (norm_nonneg _)]
  have hc_le : (∑ j, |c j|) ≤ Real.sqrt (Fintype.card ι : ℝ) * ‖w‖ := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt (s := (Finset.univ : Finset ι))
      (f := fun _ : ι => (1 : ℝ)) (g := fun j => |c j|)
    have h1 : (∑ j : ι, (1 : ℝ) ^ 2) = (Fintype.card ι : ℝ) := by simp
    calc
      (∑ j, |c j|) = ∑ j, 1 * |c j| := by simp
      _ ≤ Real.sqrt (∑ j : ι, (1 : ℝ) ^ 2) * Real.sqrt (∑ j, |c j| ^ 2) := by
        simpa using h
      _ = Real.sqrt (Fintype.card ι : ℝ) * ‖w‖ := by
        rw [show (∑ j : ι, |c j| ^ 2) = ∑ j : ι, c j ^ 2 by simp [sq_abs],
          h1, hc_sq, Real.sqrt_sq (norm_nonneg _)]
  calc
    |A v w| ≤ R * (∑ i, |a i|) * (∑ j, |c j|) := by rw [← hsum]; exact hbound
    _ ≤ R * (Real.sqrt (Fintype.card ι : ℝ) * ‖v‖) *
        (Real.sqrt (Fintype.card ι : ℝ) * ‖w‖) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left ha_le hR) hc_le
        (Finset.sum_nonneg fun j _ => abs_nonneg _)
        (mul_nonneg hR (by positivity))
    _ = (Fintype.card ι : ℝ) * R * ‖v‖ * ‖w‖ := by
      have hs : Real.sqrt (Fintype.card ι : ℝ) *
          Real.sqrt (Fintype.card ι : ℝ) = (Fintype.card ι : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg (Fintype.card ι))
      calc
        R * (Real.sqrt (Fintype.card ι : ℝ) * ‖v‖) *
            (Real.sqrt (Fintype.card ι : ℝ) * ‖w‖)
            = R * (Real.sqrt (Fintype.card ι : ℝ) *
              Real.sqrt (Fintype.card ι : ℝ)) * ‖v‖ * ‖w‖ := by ring
        _ = (Fintype.card ι : ℝ) * R * ‖v‖ * ‖w‖ := by rw [hs]; ring

end DifferentialGeometry.Analysis.InnerProductSpace

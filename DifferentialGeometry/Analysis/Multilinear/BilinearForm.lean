module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open scoped BigOperators

namespace DifferentialGeometry
namespace Tensor
namespace Multilinear

theorem abs_bilinForm_le_of_unit_self_le
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : V →L[ℝ] V →L[ℝ] ℝ)
    (hA : ∀ v w : V, A v w = A w v) {δ : ℝ}
    (h : ∀ u : V, ‖u‖ = 1 → |A u u| ≤ δ) :
    ∀ v w : V, |A v w| ≤ δ * ‖v‖ * ‖w‖ := by
  have hdiag : ∀ y : V, |A y y| ≤ δ * ‖y‖ ^ 2 := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      let c : ℝ := ‖y‖⁻¹
      let u : V := c • y
      have hu : ‖u‖ = 1 := by
        simp [u, c, norm_smul, hypos.ne']
      have hcu : A u u = c ^ 2 * A y y := by
        change A (c • y) (c • y) = c ^ 2 * A y y
        simp only [map_smul, smul_apply, smul_eq_mul]
        ring
      have hscaled : c ^ 2 * |A y y| ≤ δ := by
        calc c ^ 2 * |A y y| = |A u u| := by rw [hcu, abs_mul, abs_of_nonneg (sq_nonneg c)]
          _ ≤ δ := h u hu
      have hcpos : 0 < c ^ 2 := sq_pos_of_ne_zero (inv_ne_zero hypos.ne')
      have hle : |A y y| ≤ δ / c ^ 2 :=
        (le_div_iff₀ hcpos).mpr (by simpa [mul_comm] using hscaled)
      have hc_sq : c ^ 2 = (‖y‖ ^ 2)⁻¹ := by
        simp [c, inv_pow]
      rw [hc_sq, div_inv_eq_mul] at hle
      exact hle
  have hpair : ∀ u z : V, ‖u‖ = 1 → ‖z‖ = 1 → |A u z| ≤ δ := by
    intro u z hu hz
    have hpolar : (4 : ℝ) * A u z =
        A (u + z) (u + z) - A (u - z) (u - z) := by
      simp only [map_add, map_sub, add_apply, sub_apply]
      rw [hA z u]
      ring
    have habs : |(4 : ℝ) * A u z| ≤
        |A (u + z) (u + z)| + |A (u - z) (u - z)| := by
      rw [hpolar]
      simpa only [sub_zero, zero_sub, abs_neg] using
        (abs_sub_le (A (u + z) (u + z)) 0 (A (u - z) (u - z)))
    have hmetric : ‖u + z‖ ^ 2 + ‖u - z‖ ^ 2 = 4 := by
      rw [parallelogram_law_with_norm ℝ u z, hu, hz]
      norm_num
    have hsum := add_le_add (hdiag (u + z)) (hdiag (u - z))
    have hbound : |(4 : ℝ) * A u z| ≤ δ * 4 := by
      calc |(4 : ℝ) * A u z|
          ≤ |A (u + z) (u + z)| + |A (u - z) (u - z)| := habs
        _ ≤ δ * ‖u + z‖ ^ 2 + δ * ‖u - z‖ ^ 2 := hsum
        _ = δ * (‖u + z‖ ^ 2 + ‖u - z‖ ^ 2) := by ring
        _ = δ * 4 := by rw [hmetric]
    have hbound' : 4 * |A u z| ≤ δ * 4 := by
      simpa [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), mul_comm] using hbound
    nlinarith
  intro v w
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let r : ℝ := ‖v‖
  let s : ℝ := ‖w‖
  let u : V := r⁻¹ • v
  let z : V := s⁻¹ • w
  have hu : ‖u‖ = 1 := by
    simp [u, r, norm_smul, hvpos.ne']
  have hz : ‖z‖ = 1 := by
    simp [z, s, norm_smul, hwpos.ne']
  have hval : A v w = r * s * A u z := by
    have hvscale : r • u = v := by simp [u, r, hvpos.ne']
    have hwscale : s • z = w := by simp [z, s, hwpos.ne']
    rw [← hvscale, ← hwscale]
    simp [smul_eq_mul, mul_assoc, mul_left_comm]
  have hr : 0 ≤ r := le_of_lt (by simpa [r] using hvpos)
  have hs : 0 ≤ s := le_of_lt (by simpa [s] using hwpos)
  rw [hval, abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg hs]
  calc r * s * |A u z| ≤ r * s * δ := mul_le_mul_of_nonneg_left (hpair u z hu hz) (mul_nonneg hr hs)
    _ = δ * ‖v‖ * ‖w‖ := by simp [r, s]; ring

end Multilinear
end Tensor
end DifferentialGeometry

namespace DifferentialGeometry
namespace Tensor
namespace Multilinear

private lemma bilin_apply_sum_smul
    {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (e : ι → V) (a b : ι → ℝ) :
    B (∑ i, a i • e i) (∑ j, b j • e j) =
      ∑ p : ι × ι, (a p.1 * b p.2) * B (e p.1) (e p.2) := by
  classical
  have hBsum : B (∑ i, a i • e i) = ∑ i, a i • B (e i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul]
  rw [hBsum, sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_smul, smul_smul, smul_eq_mul]

theorem abs_bilinForm_le_sum_sq_mul_norm
    {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : OrthonormalBasis ι ℝ V) (B : V →L[ℝ] V →L[ℝ] ℝ) (v w : V) :
    |B v w| ≤ Real.sqrt (∑ i, ∑ j, (B (e i) (e j)) ^ 2) * ‖v‖ * ‖w‖ := by
  classical
  let a : ι → ℝ := fun i => (e.repr v).ofLp i
  let b : ι → ℝ := fun j => (e.repr w).ofLp j
  let c : ι × ι → ℝ := fun p => B (e p.1) (e p.2)
  have hv : (∑ i, a i • e i) = v := e.sum_repr v
  have hw : (∑ j, b j • e j) = w := e.sum_repr w
  have hvalue : B v w = ∑ p : ι × ι, (a p.1 * b p.2) * c p := by
    rw [← hv, ← hw]
    exact bilin_apply_sum_smul B (fun i => e i) a b
  have hcs : (∑ p : ι × ι, (a p.1 * b p.2) * c p) ^ 2 ≤
      (∑ p : ι × ι, (a p.1 * b p.2) ^ 2) * ∑ p : ι × ι, c p ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : ι × ι => a p.1 * b p.2) c
  have hcoefsq : (∑ p : ι × ι, (a p.1 * b p.2) ^ 2) =
      (∑ i, a i ^ 2) * ∑ j, b j ^ 2 := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  have hvnorm : (∑ i, a i ^ 2) = ‖v‖ ^ 2 := by
    have h := e.sum_sq_norm_inner_right v
    simpa [a, e.repr_apply_apply, Real.norm_eq_abs, sq_abs] using h
  have hwnorm : (∑ j, b j ^ 2) = ‖w‖ ^ 2 := by
    have h := e.sum_sq_norm_inner_right w
    simpa [b, e.repr_apply_apply, Real.norm_eq_abs, sq_abs] using h
  have hcomp : (∑ p : ι × ι, c p ^ 2) = ∑ i, ∑ j, (B (e i) (e j)) ^ 2 := by
    rw [Fintype.sum_prod_type]
  have hsquares : (B v w) ^ 2 ≤
      (∑ p : ι × ι, c p ^ 2) * (‖v‖ ^ 2 * ‖w‖ ^ 2) := by
    calc (B v w) ^ 2
        = (∑ p : ι × ι, (a p.1 * b p.2) * c p) ^ 2 := by rw [hvalue]
      _ ≤ (∑ p : ι × ι, (a p.1 * b p.2) ^ 2) * ∑ p : ι × ι, c p ^ 2 := hcs
      _ = (∑ p : ι × ι, c p ^ 2) * (‖v‖ ^ 2 * ‖w‖ ^ 2) := by
        rw [hcoefsq, hvnorm, hwnorm]
        ring
  set S : ℝ := ∑ p : ι × ι, c p ^ 2 with hS_def
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg (fun p _ => sq_nonneg (c p))
  have htarget_sq : (Real.sqrt S * ‖v‖ * ‖w‖) ^ 2 =
      S * (‖v‖ ^ 2 * ‖w‖ ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hS_nonneg]
    ring
  have hmain_sq : (B v w) ^ 2 ≤ (Real.sqrt S * ‖v‖ * ‖w‖) ^ 2 := by
    rw [htarget_sq, hS_def]
    exact hsquares
  have htarget_nonneg : 0 ≤ Real.sqrt S * ‖v‖ * ‖w‖ := by positivity
  have hS_eq : S = ∑ i, ∑ j, (B (e i) (e j)) ^ 2 := hcomp
  rw [← hS_eq]
  have habsle : |B v w| ≤ |Real.sqrt S * ‖v‖ * ‖w‖| := (sq_le_sq.mp hmain_sq)
  rwa [abs_of_nonneg htarget_nonneg] at habsle

end Multilinear
end Tensor
end DifferentialGeometry

module

public import DifferentialGeometry.Analysis.ODE.IndexForm.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set intervalIntegral MeasureTheory

open scoped RealInnerProductSpace

namespace DifferentialGeometry.Analysis.ODE

namespace IsJacobiFieldOn

theorem endpoint_deriv_le_of_curvature_lower_bound
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (R : ℝ → F →L[ℝ] F) {K L : ℝ} (hL : 0 < L)
    (hR : ContinuousOn R (Icc 0 L))
    (hR_symm : ∀ t x y, inner ℝ ((R t) x) y = inner ℝ x ((R t) y))
    {y v : ℝ → F} (hy : IsJacobiFieldOn R 0 L y v) (hy0 : y 0 = 0)
    (hcurv : ∀ t ∈ Icc 0 L, K * ‖y L‖ ^ 2 ≤ inner ℝ ((R t) (y L)) (y L))
    {m m' : ℝ → ℝ} (hm0 : m 0 = 0) (hmL : 0 < m L)
    (hm : ∀ t ∈ Icc 0 L, HasDerivAt m (m' t) t)
    (hm' : ∀ t ∈ Icc 0 L, HasDerivAt m' (-K * m t) t)
    (hindex : 0 ≤ indexForm R 0 L
      ((fun t => (m t / m L) • y L) - y)
      ((fun t => (m' t / m L) • y L) - v)
      ((fun t => (m t / m L) • y L) - y)
      ((fun t => (m' t / m L) • y L) - v)) :
    inner ℝ (v L) (y L) ≤ (m' L / m L) * ‖y L‖ ^ 2 := by
  let c : F := y L
  let z : ℝ → F := fun t => (m t / m L) • c
  let dz : ℝ → F := fun t => (m' t / m L) • c
  have hz_deriv : ∀ t ∈ Icc 0 L, HasDerivAt z (dz t) t := by
    intro t ht
    simpa only [z, dz] using ((hm t ht).div_const (m L)).smul_const c
  have hz0 : z 0 = y 0 := by
    rw [hy0]
    simp [z, hm0]
  have hzL : z L = y L := by
    simp only [z, c]
    rw [div_self hmL.ne', one_smul]
  have hdz_cont : ContinuousOn dz (Icc 0 L) := by
    have hscalar : ContinuousOn (fun t : ℝ => m' t / m L) (Icc 0 L) :=
      (ContinuousOn.div_const
        (fun t ht => (hm' t ht).continuousAt.continuousWithinAt) (m L))
    have hconst : ContinuousOn (fun _ : ℝ => c) (Icc 0 L) := continuousOn_const
    change ContinuousOn (fun t : ℝ => (m' t / m L) • c) (Icc 0 L)
    exact hscalar.smul hconst
  let d : ℝ → F := z - y
  let de : ℝ → F := dz - v
  have hd0 : d 0 = 0 := by
    dsimp only [d]
    exact sub_eq_zero.mpr hz0
  have hdL : d L = 0 := by
    dsimp only [d]
    exact sub_eq_zero.mpr hzL
  have hd_deriv : ∀ t ∈ Icc 0 L, HasDerivWithinAt d (de t) (Icc 0 L) t := by
    intro t ht
    exact (hz_deriv t ht).hasDerivWithinAt.sub (hy.deriv_fst t ht)
  have hsub : 0 ≤ indexForm R 0 L d de d de := hindex
  have hindex_le : indexForm R 0 L y v y v ≤ indexForm R 0 L z dz z dz :=
    hy.indexForm_le hL.le hR hR_symm
      (fun t ht => (hz_deriv t ht).hasDerivWithinAt) hdz_cont hz0 hzL hsub
  have hzz (t : ℝ) : inner ℝ (z t) (z t) =
      (m t / m L) ^ 2 * inner ℝ c c := by
    dsimp only [z]
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hdzdz (t : ℝ) : inner ℝ (dz t) (dz t) =
      (m' t / m L) ^ 2 * inner ℝ c c := by
    dsimp only [dz]
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hRzz (t : ℝ) : inner ℝ ((R t) (z t)) (z t) =
      (m t / m L) ^ 2 * inner ℝ ((R t) c) c := by
    dsimp only [z]
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  have hpoint : ∀ t ∈ Icc 0 L,
      indexIntegrand R z dz z dz t ≤
        (m' t ^ 2 - K * m t ^ 2) * (inner ℝ c c / m L ^ 2) := by
    intro t ht
    have hlow := hcurv t ht
    rw [← real_inner_self_eq_norm_sq c] at hlow
    have hlow' : K * ((m t / m L) ^ 2 * inner ℝ c c) ≤
        (m t / m L) ^ 2 * inner ℝ ((R t) c) c := by
      calc K * ((m t / m L) ^ 2 * inner ℝ c c)
          = (m t / m L) ^ 2 * (K * inner ℝ c c) := by ring
        _ ≤ (m t / m L) ^ 2 * inner ℝ ((R t) c) c :=
            mul_le_mul_of_nonneg_left hlow (sq_nonneg _)
    rw [indexIntegrand, hdzdz, hRzz]
    have hrhs : (m' t ^ 2 - K * m t ^ 2) * (inner ℝ c c / m L ^ 2) =
        (m' t / m L) ^ 2 * inner ℝ c c -
          K * ((m t / m L) ^ 2 * inner ℝ c c) := by
      field_simp
    rw [hrhs]
    linarith
  have hint : IntervalIntegrable (indexIntegrand R z dz z dz) volume 0 L := by
    apply intInt_indexIntegrand
    · simpa [uIcc_of_le hL.le] using hR
    · simpa [uIcc_of_le hL.le] using
        (show ContinuousOn z (Icc 0 L) from fun t ht => (hz_deriv t ht).continuousAt.continuousWithinAt)
    · simpa [uIcc_of_le hL.le] using hdz_cont
    · simpa [uIcc_of_le hL.le] using
        (show ContinuousOn z (Icc 0 L) from fun t ht => (hz_deriv t ht).continuousAt.continuousWithinAt)
    · simpa [uIcc_of_le hL.le] using hdz_cont
  have hcomp_cont : ContinuousOn
      (fun t => (m' t ^ 2 - K * m t ^ 2) * (inner ℝ c c / m L ^ 2)) (Icc 0 L) := by
    have hmc : ContinuousOn m (Icc 0 L) :=
      fun t ht => (hm t ht).continuousAt.continuousWithinAt
    have hm'c : ContinuousOn m' (Icc 0 L) :=
      fun t ht => (hm' t ht).continuousAt.continuousWithinAt
    exact ((hm'c.pow 2).sub (continuousOn_const.mul (hmc.pow 2))).mul continuousOn_const
  have hcomp_int : IntervalIntegrable
      (fun t => (m' t ^ 2 - K * m t ^ 2) * (inner ℝ c c / m L ^ 2)) volume 0 L :=
    hcomp_cont.intervalIntegrable_of_Icc hL.le
  have hmono := intervalIntegral.integral_mono_on hL.le hint hcomp_int hpoint
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) L,
      HasDerivAt (fun s => m s * m' s) (m' t ^ 2 - K * m t ^ 2) t := by
    intro t ht
    have htI : t ∈ Icc 0 L := by simpa [uIcc_of_le hL.le] using ht
    have h := (hm t htI).mul (hm' t htI)
    convert h using 1
    ring
  have hbase_int : IntervalIntegrable (fun t => m' t ^ 2 - K * m t ^ 2) volume 0 L := by
    have hmc : ContinuousOn m (Icc 0 L) :=
      fun t ht => (hm t ht).continuousAt.continuousWithinAt
    have hm'c : ContinuousOn m' (Icc 0 L) :=
      fun t ht => (hm' t ht).continuousAt.continuousWithinAt
    exact ((hm'c.pow 2).sub (continuousOn_const.mul (hmc.pow 2))).intervalIntegrable_of_Icc hL.le
  have hintegral : (∫ t in (0 : ℝ)..L, (m' t ^ 2 - K * m t ^ 2)) =
      m L * m' L := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hbase_int, hm0]
    simp
  have hRHS : (∫ t in (0 : ℝ)..L,
        (m' t ^ 2 - K * m t ^ 2) * (inner ℝ c c / m L ^ 2)) =
      (m' L / m L) * inner ℝ c c := by
    rw [intervalIntegral.integral_mul_const, hintegral]
    field_simp
  have hindex_z : indexForm R 0 L z dz z dz ≤ (m' L / m L) * inner ℝ c c := by
    rw [indexForm_def]
    rw [hRHS] at hmono
    exact hmono
  have hindex_y : indexForm R 0 L y v y v = inner ℝ (v L) (y L) := by
    rw [hy.indexForm_eq_sub hL.le hR hy.deriv_fst hy.contOn_snd, hy0]
    simp
  have hcoeff : inner ℝ (v L) (y L) ≤ (m' L / m L) * inner ℝ c c := by
    rw [← hindex_y]
    exact hindex_le.trans hindex_z
  simpa only [c, real_inner_self_eq_norm_sq] using hcoeff

end IsJacobiFieldOn

end DifferentialGeometry.Analysis.ODE

end

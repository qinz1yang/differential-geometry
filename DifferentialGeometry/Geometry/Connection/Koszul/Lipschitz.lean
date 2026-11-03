module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import DifferentialGeometry.Geometry.Geodesic.Equation.Koszul

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set
open scoped Topology ContDiff

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local instance koszulBilinNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance koszulBilinNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

omit [FiniteDimensional ℝ E] in
private theorem metric_jet_lipschitz_on_convex
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {C1 C2 : ℝ}
    (hUopen : IsOpen U) (hUconv : Convex ℝ U)
    (hsm : ContDiffOn ℝ 2 G U)
    (hD1 : ∀ q ∈ U, ‖iteratedFDeriv ℝ 1 G q‖ ≤ C1)
    (hD2 : ∀ q ∈ U, ‖iteratedFDeriv ℝ 2 G q‖ ≤ C2)
    {z y : E} (hz : z ∈ U) (hy : y ∈ U) :
    ‖G y - G z‖ ≤ C1 * ‖z - y‖ ∧
      ∀ u a b : E,
        ‖(fderiv ℝ G z - fderiv ℝ G y) u a b‖ ≤
          (C2 * ‖z - y‖) * ‖u‖ * ‖a‖ * ‖b‖ := by
  have hC2 : 0 ≤ C2 := le_trans (norm_nonneg _) (hD2 y hy)
  have hdiff : ∀ q ∈ U, DifferentiableAt ℝ G q := by
    intro q hq
    exact (hsm q hq).contDiffAt (hUopen.mem_nhds hq)
      |>.differentiableAt (by norm_num)
  have hmetric : ‖G y - G z‖ ≤ C1 * ‖z - y‖ := by
    have hmean := hUconv.norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (C := C1) hdiff (fun q hq => by
        rw [← norm_iteratedFDeriv_one (f := G)]
        exact hD1 q hq) hz hy
    calc
      ‖G y - G z‖ ≤ C1 * ‖y - z‖ := hmean
      _ = C1 * ‖z - y‖ := by rw [norm_sub_rev]
  have hdiffD : ∀ q ∈ U, DifferentiableAt ℝ (fderiv ℝ G) q := by
    intro q hq
    have hqsm := (hsm q hq).contDiffAt (hUopen.mem_nhds hq)
    have hfdsm : ContDiffAt ℝ 1 (fderiv ℝ G) q :=
      hqsm.fderiv_right (m := 1) (by norm_num)
    exact hfdsm.differentiableAt_one
  have hboundD : ∀ q ∈ U, ‖fderiv ℝ (fderiv ℝ G) q‖ ≤ C2 := by
    intro q hq
    refine ContinuousLinearMap.opNorm_le_bound _ hC2 fun d => ?_
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hC2 (norm_nonneg d)) fun u => ?_
    have hdu :
        iteratedFDeriv ℝ 2 G q ![d, u] =
          fderiv ℝ (fderiv ℝ G) q d u := by
      rw [iteratedFDeriv_two_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← hdu]
    calc
      ‖iteratedFDeriv ℝ 2 G q ![d, u]‖ ≤
          ‖iteratedFDeriv ℝ 2 G q‖ * ∏ i : Fin 2, ‖(![d, u] : Fin 2 → E) i‖ :=
        (iteratedFDeriv ℝ 2 G q).le_opNorm _
      _ = ‖iteratedFDeriv ℝ 2 G q‖ * (‖d‖ * ‖u‖) := by
        rw [Fin.prod_univ_two]
        rfl
      _ ≤ C2 * (‖d‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_right (hD2 q hq)
          (mul_nonneg (norm_nonneg d) (norm_nonneg u))
      _ = (C2 * ‖d‖) * ‖u‖ := (mul_assoc _ _ _).symm
  have hjetNorm : ‖fderiv ℝ G z - fderiv ℝ G y‖ ≤ C2 * ‖z - y‖ := by
    have hmean := hUconv.norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (C := C2) hdiffD hboundD hz hy
    calc
      ‖fderiv ℝ G z - fderiv ℝ G y‖ =
          ‖fderiv ℝ G y - fderiv ℝ G z‖ := norm_sub_rev _ _
      _ ≤ C2 * ‖y - z‖ := hmean
      _ = C2 * ‖z - y‖ := by rw [norm_sub_rev]
  refine ⟨hmetric, ?_⟩
  intro u a b
  have hu := ContinuousLinearMap.le_opNorm
    (fderiv ℝ G z - fderiv ℝ G y) u
  calc
    ‖(fderiv ℝ G z - fderiv ℝ G y) u a b‖ ≤
        ‖(fderiv ℝ G z - fderiv ℝ G y) u‖ * ‖a‖ * ‖b‖ :=
      ContinuousLinearMap.le_opNorm₂ _ a b
    _ ≤ ((C2 * ‖z - y‖) * ‖u‖) * ‖a‖ * ‖b‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (hu.trans (mul_le_mul_of_nonneg_right hjetNorm (norm_nonneg u)))
          (norm_nonneg a)) (norm_nonneg b)

omit [FiniteDimensional ℝ E] in
private theorem fderiv_apply_le_of_iteratedFDeriv_one
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {C : ℝ}
    (hB1 : ∀ z ∈ U, ‖iteratedFDeriv ℝ 1 B z‖ ≤ C)
    {y : E} (hy : y ∈ U) (u v w : E) :
    ‖(fderiv ℝ B y) u v w‖ ≤ C * ‖u‖ * ‖v‖ * ‖w‖ := by
  have hD : ‖fderiv ℝ B y‖ ≤ C := by
    rw [← norm_iteratedFDeriv_one (f := B)]
    exact hB1 y hy
  calc
    ‖(fderiv ℝ B y) u v w‖ ≤ ‖(fderiv ℝ B y) u‖ * ‖v‖ * ‖w‖ :=
      ContinuousLinearMap.le_opNorm₂ _ v w
    _ ≤ (‖fderiv ℝ B y‖ * ‖u‖) * ‖v‖ * ‖w‖ := by
      gcongr
      exact ContinuousLinearMap.le_opNorm _ u
    _ ≤ C * ‖u‖ * ‖v‖ * ‖w‖ := by gcongr

omit [FiniteDimensional ℝ E] in
theorem koszulVec_sub_le_of_bounds
    [CompleteSpace E] [CoerciveBilinInverse E]
    {U : Set E} (hUopen : IsOpen U) (hUconv : Convex ℝ U)
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {C1 C2 : ℝ}
    (hBsm : ContDiffOn ℝ 2 B U)
    (hB : ∀ z ∈ U, ∀ u : E, (1 / 2 : ℝ) * ‖u‖ * ‖u‖ ≤ B z u u)
    (hB1 : ∀ z ∈ U, ‖iteratedFDeriv ℝ 1 B z‖ ≤ C1)
    (hB2 : ∀ z ∈ U, ‖iteratedFDeriv ℝ 2 B z‖ ≤ C2)
    {z y v w : E} (hz : z ∈ U) (hy : y ∈ U) :
    ‖MetricKoszul.koszulVec ⟨(1 / 2 : ℝ), by norm_num, hB z hz⟩
          (fderiv ℝ B z) v w -
        MetricKoszul.koszulVec ⟨(1 / 2 : ℝ), by norm_num, hB y hy⟩
          (fderiv ℝ B y) v w‖ ≤
      (6 * C1 ^ 2 + 3 * C2) * ‖z - y‖ * ‖v‖ * ‖w‖ := by
  have hC1 : 0 ≤ C1 := le_trans (norm_nonneg _) (hB1 z hz)
  have hC2 : 0 ≤ C2 := le_trans (norm_nonneg _) (hB2 y hy)
  have hbounds := metric_jet_lipschitz_on_convex hUopen hUconv hBsm hB1 hB2 hz hy
  have hraw := MetricKoszul.koszul_vec_sub_le
    (⟨(1 / 2 : ℝ), by norm_num, hB z hz⟩ : IsCoercive (B z))
    (⟨(1 / 2 : ℝ), by norm_num, hB y hy⟩ : IsCoercive (B y))
    (cB := (1 / 2 : ℝ)) (cC := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)
    (hB z hz) (hB y hy)
    (fderiv ℝ B z) (fderiv ℝ B y)
    (Csub := C2 * ‖z - y‖) (CF := C1)
    (mul_nonneg hC2 (norm_nonneg _)) hC1 hbounds.2
    (fderiv_apply_le_of_iteratedFDeriv_one hB1 hy) v w
  norm_num at hraw
  calc
    ‖MetricKoszul.koszulVec ⟨(1 / 2 : ℝ), by norm_num, hB z hz⟩
          (fderiv ℝ B z) v w -
        MetricKoszul.koszulVec ⟨(1 / 2 : ℝ), by norm_num, hB y hy⟩
          (fderiv ℝ B y) v w‖
        ≤ 2 * ((3 / 2 : ℝ) * (C2 * ‖z - y‖) * ‖v‖ * ‖w‖) +
          2 * (‖B y - B z‖ *
            (2 * ((3 / 2 : ℝ) * C1 * ‖v‖ * ‖w‖))) := hraw
    _ ≤ 2 * ((3 / 2 : ℝ) * (C2 * ‖z - y‖) * ‖v‖ * ‖w‖) +
          2 * ((C1 * ‖z - y‖) *
            (2 * ((3 / 2 : ℝ) * C1 * ‖v‖ * ‖w‖))) := by
      gcongr
      exact hbounds.1
    _ = (6 * C1 ^ 2 + 3 * C2) * ‖z - y‖ * ‖v‖ * ‖w‖ := by ring

omit [FiniteDimensional ℝ E] in
theorem koszulVec_diag_sub_le_of_bounds
    [CompleteSpace E] [CoerciveBilinInverse E]
    {U : Set E} (hUopen : IsOpen U) (hUconv : Convex ℝ U)
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {C1 C2 : ℝ}
    (hBsm : ContDiffOn ℝ 2 B U)
    (hB : ∀ z ∈ U, ∀ u : E, (1 / 2 : ℝ) * ‖u‖ * ‖u‖ ≤ B z u u)
    (hB1 : ∀ z ∈ U, ‖iteratedFDeriv ℝ 1 B z‖ ≤ C1)
    (hB2 : ∀ z ∈ U, ‖iteratedFDeriv ℝ 2 B z‖ ≤ C2)
    {z y : E × E} {R : ℝ} (hR : 0 ≤ R)
    (hz : z.1 ∈ U) (hy : y.1 ∈ U)
    (hzv : ‖z.2‖ ≤ R) (hyv : ‖y.2‖ ≤ R) :
    ‖MetricKoszul.koszulVec ⟨(1 / 2 : ℝ), by norm_num, hB z.1 hz⟩
          (fderiv ℝ B z.1) z.2 z.2 -
        MetricKoszul.koszulVec ⟨(1 / 2 : ℝ), by norm_num, hB y.1 hy⟩
          (fderiv ℝ B y.1) y.2 y.2‖ ≤
      ((6 * C1 ^ 2 + 3 * C2) * R ^ 2 + 6 * C1 * R) * ‖z - y‖ := by
  have hC1 : 0 ≤ C1 := le_trans (norm_nonneg _) (hB1 z.1 hz)
  have hC2 : 0 ≤ C2 := le_trans (norm_nonneg _) (hB2 y.1 hy)
  let Kz := MetricKoszul.koszulVec ⟨(1 / 2 : ℝ), by norm_num, hB z.1 hz⟩
    (fderiv ℝ B z.1)
  let Ky := MetricKoszul.koszulVec ⟨(1 / 2 : ℝ), by norm_num, hB y.1 hy⟩
    (fderiv ℝ B y.1)
  let A : ℝ := 6 * C1 ^ 2 + 3 * C2
  have hA : 0 ≤ A := by
    dsimp only [A]
    exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg C1))
      (mul_nonneg (by norm_num) hC2)
  have hposNorm : ‖z.1 - y.1‖ ≤ ‖z - y‖ := by
    simpa only [Prod.fst_sub] using norm_fst_le (z - y)
  have hvelNorm : ‖z.2 - y.2‖ ≤ ‖z - y‖ := by
    simpa only [Prod.snd_sub] using norm_snd_le (z - y)
  have hpos : ‖Kz z.2 z.2 - Ky z.2 z.2‖ ≤ A * R ^ 2 * ‖z - y‖ := by
    have hraw := koszulVec_sub_le_of_bounds hUopen hUconv hBsm hB hB1 hB2 hz hy
      (v := z.2) (w := z.2)
    calc
      ‖Kz z.2 z.2 - Ky z.2 z.2‖ ≤
          A * ‖z.1 - y.1‖ * ‖z.2‖ * ‖z.2‖ := by
        simpa only [Kz, Ky, A] using hraw
      _ ≤ A * ‖z - y‖ * R * R := by gcongr
      _ = A * R ^ 2 * ‖z - y‖ := by ring
  have hvel : ‖Ky z.2 z.2 - Ky y.2 y.2‖ ≤ 6 * C1 * R * ‖z - y‖ := by
    have hraw := MetricKoszul.koszul_vec_diag_le
      (⟨(1 / 2 : ℝ), by norm_num, hB y.1 hy⟩ : IsCoercive (B y.1))
      (c := (1 / 2 : ℝ)) (by norm_num)
      (fun u => by
        simpa [pow_two, mul_assoc] using hB y.1 hy u)
      (fderiv ℝ B y.1)
      (C := C1) hC1
      (fderiv_apply_le_of_iteratedFDeriv_one hB1 hy) z.2 y.2
    norm_num at hraw
    calc
      ‖Ky z.2 z.2 - Ky y.2 y.2‖ ≤
          2 * ((3 / 2 : ℝ) * C1 * (‖z.2‖ + ‖y.2‖) * ‖z.2 - y.2‖) := by
        simpa only [Ky] using hraw
      _ = 3 * C1 * (‖z.2‖ + ‖y.2‖) * ‖z.2 - y.2‖ := by ring
      _ ≤ 3 * C1 * (R + R) * ‖z - y‖ := by gcongr
      _ = 6 * C1 * R * ‖z - y‖ := by ring
  have hsplit : Kz z.2 z.2 - Ky y.2 y.2 =
      (Kz z.2 z.2 - Ky z.2 z.2) + (Ky z.2 z.2 - Ky y.2 y.2) := by
    abel
  rw [hsplit]
  calc
    ‖(Kz z.2 z.2 - Ky z.2 z.2) + (Ky z.2 z.2 - Ky y.2 y.2)‖ ≤
        ‖Kz z.2 z.2 - Ky z.2 z.2‖ + ‖Ky z.2 z.2 - Ky y.2 y.2‖ :=
      norm_add_le _ _
    _ ≤ A * R ^ 2 * ‖z - y‖ + 6 * C1 * R * ‖z - y‖ := add_le_add hpos hvel
    _ = ((6 * C1 ^ 2 + 3 * C2) * R ^ 2 + 6 * C1 * R) * ‖z - y‖ := by
      dsimp only [A]
      ring

end DifferentialGeometry.Geometry.Connection

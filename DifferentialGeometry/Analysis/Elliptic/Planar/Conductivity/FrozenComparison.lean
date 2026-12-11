module

public import DifferentialGeometry.External.DeGiorgi.WeakFormulation.ExistenceTheory
public import DifferentialGeometry.Analysis.Elliptic.Euclidean.Harmonic.Decay
public import DifferentialGeometry.Analysis.Integration.Integral.MeanSquareDeviation
public import DifferentialGeometry.Analysis.Elliptic.Regularity.GradientDecayTransfer
public import DifferentialGeometry.Analysis.Elliptic.Coefficients
public import DifferentialGeometry.Analysis.Elliptic.Euclidean.DivergenceOperator
public import DifferentialGeometry.Analysis.Elliptic.Euclidean.WeakFormulation
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

public section

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace DifferentialGeometry.Analysis

open DeGiorgi

variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

omit [NeZero d] in
private theorem bilinForm_sub_coeff_bound
    {Ω : Set E} (A B : EllipticCoeff d Ω) {u v : E → ℝ}
    (hu : MemW1pWitness 2 u Ω) (hv : MemW1pWitness 2 v Ω)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hosc : ∀ᵐ x ∂volume.restrict Ω, ∀ ξ : E,
      ‖matMulE (A.a x) ξ - matMulE (B.a x) ξ‖ ≤ ε * ‖ξ‖) :
    |bilinFormOfCoeff A hu hv - bilinFormOfCoeff B hu hv| ≤
      ε * (∫ x, ‖hu.weakGrad x‖ ^ (2 : ℝ) ∂volume.restrict Ω) ^ (1 / (2 : ℝ)) *
        (∫ x, ‖hv.weakGrad x‖ ^ (2 : ℝ) ∂volume.restrict Ω) ^ (1 / (2 : ℝ)) := by
  let μ := volume.restrict Ω
  have hint : Integrable
      (fun x => bilinFormIntegrandOfCoeff A hu hv x -
        bilinFormIntegrandOfCoeff B hu hv x) μ :=
    (integrable_bilinFormIntegrandOfCoeff A hu hv).sub
      (integrable_bilinFormIntegrandOfCoeff B hu hv)
  have hdom : Integrable (fun x => ε * (‖hu.weakGrad x‖ * ‖hv.weakGrad x‖)) μ :=
    (hu.weakGrad_memLp.norm.integrable_mul hv.weakGrad_memLp.norm).const_mul ε
  have hpoint : ∀ᵐ x ∂μ,
      ‖bilinFormIntegrandOfCoeff A hu hv x - bilinFormIntegrandOfCoeff B hu hv x‖ ≤
        ε * (‖hu.weakGrad x‖ * ‖hv.weakGrad x‖) := by
    filter_upwards [hosc] with x hx
    change |⟪matMulE (A.a x) (hu.weakGrad x), hv.weakGrad x⟫_ℝ -
      ⟪matMulE (B.a x) (hu.weakGrad x), hv.weakGrad x⟫_ℝ| ≤ _
    rw [← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (hx (hu.weakGrad x))
        (norm_nonneg (hv.weakGrad x))).trans_eq (mul_assoc _ _ _))
  have hholder := integral_mul_norm_le_Lp_mul_Lq
    (μ := μ) (f := hu.weakGrad) (g := hv.weakGrad)
    Real.HolderConjugate.two_two
    (show MemLp hu.weakGrad (ENNReal.ofReal (2 : ℝ)) μ by
      simpa using hu.weakGrad_memLp)
    (show MemLp hv.weakGrad (ENNReal.ofReal (2 : ℝ)) μ by
      simpa using hv.weakGrad_memLp)
  calc
    |bilinFormOfCoeff A hu hv - bilinFormOfCoeff B hu hv| =
        ‖∫ x, (bilinFormIntegrandOfCoeff A hu hv x -
          bilinFormIntegrandOfCoeff B hu hv x) ∂μ‖ := by
      unfold bilinFormOfCoeff
      rw [integral_sub (integrable_bilinFormIntegrandOfCoeff A hu hv)
        (integrable_bilinFormIntegrandOfCoeff B hu hv), Real.norm_eq_abs]
    _ ≤ ∫ x, ‖bilinFormIntegrandOfCoeff A hu hv x -
        bilinFormIntegrandOfCoeff B hu hv x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ε * (‖hu.weakGrad x‖ * ‖hv.weakGrad x‖) ∂μ :=
      integral_mono_ae hint.norm hdom hpoint
    _ = ε * ∫ x, ‖hu.weakGrad x‖ * ‖hv.weakGrad x‖ ∂μ := integral_const_mul _ _
    _ ≤ ε * ((∫ x, ‖hu.weakGrad x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
        (∫ x, ‖hv.weakGrad x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) :=
      mul_le_mul_of_nonneg_left hholder hε
    _ = _ := (mul_assoc _ _ _).symm

theorem weakGrad_l2_sub_le_of_coefficient_oscillation
    {Ω : Set E} (hΩ : IsOpen Ω) (A B : EllipticCoeff d Ω)
    {u h : E → ℝ} (hu : IsHomogeneousWeakSolution A u)
    (hh : IsHomogeneousWeakSolution B h)
    (htrace : MemW01p 2 (fun x => h x - u x) Ω)
    (wu : MemW1pWitness 2 u Ω) (wh : MemW1pWitness 2 h Ω)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hosc : ∀ᵐ x ∂volume.restrict Ω, ∀ ξ : E,
      ‖matMulE (A.a x) ξ - matMulE (B.a x) ξ‖ ≤ ε * ‖ξ‖) :
    (∫ x, ‖wh.weakGrad x - wu.weakGrad x‖ ^ (2 : ℝ) ∂volume.restrict Ω) ^
        (1 / (2 : ℝ)) ≤
      (ε / B.lam) *
        (∫ x, ‖wu.weakGrad x‖ ^ (2 : ℝ) ∂volume.restrict Ω) ^ (1 / (2 : ℝ)) := by
  classical
  let wadd : MemW1pWitness 2 (fun x => h x + (-1) * u x) Ω :=
    wh.add (wu.smul (-1))
  let wd : MemW1pWitness 2 (fun x => h x - u x) Ω := {
    memLp := by simpa only [neg_one_mul, sub_eq_add_neg] using wadd.memLp
    weakGrad := wadd.weakGrad
    weakGrad_component_memLp := wadd.weakGrad_component_memLp
    isWeakGrad := by
      intro i
      simpa only [neg_one_mul, sub_eq_add_neg] using wadd.isWeakGrad i }
  let rhs : (E → ℝ) → ℝ := fun φ =>
    if hφ : MemW1p 2 φ Ω then
      bilinFormOfCoeff A wu hφ.someWitness - bilinFormOfCoeff B wu hφ.someWitness
    else 0
  have hrhs (φ : E → ℝ) (hφ : MemH01 φ Ω) (wφ : MemW1pWitness 2 φ Ω) :
      rhs φ = bilinFormOfCoeff A wu wφ - bilinFormOfCoeff B wu wφ := by
    dsimp only [rhs]
    rw [dite_eq_left hφ.memW1p,
      bilinFormOfCoeff_eq_right hΩ A wu _ wφ,
      bilinFormOfCoeff_eq_right hΩ B wu _ wφ]
  have hbound (φ : E → ℝ) (hφ : MemH01 φ Ω) (wφ : MemW1pWitness 2 φ Ω) :
      |rhs φ| ≤ (ε * ‖gradLpOfWitness wu‖) *
        (∫ x, ‖wφ.weakGrad x‖ ^ (2 : ℝ) ∂volume.restrict Ω) ^ (1 / (2 : ℝ)) := by
    rw [hrhs φ hφ wφ, norm_gradLpOfWitness_eq]
    exact bilinForm_sub_coeff_bound A B wu wφ hε hosc
  have hws : bilinFormOfCoeff B wd wd = rhs (fun x => h x - u x) := by
    rw [hrhs _ htrace wd, hu.2 wu _ htrace wd]
    change bilinFormOfCoeff B (wh.add (wu.smul (-1))) wd =
      0 - bilinFormOfCoeff B wu wd
    rw [bilinFormOfCoeff_add_left, bilinFormOfCoeff_smul_left,
      hh.2 wh _ htrace wd]
    ring
  have hstab := weakSolution_stability B htrace wd
    (rhs := rhs) (C_F := ε * ‖gradLpOfWitness wu‖)
    (mul_nonneg hε (norm_nonneg _)) hbound hws
  have hgrad : wd.weakGrad = fun x => wh.weakGrad x - wu.weakGrad x := by
    funext x
    simp only [wd, wadd, MemW1pWitness.add,
      MemW1pWitness.smul, neg_one_smul, sub_eq_add_neg]
  rw [hgrad] at hstab
  simpa only [norm_gradLpOfWitness_eq, div_eq_mul_inv, mul_assoc, mul_comm,
    mul_left_comm] using hstab

end DifferentialGeometry.Analysis

section FrozenExcessSource

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace DifferentialGeometry.Analysis

open DeGiorgi Parabolic.Euclidean

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem frozen_harmonic_physical_gradient_excess
    (K : Matrix (Fin 2) (Fin 2) ℝ) (hK : K.PosDef) (hdet : K.det = 1)
    {c : E} {r R M N : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hLM : ‖(spdSqrtEquiv K hK : E →L[ℝ] E)‖ ≤ M)
    (hLN : ‖((spdSqrtEquiv K hK).symm : E →L[ℝ] E)‖ ≤ N)
    (hrR : r ≤ R / (8 * M * N))
    {v : E → ℝ}
    (hgradLp : MemLp (smoothGradField v) 2 (volume.restrict (Metric.ball c R)))
    (hharm : HarmonicOnNhd (v ∘ spdSqrtEquiv K hK)
      (spdSqrtEquiv K hK ⁻¹' Metric.ball c R)) (p : E) :
    (∫ x in Metric.ball c r, ‖smoothGradField v x - smoothGradField v c‖ ^ 2) ≤
      (4096 * (M * N) ^ 6) * (r / R) ^ 4 *
        ∫ x in Metric.ball c R, ‖smoothGradField v x - p‖ ^ 2 := by
  let L := spdSqrtEquiv K hK
  let g := v ∘ L
  have he := transfer_gradient_integral_bound K hK hdet hR hr hM hN hLM hLN hrR
    hgradLp (smoothGradField v c) p 256 4 (by norm_num) (by
      intro s t hs ht hts hsub
      have hi := ((transformed_gradient_sub_memLp K hK hdet hgradLp p).mono_measure
        (Measure.restrict_mono_set volume (Metric.ball_subset_closedBall.trans hsub))).norm.integrable_sq
      have hi' : IntegrableOn (fun y => ∑ j : Fin 2,
          (fderiv ℝ g y (EuclideanSpace.single j 1) - (L p) j) ^ 2)
          (Metric.ball (L.symm c) s) := by
        simpa only [g, L, norm_smoothGradField_sub_sq] using! hi
      have hh := harmonic_integral_gradient_sub_center_sq_le_radius_ratio_pow_four hs ht hts
        (hharm.mono (Metric.ball_subset_closedBall.trans hsub)) (L p) hi'
      have hcenter : smoothGradField g (L.symm c) = L (smoothGradField v c) := by
        simp only [g, L, smoothGradField_comp_spdSqrt, ContinuousLinearEquiv.apply_symm_apply]
      rw [← hcenter]
      simp only [norm_smoothGradField_sub_sq]
      simpa only [g, L, smoothGradField] using! hh)
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hscale : N ^ 2 * (256 * (N * r / (R / (2 * M))) ^ 4 * M ^ 2) =
      (4096 * (M * N) ^ 6) * (r / R) ^ 4 := by
    field_simp [ne_of_gt hR, ne_of_gt hM0]
    ring
  rwa [hscale] at he

theorem frozen_harmonic_physical_gradient_energy
    (K : Matrix (Fin 2) (Fin 2) ℝ) (hK : K.PosDef) (hdet : K.det = 1)
    {c : E} {r R M N : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hLM : ‖(spdSqrtEquiv K hK : E →L[ℝ] E)‖ ≤ M)
    (hLN : ‖((spdSqrtEquiv K hK).symm : E →L[ℝ] E)‖ ≤ N)
    (hrR : r ≤ R / (8 * M * N))
    {v : E → ℝ}
    (hgradLp : MemLp (smoothGradField v) 2 (volume.restrict (Metric.ball c R)))
    (hharm : HarmonicOnNhd (v ∘ spdSqrtEquiv K hK)
      (spdSqrtEquiv K hK ⁻¹' Metric.ball c R)) :
    (∫ x in Metric.ball c r, ‖smoothGradField v x‖ ^ 2) ≤
      (64 * (M * N) ^ 4) * (r / R) ^ 2 *
        ∫ x in Metric.ball c R, ‖smoothGradField v x‖ ^ 2 := by
  let L := spdSqrtEquiv K hK
  let g := v ∘ L
  have he := transfer_gradient_integral_bound K hK hdet hR hr hM hN hLM hLN hrR
    hgradLp 0 0 16 2 (by norm_num) (by
      intro s t hs ht hts hsub
      have hi := ((transformed_gradient_sub_memLp K hK hdet hgradLp 0).mono_measure
        (Measure.restrict_mono_set volume (Metric.ball_subset_closedBall.trans hsub))).norm.integrable_sq
      have hi' : IntegrableOn (fun y => ∑ j : Fin 2,
          (fderiv ℝ g y (EuclideanSpace.single j 1)) ^ 2)
          (Metric.ball (L.symm c) s) := by
        simpa only [g, L, map_zero, sub_zero, norm_smoothGradField_sq] using! hi
      have hh := harmonic_integral_gradient_sq_le_radius_ratio_sq hs ht (by linarith)
        (hharm.mono (Metric.ball_subset_closedBall.trans hsub)) hi'
      simpa only [g, L, map_zero, sub_zero, norm_smoothGradField_sq] using! hh)
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hscale : N ^ 2 * (16 * (N * r / (R / (2 * M))) ^ 2 * M ^ 2) =
      (64 * (M * N) ^ 4) * (r / R) ^ 2 := by
    field_simp [ne_of_gt hR, ne_of_gt hM0]
    ring
  simpa only [hscale, sub_zero] using he

private theorem frozen_comparison_error_sq
    {Ω : Set E} (hΩ : IsOpen Ω) (A B : EllipticCoeff 2 Ω)
    {u h : E → ℝ} (hu : IsHomogeneousWeakSolution A u)
    (hh : IsHomogeneousWeakSolution B h)
    (htrace : MemW01p 2 (fun x => h x - u x) Ω)
    (wu : MemW1pWitness 2 u Ω) (wh : MemW1pWitness 2 h Ω)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hosc : ∀ᵐ x ∂volume.restrict Ω, ∀ ξ : E,
      ‖matMulE (A.a x) ξ - matMulE (B.a x) ξ‖ ≤ ε * ‖ξ‖) :
    (∫ x in Ω, ‖wh.weakGrad x - wu.weakGrad x‖ ^ 2) ≤
      (ε / B.lam) ^ 2 * ∫ x in Ω, ‖wu.weakGrad x‖ ^ 2 := by
  have hc := weakGrad_l2_sub_le_of_coefficient_oscillation hΩ A B hu hh htrace wu wh hε hosc
  simp only [Real.rpow_ofNat, ← Real.sqrt_eq_rpow] at hc
  have hs := (sq_le_sq₀ (Real.sqrt_nonneg _)
    (mul_nonneg (div_nonneg hε B.lam_nonneg) (Real.sqrt_nonneg _))).2 hc
  have hE : 0 ≤ ∫ x in Ω, ‖wh.weakGrad x - wu.weakGrad x‖ ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hU : 0 ≤ ∫ x in Ω, ‖wu.weakGrad x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  rwa [mul_pow, Real.sq_sqrt hE, Real.sq_sqrt hU] at hs

theorem weakGrad_energy_and_excess_le_of_frozen_replacement
    {c : E} {r R M N : ℝ} (hR : 0 < R) (hr : 0 < r)
    (A B : EllipticCoeff 2 (Metric.ball c R))
    (hB : B.a = fun _ => A.a c) (hAc : (A.a c).PosDef) (hdet : (A.a c).det = 1)
    (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hLM : ‖(spdSqrtEquiv (A.a c) hAc : E →L[ℝ] E)‖ ≤ M)
    (hLN : ‖((spdSqrtEquiv (A.a c) hAc).symm : E →L[ℝ] E)‖ ≤ N)
    (hrR : r ≤ R / (8 * M * N))
    {u h v : E → ℝ} (hu : IsHomogeneousWeakSolution A u)
    (hh : IsHomogeneousWeakSolution B h)
    (htrace : MemW01p 2 (fun x => h x - u x) (Metric.ball c R))
    (wu : MemW1pWitness 2 u (Metric.ball c R))
    (wh : MemW1pWitness 2 h (Metric.ball c R))
    (hgradient : wh.weakGrad =ᵐ[volume.restrict (Metric.ball c R)] smoothGradField v)
    (hharm : HarmonicOnNhd (v ∘ spdSqrtEquiv (A.a c) hAc)
      (spdSqrtEquiv (A.a c) hAc ⁻¹' Metric.ball c R))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hosc : ∀ᵐ x ∂volume.restrict (Metric.ball c R), ∀ ξ : E,
      ‖matMulE (A.a x) ξ - matMulE (A.a c) ξ‖ ≤ ε * ‖ξ‖) :
    (∫ x in Metric.ball c r, ‖wu.weakGrad x‖ ^ 2) ≤
      ((256 * (M * N) ^ 4) * (r / R) ^ 2 +
        (2 + (256 * (M * N) ^ 4) * (r / R) ^ 2) * (ε / B.lam) ^ 2) *
          ∫ x in Metric.ball c R, ‖wu.weakGrad x‖ ^ 2 ∧
    (∫ x in Metric.ball c r,
      ‖wu.weakGrad x - ⨍ y in Metric.ball c r, wu.weakGrad y‖ ^ 2) ≤
      (16384 * (M * N) ^ 6) * (r / R) ^ 4 *
        (∫ x in Metric.ball c R,
          ‖wu.weakGrad x - ⨍ y in Metric.ball c R, wu.weakGrad y‖ ^ 2) +
      (2 + (16384 * (M * N) ^ 6) * (r / R) ^ 4) * (ε / B.lam) ^ 2 *
        ∫ x in Metric.ball c R, ‖wu.weakGrad x‖ ^ 2 := by
  let F := wu.weakGrad
  let G := smoothGradField v
  let E0 := ∫ x in Metric.ball c R, ‖F x‖ ^ 2
  let Err := ∫ x in Metric.ball c R, ‖F x - G x‖ ^ 2
  let p := ⨍ y in Metric.ball c R, F y
  let Ex := ∫ x in Metric.ball c R, ‖F x - p‖ ^ 2
  let CE := (64 * (M * N) ^ 4) * (r / R) ^ 2
  let CX := (4096 * (M * N) ^ 6) * (r / R) ^ 4
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hMN : 1 ≤ M * N := by
    simpa only [one_mul] using mul_le_mul hM hN zero_le_one hM0.le
  have hden : 1 ≤ 8 * M * N := by nlinarith
  have hrle : r ≤ R := by
    have hh' := (le_div_iff₀ (by positivity : 0 < 8 * M * N)).1 hrR
    have hrr := mul_le_mul_of_nonneg_left hden hr.le
    nlinarith
  have hsub : Metric.ball c r ⊆ Metric.ball c R := Metric.ball_subset_ball hrle
  let : IsFiniteMeasure (volume.restrict (Metric.ball c R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Metric.ball c r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hF : MemLp F 2 (volume.restrict (Metric.ball c R)) := wu.weakGrad_memLp
  have hG : MemLp G 2 (volume.restrict (Metric.ball c R)) := wh.weakGrad_memLp.ae_eq hgradient
  have hFr := hF.mono_measure (Measure.restrict_mono_set volume hsub)
  have hGr := hG.mono_measure (Measure.restrict_mono_set volume hsub)
  have hoscB : ∀ᵐ x ∂volume.restrict (Metric.ball c R), ∀ ξ : E,
      ‖matMulE (A.a x) ξ - matMulE (B.a x) ξ‖ ≤ ε * ‖ξ‖ := by
    simpa only [hB] using hosc
  have hErr : Err ≤ (ε / B.lam) ^ 2 * E0 := by
    have heq : Err = ∫ x in Metric.ball c R, ‖wh.weakGrad x - wu.weakGrad x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [hgradient] with x hx
      dsimp only [F, G]
      rw [← hx, norm_sub_rev]
    rw [heq]
    exact frozen_comparison_error_sq Metric.isOpen_ball A B hu hh htrace wu wh hε hoscB
  have hErrr : (∫ x in Metric.ball c r, ‖F x - G x‖ ^ 2) ≤ Err :=
    setIntegral_mono_set (hF.sub hG).norm.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hsub)
  have hreverse (q : E) : (∫ x in Metric.ball c R, ‖G x - q‖ ^ 2) ≤
      2 * Err + 2 * ∫ x in Metric.ball c R, ‖F x - q‖ ^ 2 := by
    have hh' := integral_norm_sub_const_sq_le_two_difference_add hG hF q
    have heq : (∫ x in Metric.ball c R, ‖G x - F x‖ ^ 2) = Err := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by dsimp only [Err]; rw [norm_sub_rev]
    rw [heq] at hh'
    exact hh'
  have hCE : 0 ≤ CE := by positivity
  have hCX : 0 ≤ CX := by positivity
  have henergy := frozen_harmonic_physical_gradient_energy (A.a c) hAc hdet
    hR hr hM hN hLM hLN hrR hG hharm
  have hexcess := frozen_harmonic_physical_gradient_excess (A.a c) hAc hdet
    hR hr hM hN hLM hLN hrR hG hharm p
  constructor
  · have hsplit := integral_norm_sub_const_sq_le_two_difference_add hFr hGr (0 : E)
    have hrev := hreverse (0 : E)
    simp only [sub_zero] at hsplit hrev
    have hm := mul_le_mul_of_nonneg_left hrev (show 0 ≤ 2 * CE by positivity)
    have he := mul_le_mul_of_nonneg_left hErr (show 0 ≤ 2 + 4 * CE by positivity)
    change (∫ x in Metric.ball c r, ‖G x‖ ^ 2) ≤ CE * _ at henergy
    have hgoal : (∫ x in Metric.ball c r, ‖F x‖ ^ 2) ≤
        (4 * CE + (2 + 4 * CE) * (ε / B.lam) ^ 2) * E0 := by
      nlinarith
    have hcoef : 4 * CE = (256 * (M * N) ^ 4) * (r / R) ^ 2 := by
      dsimp only [CE]
      ring
    rw [hcoef] at hgoal
    exact hgoal
  · have hmin := integral_norm_sub_average_sq_le_integral_norm_sub_sq hFr (G c)
    have hsplit := integral_norm_sub_const_sq_le_two_difference_add hFr hGr (G c)
    have hrev := hreverse p
    have hm := mul_le_mul_of_nonneg_left hrev (show 0 ≤ 2 * CX by positivity)
    have he := mul_le_mul_of_nonneg_left hErr (show 0 ≤ 2 + 4 * CX by positivity)
    change (∫ x in Metric.ball c r, ‖G x - G c‖ ^ 2) ≤ CX * _ at hexcess
    have hgoal : (∫ x in Metric.ball c r, ‖F x - ⨍ y in Metric.ball c r, F y‖ ^ 2) ≤
        4 * CX * Ex + (2 + 4 * CX) * (ε / B.lam) ^ 2 * E0 := by
      nlinarith
    have hcoef : 4 * CX = (16384 * (M * N) ^ 6) * (r / R) ^ 4 := by
      dsimp only [CX]
      ring
    rw [hcoef] at hgoal
    exact hgoal

end DifferentialGeometry.Analysis
end
end FrozenExcessSource

section FrozenReplacementSource

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace DifferentialGeometry.Analysis

open DeGiorgi DifferentialGeometry.Analysis.Elliptic DifferentialGeometry.Analysis.Sobolev.Nirenberg.H2Regularity Parabolic.Euclidean

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private theorem exists_constant_smooth_elliptic_form
    (K : Matrix (Fin d) (Fin d) ℝ) (hK : K.PosDef) :
    ∃ S : SmoothEllipticBilinearForm d (univ : Set E), S.a = fun _ => K := by
  obtain ⟨lam, _, hlam, _, hcoer, _⟩ :=
    exists_uniform_matrix_and_inverse_quadratic_lower_bound
      (isCompact_singleton : IsCompact ({(0 : E)} : Set E)) (fun _ : E => K)
      (fun _ _ => continuousOn_const) (fun _ _ => hK)
  let S : SmoothEllipticBilinearForm d (univ : Set E) := {
    a := fun _ => K
    c := fun _ => 0
    symm := fun _ i j => (Matrix.isHermitian_iff_isSymm.mp hK.isHermitian).apply j i
    smooth_a := fun _ _ => contDiff_const
    smooth_c := contDiff_const
    lam := lam
    capLam := lam
    ellipticity_pos := hlam
    ellipticity_le_upper := le_rfl
    coercive := fun _ _ v => hcoer 0 (by simp) v }
  exact ⟨S, rfl⟩

omit [NeZero d] in
private theorem laplacian_comp_spdSqrt
    (K : Matrix (Fin d) (Fin d) ℝ) (hK : K.PosDef) (v : E → ℝ) (x : E) :
    Laplacian.laplacian (v ∘ spdSqrtEquiv K hK) x =
      matrixLap K (fderiv ℝ (fderiv ℝ v) (spdSqrtEquiv K hK x)) := by
  let L := spdSqrtEquiv K hK
  have he := L.iteratedFDerivWithin_comp_right v
    (s := univ) uniqueDiffOn_univ (x := x) (mem_univ _) 2
  simp only [preimage_univ, iteratedFDerivWithin_univ] at he
  change iteratedFDeriv ℝ 2 (v ∘ L) x =
    (iteratedFDeriv ℝ 2 v (L x)).compContinuousLinearMap
      (fun _ => L.toContinuousLinearMap) at he
  calc
    Laplacian.laplacian (v ∘ L) x =
        factorLap L (fderiv ℝ (fderiv ℝ v) (L x)) := by
      rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin d) ℝ)]
      dsimp only
      rw [he]
      simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
        iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rfl
    _ = _ := spd_factorLap K hK _

omit [NeZero d] in
private theorem harmonicOnNhd_comp_spdSqrt_of_hasWeakDiv
    {Ω : Set E} (hΩ : IsOpen Ω)
    (K : Matrix (Fin d) (Fin d) ℝ) (hK : K.PosDef) {v : E → ℝ}
    (hv : ContDiffOn ℝ 2 v Ω)
    (hdiv : HasWeakDiv 0 (fun x => matMulE K (smoothGradField v x)) Ω) :
    HarmonicOnNhd (v ∘ spdSqrtEquiv K hK) (spdSqrtEquiv K hK ⁻¹' Ω) := by
  have hclass := hdiv.sum_fderiv_eq_zero hΩ
    (contDiffOn_matMulE_smoothGradField hΩ (fun _ _ => contDiffOn_const) hv)
  have hmat (x : E) (hx : x ∈ Ω) :
      matrixLap K (fderiv ℝ (fderiv ℝ v) x) = 0 := by
    have hh := hclass x hx
    rw [divergence_matMulE_smoothGradField_eq_scalarEllipticOperator
      (fun _ : E => K) (fun _ _ => differentiableAt_const _)
      (hv.contDiffAt (hΩ.mem_nhds hx))] at hh
    simpa [scalarEllipticOperator, matrixLap, EuclideanSpace.basisFun_apply] using hh
  let L := spdSqrtEquiv K hK
  have hpre : IsOpen (L ⁻¹' Ω) := hΩ.preimage L.continuous
  intro x hx
  refine ⟨(hv.contDiffAt (hΩ.mem_nhds hx)).comp x L.contDiff.contDiffAt, ?_⟩
  filter_upwards [hpre.mem_nhds hx] with y hy
  change Laplacian.laplacian (v ∘ L) y = 0
  rw [laplacian_comp_spdSqrt]
  exact hmat (L y) hy

theorem exists_frozen_harmonic_replacement_with_gradient_comparison
    (hd : 2 ≤ d) {c : E} {R : ℝ}
    (A : EllipticCoeff d (Metric.ball c R)) (hAc : (A.a c).PosDef)
    {u : E → ℝ} (hu : IsHomogeneousWeakSolution A u)
    (wu : MemW1pWitness 2 u (Metric.ball c R))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hosc : ∀ᵐ x ∂volume.restrict (Metric.ball c R), ∀ ξ : E,
      ‖matMulE (A.a x) ξ - matMulE (A.a c) ξ‖ ≤ ε * ‖ξ‖) :
    ∃ (B : EllipticCoeff d (Metric.ball c R)) (h : E → ℝ)
      (wh : MemW1pWitness 2 h (Metric.ball c R)) (v : E → ℝ),
      B.a = (fun _ => A.a c) ∧ IsHomogeneousWeakSolution B h ∧
      MemW01p 2 (fun x => h x - u x) (Metric.ball c R) ∧
      (∫ x, ‖wh.weakGrad x - wu.weakGrad x‖ ^ (2 : ℝ)
        ∂volume.restrict (Metric.ball c R)) ^ (1 / (2 : ℝ)) ≤
        (ε / B.lam) * (∫ x, ‖wu.weakGrad x‖ ^ (2 : ℝ)
          ∂volume.restrict (Metric.ball c R)) ^ (1 / (2 : ℝ)) ∧
      ContDiffOn ℝ ∞ v (Metric.ball c R) ∧
      h =ᵐ[volume.restrict (Metric.ball c R)] v ∧
      wh.weakGrad =ᵐ[volume.restrict (Metric.ball c R)] smoothGradField v ∧
      HasWeakDiv 0 (fun x => matMulE (A.a c) (smoothGradField v x))
        (Metric.ball c R) ∧
      HarmonicOnNhd (v ∘ spdSqrtEquiv (A.a c) hAc)
        (spdSqrtEquiv (A.a c) hAc ⁻¹' Metric.ball c R) := by
  obtain ⟨B, hB⟩ := ellipticCoeff_of_continuous_posDef_on_compact
    Metric.isOpen_ball.measurableSet Metric.ball_subset_closedBall
    (isCompact_closedBall c R) (fun _ : E => A.a c)
    (fun _ _ => measurable_const) (fun _ _ => continuousOn_const) (fun _ _ => hAc)
  obtain ⟨h, hh, htrace⟩ := aHarmonic_replacement_exists hd
    Metric.isOpen_ball Metric.isBounded_ball B hu.1
  let wh := hh.1.someWitness
  have hoscB : ∀ᵐ x ∂volume.restrict (Metric.ball c R), ∀ ξ : E,
      ‖matMulE (A.a x) ξ - matMulE (B.a x) ξ‖ ≤ ε * ‖ξ‖ := by
    simpa only [hB] using hosc
  have hcompare := weakGrad_l2_sub_le_of_coefficient_oscillation
    Metric.isOpen_ball A B hu hh htrace wu wh hε hoscB
  obtain ⟨S, hS⟩ := exists_constant_smooth_elliptic_form (A.a c) hAc
  have hBS : EqOn B.a S.a (Metric.ball c R) := by
    intro x _
    rw [hB, hS]
  have hhsol := isHomogeneousWeakSolution_isSolution hh
  obtain ⟨v, hv, hhv⟩ := hhsol.exists_contDiffOn_ae_eq Metric.isOpen_ball S hBS
  let wv : MemW1pWitness 2 v (Metric.ball c R) := {
    memLp := wh.memLp.ae_eq hhv
    weakGrad := wh.weakGrad
    weakGrad_component_memLp := wh.weakGrad_component_memLp
    isWeakGrad := fun i => (wh.isWeakGrad i).congr_ae hhv EventuallyEq.rfl }
  have hv1 : ContDiffOn ℝ 1 v (Metric.ball c R) := hv.of_le (by norm_cast)
  have hgrad := wv.weakGrad_ae_eq_smoothGradField (by norm_num) Metric.isOpen_ball hv1
  have hdiv := hhsol.hasWeakDiv_smooth_representative Metric.isOpen_ball hv1 hhv
  have hdivK : HasWeakDiv 0 (fun x => matMulE (A.a c) (smoothGradField v x))
      (Metric.ball c R) := by
    simpa only [hB] using hdiv
  exact ⟨B, h, wh, v, hB, hh, htrace, hcompare, hv, hhv, hgrad, hdivK,
    harmonicOnNhd_comp_spdSqrt_of_hasWeakDiv Metric.isOpen_ball (A.a c) hAc
      (hv.of_le (by norm_cast)) hdivK⟩

omit [NeZero d] in
theorem frozen_harmonic_transformed_gradient_excess
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    (K : Matrix (Fin 2) (Fin 2) ℝ) (hK : K.PosDef)
    {v : EuclideanSpace ℝ (Fin 2) → ℝ} (hv : ContDiffOn ℝ 2 v Ω)
    (hdiv : HasWeakDiv 0 (fun x => matMulE K (smoothGradField v x)) Ω)
    {c : EuclideanSpace ℝ (Fin 2)} {r R : ℝ}
    (hR : 0 < R) (hr : 0 ≤ r) (hrR : r ≤ R / 4)
    (hsub : Metric.closedBall c R ⊆ spdSqrtEquiv K hK ⁻¹' Ω)
    (p : EuclideanSpace ℝ (Fin 2)) :
    (∫ x in Metric.ball c r, ∑ j : Fin 2,
      (fderiv ℝ (v ∘ spdSqrtEquiv K hK) x (EuclideanSpace.single j 1) -
        fderiv ℝ (v ∘ spdSqrtEquiv K hK) c (EuclideanSpace.single j 1)) ^ 2) ≤
      256 * (r / R) ^ 4 * ∫ x in Metric.ball c R, ∑ j : Fin 2,
        (fderiv ℝ (v ∘ spdSqrtEquiv K hK) x (EuclideanSpace.single j 1) - p j) ^ 2 := by
  let L := spdSqrtEquiv K hK
  have hpre : IsOpen (L ⁻¹' Ω) := hΩ.preimage L.continuous
  have hvc : ContDiffOn ℝ 2 (v ∘ L) (L ⁻¹' Ω) :=
    hv.comp L.contDiff.contDiffOn (fun _ hx => hx)
  have hD (j : Fin 2) : ContinuousOn
      (fun x => fderiv ℝ (v ∘ L) x (EuclideanSpace.single j 1)) (L ⁻¹' Ω) :=
    (hvc.continuousOn_fderiv_of_isOpen hpre (by norm_num)).clm_apply continuousOn_const
  have hc : ContinuousOn (fun x => ∑ j : Fin 2,
      (fderiv ℝ (v ∘ L) x (EuclideanSpace.single j 1) - p j) ^ 2) (L ⁻¹' Ω) := by
    simpa only [Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply, Pi.pow_apply] using!
      (((hD 0).sub continuousOn_const).pow 2).add
        (((hD 1).sub continuousOn_const).pow 2)
  have hi := ((hc.mono hsub).integrableOn_compact
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2)))) (isCompact_closedBall c R)).mono_set
    Metric.ball_subset_closedBall
  have hharm := harmonicOnNhd_comp_spdSqrt_of_hasWeakDiv hΩ K hK hv hdiv
  exact harmonic_integral_gradient_sub_center_sq_le_radius_ratio_pow_four hR hr hrR
    (hharm.mono (Metric.ball_subset_closedBall.trans hsub)) p hi

end DifferentialGeometry.Analysis
end
end FrozenReplacementSource

section AffineDirichletPerturbationSource

noncomputable section

open MeasureTheory Filter Set
open scoped InnerProductSpace ENNReal

namespace DifferentialGeometry.Analysis

open DeGiorgi

local notation "V" => EuclideanSpace ℝ (Fin 2)

private theorem norm_toLp_two_eq_sqrt_integral
    {μ : Measure V} {f : V → V} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ = Real.sqrt (∫ x, ‖f x‖ ^ (2 : ℕ) ∂μ) := by
  rw [Lp.norm_toLp, toReal_eLpNorm]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow, one_div] using
    (lpNorm_eq_integral_norm_rpow_toReal (μ := μ) (f := f) (p := (2 : ENNReal))
      (by norm_num) (by simp) hf.aestronglyMeasurable)

theorem exists_affine_dirichlet_solution_with_uniform_gradient_error
    (A B : EllipticCoeff 2 (Metric.ball (0 : V) 1))
    (K : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.a = fun _ => K)
    (e : V) (he : ‖e‖ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : ε / B.lam ≤ 1 / 2)
    (hosc : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1), ∀ ξ : V,
      ‖matMulE (A.a x) ξ - matMulE (B.a x) ξ‖ ≤ ε * ‖ξ‖) :
    ∃ (u : V → ℝ) (wu : MemW1pWitness 2 u (Metric.ball (0 : V) 1)),
      IsHomogeneousWeakSolution A u ∧
      MemW01p 2 (fun x => u x - inner ℝ e x) (Metric.ball (0 : V) 1) ∧
      (∫ x in Metric.ball (0 : V) 1, ‖wu.weakGrad x - e‖ ^ (2 : ℕ)) ≤
        4 * (ε / B.lam) ^ 2 * volume.real (Metric.ball (0 : V) 1) ∧
      (∫ x in Metric.ball (0 : V) 1, ‖wu.weakGrad x‖ ^ (2 : ℕ)) ≤
        4 * volume.real (Metric.ball (0 : V) 1) := by
  let μ := volume.restrict (Metric.ball (0 : V) 1)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let ℓ : V → ℝ := fun x => inner ℝ e x
  have hℓderiv (x : V) : fderiv ℝ ℓ x = innerSL ℝ e := (innerSL ℝ e).fderiv
  let wℓ : MemW1pWitness 2 ℓ (Metric.ball (0 : V) 1) :=
    { memLp := by
        apply MemLp.of_bound (innerSL ℝ e).continuous.aestronglyMeasurable 1
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
        have hxnorm : ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
        exact (norm_inner_le_norm e x).trans (by simpa only [he, one_mul] using hxnorm.le)
      weakGrad := fun _ => e
      weakGrad_component_memLp := fun i => memLp_const (e i)
      isWeakGrad := by
        intro i
        have hi := HasWeakPartialDeriv.of_contDiff (Ω := Metric.ball (0 : V) 1)
          (i := i) Metric.isOpen_ball
          (show ContDiff ℝ 1 ℓ from (innerSL ℝ e).contDiff)
        simpa [hℓderiv, innerSL_apply_apply, EuclideanSpace.inner_single_right] using hi }
  have hdiv_const : HasWeakDiv (fun _ : V => (0 : ℝ))
      (fun _ : V => matMulE K e) (Metric.ball (0 : V) 1) := by
    have hd := hasWeakDiv_sum_of_hasWeakPartialDeriv
      (Ω := Metric.ball (0 : V) 1) (F := fun _ : V => matMulE K e)
      (G := fun _ : Fin 2 => fun _ : V => (0 : ℝ))
      (fun i => (integrable_const ((matMulE K e) i)).locallyIntegrable)
      (fun _ => (integrable_const (0 : ℝ)).locallyIntegrable)
      (fun i => by
        simpa using HasWeakPartialDeriv.of_contDiff (i := i) Metric.isOpen_ball
          (contDiff_const : ContDiff ℝ 1 (fun _ : V => (matMulE K e) i)))
    simpa using hd
  have hℓweak : IsHomogeneousWeakSolution B ℓ := by
    refine ⟨wℓ.memW1p, ?_⟩
    intro w φ hφ wφ
    rw [bilinFormOfCoeff_eq_left Metric.isOpen_ball B w wℓ wφ]
    have hd : HasWeakDiv (fun _ : V => -(0 : ℝ))
        (fun x => matMulE (B.a x) (wℓ.weakGrad x)) (Metric.ball (0 : V) 1) := by
      simpa only [hB, wℓ, neg_zero] using hdiv_const
    have hw := (bilinFormOfCoeff_eq_integral_iff_hasWeakDiv Metric.isOpen_ball wℓ
      (memLp_const 0 : MemLp (fun _ : V => (0 : ℝ)) 2 μ)).mpr hd
    simpa only [zero_mul, integral_zero] using hw φ hφ wφ
  obtain ⟨u, hu, htrace⟩ := aHarmonic_replacement_exists (by norm_num)
    Metric.isOpen_ball Metric.isBounded_ball A wℓ.memW1p
  let wu : MemW1pWitness 2 u (Metric.ball (0 : V) 1) := hu.1.someWitness
  have htraceNeg : MemW01p 2 (fun x => ℓ x - u x) (Metric.ball (0 : V) 1) := by
    simpa only [neg_one_mul, neg_sub] using htrace.smul (-1)
  have hcompare := weakGrad_l2_sub_le_of_coefficient_oscillation Metric.isOpen_ball
    A B hu hℓweak htraceNeg wu wℓ hε hosc
  let U := gradLpOfWitness wu
  let E := gradLpOfWitness wℓ
  have hU : ‖U‖ = Real.sqrt (∫ x, ‖wu.weakGrad x‖ ^ (2 : ℕ) ∂μ) :=
    norm_toLp_two_eq_sqrt_integral wu.weakGrad_memLp
  have hE : ‖E‖ = Real.sqrt (volume.real (Metric.ball (0 : V) 1)) := by
    calc
      ‖E‖ = Real.sqrt (∫ x, ‖wℓ.weakGrad x‖ ^ (2 : ℕ) ∂μ) :=
        norm_toLp_two_eq_sqrt_integral wℓ.weakGrad_memLp
      _ = Real.sqrt (volume.real (Metric.ball (0 : V) 1)) := by simp [wℓ, he, μ]
  have hD : ‖E - U‖ =
      Real.sqrt (∫ x, ‖e - wu.weakGrad x‖ ^ (2 : ℕ) ∂μ) := by
    change ‖wℓ.weakGrad_memLp.toLp wℓ.weakGrad -
      wu.weakGrad_memLp.toLp wu.weakGrad‖ = _
    rw [← MemLp.toLp_sub]
    exact norm_toLp_two_eq_sqrt_integral (wℓ.weakGrad_memLp.sub wu.weakGrad_memLp)
  have hDU : ‖E - U‖ ≤ (ε / B.lam) * ‖U‖ := by
    rw [hD, hU]
    simpa only [wℓ, Real.rpow_two, ← Real.sqrt_eq_rpow] using hcompare
  have htriangle : ‖U‖ ≤ ‖E - U‖ + ‖E‖ := by
    calc
      ‖U‖ = ‖(U - E) + E‖ := by rw [sub_add_cancel]
      _ ≤ ‖U - E‖ + ‖E‖ := norm_add_le _ _
      _ = ‖E - U‖ + ‖E‖ := by rw [norm_sub_rev]
  have hhalf := mul_le_mul_of_nonneg_right hsmall (norm_nonneg U)
  have hUbound : ‖U‖ ≤ 2 * ‖E‖ := by linarith only [htriangle, hDU, hhalf]
  have hδ : 0 ≤ ε / B.lam := div_nonneg hε B.hlam.le
  have hDbound : ‖E - U‖ ≤ 2 * (ε / B.lam) * ‖E‖ := by
    calc
      ‖E - U‖ ≤ (ε / B.lam) * ‖U‖ := hDU
      _ ≤ (ε / B.lam) * (2 * ‖E‖) := mul_le_mul_of_nonneg_left hUbound hδ
      _ = _ := by ring
  have hU2 : ‖U‖ ^ 2 = ∫ x, ‖wu.weakGrad x‖ ^ (2 : ℕ) ∂μ := by
    rw [hU, Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)]
  have hE2 : ‖E‖ ^ 2 = volume.real (Metric.ball (0 : V) 1) := by
    rw [hE, Real.sq_sqrt (measureReal_nonneg)]
  have hD2 : ‖E - U‖ ^ 2 = ∫ x, ‖wu.weakGrad x - e‖ ^ (2 : ℕ) ∂μ := by
    rw [hD, Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      congrArg (fun r : ℝ => r ^ (2 : ℕ)) (norm_sub_rev e (wu.weakGrad x)))
  refine ⟨u, wu, hu, htrace, ?_, ?_⟩
  · have hs := (sq_le_sq₀ (norm_nonneg (E - U))
      (mul_nonneg (mul_nonneg (by norm_num) hδ) (norm_nonneg E))).mpr hDbound
    rw [hD2] at hs
    calc
      (∫ x, ‖wu.weakGrad x - e‖ ^ (2 : ℕ) ∂μ) ≤
          (2 * (ε / B.lam) * ‖E‖) ^ 2 := hs
      _ = 4 * (ε / B.lam) ^ 2 * volume.real (Metric.ball (0 : V) 1) := by
        rw [mul_pow, mul_pow, hE2]
        norm_num
  · have hs := (sq_le_sq₀ (norm_nonneg U) (mul_nonneg (by norm_num) (norm_nonneg E))).mpr
      hUbound
    rw [hU2] at hs
    calc
      (∫ x, ‖wu.weakGrad x‖ ^ (2 : ℕ) ∂μ) ≤ (2 * ‖E‖) ^ 2 := hs
      _ = 4 * volume.real (Metric.ball (0 : V) 1) := by rw [mul_pow, hE2]; norm_num

end DifferentialGeometry.Analysis
end
end AffineDirichletPerturbationSource

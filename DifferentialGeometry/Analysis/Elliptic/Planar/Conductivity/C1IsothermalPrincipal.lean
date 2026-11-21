module

public import DifferentialGeometry.Analysis.Elliptic.Planar.Conductivity.C1PrincipalChart
public import DifferentialGeometry.Analysis.Elliptic.Planar.Conductivity.NoncriticalSolution

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped ContDiff

namespace DifferentialGeometry.Analysis

theorem rescale_principal_chart
    (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (e : OpenPartialHomeomorph ℂ ℂ)
    (hzero : (0 : ℂ) ∈ e.source) (hsource : e.source ⊆ ball 0 R)
    (hezero : e 0 = 0)
    (he : ContDiffOn ℝ 1 e e.source) (hei : ContDiffOn ℝ 1 e.symm e.target)
    (hdet : ∀ z ∈ e.source, 0 < (fderiv ℝ e z).det)
    (hprincipal : ∀ z ∈ e.source, ∀ H : ℂ →L[ℝ] ℂ →L[ℝ] ℝ,
      (∑ i : Fin 2, ∑ j : Fin 2, A (ρ • z) i j *
        H (fderiv ℝ e z ((![1, Complex.I] : Fin 2 → ℂ) i))
          (fderiv ℝ e z ((![1, Complex.I] : Fin 2 → ℂ) j))) =
        (fderiv ℝ e z).det * (H 1 1 + H Complex.I Complex.I)) :
    let f : OpenPartialHomeomorph ℂ ℂ :=
      (Homeomorph.smulOfNeZero ρ⁻¹ (inv_ne_zero hρ.ne')).toOpenPartialHomeomorph.trans e
    (∀ z, f z = e (ρ⁻¹ • z)) ∧
      (∀ y, f.symm y = ρ • e.symm y) ∧
      f.source = (fun z : ℂ => ρ⁻¹ • z) ⁻¹' e.source ∧
      f.target = e.target ∧
      0 < ρ * R ∧ (0 : ℂ) ∈ f.source ∧ f.source ⊆ ball 0 (ρ * R) ∧ f 0 = 0 ∧
      ContDiffOn ℝ 1 f f.source ∧ ContDiffOn ℝ 1 f.symm f.target ∧
      (∀ z ∈ f.source, fderiv ℝ f z = ρ⁻¹ • fderiv ℝ e (ρ⁻¹ • z)) ∧
      (∀ z ∈ f.source, (fderiv ℝ f z).det =
        (ρ⁻¹) ^ 2 * (fderiv ℝ e (ρ⁻¹ • z)).det) ∧
      (∀ z ∈ f.source, 0 < (fderiv ℝ f z).det) ∧
      (∀ z ∈ f.source, ∀ H : ℂ →L[ℝ] ℂ →L[ℝ] ℝ,
        (∑ i : Fin 2, ∑ j : Fin 2, A z i j *
          H (fderiv ℝ f z ((![1, Complex.I] : Fin 2 → ℂ) i))
            (fderiv ℝ f z ((![1, Complex.I] : Fin 2 → ℂ) j))) =
          (fderiv ℝ f z).det * (H 1 1 + H Complex.I Complex.I)) := by
  intro f
  have hf_apply (z : ℂ) : f z = e (ρ⁻¹ • z) := rfl
  have hf_symm (y : ℂ) : f.symm y = ρ • e.symm y := by
    change (ρ⁻¹)⁻¹ • e.symm y = ρ • e.symm y
    rw [inv_inv]
  have hfs : f.source = (fun z : ℂ => ρ⁻¹ • z) ⁻¹' e.source := by
    change univ ∩ (fun z : ℂ => ρ⁻¹ • z) ⁻¹' e.source = _
    exact univ_inter _
  have hft : f.target = e.target := by
    change e.target ∩ e.symm ⁻¹' univ = e.target
    rw [preimage_univ, inter_univ]
  have hmap : MapsTo (fun z : ℂ => ρ⁻¹ • z) f.source e.source := by
    intro z hz
    rwa [hfs] at hz
  have hfc : ContDiffOn ℝ 1 f f.source := by
    change ContDiffOn ℝ 1 (fun z => e (ρ⁻¹ • z)) f.source
    have hs : ContDiff ℝ 1 (fun z : ℂ => ρ⁻¹ • z) :=
      (contDiff_id : ContDiff ℝ 1 (fun z : ℂ => z)).const_smul ρ⁻¹
    exact he.comp hs.contDiffOn hmap
  have hfic : ContDiffOn ℝ 1 f.symm f.target := by
    change ContDiffOn ℝ 1 (fun y => (ρ⁻¹)⁻¹ • e.symm y) f.target
    rw [inv_inv, hft]
    exact hei.const_smul ρ
  have hfd (z : ℂ) (hz : z ∈ f.source) :
      fderiv ℝ f z = ρ⁻¹ • fderiv ℝ e (ρ⁻¹ • z) := by
    have hed : DifferentiableAt ℝ e (ρ⁻¹ • z) :=
      (he.contDiffAt (e.open_source.mem_nhds (hmap hz))).differentiableAt one_ne_zero
    have hscale : HasFDerivAt (fun x : ℂ => ρ⁻¹ • x)
        (ρ⁻¹ • ContinuousLinearMap.id ℝ ℂ) z :=
      (hasFDerivAt_id z).const_smul ρ⁻¹
    change fderiv ℝ (fun x => e (ρ⁻¹ • x)) z = _
    have hd : fderiv ℝ (fun x : ℂ => e (ρ⁻¹ • x)) z =
        (fderiv ℝ e (ρ⁻¹ • z)).comp (ρ⁻¹ • ContinuousLinearMap.id ℝ ℂ) :=
      (hed.hasFDerivAt.comp z hscale).fderiv
    rw [hd]
    ext v
    change fderiv ℝ e (ρ⁻¹ • z) (ρ⁻¹ • v) =
      ρ⁻¹ • fderiv ℝ e (ρ⁻¹ • z) v
    exact map_smul _ _ _
  have hfj (z : ℂ) (hz : z ∈ f.source) :
      (fderiv ℝ f z).det = (ρ⁻¹) ^ 2 * (fderiv ℝ e (ρ⁻¹ • z)).det := by
    rw [hfd z hz]
    change LinearMap.det (ρ⁻¹ • (fderiv ℝ e (ρ⁻¹ • z)).toLinearMap) = _
    rw [LinearMap.det_smul, Complex.finrank_real_complex]
  refine ⟨hf_apply, hf_symm, hfs, hft, mul_pos hρ hR, ?_, ?_, ?_,
    hfc, hfic, hfd, hfj, ?_, ?_⟩
  · rw [hfs]
    change ρ⁻¹ • (0 : ℂ) ∈ e.source
    simpa only [smul_zero] using hzero
  · intro z hz
    have hzR : ‖ρ⁻¹ • z‖ < R := by
      simpa only [mem_ball, dist_zero_right] using hsource (hmap hz)
    have hn : ρ * ‖ρ⁻¹ • z‖ = ‖z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ),
        ← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]
    rw [mem_ball, dist_zero_right, ← hn]
    exact mul_lt_mul_of_pos_left hzR hρ
  · rw [hf_apply, smul_zero, hezero]
  · intro z hz
    rw [hfj z hz]
    exact mul_pos (pow_pos (inv_pos.mpr hρ) 2) (hdet _ (hmap hz))
  · intro z hz H
    have hp := hprincipal (ρ⁻¹ • z) (hmap hz) H
    simp only [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul] at hp
    rw [hfj z hz]
    simp only [hfd z hz, smul_apply, map_smul, smul_eq_mul]
    calc
      _ = (ρ⁻¹) ^ 2 *
          (∑ i : Fin 2, ∑ j : Fin 2, A z i j *
            H (fderiv ℝ e (ρ⁻¹ • z) ((![1, Complex.I] : Fin 2 → ℂ) i))
              (fderiv ℝ e (ρ⁻¹ • z) ((![1, Complex.I] : Fin 2 → ℂ) j))) := by
        simp only [Fin.sum_univ_two]
        ring
      _ = (ρ⁻¹) ^ 2 *
          ((fderiv ℝ e (ρ⁻¹ • z)).det * (H 1 1 + H Complex.I Complex.I)) := by rw [hp]
      _ = _ := by ring

end DifferentialGeometry.Analysis

end

end

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped ContDiff

namespace DifferentialGeometry.Analysis

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem exists_c1_isothermal_principal_chart
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∈ Ω)
    (K : ℂ → Matrix (Fin 2) (Fin 2) ℝ)
    (hK : ∀ i j, ContDiffOn ℝ 1 (fun z => K z i j) Ω)
    (hpos : ∀ z ∈ Ω, (K z).PosDef)
    (hdet : ∀ z ∈ Ω, (K z).det = 1) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,
      0 ∈ e.source ∧ e.source ⊆ Ω ∧ e 0 = 0 ∧
      ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target ∧
      (∀ z ∈ e.source, 0 < (fderiv ℝ e z).det) ∧
      ∀ z ∈ e.source, ∀ H : ℂ →L[ℝ] ℂ →L[ℝ] ℝ,
        (∑ i : Fin 2, ∑ j : Fin 2, K z i j *
          H (fderiv ℝ e z ((![1, Complex.I] : Fin 2 → ℂ) i))
            (fderiv ℝ e z ((![1, Complex.I] : Fin 2 → ℂ) j))) =
          (fderiv ℝ e z).det * (H 1 1 + H Complex.I Complex.I) := by
  let L := Complex.orthonormalBasisOneI.repr
  let ΩE : Set V := L.symm ⁻¹' Ω
  let KE : V → Matrix (Fin 2) (Fin 2) ℝ := fun x => K (L.symm x)
  have hΩE : IsOpen ΩE := hΩ.preimage L.symm.continuous
  have h0E : (0 : V) ∈ ΩE := by
    simpa only [ΩE, mem_preimage, map_zero] using h0
  have hKE : ∀ i j, ContDiffOn ℝ 1 (fun x => KE x i j) ΩE := by
    intro i j
    exact (hK i j).comp L.symm.contDiff.contDiffOn (fun x hx => hx)
  obtain ⟨ρ, hρ, hball, v, hv, hdiv, hgrad⟩ :=
    exists_noncritical_rescaled_c1_weak_conductivity_solution hΩE h0E KE hKE
      (fun x hx => hpos _ hx) (fun x hx => hdet _ hx)
  have hR : (0 : ℝ) < 1 / 8 := by norm_num
  have hinside {z : ℂ} (hz : z ∈ ball 0 (1 / 8 : ℝ)) : ρ • z ∈ Ω := by
    have hn : ‖z‖ ≤ 1 := by
      have hh := Metric.mem_ball.mp hz
      rw [dist_zero_right] at hh
      linarith
    have hh : L (ρ • z) ∈ closedBall (0 : V) ρ := by
      rw [mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map,
        norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hn hρ.le
    have hm := hball hh
    simpa only [ΩE, mem_preimage, LinearIsometryEquiv.symm_apply_apply] using hm
  have hscaled : ∀ i j, ContinuousOn (fun z => K (ρ • z) i j)
      (ball 0 (1 / 8 : ℝ)) := by
    intro i j
    exact (hK i j).continuousOn.comp (continuous_id.const_smul ρ).continuousOn
      (fun z hz => hinside hz)
  have hdiv' : DeGiorgi.HasWeakDiv 0
      (fun x => DeGiorgi.matMulE
        (K (ρ • Complex.orthonormalBasisOneI.repr.symm x))
        (DeGiorgi.smoothGradField v x)) (ball 0 (1 / 8 : ℝ)) := by
    simpa only [KE, L, map_smul] using hdiv
  obtain ⟨e, he0, heR, hezero, he, hei, hedet, heprincipal⟩ :=
    exists_c1_principal_chart_of_noncritical_weak_conductivity_solution hR
      (fun z => K (ρ • z)) hscaled (fun z hz => hpos _ (hinside hz))
      (fun z hz => hdet _ (hinside hz)) v hv hdiv' hgrad
  let f : OpenPartialHomeomorph ℂ ℂ :=
    (Homeomorph.smulOfNeZero ρ⁻¹ (inv_ne_zero hρ.ne')).toOpenPartialHomeomorph.trans e
  obtain ⟨_, _, hfs, _, _, hf0, _, hfzero, hf, hfi, _, _, hfdet, hfprincipal⟩ :=
    rescale_principal_chart K hρ hR e he0 heR hezero he hei hedet heprincipal
  refine ⟨f, hf0, ?_, hfzero, hf, hfi, hfdet, hfprincipal⟩
  intro z hz
  have hh : ρ⁻¹ • z ∈ e.source := by
    change z ∈ f.source at hz
    rw [hfs] at hz
    exact hz
  have hm := hinside (heR hh)
  simpa only [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul] using hm

end DifferentialGeometry.Analysis

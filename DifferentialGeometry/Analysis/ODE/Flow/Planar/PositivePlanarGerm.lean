module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import DifferentialGeometry.Analysis.LinearAlgebra.PositivePlanarLinearMap
public import DifferentialGeometry.Analysis.ODE.Flow.Planar.CompactFlowGerm
public import DifferentialGeometry.Analysis.ODE.Flow.Planar.IdentityTangentGerm

@[expose] public section

noncomputable section
open Set Metric Filter Topology
open scoped ContDiff Manifold

namespace DifferentialGeometry.Analysis

theorem exists_compact_isotopy_realizing_complex_mul
    (a : ℂ) (ha : a ≠ 0) (r : ℝ) (hr : 0 < r) :
    ∃ D : ℝ → Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞,
      ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ D q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ (D q.1).symm q.2) ∧
      D 0 = Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞ ∧
      (D 1 : ℂ → ℂ) =ᶠ[𝓝 0] (fun z ↦ a * z) ∧
      ∀ p z, z ∉ closedBall 0 (2 * r) → D p z = z ∧ (D p).symm z = z := by
  let v : ℂ → ℂ := fun z ↦ Complex.log a * z
  let Γ : ℂ × ℝ → ℂ := fun q ↦ Complex.exp ((q.2 : ℂ) * Complex.log a) * q.1
  have hv : ContDiff ℝ ∞ v := contDiff_const.mul contDiff_id
  have hΓ : Continuous Γ := by fun_prop
  have hzero (z : ℂ) : Γ (z, 0) = z := by simp [Γ]
  have hfixed (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) : Γ (0, t) = 0 := by simp [Γ]
  have hderiv (z : ℂ) (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s ↦ Γ (z, s)) (v (Γ (z, t))) t := by
    have hd := ((((hasDerivAt_id (t : ℂ)).mul_const (Complex.log a)).cexp).mul_const z).comp_ofReal
    convert hd using 1 <;> first | rfl | dsimp [Γ, v]; ring
  obtain ⟨D, hD, hDi, hD0, hgerm, hfix⟩ :=
    exists_compact_isotopy_realizing_flow_germ hv Γ hΓ hzero hfixed hderiv r hr
  refine ⟨D, hD, hDi, hD0, ?_, hfix⟩
  simpa only [Γ, Complex.ofReal_one, one_mul, Complex.exp_log ha] using hgerm

theorem exists_compact_isotopy_realizing_shear
    (s r : ℝ) (hr : 0 < r) :
    ∃ D : ℝ → Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞,
      ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ D q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ (D q.1).symm q.2) ∧
      D 0 = Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞ ∧
      (D 1 : ℂ → ℂ) =ᶠ[𝓝 0] (fun z ↦ z + (s * z.im : ℝ)) ∧
      ∀ p z, z ∉ closedBall 0 (2 * r) → D p z = z ∧ (D p).symm z = z := by
  let v : ℂ → ℂ := fun z ↦ (s * z.im : ℝ)
  let Γ : ℂ × ℝ → ℂ := fun q ↦ q.1 + ((q.2 * s) * q.1.im : ℝ)
  have hv : ContDiff ℝ ∞ v :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Complex.imCLM.contDiff)
  have hΓ : Continuous Γ := by fun_prop
  have hzero (z : ℂ) : Γ (z, 0) = z := by simp [Γ]
  have hfixed (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) : Γ (0, t) = 0 := by simp [Γ]
  have hderiv (z : ℂ) (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun u ↦ Γ (z, u)) (v (Γ (z, t))) t := by
    have hd := ((((hasDerivAt_id t).mul_const s).mul_const z.im).ofReal_comp).const_add z
    convert hd using 1 <;> first | rfl | simp [v, Γ]
  obtain ⟨D, hD, hDi, hD0, hgerm, hfix⟩ :=
    exists_compact_isotopy_realizing_flow_germ hv Γ hΓ hzero hfixed hderiv r hr
  refine ⟨D, hD, hDi, hD0, ?_, hfix⟩
  simpa only [Γ, one_mul] using hgerm

theorem exists_compact_isotopy_realizing_vertical_scale
    (b : ℝ) (hb : 0 < b) (r : ℝ) (hr : 0 < r) :
    ∃ D : ℝ → Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞,
      ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ D q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ (D q.1).symm q.2) ∧
      D 0 = Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞ ∧
      (D 1 : ℂ → ℂ) =ᶠ[𝓝 0] (fun z ↦ (z.re : ℂ) + (b * z.im) • Complex.I) ∧
      ∀ p z, z ∉ closedBall 0 (2 * r) → D p z = z ∧ (D p).symm z = z := by
  let v : ℂ → ℂ := fun z ↦ (Real.log b * z.im) • Complex.I
  let Γ : ℂ × ℝ → ℂ := fun q ↦ (q.1.re : ℂ) +
    (Real.exp (q.2 * Real.log b) * q.1.im) • Complex.I
  have hv : ContDiff ℝ ∞ v :=
    (contDiff_const.mul Complex.imCLM.contDiff).smul contDiff_const
  have hΓ : Continuous Γ := by fun_prop
  have hzero (z : ℂ) : Γ (z, 0) = z := by
    apply Complex.ext <;> simp [Γ]
  have hfixed (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) : Γ (0, t) = 0 := by simp [Γ]
  have hderiv (z : ℂ) (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun u ↦ Γ (z, u)) (v (Γ (z, t))) t := by
    have hd := (((((hasDerivAt_id t).mul_const (Real.log b)).exp).mul_const z.im).smul_const
      Complex.I).const_add (z.re : ℂ)
    convert hd using 1 <;> first | rfl | simp only [v, Γ, Complex.add_im, Complex.ofReal_im,
      Complex.smul_im, Complex.I_im, smul_eq_mul, mul_one, zero_add, id_eq]; congr 1; ring
  obtain ⟨D, hD, hDi, hD0, hgerm, hfix⟩ :=
    exists_compact_isotopy_realizing_flow_germ hv Γ hΓ hzero hfixed hderiv r hr
  refine ⟨D, hD, hDi, hD0, ?_, hfix⟩
  simpa only [Γ, one_mul, Real.exp_log hb] using hgerm

theorem exists_compact_isotopy_realizing_positive_linear_map
    (A : ℂ →ₗ[ℝ] ℂ) (hA : 0 < A.det) (r : ℝ) (hr : 0 < r) :
    ∃ D : ℝ → Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞,
      ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ D q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ (D q.1).symm q.2) ∧
      D 0 = Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞ ∧
      (D 1 : ℂ → ℂ) =ᶠ[𝓝 0] A ∧
      ∀ p z, z ∉ closedBall 0 (2 * r) → D p z = z ∧ (D p).symm z = z := by
  obtain ⟨a, ha, s, b, hb, hfactor⟩ := exists_positive_triangular_decomposition A hA
  obtain ⟨S, hS, hSi, hS0, hSg, hSfix⟩ := exists_compact_isotopy_realizing_shear s r hr
  obtain ⟨V, hV, hVi, hV0, hVg, hVfix⟩ :=
    exists_compact_isotopy_realizing_vertical_scale b hb r hr
  obtain ⟨M, hM, hMi, hM0, hMg, hMfix⟩ := exists_compact_isotopy_realizing_complex_mul a ha r hr
  let D (p : ℝ) := ((S p).trans (V p)).trans (M p)
  have hD : ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ D q.1 q.2) :=
    hM.comp (contDiff_fst.prodMk (hV.comp (contDiff_fst.prodMk hS)))
  have hDi : ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ (D q.1).symm q.2) :=
    hSi.comp (contDiff_fst.prodMk (hVi.comp (contDiff_fst.prodMk hMi)))
  have hSzero : S 1 0 = 0 := by simpa using hSg.eq_of_nhds
  have hVzero : V 1 0 = 0 := by simpa using hVg.eq_of_nhds
  have htS : Tendsto (S 1) (𝓝 0) (𝓝 0) := by
    simpa only [hSzero] using (S 1).continuous.tendsto 0
  have htV : Tendsto (V 1) (𝓝 0) (𝓝 0) := by
    simpa only [hVzero] using (V 1).continuous.tendsto 0
  have htVS : Tendsto (fun z ↦ V 1 (S 1 z)) (𝓝 0) (𝓝 0) := htV.comp htS
  refine ⟨D, hD, hDi, ?_, ?_, ?_⟩
  · apply Diffeomorph.ext
    intro z
    change M 0 (V 0 (S 0 z)) = z
    rw [hM0, hV0, hS0]
    rfl
  · filter_upwards [hSg, hVg.comp_tendsto htS, hMg.comp_tendsto htVS] with z hs hv hm
    change S 1 z = z + (s * z.im : ℝ) at hs
    change V 1 (S 1 z) = ((S 1 z).re : ℂ) + (b * (S 1 z).im) • Complex.I at hv
    change M 1 (V 1 (S 1 z)) = a * V 1 (S 1 z) at hm
    change M 1 (V 1 (S 1 z)) = A z
    rw [hm, hv, hs]
    exact (hfactor z).symm
  · intro p z hz
    constructor
    · change M p (V p (S p z)) = z
      rw [(hSfix p z hz).1, (hVfix p z hz).1, (hMfix p z hz).1]
    · change (S p).symm ((V p).symm ((M p).symm z)) = z
      rw [(hMfix p z hz).2, (hVfix p z hz).2, (hSfix p z hz).2]

theorem exists_compact_isotopy_realizing_positive_planar_germ
    {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (h0U : (0 : ℂ) ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hf0 : f 0 = 0)
    (A : ℂ →L[ℝ] ℂ) (hdf0 : HasFDerivAt f A 0) (hA : 0 < A.toLinearMap.det)
    (r : ℝ) (hr : 0 < r) :
    ∃ D : ℝ → Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞,
      ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ D q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ (D q.1).symm q.2) ∧
      D 0 = Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞ ∧
      (D 1 : ℂ → ℂ) =ᶠ[𝓝 0] f ∧
      ∀ p z, z ∉ closedBall 0 (2 * r) → D p z = z ∧ (D p).symm z = z := by
  obtain ⟨L, hL, hLi, hL0, hLg, hLfix⟩ :=
    exists_compact_isotopy_realizing_positive_linear_map A.toLinearMap hA r hr
  have hLzero : L 1 0 = 0 := by simpa using hLg.eq_of_nhds
  have hLizero : (L 1).symm 0 = 0 := by
    simpa only [hLzero] using (L 1).symm_apply_apply (0 : ℂ)
  let R : ℂ → ℂ := fun z ↦ f ((L 1).symm z)
  let V : Set ℂ := (L 1).symm ⁻¹' U ∩ ball 0 r
  have hV : IsOpen V := (hU.preimage (L 1).symm.continuous).inter isOpen_ball
  have h0V : (0 : ℂ) ∈ V := ⟨by simpa only [mem_preimage, hLizero] using h0U, mem_ball_self hr⟩
  have hR : ContDiffOn ℝ ∞ R V := hf.comp (L 1).symm.contMDiff.contDiff.contDiffOn
    (fun _ hz ↦ hz.1)
  have hRzero : R 0 = 0 := by simp only [R, hLizero, hf0]
  let B := fderiv ℝ (L 1).symm 0
  have hB : HasFDerivAt (L 1).symm B 0 :=
    ((L 1).symm.contMDiff.contDiff.differentiable (by simp) 0).hasFDerivAt
  have hLA : HasFDerivAt (L 1) A 0 := A.hasFDerivAt.congr_of_eventuallyEq hLg
  have hLA' : HasFDerivAt (L 1) A ((L 1).symm 0) := by simpa only [hLizero] using hLA
  have hAB : A.comp B = ContinuousLinearMap.id ℝ ℂ := by
    have hc := hLA'.comp 0 hB
    have he : (L 1) ∘ (L 1).symm = id := funext (L 1).apply_symm_apply
    rw [he] at hc
    exact hc.unique (hasFDerivAt_id 0)
  have hdR : HasFDerivAt R (ContinuousLinearMap.id ℝ ℂ) 0 := by
    have hdf' : HasFDerivAt f A ((L 1).symm 0) := by simpa only [hLizero] using hdf0
    have hh := hdf'.comp 0 hB
    rw [hAB] at hh
    exact hh
  obtain ⟨C, hC, hCi, hC0, hCg, _, K, _, hKV, hCfix⟩ :=
    exists_compact_isotopy_realizing_identity_tangent_germ hV h0V hR hRzero hdR
  let D (p : ℝ) := (L p).trans (C p)
  have hD : ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ D q.1 q.2) :=
    hC.comp (contDiff_fst.prodMk hL)
  have hDi : ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ (D q.1).symm q.2) :=
    hLi.comp (contDiff_fst.prodMk hCi)
  have htL : Tendsto (L 1) (𝓝 0) (𝓝 0) := by
    simpa only [hLzero] using (L 1).continuous.tendsto 0
  refine ⟨D, hD, hDi, ?_, ?_, ?_⟩
  · apply Diffeomorph.ext
    intro z
    change C 0 (L 0 z) = z
    rw [hC0, hL0]
    rfl
  · filter_upwards [hCg.comp_tendsto htL] with z hz
    change C 1 (L 1 z) = f ((L 1).symm (L 1 z)) at hz
    change C 1 (L 1 z) = f z
    simpa only [(L 1).symm_apply_apply] using hz
  · intro p z hz
    have hzK : z ∉ K := by
      intro hk
      have hzr : ‖z‖ < r := by simpa only [mem_ball, dist_zero_right] using (hKV hk).2
      exact hz (mem_closedBall_zero_iff.mpr (by linarith))
    constructor
    · change C p (L p z) = z
      rw [(hLfix p z hz).1, (hCfix p z hzK).1]
    · change (L p).symm ((C p).symm z) = z
      rw [(hCfix p z hzK).2, (hLfix p z hz).2]

end DifferentialGeometry.Analysis

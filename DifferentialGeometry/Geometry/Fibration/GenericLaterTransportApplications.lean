module

public import DifferentialGeometry.Geometry.Fibration.GenericLaterTransport
public import DifferentialGeometry.Geometry.Fibration.GenericMarkedPatchChartApplications
public import DifferentialGeometry.Geometry.Metric.UniformCutoffConsumer

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped ContDiff

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Analysis DifferentialGeometry.MetricGeometry

theorem adjustmentMap_cfsUniformAxisCutoff_starProjection_injOn_contDiffAt {H E : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E] {M ι : Type*}
    {I : Type*} [Fintype I] {Es : I → Type*} [∀ i, NormedAddCommGroup (Es i)]
    [∀ i, InnerProductSpace ℝ (Es i)] (Q₂ Q₃ : Submodule ℝ H) [Q₂.HasOrthogonalProjection]
    [Q₃.HasOrthogonalProjection] (h32 : Q₃ ≤ Q₂) {P₃ : H → H} (hP₃ : ∀ z, P₃ z ∈ Q₃)
    (χ : ℝ → ℝ) (ℓs : ℝ) (Rs : I → ℝ) (us : ∀ i, H →L[ℝ] Es i) (vs : I → H →L[ℝ] ℝ)
    (hus : ∀ i z, us i (Q₂.starProjection z) = us i z)
    (hvs : ∀ i z, vs i (Q₂.starProjection z) = vs i z) (g₂ : M → H)
    (Z : Set H) (u : ι → H →L[ℝ] E) (v : ι → H →L[ℝ] ℝ) (R ℓ : ι → ℝ)
    (hu : ∀ i, ∀ q ∈ Q₃, u i q = 0) (hv : ∀ i, ∀ q ∈ Q₃, v i q = 0)
    (hinj : ∀ i, InjOn (u i) (markedPatch Z (u i) (v i) (R i) (ℓ i))) :
    (∀ p, Q₂.starProjection (adjustmentMap Q₃ P₃ (cfsUniformAxisCutoff χ ℓs Rs us vs) (g₂ p)) =
      adjustmentMap Q₃ P₃ (cfsUniformAxisCutoff χ ℓs Rs us vs) (Q₂.starProjection (g₂ p))) ∧
    InjOn (adjustmentMap Q₃ P₃ (cfsUniformAxisCutoff χ ℓs Rs us vs))
      (⋃ k, markedPatch Z (u k) (v k) (R k) (ℓ k)) ∧
    ∀ y, ContDiffAt ℝ ∞ (adjustmentMap Q₃ P₃ (cfsUniformAxisCutoff χ ℓs Rs us vs)) y →
      ContDiffAt ℝ ∞ (adjustmentMap Q₃ P₃ (cfsUniformAxisCutoff χ ℓs Rs us vs))
        (Q₂.starProjection y) := by
  have hψ : ∀ z, cfsUniformAxisCutoff χ ℓs Rs us vs (Q₂.starProjection z) =
      cfsUniformAxisCutoff χ ℓs Rs us vs z := fun z =>
    congrFun (DifferentialGeometry.MetricGeometry.cfsUniformAxisCutoff_comp_of_factor χ ℓs Rs us vs
      Q₂.starProjection hus hvs) z
  obtain ⟨h1, h2, -, -, -⟩ := stage_two Q₂ Q₃ h32 hP₃ hψ g₂ univ Z u v R ℓ hu hv hinj
  exact ⟨h1, h2, fun y hy => contDiffAt_adjustmentMap_starProjection Q₂ Q₃ h32 P₃ hψ hy⟩

abbrev imaginaryAxis : Set ℂ := {z : ℂ | z.re = 0}

theorem injOn_im_markedPatch_imaginaryAxis (R ℓ : ℝ) :
    InjOn Complex.imCLM (markedPatch imaginaryAxis Complex.imCLM Complex.imCLM R ℓ) := by
  intro z₁ h₁ z₂ h₂ h
  have hre₁ : z₁.re = 0 := h₁.1
  have hre₂ : z₂.re = 0 := h₂.1
  have him : z₁.im = z₂.im := h
  exact Complex.ext (hre₁.trans hre₂.symm) him

theorem imCLM_eq_zero_of_mem_realAxis : ∀ q ∈ realAxis, Complex.imCLM q = 0 := fun _ hq =>
  im_eq_zero_of_mem_realAxis hq

theorem adjustmentMap_injOn_and_fiber_eq_imaginaryAxis :
    InjOn (adjustmentMap realAxis (fun _ => 0) (fun _ => 1))
      (⋃ _k : Unit, markedPatch imaginaryAxis Complex.imCLM Complex.imCLM 1 1) ∧
    ∀ w₀ ∈ ⋃ _k : Unit, markedPatch imaginaryAxis Complex.imCLM Complex.imCLM 1 1,
      {p : ℂ | p ∈ univ ∩ (fun q => (⊤ : Submodule ℝ ℂ).starProjection (id q)) ⁻¹'
          (⋃ _k : Unit, markedPatch imaginaryAxis Complex.imCLM Complex.imCLM 1 1) ∧
        (⊤ : Submodule ℝ ℂ).starProjection
            (adjustmentMap realAxis (fun _ => 0) (fun _ => 1) (id p)) =
          adjustmentMap realAxis (fun _ => 0) (fun _ => 1) w₀} =
      {p : ℂ | p ∈ univ ∩ (fun q => (⊤ : Submodule ℝ ℂ).starProjection (id q)) ⁻¹'
          (⋃ _k : Unit, markedPatch imaginaryAxis Complex.imCLM Complex.imCLM 1 1) ∧
        (⊤ : Submodule ℝ ℂ).starProjection (id p) = w₀} := by
  have hψ : ∀ z, (fun _ : ℂ => (1 : ℝ)) ((⊤ : Submodule ℝ ℂ).starProjection z) =
      (fun _ : ℂ => (1 : ℝ)) z := fun _ => rfl
  obtain ⟨-, h2, -, h4, -⟩ := stage_two (⊤ : Submodule ℝ ℂ) realAxis le_top
    (P₃ := fun _ => 0) (ψ₃ := fun _ => 1) (fun _ => realAxis.zero_mem) hψ id univ imaginaryAxis
    (fun _ : Unit => Complex.imCLM) (fun _ : Unit => Complex.imCLM) (fun _ => 1) (fun _ => 1)
    (fun _ => imCLM_eq_zero_of_mem_realAxis) (fun _ => imCLM_eq_zero_of_mem_realAxis)
    (fun _ => injOn_im_markedPatch_imaginaryAxis 1 1)
  exact ⟨h2, h4⟩

theorem adjustmentMap_comp_injOn_and_im_eq_imaginaryAxis :
    InjOn (fun w => adjustmentMap (⊥ : Submodule ℝ ℂ) (fun _ => 0) (fun _ => 1)
        (adjustmentMap realAxis (fun _ => 0) (fun _ => 1) w))
      (⋃ _k : Unit, markedPatch imaginaryAxis Complex.imCLM Complex.imCLM 1 1) ∧
    ∀ p : ℂ, Complex.imCLM (adjustmentMap (⊥ : Submodule ℝ ℂ) (fun _ => 0) (fun _ => 1)
        (adjustmentMap realAxis (fun _ => 0) (fun _ => 1) (id p))) = Complex.imCLM (id p) := by
  obtain ⟨h1, -, -, h4⟩ := stage_one realAxis (⊥ : Submodule ℝ ℂ) bot_le
    (P₂ := fun _ => 0) (P₃ := fun _ => 0) (fun _ => realAxis.zero_mem)
    (fun _ => (⊥ : Submodule ℝ ℂ).zero_mem) (fun _ => 1) (fun _ => 1) id univ imaginaryAxis
    (fun _ : Unit => Complex.imCLM) (fun _ : Unit => Complex.imCLM) (fun _ => 1) (fun _ => 1)
    (fun _ => imCLM_eq_zero_of_mem_realAxis) (fun _ => imCLM_eq_zero_of_mem_realAxis)
    (fun _ => injOn_im_markedPatch_imaginaryAxis 1 1)
  exact ⟨h1, fun p => h4 () p⟩

theorem imaginary_unit_mem_markedPatch_imaginaryAxis :
    Complex.I ∈ markedPatch imaginaryAxis Complex.imCLM Complex.imCLM 1 1 :=
  mem_markedPatch_of_full_marker (M := ℂ) imaginaryAxis Complex.imCLM
    Complex.imCLM_norm.le Complex.imCLM Complex.imCLM_norm.le id id (fun z => z.im) (fun _ => 1)
    (c := 0) one_pos le_rfl (by simp) (by simp) (by simp) (by norm_num) (by simp) (by norm_num)
    (by norm_num) (by norm_num)

end DifferentialGeometry.Geometry.Collapse

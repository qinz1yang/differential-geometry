module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import DifferentialGeometry.Analysis.InnerProductSpace.RetainedCoordinateInverse

@[expose] public section

noncomputable section
open Set
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_localInverse_of_hasFDerivAt_equiv_of_ne_zero
    {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {U : Set E} {x₀ : E} {A : E ≃L[𝕜] F} {n : ℕ∞ω}
    (hn : n ≠ 0) (hf : ContDiffOn 𝕜 n f U) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hdf : HasFDerivAt f (A : E →L[𝕜] F) x₀) :
    ∃ e : OpenPartialHomeomorph E F,
      x₀ ∈ e.source ∧ e.source ⊆ U ∧
      ContDiffOn 𝕜 n e e.source ∧ ContDiffOn 𝕜 n e.symm e.target ∧
      (∀ x, e x = f x) := by
  have hf₀ := hf.contDiffAt (hU.mem_nhds hx₀)
  have hinv : {x | ∃ D : E ≃L[𝕜] F, (D : E →L[𝕜] F) = fderiv 𝕜 f x} ∈ 𝓝 x₀ := by
    have hset : Set.range (fun D : E ≃L[𝕜] F ↦ (D : E →L[𝕜] F)) ∈
        𝓝 (fderiv 𝕜 f x₀) := by
      rw [hdf.fderiv]
      exact A.nhds
    exact (hf₀.continuousAt_fderiv hn).preimage_mem_nhds hset
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.mp (Filter.inter_mem hinv (hU.mem_nhds hx₀))
  let e₀ := hf₀.toOpenPartialHomeomorph f hdf hn
  let e := e₀.restrOpen V hVo
  have hsourceU : e.source ⊆ U := fun x hx ↦ (hV hx.2).2
  refine ⟨e, ⟨hf₀.mem_toOpenPartialHomeomorph_source hdf hn, hxV⟩,
    hsourceU, hf.mono hsourceU, ?_, fun _ ↦ rfl⟩
  intro y hy
  have hx := e.map_target hy
  obtain ⟨D, hD⟩ := (hV hx.2).1
  have hfe : ContDiffAt 𝕜 n e (e.symm y) :=
    hf.contDiffAt (hU.mem_nhds (hsourceU hx))
  have hde : HasFDerivAt e (D : E →L[𝕜] F) (e.symm y) := by
    rw [hD]
    exact (hfe.differentiableAt hn).hasFDerivAt
  exact (e.contDiffAt_symm hy hde hfe).contDiffWithinAt

theorem exists_localInverse_of_hasFDerivAt_equiv
    {f : E → F} {U : Set E} {x₀ : E} {A : E ≃L[ℝ] F}
    (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hdf : HasFDerivAt f (A : E →L[ℝ] F) x₀) :
    ∃ e : OpenPartialHomeomorph E F,
      x₀ ∈ e.source ∧ e.source ⊆ U ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ x, e x = f x) :=
  exists_localInverse_of_hasFDerivAt_equiv_of_ne_zero (𝕜 := ℝ) (n := ∞) (by simp) hf hU hx₀ hdf

theorem real_line_coordinate_inverse (R : ℝ) :
    IsOpen (Subtype.val '' Metric.ball (0 : (⊤ : Submodule ℝ ℝ)) R) ∧
      ∃ σ : ℝ → (⊤ : Submodule ℝ ℝ),
        InvOn σ (fun t : (⊤ : Submodule ℝ ℝ) => t.val) (Metric.ball 0 R)
          (Subtype.val '' Metric.ball (0 : (⊤ : Submodule ℝ ℝ)) R) ∧
        ContDiffOn ℝ ∞ σ (Subtype.val '' Metric.ball (0 : (⊤ : Submodule ℝ ℝ)) R) := by
  simpa only [ContinuousLinearMap.id_apply, add_zero, zero_add] using
    exists_smooth_inverse_retained_coordinate_graph (⊤ : Submodule ℝ ℝ)
      (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.norm_id_le)
      (m := 1) (a := 0) (fun v hv => by simp) (by norm_num) (by simp)
      (fun _t => (0 : ℝ)) contDiffOn_const (fun t _ht => by
        have hd : fderiv ℝ (fun _t : (⊤ : Submodule ℝ ℝ) => (0 : ℝ)) t = 0 :=
          (hasFDerivAt_const (0 : ℝ) t).fderiv
        rw [hd]
        change ‖(0 : (⊤ : Submodule ℝ ℝ) →L[ℝ] ℝ)‖ ≤ (0 : ℝ)
        exact le_of_eq ContinuousLinearMap.opNorm_zero) (0 : ℝ)

end DifferentialGeometry.Analysis

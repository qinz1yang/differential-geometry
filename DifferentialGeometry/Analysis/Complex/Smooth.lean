module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs

@[expose] public section

set_option autoImplicit false
noncomputable section

open Complex Set Function Filter Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis

variable {E E' H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']

theorem contMDiff_of_intertwines_complexStructures (I : ModelWithCorners ℝ E H)
    (J : ModelWithCorners ℝ E' H') (e : H ≃ₜ H') (L : E ≃L[ℝ] E')
    (h : ∀ x, J (e x) = L (I x)) : ContMDiff I J ∞ e := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨e.continuous.continuousAt, ?_⟩
  change ContDiffWithinAt ℝ ∞ (J ∘ e ∘ I.symm) (range I) (I x)
  apply L.contDiff.contDiffAt.contDiffWithinAt.congr_of_mem
    (fun v hv => ?_) (mem_range_self x)
  change J (e (I.symm v)) = L v
  rw [h, I.right_inv hv]

theorem contDiff_complex_mk {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun q => (⟨f q, g q⟩ : ℂ)) := by
  have h : (fun q => (⟨f q, g q⟩ : ℂ)) =
      fun q => ((f q : ℝ) : ℂ) + ((g q : ℝ) : ℂ) * Complex.I := by
    funext q
    apply Complex.ext <;> simp
  rw [h]
  exact (Complex.ofRealCLM.contDiff.comp hf).add
    ((Complex.ofRealCLM.contDiff.comp hg).mul contDiff_const)

end DifferentialGeometry.Analysis

module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.Calculus

open Set Function

theorem contDiffOn_partialFDeriv_of_succ
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → E → F} {k : ℕ∞} {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ (k + 1) (Function.uncurry f) Ω) :
    ContDiffOn ℝ k (fun p : ℝ × E => fderiv ℝ (f p.1) p.2) Ω := by
  have hfd : ContDiffOn ℝ k (fderiv ℝ (Function.uncurry f)) Ω :=
    hf.fderiv_of_isOpen hΩ le_rfl
  set postL : ((ℝ × E) →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) F).flip
      (ContinuousLinearMap.inr ℝ ℝ E) with hpostL_def
  have hpostL_apply : ∀ R : (ℝ × E) →L[ℝ] F,
      postL R = R.comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    intro R
    rfl
  have hcomp : ContDiffOn ℝ k
      (fun p : ℝ × E => postL (fderiv ℝ (Function.uncurry f) p)) Ω :=
    hfd.continuousLinearMap_comp postL
  refine hcomp.congr (fun p hp => ?_)
  have hf1 : ContDiffOn ℝ 1 (Function.uncurry f) Ω := by
    have h1 : (1 : ℕ∞) ≤ k + 1 := by
      calc (1 : ℕ∞) = 0 + 1 := by simp
        _ ≤ k + 1 := by gcongr; exact bot_le
    exact hf.of_le (by exact_mod_cast h1)
  have hdiff : DifferentiableAt ℝ (Function.uncurry f) p :=
    (hf1.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero
  have hslice : HasFDerivAt (fun y : E => f p.1 y)
      ((fderiv ℝ (Function.uncurry f) p).comp (ContinuousLinearMap.inr ℝ ℝ E)) p.2 := by
    have hg : HasFDerivAt (fun y : E => ((p.1 : ℝ), y))
        (ContinuousLinearMap.inr ℝ ℝ E) p.2 := by
      have h1 : HasFDerivAt (fun _ : E => (p.1 : ℝ)) (0 : E →L[ℝ] ℝ) p.2 :=
        hasFDerivAt_const _ _
      have h2 : HasFDerivAt (fun y : E => y) (ContinuousLinearMap.id ℝ E) p.2 :=
        hasFDerivAt_id _
      have h3 := h1.prodMk h2
      have : (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)
          = ContinuousLinearMap.inr ℝ ℝ E := by
        ext y <;> simp
      rw [this] at h3
      exact h3
    exact hdiff.hasFDerivAt.comp p.2 hg
  rw [hpostL_apply]
  exact hslice.fderiv

end DifferentialGeometry.Analysis.Calculus

end

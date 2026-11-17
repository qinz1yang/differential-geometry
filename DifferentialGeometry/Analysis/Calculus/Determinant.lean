module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Determinant
public import DifferentialGeometry.Analysis.Complex.DiskAutomorphism.PoincareDisk

@[expose] public section

noncomputable section

open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

theorem det_fderiv_comp_poincareDisk {f : ℂ → ℂ} {p : ℂ}
    (hf : DifferentiableAt ℝ f (Complex.poincareDisk p)) :
    (fderiv ℝ (f ∘ Complex.poincareDisk) p).det =
      (fderiv ℝ f (Complex.poincareDisk p)).det * (fderiv ℝ Complex.poincareDisk p).det := by
  rw [fderiv_comp p hf ((Complex.contDiff_poincareDisk.differentiable (by simp)) p)]
  exact LinearMap.det_comp _ _

theorem continuousAt_det_fderiv {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) :
    ContinuousAt (fun u => (fderiv ℝ f u).det) z :=
  ContinuousLinearMap.continuous_det.continuousAt.comp
    (hf.fderiv_right (m := 0) (by simp)).continuousAt

theorem eventually_det_fderiv_pos {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z)
    (h : 0 < (fderiv ℝ f z).det) : ∀ᶠ u in 𝓝 z, 0 < (fderiv ℝ f u).det :=
  (continuousAt_det_fderiv hf).eventually (lt_mem_nhds h)

end DifferentialGeometry.Analysis

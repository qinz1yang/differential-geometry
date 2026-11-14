module

public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

@[expose] public section

noncomputable section

open Filter
open scoped Topology Manifold

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem fderiv_ne_zero_of_eventuallyEq_comp {r : M → ℝ} {g : M → F} {h : F → ℝ} {p : M}
    (hr : r =ᶠ[𝓝 p] h ∘ g) (hg : MDifferentiableAt I 𝓘(ℝ, F) g p)
    (hh : DifferentiableAt ℝ h (g p)) (hne : mfderiv I 𝓘(ℝ, ℝ) r p ≠ 0) :
    fderiv ℝ h (g p) ≠ 0 := by
  intro h0
  have hh' : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) h (g p) 0 := by
    have := hh.hasFDerivAt.hasMFDerivAt
    rw [h0] at this
    exact this
  have hc := (hh'.comp p hg.hasMFDerivAt).congr_of_eventuallyEq hr
  apply hne
  rw [hc.mfderiv]
  ext v
  rfl

end DifferentialGeometry.Analysis

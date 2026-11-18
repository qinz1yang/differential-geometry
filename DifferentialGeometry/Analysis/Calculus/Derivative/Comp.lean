module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import DifferentialGeometry.Analysis.Calculus.FDeriv.Comp
public import DifferentialGeometry.Analysis.LinearAlgebra.Kernel

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology Manifold

namespace DifferentialGeometry.Analysis

theorem hasDerivAt_comp_div {f : ℝ → ℝ} (hf : Differentiable ℝ f) (c t : ℝ) :
    HasDerivAt (fun s => f (s / c)) (deriv f (t / c) * (1 / c)) t :=
  (hf (t / c)).hasDerivAt.comp t ((hasDerivAt_id' t).div_const c)

theorem fderiv_left_inverse {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Φ : E → F) (Pc : F →L[ℝ] E)
    (hgraph : ∀ u, Pc (Φ u) = u) {a : E} (hΦ : DifferentiableAt ℝ Φ a) (z : E) :
    Pc (fderiv ℝ Φ a z) = z := by
  have h1 : HasFDerivAt (fun u => Pc (Φ u)) (Pc.comp (fderiv ℝ Φ a)) a :=
    Pc.hasFDerivAt.comp a hΦ.hasFDerivAt
  have h2 : (fun u => Pc (Φ u)) = id := funext hgraph
  rw [h2] at h1
  have h3 := h1.unique (hasFDerivAt_id a)
  have h4 := congrArg (fun M : E →L[ℝ] E => M z) h3
  simpa using h4

theorem ker_fderiv_comp_eq_of_local_left_inverse {X H G : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : X → H} {Θ : H → G} {lam : G → H} {p : X}
    (hf : DifferentiableAt ℝ f p) (hΘ : DifferentiableAt ℝ Θ (f p))
    (hlam : DifferentiableAt ℝ lam (Θ (f p))) (hleft : (fun y => lam (Θ (f y))) =ᶠ[𝓝 p] f) :
    LinearMap.ker (fderiv ℝ (Θ ∘ f) p : X →ₗ[ℝ] G) = LinearMap.ker (fderiv ℝ f p : X →ₗ[ℝ] H) := by
  rw [fderiv_comp p hΘ hf]
  refine LinearMap.ker_comp_eq_of_left_inverse (fderiv ℝ f p : X →ₗ[ℝ] H)
    (fderiv ℝ Θ (f p) : H →ₗ[ℝ] G) (fderiv ℝ lam (Θ (f p)) : G →ₗ[ℝ] H) ?_
  have h1 : fderiv ℝ (fun y => lam (Θ (f y))) p = fderiv ℝ f p := hleft.fderiv_eq
  have h2 : fderiv ℝ (fun y => lam (Θ (f y))) p =
      (fderiv ℝ lam (Θ (f p))).comp ((fderiv ℝ Θ (f p)).comp (fderiv ℝ f p)) := by
    have := (hlam.hasFDerivAt.comp p (hΘ.hasFDerivAt.comp p hf.hasFDerivAt)).fderiv
    exact this
  rw [h2] at h1
  ext x
  have := congrArg (fun T : X →L[ℝ] H => T x) h1
  simpa using this

theorem deriv_ne_zero_of_eventuallyEq_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {r g : M → ℝ} {h : ℝ → ℝ} {p : M}
    (hr : r =ᶠ[𝓝 p] h ∘ g) (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g p)
    (hh : DifferentiableAt ℝ h (g p)) (hne : mfderiv I 𝓘(ℝ, ℝ) r p ≠ 0) :
    deriv h (g p) ≠ 0 := by
  intro h0
  exact DifferentialGeometry.Analysis.fderiv_ne_zero_of_eventuallyEq_comp hr hg hh hne
    (ContinuousLinearMap.ext_ring (by rw [zero_apply]; exact h0))

end DifferentialGeometry.Analysis

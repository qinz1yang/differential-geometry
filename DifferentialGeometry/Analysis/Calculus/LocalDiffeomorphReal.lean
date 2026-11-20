module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Algebra.Module.Equiv.Basic
public import DifferentialGeometry.Topology.Manifold.InverseFunction.ContDiffOn

@[expose] public section

noncomputable section

open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis

theorem isLocalDiffeomorphAt_real {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {x d : ℝ} (hx : x ∈ U) (hd : d ≠ 0) (hD : HasDerivAt f d x) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f x := by
  let L : ℝ ≃L[ℝ] ℝ := (LinearEquiv.smulOfNeZero ℝ ℝ d hd).toContinuousLinearEquiv
  have hL : (L : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.toSpanSingleton ℝ d := by
    apply ContinuousLinearMap.ext
    intro v
    change d * v = v * d
    ring
  apply DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
    f hf.contMDiffOn hU x hx L
  rw [hL]
  exact hD.hasFDerivAt.hasMFDerivAt

theorem isLocalDiffeomorphAt_affine (a b : ℝ) (ha : a ≠ 0) (s : ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => a * t + b) s := by
  refine isLocalDiffeomorphAt_real isOpen_univ
    ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn (mem_univ s) ha ?_
  simpa using ((hasDerivAt_id s).const_mul a).add_const b

end DifferentialGeometry.Analysis

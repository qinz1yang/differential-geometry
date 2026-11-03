module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import DifferentialGeometry.Analysis.ODE.Flow.HigherRegularity.Variational.FirstOrderDerivative

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.ODE.Flow

open Set Metric Function ContinuousLinearMap
open scoped Topology NNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]
variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem partial_spatial_fderiv_eq_comp_inl
    {x : E} {s : ℝ} (hΦdiff : DifferentiableAt ℝ Φ (x, s)) :
    fderiv ℝ (fun y => Φ (y, s)) x
      = (fderiv ℝ Φ (x, s)).comp (ContinuousLinearMap.inl ℝ E ℝ) := by
  have hslice : HasFDerivAt (fun y => Φ (y, s))
      ((fderiv ℝ Φ (x, s)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x :=
    hΦdiff.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x s)
  exact hslice.fderiv

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem flow_joint_fderiv_inr_eq
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    {x : E} {s : ℝ} (hx : x ∈ closedBall x₀ r) (hs : s ∈ Ioo tmin tmax)
    (hΦdiff : DifferentiableAt ℝ Φ (x, s)) :
    fderiv ℝ Φ (x, s) (ContinuousLinearMap.inr ℝ E ℝ 1) = f s (Φ (x, s)) := by
  have hcurve : HasDerivAt (fun u => Φ (x, u))
      (fderiv ℝ Φ (x, s) (ContinuousLinearMap.inr ℝ E ℝ 1)) s := by
    have hcomp : HasDerivAt (fun u : ℝ => (x, u)) (ContinuousLinearMap.inr ℝ E ℝ 1) s := by
      have : HasDerivAt (fun u : ℝ => (x, u)) ((0 : E), (1 : ℝ)) s := by
        simpa using (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
      simpa [ContinuousLinearMap.inr_apply] using this
    exact hΦdiff.hasFDerivAt.comp_hasDerivAt s hcomp
  have hflow : HasDerivAt (fun u => Φ (x, u)) (f s (Φ (x, s))) s := by
    have hwithin := hΦ.hasDerivWithinAt x hx s (Ioo_subset_Icc_self hs)
    exact hwithin.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  exact hcurve.unique hflow

section PerDirection

variable (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
  (hf : ContDiff ℝ ∞ (uncurry f))
  {U : Set (E × ℝ)} (hUopen : IsOpen U)
  (hΦsmooth : ContDiffOn ℝ ∞ Φ U)

include hΦ hf hUopen hΦsmooth in
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem IsLocalFlow.hasDerivAt_partial_spatial_fderiv_apply
    {x : E} {s : ℝ} (hxsU : (x, s) ∈ U)
    (hx : x ∈ ball x₀ r) (hs : s ∈ Ioo tmin tmax) (δ : E) :
    HasDerivAt (fun u : ℝ => fderiv ℝ (fun y => Φ (y, u)) x δ)
      (fderiv ℝ (f s) (Φ (x, s)) (fderiv ℝ (fun y => Φ (y, s)) x δ)) s := by
  have hf2 : ContDiff ℝ 2 (uncurry f) := hf.of_le (by simp)
  have hΦsmooth2 : ContDiffOn ℝ 2 Φ U := hΦsmooth.of_le (by simp)
  have h := IsLocalFlow.hasDerivAt_fderiv_spatialSlice hΦ hf2 hUopen hΦsmooth2 hxsU hx hs
  exact (ContinuousLinearMap.apply ℝ E δ).hasFDerivAt.comp_hasDerivAt s h

include hΦ hf hUopen hΦsmooth in
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem IsLocalFlow.hasDerivAt_partial_spatial_fderiv
    {x : E} {s : ℝ} (hxsU : (x, s) ∈ U)
    (hx : x ∈ ball x₀ r) (hs : s ∈ Ioo tmin tmax) :
    HasDerivAt (fun u : ℝ => fderiv ℝ (fun y => Φ (y, u)) x)
      ((fderiv ℝ (f s) (Φ (x, s))).comp (fderiv ℝ (fun y => Φ (y, s)) x)) s := by
  have hf2 : ContDiff ℝ 2 (uncurry f) := hf.of_le (by simp)
  have hΦsmooth2 : ContDiffOn ℝ 2 Φ U := hΦsmooth.of_le (by simp)
  exact IsLocalFlow.hasDerivAt_fderiv_spatialSlice hΦ hf2 hUopen hΦsmooth2 hxsU hx hs

end PerDirection

end DifferentialGeometry.Analysis.ODE.Flow

end

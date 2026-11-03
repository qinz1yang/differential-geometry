module

public import DifferentialGeometry.Topology.Manifold.Diffeomorph.InvFunOnSmooth

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Topology.Manifold

section Euclidean

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiffOn_two_of_leftInverse_of_isInvertible {S : Set E} {T : Set F}
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T) {f : E → F} {g : F → E}
    (hf : ContDiffOn ℝ 2 f S) (hg : ContinuousOn g T) (hgT : MapsTo g T S)
    (hfg : ∀ y ∈ T, f (g y) = y) (hinv : ∀ y ∈ T, (fderivWithin ℝ f S (g y)).IsInvertible) :
    ContDiffOn ℝ 2 g T := by
  simpa using DifferentialGeometry.Analysis.contDiffOn_rightInverse_of_invertible_fderivWithin
    2 hS hT hf hg hgT hfg hinv

end Euclidean

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]

theorem contMDiffOn_invFunOn_two_of_isInvertible_mfderiv [Nonempty M] {f : M → N} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I J 2 f U) (hinj : InjOn f U)
    (hopen : ∀ V ⊆ U, IsOpen V → IsOpen (f '' V))
    (hinv : ∀ x ∈ U, (mfderiv I J f x).IsInvertible) :
    ContMDiffOn J I 2 (invFunOn f U) (f '' U) := by
  let d : OpenPartialHomeomorph M N :=
    { toFun := f
      invFun := invFunOn f U
      source := U
      target := f '' U
      map_source' := fun x hx => ⟨x, hx, rfl⟩
      map_target' := fun y hy => invFunOn_mem hy
      left_inv' := fun x hx => hinj.leftInvOn_invFunOn hx
      right_inv' := fun y hy => invFunOn_eq hy
      continuousOn_toFun := hf.continuousOn
      continuousOn_invFun := continuousOn_invFunOn_of_isOpenMap_restrict hinj hopen hU
      open_source := hU
      open_target := hopen U subset_rfl hU }
  let : IsManifold I ((2 : ℕ) : ℕ∞ω) M := ‹IsManifold I 2 M›
  let : IsManifold J ((2 : ℕ) : ℕ∞ω) N := ‹IsManifold J 2 N›
  have hd : ContMDiffOn I J 2 d d.source := by
    simpa [d] using hf
  have hinvd : ∀ x ∈ d.source, (mfderiv I J d x).IsInvertible := by
    intro x hx
    change (mfderiv I J (f : M → N) x).IsInvertible
    exact hinv x hx
  have hsymm :=
    _root_.DifferentialGeometry.Topology.OpenPartialHomeomorph.contMDiffOn_symm_of_isInvertible_mfderiv
      2 (by norm_num) d hd hinvd
  simpa [d, OpenPartialHomeomorph.symm, PartialHomeomorph.symm, PartialEquiv.symm] using hsymm

end Manifold

end DifferentialGeometry.Topology.Manifold

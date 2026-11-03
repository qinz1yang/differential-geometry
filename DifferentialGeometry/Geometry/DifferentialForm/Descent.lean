module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.DifferentialForm.Pullback
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.VectorBundle.Constructions

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Filter
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners Real F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {k : Nat} {f : M → N} {x : M}
  {α : ∀ y : N, TangentSpace J y [⋀^Fin k]→L[Real] Real}

namespace DifferentialGeometry.DifferentialForm

theorem pullback_ne_zero
    (α : DifferentialForm J N k) (f : M → N) (hf : ContMDiff I J ∞ f) (x : M)
    (hα : α (f x) ≠ 0) (hdf : Function.Surjective (mfderiv I J f x)) :
    pullback f hf α x ≠ 0 := by
  intro h
  apply hα
  ext v
  choose w hw using fun i => hdf (v i)
  have hv := congrArg (fun β : TangentSpace I x [⋀^Fin k]→L[Real] Real => β w) h
  simpa [pullback_apply, Function.comp_def, hw] using hv

end DifferentialGeometry.DifferentialForm

theorem IsLocalDiffeomorph.contMDiff_alternating_of_pullback
    (hf : IsLocalDiffeomorph I J ∞ f) (hsurj : Function.Surjective f)
    (hα : ContMDiff I (I.prod 𝓘(Real, E [⋀^Fin k]→L[Real] Real)) ∞
      (fun y => (⟨y, (α (f y)).compContinuousLinearMap (mfderiv I J f y)⟩ :
        TotalSpace (E [⋀^Fin k]→L[Real] Real)
          (Bundle.continuousAlternatingMap Real (Fin k) E (TangentSpace I) Real
            (Bundle.Trivial M Real))))) :
    ContMDiff J (J.prod 𝓘(Real, F [⋀^Fin k]→L[Real] Real)) ∞
      (fun y => (⟨y, α y⟩ : TotalSpace (F [⋀^Fin k]→L[Real] Real)
        (Bundle.continuousAlternatingMap Real (Fin k) F (TangentSpace J) Real
          (Bundle.Trivial N Real)))) := by
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  let s := (hf x).localInverse
  have hs : ContMDiffAt J I ∞ s (f x) := (hf x).contMDiffAt_localInverse
  have h := hs.alternating_pullback (hα (s (f x)))
  apply h.congr_of_eventuallyEq
  have heq : f ∘ s =ᶠ[𝓝 (f x)] id := (hf x).localInverse_eventuallyEq_right
  have hdiff : ∀ᶠ z in 𝓝 (f x), MDifferentiableAt J I s z := by
    filter_upwards [(hf x).localInverse.open_source.mem_nhds
      (hf x).localInverse_mem_source] with z hz
    exact ((hf x).contMDiffOn_localInverse.contMDiffAt
      ((hf x).localInverse.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  filter_upwards [heq, heq.eventuallyEq_nhds, hdiff] with z hz hloc hsz
  congr 1
  ext v
  have hd : (mfderiv I J f (s z)).comp (mfderiv J I s z) = ContinuousLinearMap.id Real F := by
    rw [← mfderiv_comp z ((hf (s z)).mdifferentiableAt (by simp)) hsz,
      hloc.mfderiv_eq, mfderiv_id]
    rfl
  change α z v = α (f (s z)) (fun i => mfderiv I J f (s z) (mfderiv J I s z (v i)))
  have hv : (fun i => mfderiv I J f (s z) (mfderiv J I s z (v i))) = v := by
    funext i
    exact congrArg (fun L : F →L[Real] F => L (v i)) hd
  rw [hv]
  change f (s z) = z at hz
  have hαz := congrArg (fun z : N => (show F [⋀^Fin k]→L[Real] Real from α z)) hz
  exact congrArg (fun L : F [⋀^Fin k]→L[Real] Real => L v) hαz.symm

attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

namespace DifferentialGeometry.DifferentialForm

def localPush
    (β : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[Real] Real)
    (hf : IsLocalDiffeomorph I J ∞ f) (x : M) :
    TangentSpace J (f x) [⋀^Fin k]→L[Real] Real :=
  (β x).compContinuousLinearMap
    (hf.mfderivToContinuousLinearEquiv (by simp) x).symm.toContinuousLinearMap

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
private theorem localPush_pullback
    (β : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[Real] Real)
    (hf : IsLocalDiffeomorph I J ∞ f) (x : M) :
    (localPush β hf x).compContinuousLinearMap (mfderiv I J f x) = β x := by
  ext v
  change β x (fun i => (hf.mfderivToContinuousLinearEquiv (by simp) x).symm
    (hf.mfderivToContinuousLinearEquiv (by simp) x (v i))) = β x v
  simp only [ContinuousLinearEquiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
def descendedForm
    (β : DifferentialForm I M k)
    (hf : IsLocalDiffeomorph I J ∞ f) (hsurj : Function.Surjective f) :
    ∀ y : N, TangentSpace J y [⋀^Fin k]→L[Real] Real := fun y =>
  (hsurj y).choose_spec ▸ localPush β hf (hsurj y).choose

set_option backward.isDefEq.respectTransparency false in
omit [IsManifold J ∞ N] in
private theorem descendedForm_eq
    (β : DifferentialForm I M k)
    (hf : IsLocalDiffeomorph I J ∞ f) (hsurj : Function.Surjective f)
    (hβ : ∀ x y : M, ∀ h : f x = f y,
      h ▸ (β x).compContinuousLinearMap (hf.mfderivToContinuousLinearEquiv (by simp) x).symm.toContinuousLinearMap =
        (β y).compContinuousLinearMap (hf.mfderivToContinuousLinearEquiv (by simp) y).symm.toContinuousLinearMap)
    (x : M) : descendedForm β hf hsurj (f x) = localPush β hf x :=
  hβ _ _ (hsurj (f x)).choose_spec

set_option backward.isDefEq.respectTransparency false in
omit [IsManifold J ∞ N] in
theorem descendedForm_pullback
    (β : DifferentialForm I M k)
    (hf : IsLocalDiffeomorph I J ∞ f) (hsurj : Function.Surjective f)
    (hβ : ∀ x y : M, ∀ h : f x = f y,
      h ▸ (β x).compContinuousLinearMap (hf.mfderivToContinuousLinearEquiv (by simp) x).symm.toContinuousLinearMap =
        (β y).compContinuousLinearMap (hf.mfderivToContinuousLinearEquiv (by simp) y).symm.toContinuousLinearMap)
    (x : M) :
    (descendedForm β hf hsurj (f x)).compContinuousLinearMap (mfderiv I J f x) = β x := by
  rw [descendedForm_eq β hf hsurj hβ]
  exact localPush_pullback β hf x

set_option backward.isDefEq.respectTransparency false in
def descend
    (β : DifferentialForm I M k)
    (hf : IsLocalDiffeomorph I J ∞ f) (hsurj : Function.Surjective f)
    (hβ : ∀ x y : M, ∀ h : f x = f y,
      h ▸ (β x).compContinuousLinearMap (hf.mfderivToContinuousLinearEquiv (by simp) x).symm.toContinuousLinearMap =
        (β y).compContinuousLinearMap (hf.mfderivToContinuousLinearEquiv (by simp) y).symm.toContinuousLinearMap) :
    DifferentialForm J N k := by
  refine ⟨descendedForm β hf hsurj, hf.contMDiff_alternating_of_pullback hsurj ?_⟩
  have heq : (fun x => (⟨x, (descendedForm β hf hsurj (f x)).compContinuousLinearMap
      (mfderiv I J f x)⟩ : TotalSpace (E [⋀^Fin k]→L[Real] Real)
        (Bundle.continuousAlternatingMap Real (Fin k) E (TangentSpace I) Real
          (Bundle.Trivial M Real)))) = fun x => ⟨x, β x⟩ := by
    funext x
    rw [descendedForm_pullback β hf hsurj hβ]
  rw [heq]
  exact β.contMDiff_toFun

set_option backward.isDefEq.respectTransparency false in
theorem descend_pullback
    (β : DifferentialForm I M k)
    (hf : IsLocalDiffeomorph I J ∞ f) (hsurj : Function.Surjective f)
    (hβ : ∀ x y : M, ∀ h : f x = f y,
      h ▸ (β x).compContinuousLinearMap (hf.mfderivToContinuousLinearEquiv (by simp) x).symm.toContinuousLinearMap =
        (β y).compContinuousLinearMap (hf.mfderivToContinuousLinearEquiv (by simp) y).symm.toContinuousLinearMap) :
    pullback f hf.contMDiff (descend β hf hsurj hβ) = β := by
  apply ContMDiffSection.ext
  intro x
  exact descendedForm_pullback β hf hsurj hβ x

set_option backward.isDefEq.respectTransparency false in
theorem descend_ne_zero
    (β : DifferentialForm I M k)
    (hf : IsLocalDiffeomorph I J ∞ f) (hsurj : Function.Surjective f)
    (hβ : ∀ x y : M, ∀ h : f x = f y,
      h ▸ (β x).compContinuousLinearMap (hf.mfderivToContinuousLinearEquiv (by simp) x).symm.toContinuousLinearMap =
        (β y).compContinuousLinearMap (hf.mfderivToContinuousLinearEquiv (by simp) y).symm.toContinuousLinearMap)
    (hne : ∀ x, β x ≠ 0) (y : N) : descend β hf hsurj hβ y ≠ 0 := by
  obtain ⟨x, rfl⟩ := hsurj y
  intro h
  apply hne x
  have hp := descendedForm_pullback β hf hsurj hβ x
  change (descend β hf hsurj hβ (f x)).compContinuousLinearMap (mfderiv I J f x) = β x at hp
  rw [h] at hp
  exact hp.symm.trans (by ext v; simp)

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
private theorem cast_continuousLinearEquiv_apply
    {y z : N} (hyz : y = z) (x : M)
    (D : TangentSpace I x ≃L[Real] TangentSpace J y) (v : TangentSpace I x) :
    (hyz ▸ D) v = hyz ▸ D v := by
  cases hyz
  rfl

omit [IsManifold J ∞ N] in
theorem cast_tangent_eq_of_heq
    {y z : N} (hyz : y = z)
    (v : TangentSpace J y) (w : TangentSpace J z) (hvw : HEq v w) : hyz ▸ v = w := by
  cases hyz
  exact eq_of_heq hvw

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
private theorem cast_localPush_apply
    (β : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[Real] Real)
    (hf : IsLocalDiffeomorph I J ∞ f) (x : M) {y : N} (hxy : f x = y)
    (v : Fin k → TangentSpace J y) :
    (hxy ▸ localPush β hf x) v =
      β x (fun i => (hxy ▸ hf.mfderivToContinuousLinearEquiv (by simp) x).symm (v i)) := by
  cases hxy
  rfl

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
theorem comp_inverse_mfderiv_eq_of_fiber_preserving
    (β : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[Real] Real)
    (hf : IsLocalDiffeomorph I J ∞ f)
    (Phi : M ≃ₘ⟮I, I⟯ M) (hcomp : f ∘ (Phi : M → M) = f)
    (hβ : ∀ x (v : Fin k → TangentSpace I x),
      β (Phi x) (fun i => mfderiv I I Phi x (v i)) = β x v)
    (x : M) :
    congrFun hcomp x ▸
      (β (Phi x)).compContinuousLinearMap
        (hf.mfderivToContinuousLinearEquiv (by simp) (Phi x)).symm.toContinuousLinearMap =
      (β x).compContinuousLinearMap
        (hf.mfderivToContinuousLinearEquiv (by simp) x).symm.toContinuousLinearMap := by
  let hmap : f (Phi x) = f x := congrFun hcomp x
  let A : TangentSpace I (Phi x) ≃L[Real] TangentSpace J (f x) :=
    hmap ▸ hf.mfderivToContinuousLinearEquiv (by simp) (Phi x)
  let B : TangentSpace I x ≃L[Real] TangentSpace J (f x) :=
    hf.mfderivToContinuousLinearEquiv (by simp) x
  let C : TangentSpace I x ≃L[Real] TangentSpace I (Phi x) :=
    Phi.mfderivToContinuousLinearEquiv (by simp) x
  have hchain := mfderiv_comp x
    (hf.contMDiff.mdifferentiableAt (by simp))
    (Phi.contMDiff.mdifferentiableAt (by simp))
  rw [hcomp] at hchain
  have hAC (u : TangentSpace I x) : A (C u) = B u := by
    have hu := ContinuousLinearMap.ext_iff.mp hchain u
    change A (C u) = B u
    dsimp only [A, B, C]
    rw [cast_continuousLinearEquiv_apply]
    exact cast_tangent_eq_of_heq hmap _ _ (heq_of_eq hu.symm)
  have hinv (v : TangentSpace J (f x)) : A.symm v = C (B.symm v) := by
    apply A.injective
    rw [A.apply_symm_apply, hAC, B.apply_symm_apply]
  change congrFun hcomp x ▸ localPush β hf (Phi x) = localPush β hf x
  ext v
  rw [cast_localPush_apply]
  change β (Phi x) (fun i => A.symm (v i)) = β x (fun i => B.symm (v i))
  simp only [hinv]
  exact hβ x (fun i => B.symm (v i))

theorem pullback_injective
    (f : M → N) (hf : ContMDiff I J ∞ f) (hsurj : Function.Surjective f)
    (hdf : ∀ x, Function.Surjective (mfderiv I J f x)) :
    Function.Injective (pullback f hf : DifferentialForm J N k → DifferentialForm I M k) := by
  intro α β h
  apply ContMDiffSection.ext
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  ext v
  choose w hw using fun i => hdf x (v i)
  have hx := congrArg (fun form : DifferentialForm I M k => form x) h
  have hv := congrArg (fun form : TangentSpace I x [⋀^Fin k]→L[Real] Real => form w) hx
  simpa [pullback_apply, Function.comp_def, hw] using hv

theorem eq_descend_of_pullback_eq
    (β : DifferentialForm I M k)
    (hf : IsLocalDiffeomorph I J ∞ f) (hsurj : Function.Surjective f)
    (hβ : ∀ x y : M, ∀ h : f x = f y,
      h ▸ (β x).compContinuousLinearMap
          (hf.mfderivToContinuousLinearEquiv (by simp) x).symm.toContinuousLinearMap =
        (β y).compContinuousLinearMap
          (hf.mfderivToContinuousLinearEquiv (by simp) y).symm.toContinuousLinearMap)
    (α : DifferentialForm J N k) (hα : pullback f hf.contMDiff α = β) :
    α = descend β hf hsurj hβ := by
  apply pullback_injective f hf.contMDiff hsurj
    (fun x => (hf.mfderivToContinuousLinearEquiv (by simp) x).surjective)
  rw [hα, descend_pullback]

end DifferentialGeometry.DifferentialForm

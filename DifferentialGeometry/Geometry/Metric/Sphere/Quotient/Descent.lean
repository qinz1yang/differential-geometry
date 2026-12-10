module

public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Local
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.ConstCurvature
public import DifferentialGeometry.Geometry.Metric.Construction.BumpExtension
public import DifferentialGeometry.Geometry.Metric.Product.ScalarCurvature
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set Metric Module
open scoped Manifold Topology ContDiff RealInnerProductSpace

namespace DifferentialGeometry
namespace Geometry

universe uE uQ

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {n : ℕ} [Fact (finrank ℝ E = n + 1)] [NeZero n]

structure LocalSmoothSection (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) [Fact (finrank ℝ E = n + 1)]
    (Q : Type*) [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Q]
    (proj : sphere (0 : E) 1 → Q) (x : Q) where
  baseNeighborhood : TopologicalSpace.Opens Q
  sphereNeighborhood : TopologicalSpace.Opens (sphere (0 : E) 1)
  [baseSigmaCompact : SigmaCompactSpace baseNeighborhood]
  [baseT2 : T2Space baseNeighborhood]
  [sphereSigmaCompact : SigmaCompactSpace sphereNeighborhood]
  [sphereT2 : T2Space sphereNeighborhood]
  localSection : baseNeighborhood ≃ₘ⟮𝓡 n, 𝓡 n⟯ sphereNeighborhood
  mem_baseNeighborhood : x ∈ baseNeighborhood
  proj_localSection : ∀ r : baseNeighborhood,
    proj ((localSection r : sphereNeighborhood) : sphere (0 : E) 1) = (r : Q)

structure RoundSphereQuotient (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) [Fact (finrank ℝ E = n + 1)] where
  Q : Type uQ
  [topos : TopologicalSpace Q]
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin n)) Q]
  [mfld : IsManifold (𝓡 n) ∞ Q]
  [t2 : T2Space Q]
  [sigmaCompact : SigmaCompactSpace Q]
  Γ : Type uQ
  [grp : Group Γ]
  [finite : Finite Γ]
  ρ : Γ →* (E ≃ₗᵢ[ℝ] E)
  action_free : ∀ γ : Γ, ∀ q : sphere (0 : E) 1,
    DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) (ρ γ) q = q → γ = 1
  proj : sphere (0 : E) 1 → Q
  proj_smooth : ContMDiff (𝓡 n) (𝓡 n) ∞ proj
  proj_smul : ∀ (γ : Γ) (q : sphere (0 : E) 1),
    proj (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) (ρ γ) q) = proj q
  proj_eq_imp : ∀ q₁ q₂ : sphere (0 : E) 1,
    proj q₁ = proj q₂ → ∃ γ : Γ, DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) (ρ γ) q₁ = q₂
  sectionAt : ∀ x : Q, LocalSmoothSection E n Q proj x

attribute [instance] RoundSphereQuotient.topos RoundSphereQuotient.charted RoundSphereQuotient.mfld
  RoundSphereQuotient.t2
  RoundSphereQuotient.sigmaCompact RoundSphereQuotient.grp
  RoundSphereQuotient.finite
  LocalSmoothSection.baseSigmaCompact LocalSmoothSection.baseT2
  LocalSmoothSection.sphereSigmaCompact
  LocalSmoothSection.sphereT2

noncomputable def tangentOpenEquiv
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Q]
    (U : TopologicalSpace.Opens Q) (x : U) :
    TangentSpace (𝓡 n) (x : Q) ≃L[ℝ] TangentSpace (𝓡 n) x :=
  (tangentSpaceModelContinuousLinearEquiv (I := 𝓡 n) (x : Q)).trans
    (tangentSpaceModelContinuousLinearEquiv (I := 𝓡 n) x).symm

omit [NeZero n] in
private theorem mfderiv_subtype_val_tangentOpenEquiv
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Q]
    (U : TopologicalSpace.Opens Q) (x : U) (v : TangentSpace (𝓡 n) (x : Q)) :
    mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → Q) x (tangentOpenEquiv U x v) = v := by
  rw [mfderiv_subtype_val_apply]
  apply (tangentSpaceModelContinuousLinearEquiv (I := 𝓡 n) (x : Q)).injective
  change tangentSpaceModelContinuousLinearEquiv (I := 𝓡 n) (x : Q)
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓡 n) x).symm
        (tangentSpaceModelContinuousLinearEquiv (I := 𝓡 n) (x : Q) v)) =
    tangentSpaceModelContinuousLinearEquiv (I := 𝓡 n) (x : Q) v
  rw [tangentSpaceModelContinuousLinearEquiv_symm_apply]
  exact tangentSpaceModelContinuousLinearEquiv_apply (I := 𝓡 n) (x : Q) v

omit [NeZero n] in
private theorem tangentOpenEquiv_mfderiv_subtype_val
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Q]
    (U : TopologicalSpace.Opens Q) (x : U) (v : TangentSpace (𝓡 n) x) :
    tangentOpenEquiv U x (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → Q) x v) = v := by
  rw [mfderiv_subtype_val_apply]
  apply (tangentSpaceModelContinuousLinearEquiv (I := 𝓡 n) x).injective
  change tangentSpaceModelContinuousLinearEquiv (I := 𝓡 n) x
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓡 n) x).symm
        (tangentSpaceModelContinuousLinearEquiv (I := 𝓡 n) (x : Q) v)) =
    tangentSpaceModelContinuousLinearEquiv (I := 𝓡 n) x v
  rw [tangentSpaceModelContinuousLinearEquiv_symm_apply]
  exact (tangentSpaceModelContinuousLinearEquiv_apply (I := 𝓡 n) (x : Q) v).trans
    (tangentSpaceModelContinuousLinearEquiv_apply (I := 𝓡 n) x v).symm

namespace LocalSmoothSection

variable {Q : Type*} [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Q]
  [IsManifold (𝓡 n) ∞ Q] {proj : sphere (0 : E) 1 → Q} {x₀ : Q}
  (S : LocalSmoothSection E n Q proj x₀)

@[no_expose]
noncomputable def ofLocal
    [SigmaCompactSpace Q] [T2Space Q]
    (hsurj : Function.Surjective proj)
    (hloc : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ proj)
    (x : Q) : LocalSmoothSection E n Q proj x := by
  let q := Classical.choose (hsurj x)
  have hqx : proj q = x := Classical.choose_spec (hsurj x)
  let Φ := Classical.choose (hloc q)
  have hq : q ∈ Φ.source := (Classical.choose_spec (hloc q)).1
  have hΦ : Set.EqOn proj Φ Φ.source := (Classical.choose_spec (hloc q)).2
  let V : TopologicalSpace.Opens (sphere (0 : E) 1) :=
    ⟨Φ.source, Φ.open_source⟩
  let W : TopologicalSpace.Opens Q :=
    ⟨(Φ : sphere (0 : E) 1 → Q) '' (V : Set (sphere (0 : E) 1)),
      image_opens_isOpen Φ (by exact Subset.rfl)⟩
  letI : SigmaCompactSpace V :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (𝓡 n) V.2)
  letI : SigmaCompactSpace W :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (𝓡 n) W.2)
  let e : V ≃ₘ⟮𝓡 n, 𝓡 n⟯ W :=
    DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo Φ (by exact Subset.rfl)
  refine
    { baseNeighborhood := W
      sphereNeighborhood := V
      localSection := e.symm
      mem_baseNeighborhood := ?_
      proj_localSection := ?_ }
  · exact ⟨q, hq, (hΦ hq).symm.trans hqx⟩
  · intro r
    have hvr : ((e.symm r : V) : sphere (0 : E) 1) ∈ Φ.source :=
      (e.symm r).2
    calc
      proj ((e.symm r : V) : sphere (0 : E) 1) =
          Φ ((e.symm r : V) : sphere (0 : E) 1) := hΦ hvr
      _ = (r : Q) := by
        exact congrArg Subtype.val (e.apply_symm_apply r)

def toSphere : S.baseNeighborhood → sphere (0 : E) 1 :=
  fun r => ((S.localSection r : S.sphereNeighborhood) : sphere (0 : E) 1)

omit [FiniteDimensional ℝ E] [NeZero n] [IsManifold (𝓡 n) ∞ Q] in
theorem toSphere_proj (r : S.baseNeighborhood) : proj (S.toSphere r) = (r : Q) :=
  S.proj_localSection r

omit [FiniteDimensional ℝ E] [NeZero n] [IsManifold (𝓡 n) ∞ Q] in
theorem toSphere_contMDiff : ContMDiff (𝓡 n) (𝓡 n) ∞ S.toSphere := by
  have h : ContMDiff (𝓡 n) (𝓡 n) ∞
      ((Subtype.val : S.sphereNeighborhood → sphere (0 : E) 1) ∘
        (S.localSection : S.baseNeighborhood → S.sphereNeighborhood)) :=
    (contMDiff_subtype_val (I := 𝓡 n)).comp S.localSection.contMDiff
  exact h

omit [FiniteDimensional ℝ E] [NeZero n] [IsManifold (𝓡 n) ∞ Q] in
theorem mfderiv_toSphere_apply (r : S.baseNeighborhood) (v : TangentSpace (𝓡 n) r) :
    mfderiv (𝓡 n) (𝓡 n) S.toSphere r v = mfderiv (𝓡 n) (𝓡 n) S.localSection r v := by
  have hval : MDifferentiableAt (𝓡 n) (𝓡 n)
      (Subtype.val : S.sphereNeighborhood → sphere (0 : E) 1) (S.localSection r) :=
    (contMDiff_subtype_val (I := 𝓡 n)).mdifferentiableAt (by decide : (∞ : WithTop ℕ∞) ≠ 0)
  have hs : MDifferentiableAt (𝓡 n) (𝓡 n)
      (S.localSection : S.baseNeighborhood → S.sphereNeighborhood) r :=
    S.localSection.contMDiff.mdifferentiableAt (by decide : (∞ : WithTop ℕ∞) ≠ 0)
  have hcomp : S.toSphere = (Subtype.val : S.sphereNeighborhood → sphere (0 : E) 1) ∘
      (S.localSection : S.baseNeighborhood → S.sphereNeighborhood) := rfl
  rw [hcomp, mfderiv_comp_apply r hval hs v, mfderiv_subtype_val_apply]

omit [FiniteDimensional ℝ E] [NeZero n] in
theorem pullback_inner_eval {x : Q} (hx : x ∈ S.baseNeighborhood)
    (v w : TangentSpace (𝓡 n) (⟨x, hx⟩ : S.baseNeighborhood)) :
    (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
        ((roundMetric (E := E) (n := n)).restrictOpen S.sphereNeighborhood)
        S.localSection).inner ⟨x, hx⟩ v w
      = roundInner (n := n) (S.toSphere ⟨x, hx⟩)
          (mfderiv (𝓡 n) (𝓡 n) S.toSphere ⟨x, hx⟩ v)
          (mfderiv (𝓡 n) (𝓡 n) S.toSphere ⟨x, hx⟩ w) := by
  simp only [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner, SmoothRiemannianMetric.restrictOpen_inner,
    mfderiv_toSphere_apply]
  rfl

omit [FiniteDimensional ℝ E] [NeZero n] [IsManifold (𝓡 n) ∞ Q] in
theorem dproj_sec (hproj : ContMDiff (𝓡 n) (𝓡 n) ∞ proj) (r : S.baseNeighborhood) :
    (mfderiv (𝓡 n) (𝓡 n) proj (S.toSphere r)).comp (mfderiv (𝓡 n) (𝓡 n) S.toSphere r)
      = mfderiv (𝓡 n) (𝓡 n) (Subtype.val : S.baseNeighborhood → Q) r := by
  have hp : MDifferentiableAt (𝓡 n) (𝓡 n) proj (S.toSphere r) :=
    hproj.mdifferentiableAt (by decide : (∞ : WithTop ℕ∞) ≠ 0)
  have hts : MDifferentiableAt (𝓡 n) (𝓡 n) S.toSphere r :=
    S.toSphere_contMDiff.mdifferentiableAt (by decide : (∞ : WithTop ℕ∞) ≠ 0)
  have hpts : proj ∘ S.toSphere = (Subtype.val : S.baseNeighborhood → Q) := by
    funext r'; exact S.toSphere_proj r'
  have e1 : mfderiv (𝓡 n) (𝓡 n) (proj ∘ S.toSphere) r
      = (mfderiv (𝓡 n) (𝓡 n) proj (S.toSphere r)).comp
          (mfderiv (𝓡 n) (𝓡 n) S.toSphere r) := mfderiv_comp r hp hts
  rw [hpts] at e1
  exact e1.symm

omit [FiniteDimensional ℝ E] [NeZero n] [IsManifold (𝓡 n) ∞ Q] in
theorem dproj_inj (hproj : ContMDiff (𝓡 n) (𝓡 n) ∞ proj) (r : S.baseNeighborhood) :
    Function.Injective (mfderiv (𝓡 n) (𝓡 n) proj (S.toSphere r)) := by
  have hcomp := S.dproj_sec hproj r
  have hsurj : Function.Surjective (mfderiv (𝓡 n) (𝓡 n) proj (S.toSphere r)) := by
    intro u
    let uW : TangentSpace (𝓡 n) r := tangentOpenEquiv S.baseNeighborhood r u
    refine ⟨mfderiv (𝓡 n) (𝓡 n) S.toSphere r uW, ?_⟩
    change ((mfderiv (𝓡 n) (𝓡 n) proj (S.toSphere r)).comp
      (mfderiv (𝓡 n) (𝓡 n) S.toSphere r)) uW = u
    rw [hcomp]
    exact mfderiv_subtype_val_tangentOpenEquiv S.baseNeighborhood r u
  have hlin : Function.Injective
      ((mfderiv (𝓡 n) (𝓡 n) proj (S.toSphere r)).toLinearMap :
        TangentSpace (𝓡 n) (S.toSphere r) →ₗ[ℝ] TangentSpace (𝓡 n) (r : Q)) :=
    LinearMap.injective_iff_surjective.mpr hsurj
  exact hlin

end LocalSmoothSection

namespace RoundSphereQuotient

variable (D : RoundSphereQuotient E n)

omit [NeZero n] in
theorem proj_surjective : Function.Surjective D.proj := by
  intro x
  exact ⟨(D.sectionAt x).toSphere ⟨x, (D.sectionAt x).mem_baseNeighborhood⟩,
    (D.sectionAt x).toSphere_proj ⟨x, (D.sectionAt x).mem_baseNeighborhood⟩⟩

omit [NeZero n] in
theorem proj_injective_of_subsingleton_deckGroup [Subsingleton D.Γ] :
    Function.Injective D.proj := by
  intro a b hab
  obtain ⟨γ, hγ⟩ := D.proj_eq_imp a b hab
  have hγ1 : γ = 1 := Subsingleton.elim γ 1
  have hρ : D.ρ γ = 1 := by rw [hγ1, map_one]
  have ha : DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) (D.ρ γ) a = a := by
    rw [hρ]
    apply Subtype.ext
    simp
  rw [ha] at hγ
  exact hγ

omit [NeZero n] in
theorem proj_isLocalDiffeomorph_of_subsingleton_deckGroup [Subsingleton D.Γ] :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ D.proj := by
  classical
  have hinj := D.proj_injective_of_subsingleton_deckGroup
  intro a
  let S := D.sectionAt (D.proj a)
  let ψ : D.Q → sphere (0 : E) 1 := fun r =>
    if hr : r ∈ S.baseNeighborhood then S.toSphere ⟨r, hr⟩ else a
  have hψ : ∀ r ∈ (S.baseNeighborhood : Set D.Q), D.proj (ψ r) = r := by
    intro r hr
    dsimp only [ψ]
    split_ifs with h
    · exact S.toSphere_proj ⟨r, h⟩
    · exact absurd hr h
  have hψsmooth : ContMDiff (𝓡 n) (𝓡 n) ∞
      (fun r : S.baseNeighborhood => S.toSphere r) := S.toSphere_contMDiff
  refine ⟨{
    toFun := D.proj
    invFun := ψ
    source := D.proj ⁻¹' (S.baseNeighborhood : Set D.Q)
    target := (S.baseNeighborhood : Set D.Q)
    map_source' := fun y hy => hy
    map_target' := fun r hr => by
      change D.proj (ψ r) ∈ (S.baseNeighborhood : Set D.Q)
      rw [hψ r hr]
      exact hr
    left_inv' := fun y hy => hinj (hψ (D.proj y) hy)
    right_inv' := fun r hr => hψ r hr
    open_source := S.baseNeighborhood.isOpen.preimage D.proj_smooth.continuous
    open_target := S.baseNeighborhood.isOpen
    contMDiffOn_toFun := D.proj_smooth.contMDiffOn
    contMDiffOn_invFun := by
      intro r hr
      apply ContMDiffAt.contMDiffWithinAt
      rw [← contMDiffAt_subtype_iff (U := S.baseNeighborhood) (x := ⟨r, hr⟩)]
      refine hψsmooth.contMDiffAt.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq ?_)
      funext z
      dsimp only [ψ]
      split_ifs with h
      · exact congrArg (fun z : S.baseNeighborhood => S.toSphere z) (Subtype.ext rfl)
      · exact absurd z.2 h }, ?_, ?_⟩
  · exact S.mem_baseNeighborhood
  · intro y hy
    rfl

omit [NeZero n] in
theorem finite_deckGroup : Finite D.Γ :=
  inferInstance

omit [NeZero n] in
theorem subsingleton_deckGroup_iff_injective_proj :
    Subsingleton D.Γ ↔ Function.Injective D.proj := by
  constructor
  · intro h a b hab
    obtain ⟨γ, hγ⟩ := D.proj_eq_imp a b hab
    have hγ1 : γ = 1 := Subsingleton.elim γ 1
    have hρ : D.ρ γ = 1 := by rw [hγ1, map_one]
    have ha : DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) (D.ρ γ) a = a := by
      rw [hρ]
      apply Subtype.ext
      rw [DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo_coe]
      simp
    rw [ha] at hγ
    exact hγ
  · intro h
    have hpos : 0 < Module.finrank ℝ E := by
      have hf : Module.finrank ℝ E = n + 1 := Fact.out
      rw [hf]
      exact Nat.succ_pos n
    let : Nontrivial E := Module.nontrivial_of_finrank_pos hpos
    refine ⟨fun γ γ' => ?_⟩
    obtain ⟨x⟩ : Nonempty (sphere (0 : E) 1) :=
      (NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1)).mpr zero_le_one |>.coe_sort
    have hγx : DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) (D.ρ γ) x = x := h (D.proj_smul γ x)
    have hγ'x : DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) (D.ρ γ') x = x := h (D.proj_smul γ' x)
    rw [D.action_free γ x hγx, D.action_free γ' x hγ'x]

def gm (x : D.Q) : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ :=
  let xW : (D.sectionAt x).baseNeighborhood := ⟨x, (D.sectionAt x).mem_baseNeighborhood⟩
  let e := (tangentOpenEquiv (D.sectionAt x).baseNeighborhood xW).toContinuousLinearMap
  let g := (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
    ((roundMetric (E := E) (n := n)).restrictOpen (D.sectionAt x).sphereNeighborhood)
    (D.sectionAt x).localSection).inner xW
  ((ContinuousLinearMap.compL ℝ (TangentSpace (𝓡 n) x)
    (TangentSpace (𝓡 n) xW) ℝ).flip e).comp (g.comp e)

omit [NeZero n] in
theorem gm_apply (x : D.Q) (v w : TangentSpace (𝓡 n) x) :
    D.gm x v w =
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
        ((roundMetric (E := E) (n := n)).restrictOpen (D.sectionAt x).sphereNeighborhood)
        (D.sectionAt x).localSection).inner ⟨x, (D.sectionAt x).mem_baseNeighborhood⟩
          (tangentOpenEquiv (D.sectionAt x).baseNeighborhood
            ⟨x, (D.sectionAt x).mem_baseNeighborhood⟩ v)
          (tangentOpenEquiv (D.sectionAt x).baseNeighborhood
            ⟨x, (D.sectionAt x).mem_baseNeighborhood⟩ w) := by
  rfl

omit [NeZero n] in
theorem gm_symm (x : D.Q) (v w : TangentSpace (𝓡 n) x) : D.gm x v w = D.gm x w v :=
  by
    simp only [D.gm_apply]
    exact (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
      ((roundMetric (E := E) (n := n)).restrictOpen (D.sectionAt x).sphereNeighborhood)
      (D.sectionAt x).localSection).symm _ _ _

omit [NeZero n] in
theorem gm_pos (x : D.Q) (v : TangentSpace (𝓡 n) x) (hv : v ≠ 0) : 0 < D.gm x v v := by
  rw [D.gm_apply]
  apply (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
    ((roundMetric (E := E) (n := n)).restrictOpen (D.sectionAt x).sphereNeighborhood)
    (D.sectionAt x).localSection).pos
  intro h
  apply hv
  exact (tangentOpenEquiv (D.sectionAt x).baseNeighborhood
    ⟨x, (D.sectionAt x).mem_baseNeighborhood⟩).injective (by simpa using h)

omit [NeZero n] in
theorem sections_agree {x₁ x : D.Q} (hx : x ∈ (D.sectionAt x₁).baseNeighborhood) :
    ∃ γ : D.Γ,
      (D.sectionAt x₁).toSphere ⟨x, hx⟩
          = DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) (D.ρ γ)
              ((D.sectionAt x).toSphere ⟨x, (D.sectionAt x).mem_baseNeighborhood⟩)
      ∧ ∀ v : TangentSpace (𝓡 n) x,
          mfderiv (𝓡 n) (𝓡 n) (D.sectionAt x₁).toSphere ⟨x, hx⟩
              (tangentOpenEquiv (D.sectionAt x₁).baseNeighborhood ⟨x, hx⟩ v)
            = mfderiv (𝓡 n) (𝓡 n) (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) (D.ρ γ))
                ((D.sectionAt x).toSphere ⟨x, (D.sectionAt x).mem_baseNeighborhood⟩)
                (mfderiv (𝓡 n) (𝓡 n) (D.sectionAt x).toSphere
                  ⟨x, (D.sectionAt x).mem_baseNeighborhood⟩
                  (tangentOpenEquiv (D.sectionAt x).baseNeighborhood
                    ⟨x, (D.sectionAt x).mem_baseNeighborhood⟩ v)) := by
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  have hpq : D.proj ((D.sectionAt x).toSphere ⟨x, (D.sectionAt x).mem_baseNeighborhood⟩) = x :=
    (D.sectionAt x).toSphere_proj ⟨x, (D.sectionAt x).mem_baseNeighborhood⟩
  have hpq₁ : D.proj ((D.sectionAt x₁).toSphere ⟨x, hx⟩) = x :=
    (D.sectionAt x₁).toSphere_proj ⟨x, hx⟩
  obtain ⟨γ, hγ⟩ := D.proj_eq_imp _ _ (hpq.trans hpq₁.symm)
  refine ⟨γ, hγ.symm, fun v => ?_⟩
  apply (D.sectionAt x₁).dproj_inj D.proj_smooth ⟨x, hx⟩
  have hA1 := ContinuousLinearMap.ext_iff.mp
    ((D.sectionAt x₁).dproj_sec D.proj_smooth ⟨x, hx⟩)
      (tangentOpenEquiv (D.sectionAt x₁).baseNeighborhood ⟨x, hx⟩ v)
  simp only [ContinuousLinearMap.comp_apply] at hA1
  rw [hpq₁] at hA1
  rw [mfderiv_subtype_val_tangentOpenEquiv] at hA1
  have hφ : MDifferentiableAt (𝓡 n) (𝓡 n) (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) (D.ρ γ))
      ((D.sectionAt x).toSphere ⟨x, (D.sectionAt x).mem_baseNeighborhood⟩) :=
    (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) (D.ρ γ)).contMDiff.mdifferentiableAt h0
  have hp' : MDifferentiableAt (𝓡 n) (𝓡 n) D.proj
      (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) (D.ρ γ)
        ((D.sectionAt x).toSphere ⟨x, (D.sectionAt x).mem_baseNeighborhood⟩)) :=
    D.proj_smooth.mdifferentiableAt h0
  have hA2 : mfderiv (𝓡 n) (𝓡 n) D.proj ((D.sectionAt x₁).toSphere ⟨x, hx⟩)
      (mfderiv (𝓡 n) (𝓡 n) (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) (D.ρ γ))
        ((D.sectionAt x).toSphere ⟨x, (D.sectionAt x).mem_baseNeighborhood⟩)
        (mfderiv (𝓡 n) (𝓡 n) (D.sectionAt x).toSphere
          ⟨x, (D.sectionAt x).mem_baseNeighborhood⟩
          (tangentOpenEquiv (D.sectionAt x).baseNeighborhood
            ⟨x, (D.sectionAt x).mem_baseNeighborhood⟩ v))) = v := by
    rw [← hγ, ← mfderiv_comp_apply _ hp' hφ,
      show D.proj ∘ ⇑(DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) (D.ρ γ)) = D.proj from by
        funext y; exact D.proj_smul γ y]
    have hsx := ContinuousLinearMap.ext_iff.mp
      ((D.sectionAt x).dproj_sec D.proj_smooth ⟨x, (D.sectionAt x).mem_baseNeighborhood⟩)
        (tangentOpenEquiv (D.sectionAt x).baseNeighborhood
          ⟨x, (D.sectionAt x).mem_baseNeighborhood⟩ v)
    simp only [ContinuousLinearMap.comp_apply] at hsx
    rw [hpq] at hsx
    rw [mfderiv_subtype_val_tangentOpenEquiv] at hsx
    exact hsx
  exact hA1.trans hA2.symm

omit [NeZero n] in
theorem gm_locallyEq {x₁ x : D.Q} (hx : x ∈ (D.sectionAt x₁).baseNeighborhood)
    (v w : TangentSpace (𝓡 n) x) :
    D.gm x v w = (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
        ((roundMetric (E := E) (n := n)).restrictOpen (D.sectionAt x₁).sphereNeighborhood)
        (D.sectionAt x₁).localSection).inner ⟨x, hx⟩
          (tangentOpenEquiv (D.sectionAt x₁).baseNeighborhood ⟨x, hx⟩ v)
          (tangentOpenEquiv (D.sectionAt x₁).baseNeighborhood ⟨x, hx⟩ w) := by
  simp only [D.gm_apply]
  rw [(D.sectionAt x).pullback_inner_eval (D.sectionAt x).mem_baseNeighborhood
    (tangentOpenEquiv (D.sectionAt x).baseNeighborhood
      ⟨x, (D.sectionAt x).mem_baseNeighborhood⟩ v)
    (tangentOpenEquiv (D.sectionAt x).baseNeighborhood
      ⟨x, (D.sectionAt x).mem_baseNeighborhood⟩ w)]
  rw [(D.sectionAt x₁).pullback_inner_eval hx
    (tangentOpenEquiv (D.sectionAt x₁).baseNeighborhood ⟨x, hx⟩ v)
    (tangentOpenEquiv (D.sectionAt x₁).baseNeighborhood ⟨x, hx⟩ w)]
  obtain ⟨γ, hq₁, hd⟩ := D.sections_agree hx
  rw [hd v, hd w, hq₁, roundInner_sphereDiffeo]

omit [NeZero n] in
theorem gm_coeff (x₀ : D.Q) (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞
      (fun x => D.gm x (frameVec (I := 𝓡 n) x₀ i x) (frameVec (I := 𝓡 n) x₀ j x))
      (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x₀).baseSet := by
  intro x₁ hx₁
  apply ContMDiffAt.contMDiffWithinAt
  refine (contMDiffAt_subtype_iff (U := (D.sectionAt x₁).baseNeighborhood)
    (x := ⟨x₁, (D.sectionAt x₁).mem_baseNeighborhood⟩)).mp ?_
  have hfun : (fun r : (D.sectionAt x₁).baseNeighborhood =>
        D.gm (↑r) (frameVec (I := 𝓡 n) x₀ i ↑r) (frameVec (I := 𝓡 n) x₀ j ↑r))
      = fun r : (D.sectionAt x₁).baseNeighborhood =>
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
          ((roundMetric (E := E) (n := n)).restrictOpen (D.sectionAt x₁).sphereNeighborhood)
          (D.sectionAt x₁).localSection).inner r
          (tangentOpenEquiv (D.sectionAt x₁).baseNeighborhood r (frameVec (I := 𝓡 n) x₀ i ↑r))
          (tangentOpenEquiv (D.sectionAt x₁).baseNeighborhood r (frameVec (I := 𝓡 n) x₀ j ↑r)) := by
    funext r
    exact D.gm_locallyEq r.2 _ _
  rw [hfun]
  exact CovariantDerivative.metric_inner_contMDiffAt
    (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
      ((roundMetric (E := E) (n := n)).restrictOpen (D.sectionAt x₁).sphereNeighborhood)
      (D.sectionAt x₁).localSection)
    (frameVec_sub_cmdiffAt (I := 𝓡 n) (D.sectionAt x₁).baseNeighborhood x₀ i hx₁
      (D.sectionAt x₁).mem_baseNeighborhood)
    (frameVec_sub_cmdiffAt (I := 𝓡 n) (D.sectionAt x₁).baseNeighborhood x₀ j hx₁
      (D.sectionAt x₁).mem_baseNeighborhood)
    (le_refl _)

def gQuot : SmoothRiemannianMetric (𝓡 n) D.Q :=
  (smoothMetric_of_localCoeff (I := 𝓡 n) D.gm D.gm_symm D.gm_pos D.gm_coeff).choose

omit [NeZero n] in
theorem gQuot_inner (x : D.Q) (v w : TangentSpace (𝓡 n) x) :
    D.gQuot.inner x v w = D.gm x v w :=
  (smoothMetric_of_localCoeff (I := 𝓡 n) D.gm D.gm_symm D.gm_pos D.gm_coeff).choose_spec x v w

theorem gQuot_sectional_one (x : D.Q) (X Y : TangentSpace (𝓡 n) x) :
    metricRm04StandardAt (I := 𝓡 n) D.gQuot x X Y Y X =
      D.gQuot.inner x X X * D.gQuot.inner x Y Y
        - D.gQuot.inner x X Y * D.gQuot.inner x X Y := by
  have : IsManifold (𝓡 n) 1 D.Q := inferInstance
  have : NeZero (finrank ℝ (EuclideanSpace ℝ (Fin n))) := by
    rw [finrank_euclideanSpace_fin]; infer_instance
  set S := D.sectionAt x with hS
  have : IsManifold (𝓡 n) 1 ↥S.baseNeighborhood := inferInstance
  have : IsManifold (𝓡 n) 1 ↥S.sphereNeighborhood := inferInstance
  have : IsManifold (𝓡 n) 1 (sphere (0 : E) 1) := inferInstance
  let xW : S.baseNeighborhood := ⟨x, S.mem_baseNeighborhood⟩
  let XW : TangentSpace (𝓡 n) xW := tangentOpenEquiv S.baseNeighborhood xW X
  let YW : TangentSpace (𝓡 n) xW := tangentOpenEquiv S.baseNeighborhood xW Y
  have hXW : mfderiv (𝓡 n) (𝓡 n) (Subtype.val : S.baseNeighborhood → D.Q) xW XW = X :=
    mfderiv_subtype_val_tangentOpenEquiv S.baseNeighborhood xW X
  have hYW : mfderiv (𝓡 n) (𝓡 n) (Subtype.val : S.baseNeighborhood → D.Q) xW YW = Y :=
    mfderiv_subtype_val_tangentOpenEquiv S.baseNeighborhood xW Y
  have hB : metricRm04StandardAt (I := 𝓡 n) D.gQuot x X Y Y X
      = metricRm04StandardAt (I := 𝓡 n) (D.gQuot.restrictOpen S.baseNeighborhood)
          xW XW YW YW XW := by
    exact ((metricRm04StandardAt_restrictOpen (I := 𝓡 n) D.gQuot
      S.baseNeighborhood xW XW YW YW XW).trans
        (congrArg₂ (fun v w : TangentSpace (𝓡 n) x =>
          metricRm04StandardAt (I := 𝓡 n) D.gQuot x v w w v) hXW hYW)).symm
  have hmetric : D.gQuot.restrictOpen S.baseNeighborhood
      = DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
          ((roundMetric (E := E) (n := n)).restrictOpen S.sphereNeighborhood) S.localSection := by
    apply SmoothRiemannianMetric.ext_inner
    intro r v w
    let vQ : TangentSpace (𝓡 n) (r : D.Q) :=
      mfderiv (𝓡 n) (𝓡 n) (Subtype.val : S.baseNeighborhood → D.Q) r v
    let wQ : TangentSpace (𝓡 n) (r : D.Q) :=
      mfderiv (𝓡 n) (𝓡 n) (Subtype.val : S.baseNeighborhood → D.Q) r w
    calc
      (D.gQuot.restrictOpen S.baseNeighborhood).inner r v w = D.gQuot.inner (r : D.Q) vQ wQ := by
        simpa only [vQ, wQ, mfderiv_subtype_val_apply] using!
          SmoothRiemannianMetric.restrictOpen_inner D.gQuot S.baseNeighborhood r v w
      _ = D.gm (r : D.Q) vQ wQ := D.gQuot_inner (r : D.Q) vQ wQ
      _ = (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
          ((roundMetric (E := E) (n := n)).restrictOpen S.sphereNeighborhood)
          S.localSection).inner r (tangentOpenEquiv S.baseNeighborhood r vQ)
            (tangentOpenEquiv S.baseNeighborhood r wQ) := by
        exact D.gm_locallyEq (x₁ := x) r.2 vQ wQ
      _ = (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
          ((roundMetric (E := E) (n := n)).restrictOpen S.sphereNeighborhood)
          S.localSection).inner r v w := by
        rw [show tangentOpenEquiv S.baseNeighborhood r vQ = v from by
              exact tangentOpenEquiv_mfderiv_subtype_val S.baseNeighborhood r v,
          show tangentOpenEquiv S.baseNeighborhood r wQ = w from by
              exact tangentOpenEquiv_mfderiv_subtype_val S.baseNeighborhood r w]
  have hC : metricRm04StandardAt (I := 𝓡 n)
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
          ((roundMetric (E := E) (n := n)).restrictOpen S.sphereNeighborhood)
          S.localSection) xW XW YW YW XW
      = metricRm04StandardAt (I := 𝓡 n) (roundMetric (E := E) (n := n)) (S.toSphere xW)
          (mfderiv (𝓡 n) (𝓡 n) S.toSphere xW XW)
          (mfderiv (𝓡 n) (𝓡 n) S.toSphere xW YW)
          (mfderiv (𝓡 n) (𝓡 n) S.toSphere xW YW)
          (mfderiv (𝓡 n) (𝓡 n) S.toSphere xW XW) := by
    exact (metricRm04StandardAt_pullback_localDiffeo (I := 𝓡 n)
      (roundMetric (E := E) (n := n)) S.sphereNeighborhood S.baseNeighborhood
      S.localSection xW XW YW YW XW).trans
        (congrArg₂ (fun v w : TangentSpace (𝓡 n) (S.toSphere xW) =>
          metricRm04StandardAt (I := 𝓡 n) (roundMetric (E := E) (n := n))
            (S.toSphere xW) v w w v)
          (S.mfderiv_toSphere_apply xW XW).symm
          (S.mfderiv_toSphere_apply xW YW).symm)
  have hbridge : ∀ v w : TangentSpace (𝓡 n) x,
      (roundMetric (E := E) (n := n)).inner (S.toSphere xW)
          (mfderiv (𝓡 n) (𝓡 n) S.toSphere xW (tangentOpenEquiv S.baseNeighborhood xW v))
          (mfderiv (𝓡 n) (𝓡 n) S.toSphere xW (tangentOpenEquiv S.baseNeighborhood xW w))
        = D.gQuot.inner x v w := by
    intro v w
    exact (S.pullback_inner_eval S.mem_baseNeighborhood
      (tangentOpenEquiv S.baseNeighborhood xW v)
      (tangentOpenEquiv S.baseNeighborhood xW w)).symm.trans
        ((D.gm_apply x v w).symm.trans (D.gQuot_inner x v w).symm)
  rw [hmetric] at hB
  exact hB.trans (hC.trans ((roundMetric_sec_value (S.toSphere xW)
    (mfderiv (𝓡 n) (𝓡 n) S.toSphere xW XW)
    (mfderiv (𝓡 n) (𝓡 n) S.toSphere xW YW)).trans
    (congrArg₂ (fun a b : ℝ => a - b)
      (congrArg₂ (fun a b : ℝ => a * b) (hbridge X X) (hbridge Y Y))
      (congrArg (fun a : ℝ => a * a) (hbridge X Y)))))

theorem gQuot_constPosSec :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : D.Q) (X Y : TangentSpace (𝓡 n) x),
      metricRm04StandardAt (I := 𝓡 n) D.gQuot x X Y Y X =
        c * (D.gQuot.inner x X X * D.gQuot.inner x Y Y
          - D.gQuot.inner x X Y * D.gQuot.inner x X Y) := by
  exact ⟨1, one_pos, fun x X Y =>
    (D.gQuot_sectional_one x X Y).trans (one_mul _).symm⟩

theorem gQuot_metricScalarAt_eq_six_mul
    (Dq : RoundSphereQuotient.{0, uQ} (EuclideanSpace ℝ (Fin 4)) 3)
    {c : ℝ}
    (hsec : ∀ (x : Dq.Q) (X Y : TangentSpace (𝓡 3) x),
      metricRm04StandardAt (I := 𝓡 3) Dq.gQuot x X Y Y X =
        c * (Dq.gQuot.inner x X X * Dq.gQuot.inner x Y Y
          - Dq.gQuot.inner x X Y * Dq.gQuot.inner x X Y))
    (x : Dq.Q) : metricScalarAt (I := 𝓡 3) Dq.gQuot x = 6 * c := by
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 3) x) = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    simp
  have hb := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := 𝓡 3) Dq.gQuot x
  rw [hdim] at hb
  obtain ⟨bas, hbas⟩ := hb
  have hentry : ∀ i j : Fin 3,
      metricRm04StandardAt (I := 𝓡 3) Dq.gQuot x (bas j) (bas i) (bas i) (bas j) =
        c * ((if j = j then (1 : ℝ) else 0) * (if i = i then (1 : ℝ) else 0) -
          (if j = i then (1 : ℝ) else 0) * (if j = i then (1 : ℝ) else 0)) := by
    intro i j
    rw [hsec, hbas, hbas, hbas]
  rw [Metric.metricScalarAt_eq_sum_sum_metricRm04At_of_orthonormal Dq.gQuot bas hbas]
  change (∑ i : Fin 3, ∑ j : Fin 3,
    metricRm04StandardAt (I := 𝓡 3) Dq.gQuot x (bas j) (bas i) (bas i) (bas j)) = 6 * c
  simp only [hentry, Fin.sum_univ_three]
  norm_num [(by decide : ¬((0 : Fin 3) = 1)), (by decide : ¬((0 : Fin 3) = 2)),
    (by decide : ¬((1 : Fin 3) = 0)), (by decide : ¬((1 : Fin 3) = 2)),
    (by decide : ¬((2 : Fin 3) = 0)), (by decide : ¬((2 : Fin 3) = 1))]
  ring

theorem exists_roundSphereQuotient_metricScalarAt_const
    (Dq : RoundSphereQuotient (EuclideanSpace ℝ (Fin 4)) 3) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : Dq.Q, metricScalarAt (I := 𝓡 3) Dq.gQuot x = R := by
  classical
  obtain ⟨c, hc, hsec⟩ := Dq.gQuot_constPosSec
  refine ⟨6 * c, by linarith, fun x => ?_⟩
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 3) x) = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    simp
  have hb := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := 𝓡 3) Dq.gQuot x
  rw [hdim] at hb
  obtain ⟨bas, hbas⟩ := hb
  have hentry : ∀ i j : Fin 3,
      metricRm04StandardAt (I := 𝓡 3) Dq.gQuot x (bas j) (bas i) (bas i) (bas j) =
        c * ((if j = j then (1 : ℝ) else 0) * (if i = i then (1 : ℝ) else 0) -
          (if j = i then (1 : ℝ) else 0) * (if j = i then (1 : ℝ) else 0)) := by
    intro i j
    rw [hsec, hbas, hbas, hbas]
  rw [Metric.metricScalarAt_eq_sum_sum_metricRm04At_of_orthonormal Dq.gQuot bas hbas]
  change (∑ i : Fin 3, ∑ j : Fin 3,
    metricRm04StandardAt (I := 𝓡 3) Dq.gQuot x (bas j) (bas i) (bas i) (bas j)) = 6 * c
  simp only [hentry, Fin.sum_univ_three]
  norm_num [(by decide : ¬((0 : Fin 3) = 1)), (by decide : ¬((0 : Fin 3) = 2)),
    (by decide : ¬((1 : Fin 3) = 0)), (by decide : ¬((1 : Fin 3) = 2)),
    (by decide : ¬((2 : Fin 3) = 0)), (by decide : ¬((2 : Fin 3) = 1))]
  ring

end RoundSphereQuotient

end Geometry
end DifferentialGeometry

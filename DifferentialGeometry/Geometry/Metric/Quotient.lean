module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Homotopy.Lifting
public import DifferentialGeometry.Geometry.Metric.Completeness
public import DifferentialGeometry.Geometry.Metric.Construction.BumpExtension
public import DifferentialGeometry.Topology.Covering.DeckDiffeomorph
public import DifferentialGeometry.Topology.Covering.DeckAction
public import DifferentialGeometry.Topology.Covering.Smooth.LocalDiffeomorph
public import DifferentialGeometry.Geometry.DifferentialForm.Descent
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Group.Subgroup.Actions
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.NNReal.Basic
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.Algebra.SMul
import all Mathlib.Geometry.Manifold.Instances.Quotient
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.CompleteLattice.Basic
import all Mathlib.Order.Filter.AtTopBot.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.EMetricSpace.Basic
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Separation.Regular
import all Mathlib.Topology.VectorBundle.Constructions

@[expose] public section

noncomputable section

namespace DifferentialGeometry

open Bundle _root_.Manifold Set TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N]

noncomputable def localPushInner
    (g : SmoothRiemannianMetric I M) (f : M → N)
    (hf : IsLocalDiffeomorph I I ∞ f) (x : M) :
    TangentSpace I (f x) →L[Real] TangentSpace I (f x) →L[Real] Real :=
  let D : TangentSpace I (f x) →L[Real] TangentSpace I x :=
    (hf.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x).symm
  (ContinuousLinearMap.precomp Real D).comp ((g.inner x).comp D)

omit [FiniteDimensional Real E] [IsManifold I ∞ N] in
theorem localPushInner_apply
    (g : SmoothRiemannianMetric I M) (f : M → N)
    (hf : IsLocalDiffeomorph I I ∞ f) (x : M)
    (v w : TangentSpace I (f x)) :
    localPushInner g f hf x v w =
      g.inner x
        ((hf.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x).symm v)
        ((hf.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x).symm w) := by
  simp only [localPushInner, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply]
  rfl

omit [FiniteDimensional Real E] [IsManifold I ∞ N] in
private theorem cast_bilinear_symm
    {x y : N} (hxy : x = y)
    (b : TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real)
    (hb : ∀ v w, b v w = b w v) (v w : TangentSpace I y) :
    (hxy ▸ b) v w = (hxy ▸ b) w v := by
  cases hxy
  exact hb v w

omit [FiniteDimensional Real E] [IsManifold I ∞ N] in
private theorem cast_bilinear_pos
    {x y : N} (hxy : x = y)
    (b : TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real)
    (hb : ∀ v, v ≠ 0 → 0 < b v v) (v : TangentSpace I y) (hv : v ≠ 0) :
    0 < (hxy ▸ b) v v := by
  cases hxy
  exact hb v hv

omit [FiniteDimensional Real E] [IsManifold I ∞ N] in
private theorem cast_continuousLinearEquiv_apply
    {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module Real V]
    {x y : N} (hxy : x = y)
    (e : V ≃L[Real] TangentSpace I x) (v : V) :
    (hxy ▸ e) v = hxy ▸ e v := by
  cases hxy
  rfl

def metricFiberCompatible
    (g : SmoothRiemannianMetric I M) (f : M → N)
    (hf : IsLocalDiffeomorph I I ∞ f) : Prop :=
  ∀ (x y : M) (hxy : f x = f y),
    hxy ▸ localPushInner g f hf x = localPushInner g f hf y

theorem pullbackMetric_localPullMetric_of_comp_eq
    [T2Space M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {P : Type*} [TopologicalSpace P] [ChartedSpace G P] [IsManifold J ∞ P]
    (g : SmoothRiemannianMetric J P) (f : M → P)
    (hf : IsLocalDiffeomorph I J ∞ f) (Φ : M ≃ₘ⟮I, I⟯ M)
    (hcomp : f ∘ (Φ : M → M) = f) :
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (localPullMetric g f hf) Φ = localPullMetric g f hf := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner, localPullMetric_inner, localPullMetric_inner]
  have hd := mfderiv_comp x
    (hf.contMDiff.mdifferentiableAt (by simp))
    (Φ.contMDiff.mdifferentiableAt (by simp))
  have hv := ContinuousLinearMap.ext_iff.mp hd v
  have hw := ContinuousLinearMap.ext_iff.mp hd w
  simp only [ContinuousLinearMap.comp_apply] at hv hw
  rw [← hv, ← hw]
  exact congrArg (fun f : M → P =>
    g.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w)) hcomp

noncomputable def chosenPreimage
    {f : M → N} (hsurj : Function.Surjective f) (y : N) : M :=
  Classical.choose (hsurj y)

noncomputable def descendedInner
    (g : SmoothRiemannianMetric I M) (f : M → N)
    (hf : IsLocalDiffeomorph I I ∞ f)
    (hsurj : Function.Surjective f) (y : N) :
    TangentSpace I y →L[Real] TangentSpace I y →L[Real] Real :=
  Classical.choose_spec (hsurj y) ▸
    localPushInner g f hf (chosenPreimage hsurj y)

omit [FiniteDimensional Real E] [IsManifold I ∞ N] in
theorem descendedInner_eq_localPushInner
    (g : SmoothRiemannianMetric I M) (f : M → N)
    (hf : IsLocalDiffeomorph I I ∞ f)
    (hsurj : Function.Surjective f)
    (hcompat : metricFiberCompatible g f hf) (x : M) :
    descendedInner g f hf hsurj (f x) = localPushInner g f hf x := by
  exact hcompat (chosenPreimage hsurj (f x)) x
    (Classical.choose_spec (hsurj (f x)))

omit [FiniteDimensional Real E] [IsManifold I ∞ N] in
theorem descendedInner_eq_localPushInner_of_eq
    (g : SmoothRiemannianMetric I M) (f : M → N)
    (hf : IsLocalDiffeomorph I I ∞ f)
    (hsurj : Function.Surjective f)
    (hcompat : metricFiberCompatible g f hf)
    (x : M) (y : N) (hxy : f x = y) :
    descendedInner g f hf hsurj y = hxy ▸ localPushInner g f hf x := by
  cases hxy
  exact descendedInner_eq_localPushInner g f hf hsurj hcompat x

omit [FiniteDimensional Real E] [IsManifold I ∞ N] in
theorem cast_localPushInner_apply
    (g : SmoothRiemannianMetric I M) (f : M → N)
    (hf : IsLocalDiffeomorph I I ∞ f)
    (x : M) (y : N) (hxy : f x = y)
    (v w : TangentSpace I y) :
    (hxy ▸ localPushInner g f hf x) v w =
      g.inner x
        ((hxy ▸ hf.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x).symm v)
        ((hxy ▸ hf.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x).symm w) := by
  cases hxy
  exact localPushInner_apply g f hf x v w

omit [IsManifold I ∞ N] in
theorem localPushInner_eq_of_fiber_preserving_isometry
    [T2Space M]
    (g : SmoothRiemannianMetric I M) (f : M → N)
    (hf : IsLocalDiffeomorph I I ∞ f)
    (Phi : M ≃ₘ⟮I, I⟯ M)
    (hcomp : f ∘ (Phi : M → M) = f)
    (hmetric : DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Phi = g)
    (x : M) :
    congrFun hcomp x ▸ localPushInner g f hf (Phi x) =
      localPushInner g f hf x := by
  let hmap : f (Phi x) = f x := congrFun hcomp x
  let A : TangentSpace I (Phi x) ≃L[Real] TangentSpace I (f x) :=
    hmap ▸ hf.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (Phi x)
  let B : TangentSpace I x ≃L[Real] TangentSpace I (f x) :=
    hf.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x
  let C : TangentSpace I x ≃L[Real] TangentSpace I (Phi x) :=
    Phi.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x
  have hchain := mfderiv_comp x
    (hf.contMDiff.mdifferentiableAt (WithTop.coe_ne_zero.mpr ENat.top_ne_zero))
    (Phi.contMDiff.mdifferentiableAt (WithTop.coe_ne_zero.mpr ENat.top_ne_zero))
  rw [hcomp] at hchain
  have hAC (u : TangentSpace I x) : A (C u) = B u := by
    have hu := ContinuousLinearMap.ext_iff.mp hchain u
    change A (C u) = B u
    dsimp only [A, B, C]
    rw [cast_continuousLinearEquiv_apply]
    change hmap ▸ mfderiv I I f (Phi x) (mfderiv I I Phi x u) =
      mfderiv I I f x u
    exact DifferentialForm.cast_tangent_eq_of_heq hmap _ _ (heq_of_eq hu.symm)
  have hinv (v : TangentSpace I (f x)) : A.symm v = C (B.symm v) := by
    apply A.injective
    rw [A.apply_symm_apply, hAC, B.apply_symm_apply]
  have hisometry (u z : TangentSpace I x) :
      g.inner (Phi x) (C u) (C z) = g.inner x u z := by
    have h := DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner g Phi x u z
    rw [hmetric] at h
    change g.inner (Phi x) (mfderiv I I Phi x u)
      (mfderiv I I Phi x z) = g.inner x u z
    exact h.symm
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [cast_localPushInner_apply, localPushInner_apply]
  change g.inner (Phi x) (A.symm v) (A.symm w) =
    g.inner x (B.symm v) (B.symm w)
  rw [hinv, hinv]
  exact hisometry (B.symm v) (B.symm w)

omit [IsManifold I ∞ N] in
theorem metricFiberCompatible_of_coveringDeckGroup_invariant
    [T2Space M] [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (f : M → N)
    (hf : IsLocalDiffeomorph I I ∞ f) (hcover : IsCoveringMap f)
    (hinvariant : ∀ γ : coveringDeckGroup f,
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g (coveringDeckGroupDiffeomorph hf γ) = g) :
    metricFiberCompatible g f hf := by
  intro x y hxy
  obtain ⟨γ, hγ⟩ := (coveringDeckGroup_apply_eq_iff hcover).mp hxy
  subst x
  let Φ := coveringDeckGroupDiffeomorph hf γ
  have hcomp : f ∘ (Φ : M → M) = f := by
    funext z
    exact coveringDeckGroup_map γ z
  exact localPushInner_eq_of_fiber_preserving_isometry g f hf Φ hcomp (hinvariant γ) y

omit [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] in
theorem metricFiberCompatible_quotientMk_of_invariant
    {G : Type*} [Group G] [MulAction G M]
    [ProperlyDiscontinuousSMul G M] [ContinuousConstSMul G M]
    [IsCancelSMul G M] [T2Space M] [LocallyCompactSpace M]
    [ContMDiffConstSMul I ∞ G M]
    (g : SmoothRiemannianMetric I M)
    (hinvariant : ∀ gamma : G,
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g
        (MulAction.smulDiffeomorph (n := ∞) I gamma) = g) :
    metricFiberCompatible g
      (Quotient.mk'' : M → MulAction.orbitRel.Quotient G M)
      (MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul
        (n := ∞) I) := by
  let q : M → MulAction.orbitRel.Quotient G M := Quotient.mk''
  let hq : IsLocalDiffeomorph I I ∞ q :=
    MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul I
  change metricFiberCompatible g q hq
  intro x y hxy
  obtain ⟨gamma, hgamma⟩ :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.apply_eq_iff_mem_orbit.mp
      hxy
  subst x
  let Phi : M ≃ₘ⟮I, I⟯ M :=
    MulAction.smulDiffeomorph (n := ∞) I gamma
  have hcomp : q ∘ (Phi : M → M) = q := by
    funext z
    exact MulAction.orbitRel.Quotient.quotient_smul_eq
  exact localPushInner_eq_of_fiber_preserving_isometry
    g q hq Phi hcomp (hinvariant gamma) y

omit [FiniteDimensional Real E] [IsManifold I ∞ N] in
theorem descendedInner_symm
    (g : SmoothRiemannianMetric I M) (f : M → N)
    (hf : IsLocalDiffeomorph I I ∞ f)
    (hsurj : Function.Surjective f) (y : N)
    (v w : TangentSpace I y) :
    descendedInner g f hf hsurj y v w =
      descendedInner g f hf hsurj y w v := by
  let x := chosenPreimage hsurj y
  let hxy : f x = y := Classical.choose_spec (hsurj y)
  change (hxy ▸ localPushInner g f hf x) v w =
    (hxy ▸ localPushInner g f hf x) w v
  apply cast_bilinear_symm hxy
  intro a b
  rw [localPushInner_apply, localPushInner_apply]
  exact g.symm x _ _

omit [FiniteDimensional Real E] [IsManifold I ∞ N] in
theorem descendedInner_pos
    (g : SmoothRiemannianMetric I M) (f : M → N)
    (hf : IsLocalDiffeomorph I I ∞ f)
    (hsurj : Function.Surjective f) (y : N)
    (v : TangentSpace I y) (hv : v ≠ 0) :
    0 < descendedInner g f hf hsurj y v v := by
  let x := chosenPreimage hsurj y
  let hxy : f x = y := Classical.choose_spec (hsurj y)
  change 0 < (hxy ▸ localPushInner g f hf x) v v
  apply cast_bilinear_pos hxy _ _ v hv
  intro a ha
  rw [localPushInner_apply]
  apply g.pos
  exact (hf.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x).symm.map_ne_zero_iff.mpr ha

noncomputable def tangentOpenEquiv
    (U : Opens N) (x : U) :
    TangentSpace I (x : N) ≃L[Real] TangentSpace I x :=
  (tangentSpaceModelContinuousLinearEquiv (I := I) (x : N)).trans
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm

omit [FiniteDimensional Real E] [IsManifold I ∞ N] in
theorem mfderiv_subtype_val_tangentOpenEquiv
    (U : Opens N) (x : U) (v : TangentSpace I (x : N)) :
    mfderiv I I (Subtype.val : U → N) x (tangentOpenEquiv U x v) = v := by
  rw [mfderiv_subtype_val_apply]
  apply (tangentSpaceModelContinuousLinearEquiv (I := I) (x : N)).injective
  change tangentSpaceModelContinuousLinearEquiv (I := I) (x : N)
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
        (tangentSpaceModelContinuousLinearEquiv (I := I) (x : N) v)) =
    tangentSpaceModelContinuousLinearEquiv (I := I) (x : N) v
  rw [tangentSpaceModelContinuousLinearEquiv_symm_apply]
  exact tangentSpaceModelContinuousLinearEquiv_apply (I := I) (x : N) v

structure LocalSection
    (I : ModelWithCorners Real E H)
    (f : M → N) (y : N) where
  U : Opens N
  V : Opens M
  s : U ≃ₘ⟮I, I⟯ V
  mem : y ∈ U
  isSec : ∀ z : U, f ((s z : V) : M) = (z : N)

noncomputable def LocalSection.ofLocal
    (f : M → N) (hf : IsLocalDiffeomorph I I ∞ f)
    (hsurj : Function.Surjective f) (y : N) : LocalSection I f y := by
  let x := chosenPreimage hsurj y
  have hxy : f x = y := Classical.choose_spec (hsurj y)
  let hex : ∃ Φ : PartialDiffeomorph I I M N ∞, x ∈ Φ.source ∧ Set.EqOn f Φ Φ.source := by
    show ∃ Φ : PartialDiffeomorph I I M N ∞, x ∈ Φ.source ∧ Set.EqOn f Φ Φ.source
    exact hf x
  let Phi := Classical.choose hex
  have hx : x ∈ Phi.source := (Classical.choose_spec hex).1
  have hPhi : Set.EqOn f Phi Phi.source := (Classical.choose_spec hex).2
  let V : Opens M := ⟨Phi.source, Phi.open_source⟩
  let U : Opens N :=
    ⟨(Phi : M → N) '' (V : Set M), image_opens_isOpen Phi Set.Subset.rfl⟩
  let e : V ≃ₘ⟮I, I⟯ U :=
    DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo Phi Set.Subset.rfl
  refine
    { U := U
      V := V
      s := e.symm
      mem := ?_
      isSec := ?_ }
  · exact ⟨x, hx, (hPhi hx).symm.trans hxy⟩
  · intro z
    have hz : (((e.symm z : V) : M)) ∈ Phi.source := (e.symm z).2
    calc
      f ((e.symm z : V) : M) = Phi ((e.symm z : V) : M) := hPhi hz
      _ = (z : N) := congrArg Subtype.val (e.apply_symm_apply z)

namespace LocalSection

variable {f : M → N} {y : N} (S : LocalSection I f y)

def toSource : S.U → M := fun z => ((S.s z : S.V) : M)

omit [FiniteDimensional Real E] [IsManifold I ∞ M] [IsManifold I ∞ N] in
theorem toSource_contMDiff : ContMDiff I I ∞ S.toSource := by
  exact (contMDiff_subtype_val (I := I)).comp S.s.contMDiff

omit [FiniteDimensional Real E] [IsManifold I ∞ M] [IsManifold I ∞ N] in
theorem mfderiv_toSource_apply
    (z : S.U) (v : TangentSpace I z) :
    mfderiv I I S.toSource z v = mfderiv I I S.s z v := by
  have hval : MDifferentiableAt I I
      (Subtype.val : S.V → M) (S.s z) :=
    (contMDiff_subtype_val (I := I)).mdifferentiableAt (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
  have hs : MDifferentiableAt I I (S.s : S.U → S.V) z :=
    S.s.contMDiff.mdifferentiableAt (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
  rw [show S.toSource = (Subtype.val : S.V → M) ∘ (S.s : S.U → S.V) from rfl,
    mfderiv_comp_apply z hval hs v, mfderiv_subtype_val_apply]

omit [FiniteDimensional Real E] [IsManifold I ∞ M] [IsManifold I ∞ N] in
theorem dproj_sec
    (hf : IsLocalDiffeomorph I I ∞ f) (z : S.U) :
    (mfderiv I I f (S.toSource z)).comp (mfderiv I I S.toSource z) =
      mfderiv I I (Subtype.val : S.U → N) z := by
  have hcomp := mfderiv_comp z
    (hf.contMDiff.mdifferentiableAt (WithTop.coe_ne_zero.mpr ENat.top_ne_zero))
    (S.toSource_contMDiff.mdifferentiableAt (WithTop.coe_ne_zero.mpr ENat.top_ne_zero))
  have heq : f ∘ S.toSource = (Subtype.val : S.U → N) := by
    funext z'
    exact S.isSec z'
  rw [heq] at hcomp
  exact hcomp.symm

omit [FiniteDimensional Real E] [IsManifold I ∞ M] [IsManifold I ∞ N] in
theorem inverse_mfderiv_eq
    (hf : IsLocalDiffeomorph I I ∞ f) (z : S.U)
    (hsec : f (S.toSource z) = (z : N))
    (v : TangentSpace I (z : N)) :
    (hsec ▸ hf.mfderivToContinuousLinearEquiv
        (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (S.toSource z)).symm v =
      mfderiv I I S.toSource z (tangentOpenEquiv S.U z v) := by
  have hright := ContinuousLinearMap.ext_iff.mp (S.dproj_sec hf z)
    (tangentOpenEquiv S.U z v)
  simp only [ContinuousLinearMap.comp_apply] at hright
  rw [hsec] at hright
  rw [mfderiv_subtype_val_tangentOpenEquiv] at hright
  let D : TangentSpace I (S.toSource z) ≃L[Real] TangentSpace I (z : N) :=
    hsec ▸ hf.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (S.toSource z)
  change D.symm v = mfderiv I I S.toSource z (tangentOpenEquiv S.U z v)
  apply D.symm_apply_eq.mpr
  rw [show D (mfderiv I I S.toSource z (tangentOpenEquiv S.U z v)) =
      hsec ▸ (hf.mfderivToContinuousLinearEquiv
        (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (S.toSource z))
          (mfderiv I I S.toSource z (tangentOpenEquiv S.U z v)) by
        exact cast_continuousLinearEquiv_apply hsec _ _]
  have heq :
      (hf.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (S.toSource z))
          (mfderiv I I S.toSource z (tangentOpenEquiv S.U z v)) =
        mfderiv I I f (S.toSource z)
          (mfderiv I I S.toSource z (tangentOpenEquiv S.U z v)) := by
    have hcoe := hf.mfderivToContinuousLinearEquiv_coe
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (S.toSource z)
    exact congrArg
      (fun L : TangentSpace I (S.toSource z) →L[Real]
          TangentSpace I (f (S.toSource z)) =>
        L (mfderiv I I S.toSource z (tangentOpenEquiv S.U z v))) hcoe
  rw [heq]
  exact (DifferentialForm.cast_tangent_eq_of_heq hsec _ _ (heq_of_eq hright)).symm

theorem pullback_inner_eval
    [T2Space M] [T2Space N]
    (g : SmoothRiemannianMetric I M) (z : S.U)
    (v w : TangentSpace I z) :
    (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
        (g.restrictOpen (I := I) S.V) S.s).inner z v w =
      g.inner (S.toSource z)
        (mfderiv I I S.toSource z v)
        (mfderiv I I S.toSource z w) := by
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner,
    SmoothRiemannianMetric.restrictOpen_inner,
    S.mfderiv_toSource_apply, S.mfderiv_toSource_apply]
  rfl

theorem descendedInner_locally_eq
    [T2Space M] [T2Space N]
    (g : SmoothRiemannianMetric I M)
    (hf : IsLocalDiffeomorph I I ∞ f)
    (hsurj : Function.Surjective f)
    (hcompat : metricFiberCompatible g f hf)
    (z : S.U) (v w : TangentSpace I (z : N)) :
    descendedInner g f hf hsurj (z : N) v w =
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
        (g.restrictOpen (I := I) S.V) S.s).inner z
          (tangentOpenEquiv S.U z v) (tangentOpenEquiv S.U z w) := by
  have hsec := S.isSec z
  change f (S.toSource z) = (z : N) at hsec
  rw [show descendedInner g f hf hsurj (z : N) =
      hsec ▸ localPushInner g f hf (S.toSource z) from
        descendedInner_eq_localPushInner_of_eq
          g f hf hsurj hcompat (S.toSource z) (z : N) hsec]
  rw [cast_localPushInner_apply, S.pullback_inner_eval]
  rw [S.inverse_mfderiv_eq hf z hsec,
    S.inverse_mfderiv_eq hf z hsec]

end LocalSection

theorem descendedInner_coeff
    [T2Space M] [T2Space N]
    (g : SmoothRiemannianMetric I M) (f : M → N)
    (hf : IsLocalDiffeomorph I I ∞ f)
    (hsurj : Function.Surjective f)
    (hcompat : metricFiberCompatible g f hf)
    (x₀ : N) (i j : Fin (Module.finrank Real E)) :
    ContMDiffOn I (modelWithCornersSelf Real Real) ∞
      (fun x => descendedInner g f hf hsurj x
        (Geometry.frameVec (I := I) x₀ i x)
        (Geometry.frameVec (I := I) x₀ j x))
      (trivializationAt E (TangentSpace I) x₀).baseSet := by
  intro y hy
  let S := LocalSection.ofLocal f hf hsurj y
  apply ContMDiffAt.contMDiffWithinAt
  refine (contMDiffAt_subtype_iff (U := S.U)
    (x := ⟨y, S.mem⟩)).mp ?_
  have hfun :
      (fun z : S.U => descendedInner g f hf hsurj (z : N)
        (Geometry.frameVec (I := I) x₀ i (z : N))
        (Geometry.frameVec (I := I) x₀ j (z : N))) =
      fun z : S.U =>
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
          (g.restrictOpen (I := I) S.V) S.s).inner z
          (tangentOpenEquiv S.U z
            (Geometry.frameVec (I := I) x₀ i (z : N)))
          (tangentOpenEquiv S.U z
            (Geometry.frameVec (I := I) x₀ j (z : N))) := by
    funext z
    exact S.descendedInner_locally_eq g hf hsurj hcompat z _ _
  rw [hfun]
  exact CovariantDerivative.metric_inner_contMDiffAt
    (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
      (g.restrictOpen (I := I) S.V) S.s)
    (Geometry.frameVec_sub_cmdiffAt (I := I) S.U x₀ i hy S.mem)
    (Geometry.frameVec_sub_cmdiffAt (I := I) S.U x₀ j hy S.mem)
    (le_refl _)

noncomputable def descendedMetric
    [T2Space M] [T2Space N]
    (g : SmoothRiemannianMetric I M) (f : M → N)
    (hf : IsLocalDiffeomorph I I ∞ f)
    (hsurj : Function.Surjective f)
    (hcompat : metricFiberCompatible g f hf) :
    SmoothRiemannianMetric I N :=
  (Geometry.smoothMetric_of_localCoeff
    (descendedInner g f hf hsurj)
    (descendedInner_symm g f hf hsurj)
    (descendedInner_pos g f hf hsurj)
    (descendedInner_coeff g f hf hsurj hcompat)).choose

theorem descendedMetric_inner
    [T2Space M] [T2Space N]
    (g : SmoothRiemannianMetric I M) (f : M → N)
    (hf : IsLocalDiffeomorph I I ∞ f)
    (hsurj : Function.Surjective f)
    (hcompat : metricFiberCompatible g f hf)
    (y : N) (v w : TangentSpace I y) :
    (descendedMetric g f hf hsurj hcompat).inner y v w =
      descendedInner g f hf hsurj y v w :=
  (Geometry.smoothMetric_of_localCoeff
    (descendedInner g f hf hsurj)
    (descendedInner_symm g f hf hsurj)
    (descendedInner_pos g f hf hsurj)
    (descendedInner_coeff g f hf hsurj hcompat)).choose_spec y v w

theorem localPullMetric_descendedMetric
    [T2Space M] [T2Space N]
    (g : SmoothRiemannianMetric I M) (f : M → N)
    (hf : IsLocalDiffeomorph I I ∞ f)
    (hsurj : Function.Surjective f)
    (hcompat : metricFiberCompatible g f hf) :
    localPullMetric (descendedMetric g f hf hsurj hcompat) f hf = g := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [localPullMetric_inner, descendedMetric_inner,
    descendedInner_eq_localPushInner g f hf hsurj hcompat,
    localPushInner_apply]
  let D := hf.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x
  change g.inner x (D.symm (mfderiv I I f x v))
      (D.symm (mfderiv I I f x w)) = g.inner x v w
  have hcoe : (D : TangentSpace I x →L[Real] TangentSpace I (f x)) =
      mfderiv I I f x := hf.mfderivToContinuousLinearEquiv_coe (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x
  rw [← hcoe]
  have hv : D.symm ((D : TangentSpace I x →L[Real]
      TangentSpace I (f x)) v) = v := D.symm_apply_apply v
  have hw : D.symm ((D : TangentSpace I x →L[Real]
      TangentSpace I (f x)) w) = w := D.symm_apply_apply w
  rw [hv, hw]

theorem localPullMetric_injective_of_surjective
    [T2Space M]
    (f : M → N) (hf : IsLocalDiffeomorph I I ∞ f)
    (hsurj : Function.Surjective f)
    {g h : SmoothRiemannianMetric I N}
    (heq : localPullMetric g f hf = localPullMetric h f hf) : g = h := by
  apply SmoothRiemannianMetric.ext_inner
  intro y v w
  obtain ⟨x, rfl⟩ := hsurj y
  let D := hf.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x
  have hinner := congrArg
    (fun k : SmoothRiemannianMetric I M =>
      k.inner x (D.symm v) (D.symm w)) heq
  rw [localPullMetric_inner, localPullMetric_inner] at hinner
  have hcoe : (D : TangentSpace I x →L[Real] TangentSpace I (f x)) =
      mfderiv I I f x := hf.mfderivToContinuousLinearEquiv_coe (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x
  rw [← hcoe] at hinner
  have hv : (D : TangentSpace I x →L[Real]
      TangentSpace I (f x)) (D.symm v) = v := D.apply_symm_apply v
  have hw : (D : TangentSpace I x →L[Real]
      TangentSpace I (f x)) (D.symm w) = w := D.apply_symm_apply w
  rw [hv, hw] at hinner
  exact hinner

theorem exists_unique_metric_of_surjective_localDiffeomorph
    [T2Space M] [T2Space N]
    (g : SmoothRiemannianMetric I M) (f : M → N)
    (hf : IsLocalDiffeomorph I I ∞ f)
    (hsurj : Function.Surjective f)
    (hcompat : metricFiberCompatible g f hf) :
    ∃! h : SmoothRiemannianMetric I N, localPullMetric h f hf = g := by
  refine ⟨descendedMetric g f hf hsurj hcompat,
    localPullMetric_descendedMetric g f hf hsurj hcompat, ?_⟩
  intro h hh
  exact localPullMetric_injective_of_surjective f hf hsurj
    (hh.trans (localPullMetric_descendedMetric g f hf hsurj hcompat).symm)

section CoveringCompleteness

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
variable {G : Type*} [TopologicalSpace G]
variable {J : ModelWithCorners Real F G}
variable {P : Type*} [TopologicalSpace P] [ChartedSpace G P]
  [IsManifold J ∞ P]

private theorem exists_lift_edist_lt
    [T2Space M]
    (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J P)
    {f : M → P}
    (hf : IsLocalDiffeomorph I J ∞ f)
    (hcover : IsCoveringMap f)
    (hpull : localPullMetric h f hf = g)
    {r : ENNReal} {x : M} {y z : P}
    (hxy : f x = y)
    (hdist : riemannianEDistOf (I := J) h y z < r) :
    ∃ x' : M, f x' = z ∧
      riemannianEDistOf (I := I) g x x' < r := by
  rw [edistOf_iInf] at hdist
  simp only [iInf_lt_iff, exists_prop] at hdist
  obtain ⟨gamma, hgamma, hgammaLen⟩ := hdist
  let gammaLiftC := hcover.liftPath gamma.toContinuousMap x
    (gamma.source.trans hxy.symm)
  let x' : M := gammaLiftC 1
  let gammaLift : Path x x' :=
    { toContinuousMap := gammaLiftC
      source' := hcover.liftPath_zero gamma.toContinuousMap x
        (gamma.source.trans hxy.symm)
      target' := rfl }
  have hproj : f ∘ (gammaLift : unitInterval → M) = gamma :=
    hcover.liftPath_lifts gamma.toContinuousMap x
      (gamma.source.trans hxy.symm)
  have hgammaLift : CMDiff 1 gammaLift := by
    refine hf.contMDiff_of_continuous_of_comp gammaLift.continuous ?_ (by norm_num)
    rw [hproj]
    exact hgamma
  have hx' : f x' = z := by
    exact (congrFun hproj 1).trans gamma.target
  refine ⟨x', hx', lt_of_le_of_lt ?_ hgammaLen⟩
  rw [edistOf_iInf]
  refine iInf_le_of_le gammaLift (iInf_le_of_le hgammaLift ?_)
  apply le_of_eq
  rw [← hproj]
  apply MeasureTheory.lintegral_congr
  intro t
  have hder := mfderiv_comp_apply t
    (hf.contMDiff.contMDiffAt.mdifferentiableAt (by norm_num))
    (hgammaLift.contMDiffAt.mdifferentiableAt (by norm_num)) 1
  congr 2
  calc
    g.inner (gammaLift t) (mfderiv% gammaLift t 1)
        (mfderiv% gammaLift t 1) =
        (localPullMetric h f hf).inner (gammaLift t)
          (mfderiv% gammaLift t 1) (mfderiv% gammaLift t 1) := by
      rw [hpull]
    _ = h.inner (f (gammaLift t))
          (mfderiv I J f (gammaLift t) (mfderiv% gammaLift t 1))
          (mfderiv I J f (gammaLift t) (mfderiv% gammaLift t 1)) :=
      localPullMetric_inner h f hf _ _ _
    _ = h.inner ((f ∘ (gammaLift : unitInterval → M)) t)
          (mfderiv% (f ∘ (gammaLift : unitInterval → M)) t 1)
          (mfderiv% (f ∘ (gammaLift : unitInterval → M)) t 1) := by
      simp only [Function.comp_apply]
      rw [hder]

theorem le_edistOf_of_coveringMap_localPullMetric
    [T2Space M]
    (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J P)
    {f : M → P}
    (hf : IsLocalDiffeomorph I J ∞ f)
    (hcover : IsCoveringMap f)
    (hpull : localPullMetric h f hf = g)
    {r : ENNReal} (x : M) (z : P)
    (hlower : ∀ x' : M, f x' = z → r ≤ riemannianEDistOf (I := I) g x x') :
    r ≤ riemannianEDistOf (I := J) h (f x) z := by
  by_contra! hlt
  obtain ⟨x', hx', hshort⟩ := exists_lift_edist_lt g h hf hcover hpull rfl hlt
  exact (not_lt_of_ge (hlower x' hx')) hshort

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem RiemannianMetricComplete.of_coveringMap_localPullMetric
    [FiniteDimensional Real F]
    [T2Space M] [SigmaCompactSpace M]
    [T2Space P] [SigmaCompactSpace P]
    (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J P)
    {f : M → P}
    (hf : IsLocalDiffeomorph I J ∞ f)
    (hcover : IsCoveringMap f)
    (hsurj : Function.Surjective f)
    (hpull : localPullMetric h f hf = g)
    (hg : RiemannianMetricComplete (I := I) g) :
    RiemannianMetricComplete (I := J) h := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace Real E
  let _ : CompleteSpace F := FiniteDimensional.completeSpace Real F
  let : IsManifold J 1 P :=
    IsManifold.of_le (I := J) (M := P) (n := ∞)
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : TopologicalSpace.MetrizableSpace P := Manifold.metrizableSpace J P
  let : T3Space P := inferInstance
  refine ⟨?_⟩
  let : RiemannianBundle (fun y : P => TangentSpace J y) :=
    ⟨h.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle F
      (fun y : P => TangentSpace J y) :=
    ⟨h.inner, h.contMDiff.continuous, by intro y v w; rfl⟩
  let : EMetricSpace P := EMetricSpace.ofRiemannianMetric J P
  refine EMetric.complete_of_cauchySeq_tendsto (γ := P) fun s hs => ?_
  let d : ℕ → NNReal := fun n => (2⁻¹ : NNReal) ^ n
  have hdPos (n : ℕ) : 0 < (d n : ENNReal) := by
    positivity
  obtain ⟨phi, hphiMono, hphiStep⟩ :=
    hs.subseq_mem (fun n => edist_mem_uniformity (hdPos n))
  have htargetStep (n : ℕ) :
      riemannianEDistOf (I := J) h (s (phi n)) (s (phi (n + 1))) <
        (d n : ENNReal) := by
    change edist (s (phi n)) (s (phi (n + 1))) < (d n : ENNReal)
    rw [edist_comm]
    exact hphiStep n
  let x0 : {x : M // f x = s (phi 0)} :=
    ⟨Classical.choose (hsurj (s (phi 0))),
      Classical.choose_spec (hsurj (s (phi 0)))⟩
  have hnext (n : ℕ) (x : {x : M // f x = s (phi n)}) :
      ∃ y : M, f y = s (phi (n + 1)) ∧
        riemannianEDistOf (I := I) g x y < (d n : ENNReal) :=
    exists_lift_edist_lt g h hf hcover hpull x.property (htargetStep n)
  let next (n : ℕ) (x : {x : M // f x = s (phi n)}) :
      {y : M // f y = s (phi (n + 1)) ∧
        riemannianEDistOf (I := I) g x y < (d n : ENNReal)} :=
    ⟨Classical.choose (hnext n x), Classical.choose_spec (hnext n x)⟩
  let x : (n : ℕ) → {x : M // f x = s (phi n)} := fun n =>
    Nat.rec (motive := fun k => {x : M // f x = s (phi k)}) x0
      (fun k xk => ⟨(next k xk).1, (next k xk).2.1⟩) n
  let : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞)
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun y : M => TangentSpace I y) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E
      (fun y : M => TangentSpace I y) :=
    ⟨g.inner, g.contMDiff.continuous, by intro y v w; rfl⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := hg.complete
  have hxStep (n : ℕ) : edist (x n : M) (x (n + 1) : M) ≤ (d n : ENNReal) := by
    change riemannianEDistOf (I := I) g (x n : M) (x (n + 1) : M) ≤
      (d n : ENNReal)
    change riemannianEDistOf (I := I) g (x n : M) (next n (x n)).1 ≤
      (d n : ENNReal)
    exact (next n (x n)).2.2.le
  have hdSummable : Summable d := by
    simpa only [d] using
      (NNReal.summable_geometric (r := (2⁻¹ : NNReal)) (by norm_num))
  have hxCauchy : CauchySeq (fun n => (x n : M)) :=
    cauchySeq_of_edist_le_of_summable d hxStep hdSummable
  obtain ⟨xLimit, hxLimit⟩ := cauchySeq_tendsto_of_complete hxCauchy
  refine ⟨f xLimit, tendsto_nhds_of_cauchySeq_of_subseq hs
    hphiMono.tendsto_atTop ?_⟩
  have hprojected :
      Filter.Tendsto (fun n => f (x n : M)) Filter.atTop (𝓝 (f xLimit)) :=
    (hf.contMDiff.continuous.tendsto xLimit).comp hxLimit
  have heq : (fun n => f (x n : M)) = s ∘ phi := by
    funext n
    exact (x n).property
  rw [← heq]
  exact hprojected

end CoveringCompleteness

end DifferentialGeometry

namespace DifferentialGeometry.Geometry

open _root_.Bundle _root_.Manifold Set TopologicalSpace
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
  [FiniteDimensional Real F]
variable {G : Type*} [TopologicalSpace G] {J : ModelWithCorners Real F G}
variable {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J ∞ N] [T2Space N]
variable {L : Type*} [NormedAddCommGroup L] [NormedSpace Real L]
  [FiniteDimensional Real L]
variable {K' : Type*} [TopologicalSpace K'] {K : ModelWithCorners Real L K'}
variable {Q : Type*} [TopologicalSpace Q] [ChartedSpace K' Q]
  [IsManifold K ∞ Q] [T2Space Q]

omit [FiniteDimensional Real E] [T2Space M] in
theorem pullbackMetricCross_eq_of_common_local_isometry
    {g : SmoothRiemannianMetric I M} {k : SmoothRiemannianMetric K Q}
    {h : SmoothRiemannianMetric J N}
    {p : N → M} {q : N → Q} {e : Q ≃ₘ⟮K, I⟯ M}
    (hpld : IsLocalDiffeomorph J I ∞ p)
    (hqld : IsLocalDiffeomorph J K ∞ q)
    (hp : localPullMetric g p hpld = h)
    (hq : localPullMetric k q hqld = h)
    (hqsurj : Function.Surjective q)
    (he : ∀ x, e (q x) = p x) :
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g e = k := by
  apply SmoothRiemannianMetric.ext_inner
  intro y v w
  obtain ⟨x, rfl⟩ := hqsurj y
  let D : TangentSpace J x ≃L[Real] TangentSpace K (q x) :=
    hqld.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x
  have hD (u : TangentSpace K (q x)) :
      mfderiv J K q x (D.symm u) = u := by
    rw [← hqld.mfderivToContinuousLinearEquiv_coe (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x]
    exact D.apply_symm_apply u
  have hcomp : (e : Q → M) ∘ q = p := funext he
  have hderiv : mfderiv K I e (q x) ∘L mfderiv J K q x = mfderiv J I p x := by
    have hd := mfderiv_comp x
      (e.contMDiff.mdifferentiableAt (WithTop.coe_ne_zero.mpr ENat.top_ne_zero))
      (hqld.contMDiff.mdifferentiableAt (WithTop.coe_ne_zero.mpr ENat.top_ne_zero))
    rw [hcomp] at hd
    exact hd.symm
  have heD (u : TangentSpace K (q x)) :
      mfderiv K I e (q x) u = mfderiv J I p x (D.symm u) := by
    have hd := congrArg (fun L => L (D.symm u)) hderiv
    change mfderiv K I e (q x) (mfderiv J K q x (D.symm u)) =
      mfderiv J I p x (D.symm u) at hd
    erw [hD] at hd
    exact hd
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, heD, heD, he x,
    ← localPullMetric_inner g p hpld x (D.symm v) (D.symm w), hp,
    ← hq, localPullMetric_inner k q hqld x (D.symm v) (D.symm w),
    hD v, hD w]

theorem min_le_dist_of_ball_image_eq_of_lipschitz_invariant
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (pi : X → Y) {c : Real} (hc : 0 < c)
    (hball : ∀ x r, 0 < r → pi '' Metric.ball x r = Metric.ball (pi x) (r / c))
    (b : X → Real) (hb : LipschitzWith 1 b)
    {U : Set X}
    (hconst : ∀ x ∈ U, ∀ y ∈ U, pi x = pi y → b x = b y)
    {p q : X} (hq : q ∈ U) {R : Real}
    (hR : Metric.ball p (c * R) ⊆ U) :
    min R (|b q - b p| / c) ≤ dist (pi p) (pi q) := by
  by_contra h
  have hd : dist (pi p) (pi q) < min R (|b q - b p| / c) := lt_of_not_ge h
  obtain ⟨a, hda, ha⟩ := exists_between hd
  have ha0 : 0 < a := lt_of_le_of_lt dist_nonneg hda
  have hca : 0 < c * a := mul_pos hc ha0
  have haR : a < R := ha.trans_le (min_le_left _ _)
  have haδ : a < |b q - b p| / c := ha.trans_le (min_le_right _ _)
  have hqa : pi q ∈ Metric.ball (pi p) a := by
    rw [Metric.mem_ball]
    simpa [dist_comm] using hda
  have himage := hball p (c * a) hca
  have hdiv : c * a / c = a := by field_simp [hc.ne']
  have hmem : pi q ∈ pi '' Metric.ball p (c * a) := by
    rw [himage, hdiv]
    exact hqa
  obtain ⟨z, hz, hzq⟩ := hmem
  have hzR : z ∈ Metric.ball p (c * R) := by
    rw [Metric.mem_ball] at hz ⊢
    exact lt_trans hz (mul_lt_mul_of_pos_left haR hc)
  have hzU : z ∈ U := hR hzR
  have hbz : b z = b q := hconst z hzU q hq hzq
  have hlip : |b z - b p| ≤ dist z p := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hb.dist_le_mul z p
  have hδlt : |b q - b p| < c * a := by
    rw [← hbz]
    exact lt_of_le_of_lt hlip hz
  have hcalta : c * a < |b q - b p| := by
    simpa [mul_comm] using (lt_div_iff₀ hc).mp haδ
  linarith

open DifferentialGeometry.Topology.Covering.UniversalCover

theorem metricFiberCompatible_proj_of_deck_invariant {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [LocallyPathConnectedSpace M] [DifferentialGeometry.Topology.Covering.SemilocallySimplyConnectedSpace M]
    [Inhabited M] (g : SmoothRiemannianMetric I (DifferentialGeometry.Topology.Covering.UniversalCover M))
    (hinv : ∀ a : FundamentalGroup M (default : M),
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g (deckDiffeo (I := I) a) = g) :
    metricFiberCompatible g DifferentialGeometry.Topology.Covering.UniversalCover.proj (proj_localDiffeo (I := I)) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := (proj_eq_iff_smul y x).mp hxy.symm
  exact localPushInner_eq_of_fiber_preserving_isometry g DifferentialGeometry.Topology.Covering.UniversalCover.proj (proj_localDiffeo (I := I))
    (deckDiffeo (I := I) a) (funext fun _ => rfl) (hinv a) y

end DifferentialGeometry.Geometry

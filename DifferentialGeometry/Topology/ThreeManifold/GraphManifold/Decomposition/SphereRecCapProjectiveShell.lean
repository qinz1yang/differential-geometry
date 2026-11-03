module

public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.BallComplement
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Topology.UniformSpace.Periodic
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Torsion.Free
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.Algebra.SMul
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.DedekindDomain.Basic
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold Metric Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

def shellRadial (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (0 : ℝ) 1) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 + (p.2 : ℝ) / 2) • (p.1 : EuclideanSpace ℝ (Fin 3))

theorem norm_shellRadial (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (0 : ℝ) 1) :
    ‖shellRadial p‖ = 1 + (p.2 : ℝ) / 2 := by
  have h0 : (0 : ℝ) ≤ p.2 := p.2.2.1
  rw [shellRadial, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), norm_eq_of_mem_sphere,
    mul_one]

theorem one_le_norm_shellRadial (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (0 : ℝ) 1) :
    1 ≤ ‖shellRadial p‖ := by
  rw [norm_shellRadial]
  linarith [p.2.2.1]

theorem norm_shellRadial_le (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (0 : ℝ) 1) :
    ‖shellRadial p‖ ≤ 3 / 2 := by
  rw [norm_shellRadial]
  linarith [p.2.2.2]

theorem shellRadial_injective : Injective shellRadial := by
  intro p q h
  have hn := congrArg norm h
  rw [norm_shellRadial, norm_shellRadial] at hn
  have ht : (p.2 : ℝ) = q.2 := by linarith
  have hpos : (1 + (p.2 : ℝ) / 2) ≠ 0 := by linarith [p.2.2.1]
  have hz : (p.1 : EuclideanSpace ℝ (Fin 3)) = q.1 := by
    have h' : (1 + (p.2 : ℝ) / 2) • (p.1 : EuclideanSpace ℝ (Fin 3)) =
        (1 + (p.2 : ℝ) / 2) • (q.1 : EuclideanSpace ℝ (Fin 3)) := by
      have h1 : shellRadial p = shellRadial q := h
      unfold shellRadial at h1
      rw [h1, ht]
    exact smul_right_injective _ hpos h'
  exact Prod.ext (Subtype.ext hz) (Subtype.ext ht)

theorem contMDiff_shellRadial : ContMDiff ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) ∞ shellRadial := by
  have ht : ContMDiff ((𝓡 2).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (0 : ℝ) 1 =>
        1 + (p.2 : ℝ) / 2) := by
    have hs : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun z : Icc (0 : ℝ) 1 => (z : ℝ)) :=
      contMDiff_subtypeVal_Icc
    have ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => 1 + t / 2) :=
      (contDiff_const.add (contDiff_id.div_const 2)).contMDiff
    exact ha.comp (hs.comp contMDiff_snd)
  exact ht.smul (contMDiff_coe_sphere.comp contMDiff_fst)

def shellAffineHalf : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ where
  toFun t := 1 + t / 2
  invFun t := 2 * (t - 1)
  left_inv t := by dsimp; ring
  right_inv t := by dsimp; ring
  contMDiff_toFun := (contDiff_const.add (contDiff_id.div_const 2)).contMDiff
  contMDiff_invFun := (contDiff_const.mul (contDiff_id.sub contDiff_const)).contMDiff

theorem mfderiv_shellRadial_bijective
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (0 : ℝ) 1) :
    Bijective (mfderiv ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) shellRadial p) := by
  let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (0 : ℝ) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ := Prod.map id Subtype.val
  have hs : IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun z : Icc (0 : ℝ) 1 => (z : ℝ)) :=
    isSmoothEmbedding_subtypeVal_Icc
  have he : ContMDiff ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ e :=
    contMDiff_id.prodMap hs.contMDiff
  have hBe : Bijective (mfderiv ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e p) := by
    have hBs : Bijective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun z : Icc (0 : ℝ) 1 => (z : ℝ)) p.2) :=
      bijective_mfderiv_of_isImmersionAt (𝓡∂ 1) 𝓘(ℝ, ℝ) _ p.2
        (hs.isImmersion.isImmersionAt p.2) (by simp)
    rw [mfderiv_prodMap mdifferentiableAt_id (hs.contMDiff.mdifferentiable (by simp) _), mfderiv_id]
    exact Function.bijective_id.prodMap hBs
  let R : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) ∞ :=
    (Diffeomorph.refl (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞).prodCongr
      shellAffineHalf
  let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun q => (R q).2 • ((R q).1 : EuclideanSpace ℝ (Fin 3))
  have hpos : 0 < (R (e p)).2 := by
    change 0 < 1 + (p.2 : ℝ) / 2
    linarith [p.2.2.1]
  have hg : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ g (e p) :=
    (R.isLocalDiffeomorph (e p)).comp (𝓡 3) (EuclideanSpace ℝ (Fin 3))
      (isLocalDiffeomorphAt_sphere_smul (R (e p)) hpos)
  have hBg : Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) g (e p)) :=
    (hg.mfderivToContinuousLinearEquiv (by simp)).bijective
  have hcomp : shellRadial = g ∘ e := rfl
  rw [hcomp, mfderiv_comp p (hg.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp))]
  exact hBg.comp hBe

section Punctured

variable {Y : ConnectedClosedOrientedManifold.{u} 3}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  (c : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (EuclideanSpace ℝ (Fin 3))
    Y.Carrier ∞)
  {f : M → Y.Carrier}

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] in
theorem mfderiv_bijective_of_isSmoothEmbedding (hf : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ f) (q : M) :
    Bijective (mfderiv (𝓡∂ 3) (𝓡 3) f q) :=
  bijective_mfderiv_of_isImmersionAt (𝓡∂ 3) (𝓡 3) f q (hf.isImmersion.isImmersionAt q) (by simp)

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] in
theorem interior_range_eq_compl_image_closedBall
    (hc : Metric.closedBall 0 1 ⊆ c.source)
    (hrange : range f = {x | x ∉ c '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1}) :
    interior (range f) = (c '' Metric.closedBall 0 1)ᶜ := by
  exact DifferentialGeometry.Topology.Manifold.interior_range_eq_compl_image_closedBall
    (c := c) hc hrange

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem mem_image_sphere_of_isBoundaryPoint (hf : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ f)
    (hc : Metric.closedBall 0 1 ⊆ c.source)
    (hrange : range f = {x | x ∉ c '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1})
    {q : M} (hq : (𝓡∂ 3).IsBoundaryPoint q) :
    f q ∈ c '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  exact DifferentialGeometry.Topology.Manifold.mem_image_sphere_of_isBoundaryPoint
    (c := c) hf hc hrange hq

omit [CompactSpace M] in
theorem notMem_image_closedBall_of_isInteriorPoint (hf : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ f)
    (hc : Metric.closedBall 0 1 ⊆ c.source)
    (hrange : range f = {x | x ∉ c '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1})
    {q : M} (hq : (𝓡∂ 3).IsInteriorPoint q) :
    f q ∉ c '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  exact DifferentialGeometry.Topology.Manifold.notMem_image_closedBall_of_isInteriorPoint
    (c := c) hf hc hrange hq

theorem isBoundaryPoint_iff_mem_image_sphere (hf : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ f)
    (hc : Metric.closedBall 0 1 ⊆ c.source)
    (hrange : range f = {x | x ∉ c '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1}) {q : M} :
    (𝓡∂ 3).IsBoundaryPoint q ↔ f q ∈ c '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  exact DifferentialGeometry.Topology.Manifold.isBoundaryPoint_iff_mem_image_sphere
    (c := c) hf hc hrange

variable {T : Type*} [TopologicalSpace T] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) T]
  [IsManifold (𝓡 3) ∞ T]

theorem exists_partialDiffeomorph_comp_inv [Nonempty M] (hf : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ f)
    (hc : Metric.closedBall 0 1 ⊆ c.source)
    (hrange : range f = {x | x ∉ c '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1})
    (g : M → T) (hg : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ g) (hginj : Injective g)
    (hgb : ∀ q, Bijective (mfderiv (𝓡∂ 3) (𝓡 3) g q)) :
    ∃ Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) Y.Carrier T ∞,
      Φ.source = (c '' Metric.closedBall 0 1)ᶜ ∧ ∀ q, f q ∈ Φ.source → Φ (f q) = g q := by
  exact DifferentialGeometry.Topology.Manifold.exists_partialDiffeomorph_comp_inv
    (n := 3) c hc hf hrange g hg hginj hgb

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [IsManifold (𝓡 3) ∞ T] in
theorem exists_shellLift (hf : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ f)
    (hc : Metric.closedBall 0 2 ⊆ c.source)
    (hrange : range f = {x | x ∉ c '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1})
    (g : M → T) (hg : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ g) (hginj : Injective g)
    (hgb : ∀ q, Bijective (mfderiv (𝓡∂ 3) (𝓡 3) g q)) :
    ∃ F₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (0 : ℝ) 1 → T,
      ContMDiff ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) ∞ F₀ ∧ Injective F₀ ∧
      (∀ p, Bijective (mfderiv ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) F₀ p)) ∧
      ∀ p, ∃ q, f q = c (shellRadial p) ∧ F₀ p = g q := by
  have hsrc : ∀ p, shellRadial p ∈ c.source := fun p =>
    hc (mem_closedBall_zero_iff.mpr ((norm_shellRadial_le p).trans (by norm_num)))
  let k : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (0 : ℝ) 1 → Y.Carrier :=
    fun p => c (shellRadial p)
  have hk : ContMDiff ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) ∞ k :=
    c.contMDiffOn_toFun.comp_contMDiff contMDiff_shellRadial hsrc
  have hkinj : Injective k := fun p p' h =>
    shellRadial_injective (c.toOpenPartialHomeomorph.injOn (hsrc p) (hsrc p') h)
  have hkb : ∀ p, Bijective (mfderiv ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) k p) := by
    intro p
    have hcl := c.isLocalDiffeomorphAt _ _ ∞ (hsrc p)
    have hcomp : k = c ∘ shellRadial := rfl
    rw [hcomp, mfderiv_comp p (hcl.mdifferentiableAt (by simp))
      (contMDiff_shellRadial.mdifferentiableAt (by simp))]
    exact (hcl.mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      (mfderiv_shellRadial_bijective p)
  have hkf : range k ⊆ range f := by
    rintro _ ⟨p, rfl⟩
    rw [hrange]
    rintro ⟨x, hx, hxp⟩
    have hxs : x ∈ c.source := hc (ball_subset_closedBall.trans
      (_root_.Metric.closedBall_subset_closedBall (by norm_num)) hx)
    have hxe : x = shellRadial p := c.toOpenPartialHomeomorph.injOn hxs (hsrc p) hxp
    have h1 := one_le_norm_shellRadial p
    rw [← hxe] at h1
    exact absurd (mem_ball_zero_iff.mp hx) (not_lt.mpr h1)
  let r := hf.lift k hkf
  have hr : ContMDiff ((𝓡 2).prod (𝓡∂ 1)) (𝓡∂ 3) ∞ r := hf.contMDiff_lift hk hkf
  have hfr : ∀ p, f (r p) = k p := hf.comp_lift hkf
  have hrb : ∀ p, Bijective (mfderiv ((𝓡 2).prod (𝓡∂ 1)) (𝓡∂ 3) r p) := by
    intro p
    have hchain : mfderiv ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) k p =
        (mfderiv (𝓡∂ 3) (𝓡 3) f (r p)).comp (mfderiv ((𝓡 2).prod (𝓡∂ 1)) (𝓡∂ 3) r p) := by
      have hfun : k = f ∘ r := funext fun p => (hfr p).symm
      rw [hfun]
      exact mfderiv_comp p (hf.contMDiff.mdifferentiableAt (by simp))
        (hr.mdifferentiableAt (by simp))
    have hfb := mfderiv_bijective_of_isSmoothEmbedding hf (r p)
    constructor
    · intro v w hvw
      apply (hkb p).1
      rw [hchain]
      exact congrArg (mfderiv (𝓡∂ 3) (𝓡 3) f (r p)) hvw
    · intro w
      obtain ⟨v, hv⟩ := (hkb p).2 (mfderiv (𝓡∂ 3) (𝓡 3) f (r p) w)
      refine ⟨v, hfb.1 ?_⟩
      rw [← hv, hchain]
      rfl
  refine ⟨g ∘ r, hg.comp hr, ?_, fun p => ?_, fun p => ⟨r p, hfr p, rfl⟩⟩
  · intro p p' h
    apply hkinj
    rw [← hfr p, ← hfr p', hginj h]
  · rw [mfderiv_comp p (hg.mdifferentiableAt (by simp)) (hr.mdifferentiableAt (by simp))]
    exact (hgb (r p)).comp (hrb p)

end Punctured

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

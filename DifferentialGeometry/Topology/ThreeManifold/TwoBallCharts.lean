module

public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.BallComplement
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.BallSphere
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff
open scoped EuclideanSpace

namespace DifferentialGeometry.Topology.ThreeManifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S3" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

private def stereographicInversePartial (p : S3) :
    PartialDiffeomorph (𝓡 3) (𝓡 3) E3 S3 ∞ where
  toPartialEquiv := (stereographic' 3 p).symm.toPartialEquiv
  open_source := (stereographic' 3 p).symm.open_source
  open_target := (stereographic' 3 p).symm.open_target
  contMDiffOn_toFun := (DifferentialGeometry.Topology.Manifold.stereographicInverse_isLocalDiffeomorph p).contMDiff.contMDiffOn
  contMDiffOn_invFun := (DifferentialGeometry.Topology.Manifold.stereographic_isLocalDiffeomorphOn p).contMDiffOn

private def standardHemisphereChart (p : S3) :
    PartialDiffeomorph (𝓡 3) (𝓡 3) E3 S3 ∞ :=
  ((LinearEquiv.smulOfNeZero ℝ E3 (2 : ℝ) (by norm_num)).toContinuousLinearEquiv.toDiffeomorph).toPartialDiffeomorph.trans (stereographicInversePartial p)

private def oppositeHemisphereChart (p : S3) :
    PartialDiffeomorph (𝓡 3) (𝓡 3) E3 S3 ∞ :=
  (standardHemisphereChart p).trans
    (DifferentialGeometry.Topology.Manifold.sphereAntipodalDiffeomorph (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).toPartialDiffeomorph

private theorem standardHemisphereChart_source (p : S3) :
    (standardHemisphereChart p).source = univ := by
  ext x
  change (x ∈ (univ : Set E3) ∧ ((LinearEquiv.smulOfNeZero ℝ E3 (2 : ℝ) (by norm_num)).toContinuousLinearEquiv.toDiffeomorph) x ∈ (stereographic' 3 p).target) ↔ x ∈ univ
  rw [stereographic'_target]
  simp only [mem_univ, and_self]

private theorem oppositeHemisphereChart_source (p : S3) :
    (oppositeHemisphereChart p).source = univ := by
  ext x
  change (x ∈ (standardHemisphereChart p).source ∧
    standardHemisphereChart p x ∈ (univ : Set S3)) ↔ x ∈ univ
  rw [standardHemisphereChart_source]
  simp only [mem_univ, and_self]

private theorem doubleSpace_image_ball :
    ((LinearEquiv.smulOfNeZero ℝ E3 (2 : ℝ) (by norm_num)).toContinuousLinearEquiv.toDiffeomorph) '' ball (0 : E3) 1 = ball 0 2 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_ball_zero_iff]
    change ‖(2 : ℝ) • y‖ < 2
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h := mem_ball_zero_iff.mp hy
    linarith
  · intro hx
    refine ⟨(1 / 2 : ℝ) • x, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h := mem_ball_zero_iff.mp hx
      linarith
    · change (2 : ℝ) • ((1 / 2 : ℝ) • x) = x
      rw [smul_smul]
      norm_num

private theorem doubleSpace_image_closedBall :
    ((LinearEquiv.smulOfNeZero ℝ E3 (2 : ℝ) (by norm_num)).toContinuousLinearEquiv.toDiffeomorph) '' closedBall (0 : E3) 1 = closedBall 0 2 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_closedBall_zero_iff]
    change ‖(2 : ℝ) • y‖ ≤ 2
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h := mem_closedBall_zero_iff.mp hy
    linarith
  · intro hx
    refine ⟨(1 / 2 : ℝ) • x, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h := mem_closedBall_zero_iff.mp hx
      linarith
    · change (2 : ℝ) • ((1 / 2 : ℝ) • x) = x
      rw [smul_smul]
      norm_num

private theorem hemisphere_complement (p : S3) :
    (oppositeHemisphereChart p) '' closedBall (0 : E3) 1 =
      ((standardHemisphereChart p) '' ball (0 : E3) 1)ᶜ := by
  have h := DifferentialGeometry.Topology.Manifold.antipodal_image_stereographic_symm_closedBall (n := 3) p (by norm_num : (0 : ℝ) < 2)
  norm_num only [show (4 : ℝ) / 2 = 2 by norm_num] at h
  change (Neg.neg ∘ ((stereographic' 3 p).symm ∘ ((LinearEquiv.smulOfNeZero ℝ E3 (2 : ℝ) (by norm_num)).toContinuousLinearEquiv.toDiffeomorph))) '' closedBall 0 1 =
    (((stereographic' 3 p).symm ∘ ((LinearEquiv.smulOfNeZero ℝ E3 (2 : ℝ) (by norm_num)).toContinuousLinearEquiv.toDiffeomorph)) '' ball 0 1)ᶜ
  rw [image_comp, image_comp, image_comp, doubleSpace_image_closedBall, doubleSpace_image_ball]
  exact h

theorem exists_sphere_diffeomorph_of_complementary_ball_charts_eqOn_neighborhood
    {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [T2Space M]
    (A B : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 M ∞)
    (hA : closedBall (0 : E3) 1 ⊆ A.source)
    (hB : closedBall (0 : E3) 1 ⊆ B.source)
    (hcover : B '' ball (0 : E3) 1 = (A '' closedBall (0 : E3) 1)ᶜ) :
    ∃ e : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      ∃ a b : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 S3 ∞,
        a.source = univ ∧ b.source = univ ∧
        a '' closedBall (0 : E3) 1 = (b '' ball (0 : E3) 1)ᶜ ∧
        (∀ z ∈ closedBall (0 : E3) 1, e (a z) = A z) ∧
        ∃ D : E3 ≃ₘ[ℝ] E3,
          D '' closedBall (0 : E3) 1 = closedBall (0 : E3) 1 ∧
          (∀ z ∈ closedBall (0 : E3) 1, e (b z) = B (D z)) ∧
          ∃ U : Set M, IsOpen U ∧ A '' closedBall (0 : E3) 1 ⊆ U ∧
            U ⊆ (A.symm.trans a).source ∧ EqOn e.symm (A.symm.trans a) U := by
  let p : S3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let b := standardHemisphereChart p
  let a := oppositeHemisphereChart p
  have ha : a.source = univ := oppositeHemisphereChart_source p
  have hb : b.source = univ := standardHemisphereChart_source p
  have hcomp : a '' closedBall (0 : E3) 1 = (b '' ball (0 : E3) 1)ᶜ :=
    hemisphere_complement p
  have hainv (z : E3) : a.symm (a z) = z := a.left_inv' (ha ▸ mem_univ z)
  let P := a.symm.trans A
  have hKP : (b '' ball (0 : E3) 1)ᶜ ⊆ P.source := by
    rw [← hcomp]
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨a.map_source (ha ▸ mem_univ z), ?_⟩
    change a.symm (a z) ∈ A.source
    rw [hainv z]
    exact hA hz
  have hPU : P '' (b '' ball (0 : E3) 1)ᶜ = A '' closedBall (0 : E3) 1 := by
    rw [← hcomp, image_image]
    apply image_congr
    intro z hz
    change A (a.symm (a z)) = A z
    rw [hainv z]
  obtain ⟨e, heP, _, D, hD, heB, O, hO, hKO, hOP, heO⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_diffeomorph_of_ball_complement_and_ball b P B
      (hb ▸ subset_univ _) hKP hB hPU hcover
  have heA (z : E3) (hz : z ∈ closedBall (0 : E3) 1) : e (a z) = A z := by
    have he := heP (hcomp ▸ mem_image_of_mem a hz)
    change e (a z) = A (a.symm (a z)) at he
    rwa [hainv z] at he
  refine ⟨e,a,b,ha,hb,hcomp,heA,D,hD,heB,e '' O,e.toHomeomorph.isOpenMap _ hO,?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨a z,hKO (hcomp ▸ mem_image_of_mem a hz),heA z hz⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hxP := hOP hx
    have he : e x = A (a.symm x) := heO hx
    refine ⟨?_,ha ▸ mem_univ _⟩
    rw [he]
    exact A.map_source hxP.2
  · rintro _ ⟨x,hx,rfl⟩
    rw [e.symm_apply_apply]
    change x = a (A.symm (e x))
    have he : e x = A (a.symm x) := heO hx
    have hAs : a.symm x ∈ A.source := (hOP hx).2
    have hAi : A.symm (A (a.symm x)) = a.symm x := A.left_inv hAs
    rw [he,hAi]
    exact (a.right_inv (hOP hx).1).symm

theorem exists_sphere_diffeomorph_of_complementary_ball_charts
    {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [T2Space M]
    (A B : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 M ∞)
    (hA : closedBall (0 : E3) 1 ⊆ A.source)
    (hB : closedBall (0 : E3) 1 ⊆ B.source)
    (hcover : B '' ball (0 : E3) 1 = (A '' closedBall (0 : E3) 1)ᶜ) :
    ∃ e : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      ∃ a b : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 S3 ∞,
        a.source = univ ∧ b.source = univ ∧
        a '' closedBall (0 : E3) 1 = (b '' ball (0 : E3) 1)ᶜ ∧
        (∀ z ∈ closedBall (0 : E3) 1, e (a z) = A z) ∧
        ∃ D : E3 ≃ₘ[ℝ] E3,
          D '' closedBall (0 : E3) 1 = closedBall (0 : E3) 1 ∧
          ∀ z ∈ closedBall (0 : E3) 1, e (b z) = B (D z) := by
  obtain ⟨e,a,b,ha,hb,hab,heA,D,hD,heB,_⟩ :=
    exists_sphere_diffeomorph_of_complementary_ball_charts_eqOn_neighborhood A B hA hB hcover
  exact ⟨e,a,b,ha,hb,hab,heA,D,hD,heB⟩

end DifferentialGeometry.Topology.ThreeManifold

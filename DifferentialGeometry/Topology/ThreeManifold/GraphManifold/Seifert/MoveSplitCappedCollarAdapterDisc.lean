module

public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Topology.Diffeomorph.Radial
public import DifferentialGeometry.Topology.Homeomorph.Ball
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import DifferentialGeometry.Analysis.ODE.Flow.Planar.ConstantOutsideCompactFlow
public import DifferentialGeometry.Analysis.ODE.Flow.GlobalSliceSmoothness
public import DifferentialGeometry.Analysis.ODE.Flow.RadialCompression
public import DifferentialGeometry.Topology.Manifold.RadialCollarCompression
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedSphere
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.CStarAlgebra.Classes
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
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

open Set Metric
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

local instance instChartedSpaceMoveSplitCappedCollarAdapterDisc : ChartedSpace (EuclideanHalfSpace 2)
    (discPlanarBase.{u} 1).surface.Carrier :=
  inferInstanceAs (ChartedSpace (EuclideanHalfSpace 2) discSet.{u})

private theorem compressionDisc_mem (R : ℂ ≃ₘ[ℝ] ℂ)
    (hR : R '' closedBall 0 3 = closedBall 0 3) (z : ℂ) : ‖z‖ ≤ 3 ↔ ‖R z‖ ≤ 3 := by
  constructor
  · intro hz
    exact mem_closedBall_zero_iff.mp (hR.subset ⟨z, mem_closedBall_zero_iff.mpr hz, rfl⟩)
  · intro hz
    obtain ⟨w, hw, hwe⟩ := hR.symm.subset (mem_closedBall_zero_iff.mpr hz)
    rw [R.injective hwe] at hw
    exact mem_closedBall_zero_iff.mp hw

private def compressionDiscEquiv (R : ℂ ≃ₘ[ℝ] ℂ)
    (hR : R '' closedBall 0 3 = closedBall 0 3) : discSet.{u} ≃ discSet.{u} where
  toFun x := ⟨ULift.up (R x.val.down), (mem_discSet_iff _).mpr
    ((compressionDisc_mem R hR x.val.down).mp ((mem_discSet_iff _).mp x.property))⟩
  invFun x := ⟨ULift.up (R.symm x.val.down), (mem_discSet_iff _).mpr
    ((compressionDisc_mem R hR (R.symm x.val.down)).mpr (by
      rw [R.apply_symm_apply]
      exact (mem_discSet_iff _).mp x.property))⟩
  left_inv x := by apply Subtype.ext; apply ULift.ext; exact R.symm_apply_apply x.val.down
  right_inv x := by apply Subtype.ext; apply ULift.ext; exact R.apply_symm_apply x.val.down

private def compressionDisc (R : ℂ ≃ₘ[ℝ] ℂ)
    (hR : R '' closedBall 0 3 = closedBall 0 3) : discSet.{u} ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ discSet.{u} where
  toEquiv := compressionDiscEquiv R hR
  contMDiff_toFun := (discAtlas.contMDiff_iff_subtype_val _).mpr
    (contMDiff_planeLift_up.comp (R.contMDiff.comp contMDiff_discSet_down))
  contMDiff_invFun := (discAtlas.contMDiff_iff_subtype_val _).mpr
    (contMDiff_planeLift_up.comp (R.symm.contMDiff.comp contMDiff_discSet_down))

theorem exists_discCollarCompression {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) :
    ∃ R : (discPlanarBase.{u} 1).surface.Carrier ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯
      (discPlanarBase.{u} 1).surface.Carrier,
      (∀ z, ‖(discPlanarBase.{u} 1).embedding z‖ ≤ 1 → R z = z) ∧
      ∀ (θ : Circle) (s : ℝ) (hs : 0 ≤ s), s < 1 →
        R ((discPlanarBase.{u} 1).collar 0 (θ, halfSpacePoint s hs)) =
          (discPlanarBase.{u} 1).collar 0 (θ, halfSpacePoint (k * s) (mul_nonneg hk.le hs)) := by
  obtain ⟨D, hfix, hray, hdisc⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_radialDiffeomorph_collar hk hk1
  refine ⟨compressionDisc D hdisc, ?_, ?_⟩
  · intro z hz
    apply Subtype.ext
    apply ULift.ext
    exact hfix z.val.down hz
  · intro θ s hs hs1
    have hks : k * s < 1 := by
      exact (mul_lt_mul_of_pos_left hs1 hk).trans_le (by simpa using hk1)
    apply Subtype.ext
    apply ULift.ext
    change D ((discCollar.{u} 1 (θ, halfSpacePoint s hs)).val.down) =
      (discCollar.{u} 1 (θ, halfSpacePoint (k * s) (mul_nonneg hk.le hs))).val.down
    rw [discCollar_apply_val 1 hs1, discCollar_apply_val 1 hks,
      ElementaryPresentation.seamRadius_one, ElementaryPresentation.seamRadius_one]
    change D ((3 + 3 * -s / 2 : ℝ) • (θ : ℂ)) =
      (3 + 3 * -(k * s) / 2 : ℝ) • (θ : ℂ)
    have he : 3 + 3 * -s / 2 = 3 - 3 * s / 2 := by ring
    rw [he, hray θ (3 - 3 * s / 2) (by linarith) (by linarith)]
    congr 1
    ring

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

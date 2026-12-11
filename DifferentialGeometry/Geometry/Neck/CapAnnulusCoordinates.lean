module

public import DifferentialGeometry.Geometry.Neck.StaticCap
public import DifferentialGeometry.Geometry.Metric.CompactSourceDerivative
public import DifferentialGeometry.Topology.Manifold.SphereDirection
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import Mathlib.Topology.Separation.CompletelyRegular
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.Metric
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Module.RCLike.Real
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.Separation.CompletelyRegular
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff NNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.Homotopy.LoopModel

private local instance : ChartedSpace (EuclideanSpace ℝ (Fin 2) × ℝ) StaticCap.NeckCylinder :=
  inferInstanceAs (ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) StaticCap.NeckCylinder)

private local instance :
    IsManifold (H := EuclideanSpace ℝ (Fin 2) × ℝ) StaticCap.NeckCylinderModel ∞ StaticCap.NeckCylinder :=
  IsManifold.prod (Sphere 2) ℝ

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

def capSeamWidth : ℝ := min (DifferentialGeometry.Geometry.Neck.standardCapL / 8) (1 / 8)

theorem capSeamWidth_pos : 0 < capSeamWidth := by
  apply lt_min
  · exact div_pos (by
      rw [DifferentialGeometry.Geometry.Neck.standardCapL_eq_transitionEnd]
      exact DifferentialGeometry.Geometry.Neck.transitionEnd_pos) (by norm_num)
  · norm_num

theorem capSeamWidth_le_radius : capSeamWidth ≤ DifferentialGeometry.Geometry.Neck.standardCapL / 8 := min_le_left _ _

theorem capSeamWidth_le_one : capSeamWidth ≤ 1 / 8 := min_le_right _ _

def capSeamAnnulus : Set ThreeSpace :=
  {x | DifferentialGeometry.Geometry.Neck.standardCapL - 2 * capSeamWidth ≤ ‖x‖ ∧
    ‖x‖ ≤ DifferentialGeometry.Geometry.Neck.standardCapL + 2 * capSeamWidth}

def capRadialCoordinates (x : ThreeSpace) : StaticCap.NeckCylinder :=
  (sphereDirection (Classical.choice (inferInstance : Nonempty (Sphere 2))) x,
    ‖x‖ - DifferentialGeometry.Geometry.Neck.standardCapL)

theorem capRadialCoordinates_pos_smul (y : Sphere 2) {r : ℝ} (hr : 0 < r) :
    capRadialCoordinates (r • (y : ThreeSpace)) = (y, r - DifferentialGeometry.Geometry.Neck.standardCapL) := by
  simp only [capRadialCoordinates, sphereDirection_pos_smul _ _ hr,
    norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere, mul_one]

theorem capSeamAnnulus_ne_zero {x : ThreeSpace} (hx : x ∈ capSeamAnnulus) : x ≠ 0 := by
  have hL : 0 < DifferentialGeometry.Geometry.Neck.standardCapL := by
    rw [DifferentialGeometry.Geometry.Neck.standardCapL_eq_transitionEnd]
    exact DifferentialGeometry.Geometry.Neck.transitionEnd_pos
  apply norm_pos_iff.mp
  have ha := capSeamWidth_le_radius
  have hlo := hx.1
  linarith

theorem isCompact_capSeamAnnulus : IsCompact capSeamAnnulus := by
  apply (isCompact_closedBall (0 : ThreeSpace)
    (DifferentialGeometry.Geometry.Neck.standardCapL + 2 * capSeamWidth)).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · intro x hx
    exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hx.2)

theorem capRadialCoordinates_smooth :
    ContMDiffOn Background.ThreeModel StaticCap.NeckCylinderModel ∞ capRadialCoordinates ({0}ᶜ : Set ThreeSpace) := by
  have hn : ContMDiffOn Background.ThreeModel 𝓘(ℝ, ℝ) ∞
      (fun x : ThreeSpace => ‖x‖ - DifferentialGeometry.Geometry.Neck.standardCapL) ({0}ᶜ : Set ThreeSpace) := by
    intro x hx
    exact ((contDiffAt_norm ℝ (show x ≠ 0 from hx)).sub contDiffAt_const).contMDiffAt.contMDiffWithinAt
  exact (contMDiffOn_sphereDirection (E := ThreeSpace) (n := 2)
    (Classical.choice (inferInstance : Nonempty (Sphere 2)))).prodMk hn

private theorem compact_bound_of_self_model
    (J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)
      (EuclideanSpace ℝ (Fin 2) × ℝ))
    [IsManifold J ∞ StaticCap.NeckCylinder]
    (hJ : J = 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ))
    (g : SmoothRiemannianMetric J StaticCap.NeckCylinder)
    {f : ThreeSpace → StaticCap.NeckCylinder} {U K : Set ThreeSpace}
    (hU : IsOpen U) (hf : ContMDiffOn Background.ThreeModel J 1 f U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ B : ℝ≥0, ∀ x ∈ K, ∀ v : ThreeSpace,
      Real.sqrt (g.inner (f x) (mfderiv Background.ThreeModel J f x v)
        (mfderiv Background.ThreeModel J f x v)) ≤ B * ‖v‖ := by
  cases hJ
  exact exists_compact_source_mfderiv_bound g hU hf hK hKU

theorem exists_capRadialCoordinates_bound :
    ∃ B : ℝ≥0, 1 ≤ B ∧ ∀ x ∈ capSeamAnnulus, ∀ v : ThreeSpace,
      Real.sqrt (StaticCap.roundCylinderMetric.inner (capRadialCoordinates x)
        (mfderiv Background.ThreeModel StaticCap.NeckCylinderModel capRadialCoordinates x v)
        (mfderiv Background.ThreeModel StaticCap.NeckCylinderModel capRadialCoordinates x v)) ≤ B * ‖v‖ := by
  have hmodel : StaticCap.NeckCylinderModel = 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) :=
    modelWithCornersSelf_prod.symm
  obtain ⟨B, hB⟩ := compact_bound_of_self_model StaticCap.NeckCylinderModel hmodel
    StaticCap.roundCylinderMetric isOpen_compl_singleton
    (capRadialCoordinates_smooth.of_le (by decide)) isCompact_capSeamAnnulus
    (fun _ hx => capSeamAnnulus_ne_zero hx)
  refine ⟨max B 1, le_max_right _ _, fun x hx v => (hB x hx v).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left B 1) (norm_nonneg v)

end DifferentialGeometry.Geometry.Neck

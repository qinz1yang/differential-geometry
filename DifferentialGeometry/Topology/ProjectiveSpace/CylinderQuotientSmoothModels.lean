module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import DifferentialGeometry.Topology.Manifold.Involution.QuotientProjection
public import DifferentialGeometry.Topology.ProjectiveSpace.CylinderDiagonalQuotient
public import DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.BallSphere
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Instances.Quotient
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Set Manifold
open scoped ContDiff

local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "SphereI" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
local notation "Cylinder" => SphereTwo × ℝ
local notation "CylinderI" => ModelWithCorners.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ)

local instance cylinderQuotientSmoothDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

def sphereAntipodalDiffeomorph : SphereTwo ≃ₘ⟮SphereI, SphereI⟯ SphereTwo where
  toEquiv := {
    toFun := fun x => -x
    invFun := fun x => -x
    left_inv := neg_neg
    right_inv := neg_neg }
  contMDiff_toFun := contMDiff_neg_sphere (n := 2) (m := ∞)
  contMDiff_invFun := contMDiff_neg_sphere (n := 2) (m := ∞)

theorem sphereAntipodalDiffeomorph_ne_self (x : SphereTwo) :
    sphereAntipodalDiffeomorph x ≠ x := by
  intro h
  have hzero : (x : EuclideanSpace ℝ (Fin 3)) = 0 := by
    ext i
    have hi := congrArg (fun y : SphereTwo => (y : EuclideanSpace ℝ (Fin 3)) i) h
    change -(x : EuclideanSpace ℝ (Fin 3)) i = (x : EuclideanSpace ℝ (Fin 3)) i at hi
    change (x : EuclideanSpace ℝ (Fin 3)) i = 0
    linarith
  have hnorm : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using x.property
  rw [hzero, norm_zero] at hnorm
  norm_num at hnorm

abbrev cylinderDiagonalDiffeomorph : Cylinder ≃ₘ⟮CylinderI, CylinderI⟯ Cylinder :=
  Geometry.cylinderDiagonalDiffeomorph

theorem cylinderDiagonalDiffeomorph_ne_self (p : Cylinder) :
    cylinderDiagonalDiffeomorph p ≠ p :=
  Geometry.cylinderDiagonalDiffeomorph_fixed_point_free p

private theorem twoPointQuotient_t2Space
    {X Q : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Q]
    (tau : X → X) (htau : Continuous tau) (pi : X → Q)
    (hlocal : IsLocalHomeomorph pi) (hsurj : Function.Surjective pi)
    (hfibres : ∀ x y : X, pi x = pi y ↔ y = x ∨ y = tau x) : T2Space Q := by
  have hopen : IsOpenQuotientMap pi := ⟨hsurj, hlocal.continuous, hlocal.isOpenMap⟩
  apply (t2Space_iff_of_isOpenQuotientMap hopen).mpr
  have hrel : {p : X × X | pi p.1 = pi p.2} =
      {p : X × X | p.2 = p.1} ∪ {p : X × X | p.2 = tau p.1} := by
    ext p
    exact hfibres p.1 p.2
  rw [hrel]
  exact (isClosed_eq continuous_snd continuous_fst).union
    (isClosed_eq continuous_snd (htau.comp continuous_fst))

namespace SphereAntipodalQuotient

theorem isLocalHomeomorph_proj : IsLocalHomeomorph proj :=
  isLocalHomeomorph_of_free_two_point_fibres sphereAntipodalDiffeomorph
    sphereAntipodalDiffeomorph.continuous sphereAntipodalDiffeomorph_ne_self
    proj continuous_proj isOpenMap_proj proj_eq_iff

instance instChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 2)) SphereAntipodalQuotient :=
  isLocalHomeomorph_proj.chartedSpace surjective_proj

instance instIsManifold : IsManifold SphereI ∞ SphereAntipodalQuotient :=
  involutionQuotient_isManifold sphereAntipodalDiffeomorph
    sphereAntipodalDiffeomorph_ne_self proj proj_eq_iff isLocalHomeomorph_proj surjective_proj

instance instT2Space : T2Space SphereAntipodalQuotient :=
  twoPointQuotient_t2Space sphereAntipodalDiffeomorph sphereAntipodalDiffeomorph.continuous
    proj isLocalHomeomorph_proj surjective_proj proj_eq_iff

theorem isLocalDiffeomorph_proj : IsLocalDiffeomorph SphereI SphereI ∞ proj :=
  involutionQuotient_projection_isLocalDiffeomorph sphereAntipodalDiffeomorph
    sphereAntipodalDiffeomorph_ne_self proj proj_eq_iff isLocalHomeomorph_proj surjective_proj

end SphereAntipodalQuotient

namespace CylinderDiagonalQuotient

theorem isLocalHomeomorph_proj : IsLocalHomeomorph proj :=
  Geometry.cylinderDiagonalQuotientMap_isLocalDiffeomorph.isLocalHomeomorph

theorem isLocalDiffeomorph_proj : IsLocalDiffeomorph CylinderI CylinderI ∞ proj :=
  involutionQuotient_projection_isLocalDiffeomorph cylinderDiagonalDiffeomorph
    cylinderDiagonalDiffeomorph_ne_self proj proj_eq_iff isLocalHomeomorph_proj surjective_proj

end CylinderDiagonalQuotient

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

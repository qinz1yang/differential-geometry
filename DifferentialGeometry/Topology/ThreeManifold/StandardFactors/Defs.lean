module

public import DifferentialGeometry.Topology.Manifold.ProductOrientation
public import DifferentialGeometry.Topology.Manifold.SphereOrientation
public import DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.Trace
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Module.Connected
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.SMul
import all Mathlib.Geometry.Manifold.Instances.Quotient
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods

public section

noncomputable section

open Metric
open scoped Manifold ContDiff
open scoped EuclideanSpace

namespace DifferentialGeometry.Topology

universe u

structure SphericalSpaceFormGroup where
  group : Subgroup (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
  [finite : Finite group]
  positive : ∀ γ : group, (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) γ.val).preservesOrientation
    (sphereOrientation 3 (by decide)) (sphereOrientation 3 (by decide))
  free : ∀ γ : group, ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) γ.val x = x → γ = 1

attribute [instance] SphericalSpaceFormGroup.finite

namespace SphericalSpaceFormGroup

variable (G : SphericalSpaceFormGroup)

instance instMulActionSphere : MulAction G.group (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  smul γ x := DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) γ.val x
  one_smul x := by
    apply Subtype.ext
    change (((1 : G.group) : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
      (x : EuclideanSpace ℝ (Fin 4))) = (x : EuclideanSpace ℝ (Fin 4))
    simp
  mul_smul a b x := by
    apply Subtype.ext
    change (((a * b : G.group) : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
        (x : EuclideanSpace ℝ (Fin 4))) =
      ((a : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
        (((b : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)))
          (x : EuclideanSpace ℝ (Fin 4))))
    simp

instance instContMDiffConstSMulSphere :
    ContMDiffConstSMul (𝓡 3) ∞ G.group (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  contMDiff_const_smul γ :=
    (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) γ.val).contMDiff

instance instContinuousConstSMulSphere :
    ContinuousConstSMul G.group (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  continuous_const_smul γ :=
    ((DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) γ.val).contMDiff).continuous

instance instIsCancelSMulSphere : IsCancelSMul G.group (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  right_cancel' a b c h := by
    have h1 : (b⁻¹ * a) • c = c := by
      calc (b⁻¹ * a) • c = b⁻¹ • (a • c) := mul_smul b⁻¹ a c
        _ = b⁻¹ • (b • c) := by rw [h]
        _ = c := inv_smul_smul b c
    have h2 : b⁻¹ * a = 1 := G.free (b⁻¹ * a) c h1
    calc a = b * (b⁻¹ * a) := (mul_inv_cancel_left b a).symm
      _ = b * 1 := by rw [h2]
      _ = b := mul_one b

@[expose] def orbitSetoid : Setoid (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  MulAction.orbitRel G.group (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

abbrev Orbit := Quotient G.orbitSetoid

@[expose] def projection : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → G.Orbit :=
  Quotient.mk G.orbitSetoid

structure SmoothQuotient where
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin 3)) G.Orbit]
  [smooth : IsManifold (𝓡 3) ∞ G.Orbit]
  [hausdorff : T2Space G.Orbit]
  [compact : CompactSpace G.Orbit]
  [connected : ConnectedSpace G.Orbit]
  local_diffeomorph : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ G.projection
  covering : IsCoveringMap G.projection
  orientation : ManifoldOrientation (𝓡 3) G.Orbit 3
  positive : ∀ x, Orientation.map (Fin 3)
    (local_diffeomorph.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
    ((sphereOrientation 3 (by decide)).orientation x) = orientation.orientation (G.projection x)

end SphericalSpaceFormGroup

abbrev SphereTwoTimesCircle :=
  sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

@[expose] def sphereTwoTimesCircleOrientation :
    ManifoldOrientation ((𝓡 2).prod (𝓡 1)) SphereTwoTimesCircle 3 :=
  productOrientation (𝓡 2) (𝓡 1) (by decide) (by decide)
    (sphereOrientation 2 (by decide)) (sphereOrientation 1 (by decide))

end DifferentialGeometry.Topology

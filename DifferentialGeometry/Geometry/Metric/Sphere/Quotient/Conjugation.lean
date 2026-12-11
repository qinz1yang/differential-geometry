module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import DifferentialGeometry.Topology.Manifold.Orientation
public import DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction
import DifferentialGeometry.External.CanonicalTopology.LinearAlgebra.Orientation
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.LinearAlgebra.Ray
import all Mathlib.Order.Notation

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Metric Module
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

theorem quotientDiffeomorph_preservesOrientation_opposite
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} [Fact (finrank ℝ E = n + 1)]
    {Q Q' : Type*}
    [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Q]
    [IsManifold (𝓡 n) ∞ Q]
    [TopologicalSpace Q'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Q']
    [IsManifold (𝓡 n) ∞ Q']
    {proj : sphere (0 : E) 1 → Q} {proj' : sphere (0 : E) 1 → Q'}
    (hloc : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ proj)
    (hloc' : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ proj')
    (hsurj : Function.Surjective proj)
    (phi : E ≃ₗᵢ[ℝ] E)
    (o_s : ManifoldOrientation (𝓡 n) (sphere (0 : E) 1) n)
    (hphi : (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) phi).preservesOrientation o_s o_s.opposite)
    (o : ManifoldOrientation (𝓡 n) Q n)
    (o' : ManifoldOrientation (𝓡 n) Q' n)
    (hpos : ∀ x, Orientation.map (Fin n)
      (hloc.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
      (o_s.orientation x) = o.orientation (proj x))
    (hpos' : ∀ x, Orientation.map (Fin n)
      (hloc'.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
      (o_s.orientation x) = o'.orientation (proj' x))
    (e : Diffeomorph (𝓡 n) (𝓡 n) Q Q' ∞)
    (he : ∀ x, e (proj x) = proj' (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) phi x)) :
    e.preservesOrientation o.opposite o' := by
  intro q
  obtain ⟨x, rfl⟩ := hsurj q
  generalize hy : e (proj x) = y
  have hxy : y = proj' (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) phi x) := by
    rw [← hy]
    exact he x
  let L : TangentSpace (𝓡 n) (proj x) ≃ₗ[ℝ] TangentSpace (𝓡 n) y :=
    (e.mfderivToContinuousLinearEquiv (by simp) (proj x)).toLinearEquiv
  subst hxy
  let Lπ : TangentSpace (𝓡 n) x ≃ₗ[ℝ] TangentSpace (𝓡 n) (proj x) :=
    (hloc.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  let Ls : TangentSpace (𝓡 n) x ≃ₗ[ℝ]
      TangentSpace (𝓡 n) (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) phi x) :=
    ((DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) phi).mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  let Lπ' : TangentSpace (𝓡 n) (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) phi x) ≃ₗ[ℝ]
      TangentSpace (𝓡 n) (proj' (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) phi x)) :=
    (hloc'.mfderivToContinuousLinearEquiv (by simp) (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) phi x)).toLinearEquiv
  have hL : ⇑L = ⇑(mfderiv (𝓡 n) (𝓡 n) (e : Q → Q') (proj x)) := by
    change ⇑((e.mfderivToContinuousLinearEquiv (by simp) (proj x)).toLinearEquiv) = _
    rw [ContinuousLinearEquiv.coe_toLinearEquiv]
    rfl
  have hLπ : ⇑Lπ = ⇑(mfderiv (𝓡 n) (𝓡 n) (proj : sphere (0 : E) 1 → Q) x) := by
    change ⇑((hloc.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv) = _
    rw [ContinuousLinearEquiv.coe_toLinearEquiv]
    rfl
  have hLs : ⇑Ls = ⇑(mfderiv (𝓡 n) (𝓡 n)
      ((DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) phi) : sphere (0 : E) 1 → sphere (0 : E) 1) x) := by
    change ⇑(((DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) phi).mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv) = _
    rw [ContinuousLinearEquiv.coe_toLinearEquiv]
    rfl
  have hLπ' : ⇑Lπ' = ⇑(mfderiv (𝓡 n) (𝓡 n)
      (proj' : sphere (0 : E) 1 → Q') (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) phi x)) := by
    change ⇑((hloc'.mfderivToContinuousLinearEquiv (by simp) (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) phi x)).toLinearEquiv) = _
    rw [ContinuousLinearEquiv.coe_toLinearEquiv]
    rfl
  have hproj_md : MDifferentiableAt (𝓡 n) (𝓡 n) (proj : sphere (0 : E) 1 → Q) x :=
    hloc.mdifferentiable (by simp) x
  have he_md : MDifferentiableAt (𝓡 n) (𝓡 n) (e : Q → Q') (proj x) :=
    e.mdifferentiable (by simp) (proj x)
  have hs_md : MDifferentiableAt (𝓡 n) (𝓡 n)
      ((DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) phi) : sphere (0 : E) 1 → sphere (0 : E) 1) x :=
    (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) phi).mdifferentiable (by simp) x
  have hproj'_md : MDifferentiableAt (𝓡 n) (𝓡 n) (proj' : sphere (0 : E) 1 → Q')
      (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) phi x) :=
    hloc'.mdifferentiable (by simp) _
  have hcomp : ((e : Q → Q') ∘ (proj : sphere (0 : E) 1 → Q)) =
      (proj' : sphere (0 : E) 1 → Q') ∘
        ((DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) phi) : sphere (0 : E) 1 → sphere (0 : E) 1) :=
    funext he
  have hlin : Lπ.trans L = Ls.trans Lπ' := by
    apply LinearEquiv.ext
    intro v
    change L (Lπ v) = Lπ' (Ls v)
    rw [hL, hLπ, hLs, hLπ']
    rw [← mfderiv_comp_apply (x := x) (f := (proj : sphere (0 : E) 1 → Q))
      (g := (e : Q → Q')) he_md hproj_md v]
    rw [hcomp]
    exact mfderiv_comp_apply (x := x)
      (f := ((DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) phi) : sphere (0 : E) 1 → sphere (0 : E) 1))
      (g := (proj' : sphere (0 : E) 1 → Q')) hproj'_md hs_md v
  change Orientation.map (Fin n) L (o.opposite.orientation (proj x)) =
    o'.orientation (proj' (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) phi x))
  rw [ManifoldOrientation.opposite_orientation, Orientation.map_neg]
  have hmain : Orientation.map (Fin n) L (o.orientation (proj x)) =
      - o'.orientation (proj' (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) phi x)) := by
    calc
      Orientation.map (Fin n) L (o.orientation (proj x))
          = Orientation.map (Fin n) L (Orientation.map (Fin n) Lπ (o_s.orientation x)) := by
              rw [hpos x]
      _ = Orientation.map (Fin n) (Lπ.trans L) (o_s.orientation x) :=
            (DifferentialGeometry.orientation_map_trans Lπ L (o_s.orientation x)).symm
      _ = Orientation.map (Fin n) (Ls.trans Lπ') (o_s.orientation x) := by rw [hlin]
      _ = Orientation.map (Fin n) Lπ' (Orientation.map (Fin n) Ls (o_s.orientation x)) :=
            DifferentialGeometry.orientation_map_trans Ls Lπ' (o_s.orientation x)
      _ = Orientation.map (Fin n) Lπ' (-(o_s.orientation (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) phi x))) := by
            rw [hphi x]
            rfl
      _ = - Orientation.map (Fin n) Lπ' (o_s.orientation (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) phi x)) := by
            rw [Orientation.map_neg]
      _ = - o'.orientation (proj' (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) phi x)) := by rw [hpos' _]
  rw [hmain, neg_neg]

end DifferentialGeometry.Geometry

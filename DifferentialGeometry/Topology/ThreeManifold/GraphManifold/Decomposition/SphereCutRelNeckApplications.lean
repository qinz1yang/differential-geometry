module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Seams
public import DifferentialGeometry.Analysis.Calculus.Interpolation.AffineNeck
public import DifferentialGeometry.Topology.UniformSpace.Periodic
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

def SphereSeam.neckCollar {W : CompactCarrier.{u}} (S : SphereSeam W)
    (h : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ) :
    PartialDiffeomorph sphereSignedCollarModel W.model (ClosureSphere.{u} × ℝ) W.Carrier ∞ :=
  ((Diffeomorph.refl (𝓡 2) ClosureSphere.{u} ∞).prodCongr h).toPartialDiffeomorph.trans S.collar

namespace SphereSeam

variable {W : CompactCarrier.{u}} (S : SphereSeam W) (h : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ)

theorem neckCollar_apply (p : ClosureSphere.{u} × ℝ) :
    S.neckCollar h p = S.collar (p.1, h p.2) := by
  rw [SphereSeam.neckCollar, PartialDiffeomorph.trans_apply]
  rfl

theorem neckCollar_source : (S.neckCollar h).source = univ ×ˢ (h ⁻¹' Ioo (-1) 1) := by
  ext p
  change (p ∈ univ ∧ (p.1, h p.2) ∈ S.collar.source) ↔ _
  rw [S.source_eq]
  simp [sphereSignedCollarSource]

end SphereSeam

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

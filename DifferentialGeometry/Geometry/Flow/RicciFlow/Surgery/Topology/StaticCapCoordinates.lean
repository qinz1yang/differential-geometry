module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCapWitnessReparametrization
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.StaticCapWitness

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M]
  {g : SmoothRiemannianMetric ThreeModel M} {δ : ℝ} {k : ℕ}
  {neck : NormalizedNeck g δ k} {fixed : StaticCapScaffold} {D : ℝ} {m : ℕ} {ε : ℝ}

def HasRadialCoordinates (S : StaticCapWitness neck fixed D m ε) : Prop :=
  (∀ (x : ThreeSpace) (hx : x ∈ standardCapWindow D) (hc : x ∈ standardCapClosedCore),
    S.window ⟨x, hx⟩ = S.capChart ⟨x, hc⟩) ∧
  (∀ (x : neckRetainedCollar δ)
    (hx : (Geometry.Neck.StandardCap.standardCapL + x.val.2) • (x.val.1 : ThreeSpace) ∈ standardCapWindow D),
    S.window ⟨(Geometry.Neck.StandardCap.standardCapL + x.val.2) • (x.val.1 : ThreeSpace), hx⟩ = S.retained x)

theorem HasRadialCoordinates.reparametrizeCapOfLinearIsometry
    {S : StaticCapWitness neck fixed D m ε} (hS : S.HasRadialCoordinates)
    (A : ThreeSpace ≃ₗᵢ[ℝ] ThreeSpace)
    (a : Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere 2)
    (ha : ∀ y : Sphere 2, (a y : ThreeSpace) = A y) :
    (S.reparametrizeCapOfLinearIsometry A a ha).HasRadialCoordinates := by
  exact hS

end DifferentialGeometry.RicciFlow.Surgery.Topology.StaticCapWitness

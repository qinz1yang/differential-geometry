module

public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts
public import DifferentialGeometry.Geometry.Exponential.CartanHadamard
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
public import DifferentialGeometry.Topology.Manifold.ClosedOriented

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem exists_isCoveringMap_of_nonpos_curvature (P : ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) P.Carrier)
    (hc : DifferentialGeometry.RiemannianMetricComplete g)
    (hR : ∀ (x : P.Carrier) (v Y : TangentSpace (𝓡 3) x),
      g.inner x (riemannOp (leviCivitaConnection (I := 𝓡 3) g)
        (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := 𝓡 3) g) x v Y Y) v ≤ 0) :
    ∃ p : E3 → P.Carrier, IsCoveringMap p ∧ Function.Surjective p ∧
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p := by
  let : IsManifold (𝓡 3) 1 P.Carrier :=
    IsManifold.of_le (I := 𝓡 3) (M := P.Carrier) (n := (∞ : WithTop ℕ∞)) (by decide)
  let : TopologicalSpace.MetrizableSpace P.Carrier := Manifold.metrizableSpace (𝓡 3) P.Carrier
  let : T3Space P.Carrier := inferInstance
  let : RiemannianBundle (fun x : P.Carrier => TangentSpace (𝓡 3) x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E3 (fun x : P.Carrier => TangentSpace (𝓡 3) x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace P.Carrier := EMetricSpace.ofRiemannianMetric (𝓡 3) P.Carrier
  let : CompleteSpace P.Carrier := hc.complete
  have hEg : IsMetricNorm (I := 𝓡 3) (M := P.Carrier) g := fun z v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := 𝓡 3) g z v
  obtain ⟨x₀⟩ := (inferInstance : Nonempty P.Carrier)
  exact ⟨_, DifferentialGeometry.Geometry.Riemannian.Exponential.framedExpMap_isCoveringMap_of_nonpos g hEg x₀ hR,
    DifferentialGeometry.Geometry.Riemannian.Exponential.framedExpMap_surjective g hEg x₀,
    DifferentialGeometry.Geometry.Riemannian.Exponential.framedExpMap_isLocalDiffeomorph_of_nonpos g hEg x₀ hR⟩

end DifferentialGeometry.Geometry

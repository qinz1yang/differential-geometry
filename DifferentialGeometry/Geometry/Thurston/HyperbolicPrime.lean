module

public import DifferentialGeometry.Geometry.Thurston.FlatPrime
public import DifferentialGeometry.Geometry.Exponential.CartanHadamard
public import DifferentialGeometry.Topology.ThreeManifold.PrimeCovering
public import DifferentialGeometry.Topology.Covering.PathLiftingCriterion
public import DifferentialGeometry.Geometry.Exponential.ConjugatePoint.CurvatureBound
public import DifferentialGeometry.Geometry.Exponential.GaussLemma.Framed
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Agreement
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Lift
public import DifferentialGeometry.Geometry.Comparison.Hadamard.CoveringMap

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Thurston

open DifferentialGeometry DifferentialGeometry.Topology

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection in
theorem inner_riemannOp_le_zero_of_hyperbolic {P : ConnectedClosedOrientedManifold.{u} 3}
    (g : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier) (hg : g.model = .hyperbolic)
    (x : P.Carrier) (v Y : TangentSpace (𝓡 3) x) :
    g.metric.inner x (riemannOp (leviCivitaConnection (I := 𝓡 3) g.metric)
        (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := 𝓡 3) g.metric) x v Y Y) v ≤ 0 := by
  have hA : DifferentialGeometry.Geometry.HasThurstonAtlas g.metric .hyperbolic := hg ▸ g.atlas
  have hsec := DifferentialGeometry.Geometry.hasConstantSectionalCurvature_of_hasThurstonAtlas_hyperbolic hA
  rw [DifferentialGeometry.Geometry.riemannOp_eq_smul_of_hasConstantSectionalCurvature hsec x v Y Y]
  simp only [map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul]
  have hcs := SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g.metric x v Y
  rw [g.metric.symm x Y v]
  nlinarith

theorem exists_isCoveringMap_of_hyperbolic (P : ConnectedClosedOrientedManifold.{u} 3)
    (g : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier) (hg : g.model = .hyperbolic) :
    ∃ p : E3 → P.Carrier, IsCoveringMap p ∧ Function.Surjective p ∧
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p :=
  DifferentialGeometry.Geometry.exists_isCoveringMap_of_nonpos_curvature P g.metric g.complete
    (inner_riemannOp_le_zero_of_hyperbolic g hg)

theorem isIrreducible_of_hyperbolicStructure (P : ConnectedClosedOrientedManifold.{u} 3)
    (g : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier) (hg : g.model = .hyperbolic) :
    ThreeManifold.IsIrreducible P := by
  obtain ⟨p, hp, hsurj, hlocal⟩ := exists_isCoveringMap_of_hyperbolic P g hg
  exact ThreeManifold.isIrreducible_of_isCoveringMap P hp hsurj hlocal

def HyperbolicStructurePrime : Prop :=
  ∀ P : ConnectedClosedOrientedManifold.{u} 3,
    ∀ g : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier, g.model = .hyperbolic → ThreeManifold.IsPrime P

end DifferentialGeometry.Geometry.Thurston

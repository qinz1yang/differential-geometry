module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.Diffeomorph
public import DifferentialGeometry.Topology.Manifold.ClosedThreeBall
public import DifferentialGeometry.Topology.Attachment.CappingComponents
public import DifferentialGeometry.Topology.ThreeManifold.CutCap
public import DifferentialGeometry.Topology.ThreeManifold.CutBandFrontier

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Function

namespace DifferentialGeometry.Topology.ThreeManifold.Capping

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {T : TubeSystem M} (K : Capping T N)
  (A : T.Boundary → Topology.Manifold.ThreeBall ≃ₜ Topology.Manifold.ThreeBall)
  (a : T.Boundary → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 ≃ₜ DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)
  (hboundary : ∀ b y, A b (Topology.Manifold.sphereToThreeBall y) = Topology.Manifold.sphereToThreeBall (a b y))

def reparametrizeCaps : Capping T N where
  coreInclusion := K.coreInclusion
  coreEmbedding := K.coreEmbedding
  cap b := (K.cap b).comp ⟨A b, (A b).continuous⟩
  capEmbedding b := (K.capEmbedding b).comp (A b).isEmbedding
  attaching b := (a b).trans (K.attaching b)
  boundary_eq b y := by
    change K.cap b (A b (Topology.Manifold.sphereToThreeBall y)) =
      K.coreInclusion (T.coreBoundarySphere b (K.attaching b (a b y)))
    rw [hboundary]
    exact K.boundary_eq b (a b y)
  exhaustive := by
    change range K.coreInclusion ∪ (⋃ b, range (K.cap b ∘ A b)) = univ
    simp only [Surjective.range_comp (A _).surjective]
    exact K.exhaustive
  core_cap_intersection b := by
    change range K.coreInclusion ∩ range (K.cap b ∘ A b) =
      range (K.coreInclusion.comp (T.coreBoundarySphere b))
    rw [(A b).surjective.range_comp]
    exact K.core_cap_intersection b
  cap_disjoint := by
    intro b c hbc
    change Disjoint (range (K.cap b ∘ A b)) (range (K.cap c ∘ A c))
    rw [(A b).surjective.range_comp, (A c).surjective.range_comp]
    exact K.cap_disjoint hbc




theorem range_cap_reparametrizeCaps (b : T.Boundary) :
    range ((K.reparametrizeCaps A a hboundary).cap b) = range (K.cap b) :=
  (A b).surjective.range_comp (K.cap b)

end DifferentialGeometry.Topology.ThreeManifold.Capping

namespace DifferentialGeometry.Topology.ThreeManifold.CutCapTopology

variable {M Q D N : Type*} [TopologicalSpace M] [TopologicalSpace Q]
  [TopologicalSpace D] [TopologicalSpace N] (E : CutCapTopology M Q D N)
  (A : E.tubes.Boundary → Topology.Manifold.ThreeBall ≃ₜ Topology.Manifold.ThreeBall)
  (a : E.tubes.Boundary → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 ≃ₜ DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)
  (hboundary : ∀ b y, A b (Topology.Manifold.sphereToThreeBall y) = Topology.Manifold.sphereToThreeBall (a b y))

def reparametrizeCaps : CutCapTopology M Q D N where
  tubes := E.tubes
  capping := E.capping.reparametrizeCaps A a hboundary
  presentation := E.presentation
  nontrivial := E.nontrivial




end DifferentialGeometry.Topology.ThreeManifold.CutCapTopology

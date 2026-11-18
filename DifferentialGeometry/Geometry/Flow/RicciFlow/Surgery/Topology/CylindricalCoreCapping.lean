module

public import DifferentialGeometry.Topology.ThreeManifold.CylindricalCoreCapping
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.CutBandCylinder

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCapping

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

theorem isPoincareStandard_component_of_cylindrical_core
    (x : T.core) (U : PartialDiffeomorph Geometry.Neck.CylinderModel (𝓡 3) Geometry.Neck.Cylinder M.Carrier ∞)
    (hU : univ ×ˢ Icc (0 : ℝ) 1 ⊆ U.source)
    (hcore : U '' (univ ×ˢ Icc (0 : ℝ) 1) = Subtype.val '' connectedComponent x)
    (b₀ b₁ : T.Boundary)
    (hzero : ∀ z : Sphere 2, U (z, 0) = T.boundarySphere b₀ z)
    (hone : ∀ z : Sphere 2, U (z, 1) = T.boundarySphere b₁ z)
    (hboundary : ∀ b : T.Boundary,
      (∃ z : Sphere 2, T.coreBoundarySphere b z ∈ connectedComponent x) →
        b = b₀ ∨ b = b₁) :
    isPoincareStandard (N.component (ConnectedComponents.mk (C.coreInclusion x))).Carrier := by
  apply C.isPoincareStandard_component_of_cylindrical_core_boundary_ranges x U hU hcore b₀ b₁
    (by simp only [hzero]) (by simp only [hone]) hboundary

end DifferentialGeometry.Topology.SphericalCapping

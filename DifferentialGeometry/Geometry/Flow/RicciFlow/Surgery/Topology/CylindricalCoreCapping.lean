module

public import DifferentialGeometry.Topology.ThreeManifold.CylindricalCoreCapping
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutBandCylinder

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCapping

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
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


theorem isPoincareStandard_component_of_returned_cylinder
    (R : PartialDiffeomorph Geometry.Neck.CylinderModel Manifold.ThreeSpaceModel Geometry.Neck.Cylinder M.Carrier ∞)
    (hR : univ ×ˢ Icc (0 : ℝ) 1 ⊆ R.source)
    (b₀ b₁ : T.Boundary)
    (hzero : range (fun z : Sphere 2 => R (z, 0)) = range (T.boundarySphere b₀))
    (hone : range (fun z : Sphere 2 => R (z, 1)) = range (T.boundarySphere b₁))
    (hinter : R '' (univ ×ˢ Icc (0 : ℝ) 1) ∩
        (⋃ a, T.tube a '' {q : TubeDomain | (-1 : ℝ) ≤ q.2.val ∧ q.2.val ≤ 1}) =
      range (T.boundarySphere b₀) ∪ range (T.boundarySphere b₁))
    (hfront : frontier ((⋃ a, T.tube a ''
        {q : TubeDomain | (-1 : ℝ) ≤ q.2.val ∧ q.2.val ≤ 1}) ∪
        R '' (univ ×ˢ Icc (0 : ℝ) 1)) ⊆
      ⋃ b : {b : T.Boundary // b ≠ b₀ ∧ b ≠ b₁}, range (T.boundarySphere b.val))
    (x : T.core) (hx : x.val ∈ R '' (univ ×ˢ Icc (0 : ℝ) 1)) :
    isPoincareStandard (N.component (ConnectedComponents.mk (C.coreInclusion x))).Carrier := by
  obtain ⟨_, hcomponent⟩ := T.toTopological.cylinder_eq_image_coreComponent_of_return
    R hR b₀ b₁ hinter hfront
  obtain ⟨hcore, hboundary⟩ := hcomponent x hx
  exact C.isPoincareStandard_component_of_cylindrical_core_boundary_ranges
    x R hR hcore b₀ b₁ hzero hone hboundary

end DifferentialGeometry.Topology.SphericalCapping

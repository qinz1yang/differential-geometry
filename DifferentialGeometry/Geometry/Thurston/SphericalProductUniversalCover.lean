module

public import DifferentialGeometry.Geometry.Metric.LocalIsometryCovering
public import DifferentialGeometry.Geometry.Metric.Product.SphereLine.UniversalCover
public import DifferentialGeometry.Geometry.Thurston.SphericalProductDevelopingMap
public import DifferentialGeometry.Geometry.Thurston.SphericalProductOrientation
public import DifferentialGeometry.Topology.Attachment.CappingComponents
public import DifferentialGeometry.Topology.Covering.CylindricalModel
public import DifferentialGeometry.Topology.Covering.SmoothLift
public import DifferentialGeometry.Topology.LoopSpace.FamilySphere
import all DifferentialGeometry.Topology.Attachment.CappingComponents

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.SphericalProduct

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "CI" => SpatialNeckCylinderModel

universe u

theorem mem_developingDeckGroup_iff {M : Type*} (f : SpatialNeckCylinder → M)
    (γ : CylinderIsometry) :
    γ ∈ developingDeckGroup f ↔ ∀ p, f (cylinderAct γ p) = f p := Iff.rfl

theorem sphericalProductUniversalCover : SphericalProductUniversalCover.{u} := by
  intro P g hg
  have hA : DifferentialGeometry.Geometry.HasThurstonAtlas g.metric .sphericalProduct := hg ▸ g.atlas
  obtain ⟨f, hf, hiso⟩ := exists_developing_of_modelAtlas g.metric g.complete hA
  exact exists_cylinderQuotientPresentation_of_developing g.metric hf hiso P.orientation

end DifferentialGeometry.Geometry.SphericalProduct

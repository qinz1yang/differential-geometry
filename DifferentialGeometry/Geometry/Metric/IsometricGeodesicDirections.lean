module

public import DifferentialGeometry.Geometry.Metric.IsometricGeodesicRepresentative
public import DifferentialGeometry.Geometry.Metric.SpaceOfDirections

@[expose] public section

set_option autoImplicit false

noncomputable section

open UniformSpace (Completion)

namespace Metric

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {p : X}
variable (f : X → Y) (hf : Isometry f) [HasAnglesAt p] [HasAnglesAt (f p)]

def GeodesicDirections.map : GeodesicDirections p → GeodesicDirections (f p) :=
  SeparationQuotient.map (fun σ : GeodesicRepresentative p => σ.map f hf)

theorem GeodesicDirections.isometry_map :
    Isometry (map f hf : GeodesicDirections p → GeodesicDirections (f p)) := by
  apply Isometry.of_dist_eq
  intro a b
  obtain ⟨σ, rfl⟩ := SeparationQuotient.surjective_mk a
  obtain ⟨τ, rfl⟩ := SeparationQuotient.surjective_mk b
  change dist (map f hf σ.geodesicDirection) (map f hf τ.geodesicDirection) =
    dist σ.geodesicDirection τ.geodesicDirection
  rw [show GeodesicDirections.map f hf σ.geodesicDirection = (σ.map f hf).geodesicDirection from
      SeparationQuotient.map_mk (GeodesicRepresentative.isometry_map f hf).uniformContinuous σ,
    show GeodesicDirections.map f hf τ.geodesicDirection = (τ.map f hf).geodesicDirection from
      SeparationQuotient.map_mk (GeodesicRepresentative.isometry_map f hf).uniformContinuous τ]
  change dist (SeparationQuotient.mk (σ.map f hf)) (SeparationQuotient.mk (τ.map f hf)) =
    dist (SeparationQuotient.mk σ) (SeparationQuotient.mk τ)
  rw [SeparationQuotient.dist_mk, SeparationQuotient.dist_mk]
  exact σ.angle_map τ f hf

def SpaceOfDirections.map : SpaceOfDirections p → SpaceOfDirections (f p) :=
  Completion.map (GeodesicDirections.map f hf)

theorem SpaceOfDirections.isometry_map :
    Isometry (map f hf : SpaceOfDirections p → SpaceOfDirections (f p)) :=
  (GeodesicDirections.isometry_map f hf).completion_map

theorem SpaceOfDirections.map_direction (σ : GeodesicRepresentative p) :
    map f hf σ.direction = (σ.map f hf).direction := by
  change map f hf σ.geodesicDirection.toDirection =
    (σ.map f hf).geodesicDirection.toDirection
  rw [show SpaceOfDirections.map f hf σ.geodesicDirection.toDirection =
      (GeodesicDirections.map f hf σ.geodesicDirection).toDirection from
    Completion.map_coe (GeodesicDirections.isometry_map f hf).uniformContinuous _,
    show GeodesicDirections.map f hf σ.geodesicDirection =
      (σ.map f hf).geodesicDirection from
    SeparationQuotient.map_mk (GeodesicRepresentative.isometry_map f hf).uniformContinuous σ]

end Metric

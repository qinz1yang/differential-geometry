import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.Width
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.ClassWidthDeformation
import DifferentialGeometry.Topology.ThreeManifold.EventData

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.Families

open Surgery.Topology Width CurveShortening

universe u

abbrev ComponentInteriorRampDeformation (P : OrientedThreeStage.{u}) (a b : ℝ) (hab : a < b)
    (c : ConnectedComponents P.Carrier) : Prop :=
  letI := P.component_connected c
  ∀ (u : ℝ) (_hu : u ∈ Ioo a b) (v : ℝ) (_hv : v ∈ Ioo u b)
    (B : RicciBackground (I := ThreeModel) (M := (P.component c).Carrier)
      (RealTimeInterval.closedOpen a b hab) u v),
    ∀ (s t : ℝ) (hst : s < t), u ≤ s → t ≤ v → RampFamilyDeformation s t hst B.family

theorem componentInteriorRampDeformation_of_family_deformation {P : OrientedThreeStage.{u}}
    {a b : ℝ} {hab : a < b} (c : ConnectedComponents P.Carrier) :
    ComponentInteriorRampDeformation P a b hab c := by
  intro u _hu v _hv B s t hst hs ht
  exact @rfs_rampFamilyDeformation_of_family_deformation _ _ _ _ _ _ _ _ _
    (inferInstance : TopologicalSpace (P.component c).Carrier)
    (inferInstance : ChartedSpace ThreeSpace (P.component c).Carrier)
    (inferInstance : IsManifold ThreeModel ∞ (P.component c).Carrier)
    (inferInstance : SigmaCompactSpace (P.component c).Carrier)
    (inferInstance : T2Space (P.component c).Carrier)
    (inferInstance : CompactSpace (P.component c).Carrier)
    (P.component_connected c)
    (inferInstance : ModelWithCorners.Boundaryless ThreeModel)
    _ _ _ B (by simp [ThreeSpace]) s t hst hs ht

end DifferentialGeometry.RicciFlow.Extinction.Families

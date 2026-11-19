module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.SphericalSpaceFormGraphPresentation
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.SphereProductGraphPresentation
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RawConnectedSumConnector
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereBundle
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.ProjectiveLens
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.NormalizeTerminalSplit
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SphereProduct

@[expose] public section

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Topology.ThreeManifold.Seifert
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem rawGraphPresentation_connectedSum_of_sphericalSpaceForm_cyclic
    (G₁ G₂ : SphericalSpaceFormGroup) [IsCyclic G₁.group] [IsCyclic G₂.group] :
    Nonempty (RawGraphPresentation (NoCuts.carrier
      (connectedSum G₁.manifold.ulift.{0, u} G₂.manifold.ulift.{0, u}))) := by
  obtain ⟨R₁⟩ := rawGraphPresentation_of_sphericalSpaceForm_cyclic.{u} G₁
  obtain ⟨R₂⟩ := rawGraphPresentation_of_sphericalSpaceForm_cyclic.{u} G₂
  exact rawGraphPresentation_connectedSum _ _ R₁ R₂

theorem rawGraphPresentation_connectedSum_projectiveThreeSpaceLift_sphereTwoTimesCircleLift :
    Nonempty (RawGraphPresentation (NoCuts.carrier
      (connectedSum projectiveThreeSpaceLift.{u} sphereTwoTimesCircleLift.ulift.{0, u}))) := by
  obtain ⟨R₁, -⟩ := exists_rawGraphPresentation_of_projectiveThreeSpaceLift_diffeomorph
    (W := NoCuts.carrier projectiveThreeSpaceLift.{u}) (Diffeomorph.refl _ _ ∞)
  obtain ⟨R₂⟩ := exists_rawGraphPresentation_of_sphereTwoTimesCircle_diffeomorph
    (NoCuts.carrier sphereTwoTimesCircleLift.ulift.{0, u})
    (sphereTwoTimesCircleUliftProduct.{u}.trans
      ((uliftDiffeomorph (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).symm.prodCongr
        sphereOneDiffeomorphCircle.symm))
  exact rawGraphPresentation_connectedSum _ _ R₁ R₂

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

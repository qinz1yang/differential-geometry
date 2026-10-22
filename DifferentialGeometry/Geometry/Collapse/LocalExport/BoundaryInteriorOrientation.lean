import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorCompletion
import DifferentialGeometry.Topology.Manifold.SmoothOrientationPullback
import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.SeamOrientationGlue

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u

theorem nonempty_interiorOrientation_BDRY5 (W : CompactCarrier.{u}) :
    letI := interiorCharted_BDRY1 W
    haveI := interiorManifold_BDRY1 W
    Nonempty (ManifoldOrientation (𝓡 3) (W.pieceInterior ⊤) 3) := by
  let _ := interiorCharted_BDRY1 W
  have _ := interiorManifold_BDRY1 W
  let o₀ : ManifoldOrientation W.model (W.pieceInterior ⊤) 3 :=
    W.orientation.restrictOpen (W.pieceInterior ⊤)
  have hdim : Module.finrank ℝ E3 = 3 := by simp
  let o₁ : ManifoldOrientation W.model (W.pieceInterior ⊤) (Module.finrank ℝ E3) :=
    OrientationAssembly.reindexManifoldOrientation W.model (finCongr hdim.symm) o₀
  let so := DifferentialGeometry.Topology.Manifold.smoothOrientationOfManifoldOrientation
    W.model o₁
  let F := (DifferentialGeometry.Manifold.interiorAtlasDiffeomorph W.model ∞
    (M := W.pieceInterior ⊤)).symm
  let so' := DifferentialGeometry.Topology.Manifold.pullbackSmoothOrientation (𝓡 3) W.model F
    F.contMDiff (fun x => (F.mfderivToContinuousLinearEquiv (by simp) x).bijective) so
  obtain ⟨O, -⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_manifoldOrientation_eq_of_smoothOrientation
      (𝓡 3) so'
  exact ⟨OrientationAssembly.reindexManifoldOrientation (𝓡 3) (finCongr hdim) O⟩

end DifferentialGeometry.Geometry.Collapse

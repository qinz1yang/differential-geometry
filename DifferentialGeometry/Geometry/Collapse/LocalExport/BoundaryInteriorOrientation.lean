module

public import DifferentialGeometry.Geometry.Boundary.InteriorCompletion
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u

theorem nonempty_interiorOrientation (W : CompactCarrier.{u}) :
    letI := interiorCharted W
    haveI := interiorManifold W
    Nonempty (ManifoldOrientation (𝓡 3) (W.pieceInterior ⊤) 3) := by
  let _ := interiorCharted W
  have _ := interiorManifold W
  let o₀ : ManifoldOrientation W.model (W.pieceInterior ⊤) 3 :=
    W.orientation.restrictOpen (W.pieceInterior ⊤)
  have hdim : Module.finrank ℝ E3 = 3 := by simp
  let o₁ : ManifoldOrientation W.model (W.pieceInterior ⊤) (Module.finrank ℝ E3) :=
    ConnectedSum.SeamOrientation.reindexManifoldOrientation W.model (finCongr hdim.symm) o₀
  let so := DifferentialGeometry.Topology.Manifold.smoothOrientationOfManifoldOrientation
    W.model o₁
  let F := (DifferentialGeometry.Manifold.interiorAtlasDiffeomorph W.model ∞
    (M := W.pieceInterior ⊤)).symm
  let so' := DifferentialGeometry.Topology.Manifold.pullbackSmoothOrientation (𝓡 3) W.model F
    F.contMDiff (fun x => (F.mfderivToContinuousLinearEquiv (by simp) x).bijective) so
  obtain ⟨O, -⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_manifoldOrientation_eq_of_smoothOrientation
      (𝓡 3) so'
  exact ⟨ConnectedSum.SeamOrientation.reindexManifoldOrientation (𝓡 3) (finCongr hdim) O⟩

end DifferentialGeometry.Geometry.Collapse

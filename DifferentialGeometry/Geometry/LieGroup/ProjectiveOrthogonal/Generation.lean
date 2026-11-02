/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hongzhou Lin
-/
import DifferentialGeometry.Geometry.LieGroup.ProjectiveOrthogonal.HorosphericalGenerators
import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Generation

noncomputable section

open Set Matrix
open DifferentialGeometry.ProjectiveOrthogonalGroup

namespace DifferentialGeometry.TransverseGeneration

open Hyperbolic HyperbolicAction HyperbolicFaithful HyperbolicBoundary
open BoundaryTopology MobiusBoundary Horospherical AsymptoticRays HorosphereProjection
open GeodesicFlow LorentzGenerators

variable {m : ℕ}

local instance : MulAction (IsometryGroup m) (HUpper (m + 1)) := poMulAction (by omega)
local instance : MulAction (IsometryGroup m) (BoundaryH (m + 1)) := poBoundaryMulAction (by omega)

theorem exists_smul_standard (v : Tangent m) :
    ∃ g : IsometryGroup m, g • (standardTangent : Tangent m) = v := by
  obtain ⟨g, _, hg⟩ := exists_mem_smul_standard ⊤ (fun _ => trivial)
    (fun _ => trivial) (by trivial) v
  exact ⟨g, hg⟩

theorem frameProjection_surjective (Γ : Subgroup (IsometryGroup m)) :
    Function.Surjective (frameProjection Γ) := by
  intro q
  induction q using Quotient.inductionOn with
  | h v =>
    obtain ⟨g, hg⟩ := exists_smul_standard v
    refine ⟨DifferentialGeometry.HomogeneousSpaceMeasure.projection Γ g, ?_⟩
    change GeodesicFlow.projection Γ (g • (standardTangent : Tangent m)) =
      GeodesicFlow.projection Γ v
    rw [hg]

theorem frameProjection_right_transverse (Γ : Subgroup (IsometryGroup m))
    {h : IsometryGroup m} (hh : h ∈ transverse)
    (q : DifferentialGeometry.HomogeneousSpaceMeasure.FrameQuotient Γ) :
    frameProjection Γ (DifferentialGeometry.HomogeneousSpaceMeasure.right Γ h q) = frameProjection Γ q := by
  induction q using Quotient.inductionOn with
  | h g =>
    change GeodesicFlow.projection Γ ((g * h) • (standardTangent : Tangent m)) =
      GeodesicFlow.projection Γ (g • standardTangent)
    rw [mul_smul, mem_transverse h |>.mp hh]

end DifferentialGeometry.TransverseGeneration

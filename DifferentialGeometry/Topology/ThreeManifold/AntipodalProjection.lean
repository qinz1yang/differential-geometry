module

public import DifferentialGeometry.Topology.ThreeManifold.SphericalSpaceFormProjective

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

local notation "E4" => EuclideanSpace ℝ (Fin 4)

theorem eq_or_eq_neg_of_antipodal_projection_eq (x y : sphere (0 : E4) 1)
    (h : SphericalSpaceFormGroup.antipodal.projection x =
      SphericalSpaceFormGroup.antipodal.projection y) :
    (y : E4) = x ∨ (y : E4) = -x := by
  obtain ⟨γ, hγ⟩ := (SphericalSpaceFormGroup.antipodal.projection_eq_iff x y).1 h
  have hv := congrArg (fun z : sphere (0 : E4) 1 => (z : E4)) hγ
  simp only [DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo_coe] at hv
  rcases γ.2 with h1 | h1
  · left
    rw [← hv, h1]
    rfl
  · right
    rw [← hv]
    have h2 : γ.val = LinearIsometryEquiv.neg ℝ := h1
    rw [h2]
    rfl

theorem antipodal_projection_neg (p : sphere (0 : E4) 1) :
    SphericalSpaceFormGroup.antipodal.projection (-p) =
      SphericalSpaceFormGroup.antipodal.projection p := by
  have hmem : LinearIsometryEquiv.neg ℝ ∈ SphericalSpaceFormGroup.antipodal.group :=
    Or.inr rfl
  symm
  refine (SphericalSpaceFormGroup.antipodal.projection_eq_iff _ _).2
    ⟨⟨LinearIsometryEquiv.neg ℝ, hmem⟩, ?_⟩
  refine Subtype.ext ?_
  rw [DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo_coe]
  exact rfl

end DifferentialGeometry.Topology

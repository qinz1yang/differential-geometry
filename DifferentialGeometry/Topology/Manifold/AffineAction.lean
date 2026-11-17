module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Geometry.Manifold.Instances.Real

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Γ : Type*} [Group Γ] [MulAction Γ E3]

theorem properlyDiscontinuousSMul_of_affine (A : Γ → E3 ≃ₗᵢ[ℝ] E3) (c : Γ → E3)
    (hact : ∀ γ x, γ • x = A γ x + c γ) (hfin : ∀ R : ℝ, {γ : Γ | ‖c γ‖ ≤ R}.Finite) :
    ProperlyDiscontinuousSMul Γ E3 := by
  refine ⟨fun {K L} hK hL => ?_⟩
  obtain ⟨R, hR⟩ := (hK.isBounded.union hL.isBounded).subset_closedBall (0 : E3)
  refine (hfin (R + R)).subset ?_
  rintro γ ⟨_, ⟨k, hk, rfl⟩, hl⟩
  have hk' : ‖k‖ ≤ R := mem_closedBall_zero_iff.mp (hR (Or.inl hk))
  have hl' : ‖A γ k + c γ‖ ≤ R := by
    rw [← hact]
    exact mem_closedBall_zero_iff.mp (hR (Or.inr hl))
  change ‖c γ‖ ≤ R + R
  calc ‖c γ‖ = ‖(A γ k + c γ) - A γ k‖ := by rw [add_sub_cancel_left]
    _ ≤ ‖A γ k + c γ‖ + ‖A γ k‖ := norm_sub_le _ _
    _ ≤ R + R := by rw [LinearIsometryEquiv.norm_map]; linarith

theorem continuousConstSMul_of_affine (A : Γ → E3 ≃ₗᵢ[ℝ] E3) (c : Γ → E3)
    (hact : ∀ γ x, γ • x = A γ x + c γ) : ContinuousConstSMul Γ E3 := by
  refine ⟨fun γ => ?_⟩
  rw [show (fun x : E3 => γ • x) = fun x => A γ x + c γ from funext (hact γ)]
  exact (A γ).continuous.add continuous_const

theorem contMDiffConstSMul_of_affine (A : Γ → E3 ≃ₗᵢ[ℝ] E3) (c : Γ → E3)
    (hact : ∀ γ x, γ • x = A γ x + c γ) : ContMDiffConstSMul (𝓡 3) ∞ Γ E3 := by
  refine ⟨fun γ => ?_⟩
  rw [show (fun x : E3 => γ • x) = fun x => A γ x + c γ from funext (hact γ)]
  exact contMDiff_iff_contDiff.mpr ((A γ).contDiff.add contDiff_const)

end DifferentialGeometry.Topology.Manifold

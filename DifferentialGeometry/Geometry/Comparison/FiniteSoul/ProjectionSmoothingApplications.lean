module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.ProjectionSmoothing

@[expose] public section

set_option autoImplicit false

noncomputable section

open Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.FiniteSoul

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_smooth_projection_linearIsometryEquiv_circle {k : ℕ}
    (P : sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 → F →L[ℝ] F)
    (hP : ContMDiff (𝓡 1) 𝓘(ℝ, F →L[ℝ] F) k P) (hidem : ∀ s, P s ∘L P s = P s)
    (hsymm : ∀ s, (P s).adjoint = P s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Phat : sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 → F →L[ℝ] F)
      (B : sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 → F ≃ₗᵢ[ℝ] F),
      ContMDiff (𝓡 1) 𝓘(ℝ, F →L[ℝ] F) ∞ Phat ∧
      ContMDiff (𝓡 1) 𝓘(ℝ, F →L[ℝ] F) k (fun s => ((B s).toContinuousLinearEquiv : F →L[ℝ] F)) ∧
      (∀ s, ‖Phat s - P s‖ < δ) ∧ ∀ s v, B s (P s v) = Phat s (B s v) := by
  obtain ⟨Phat, Bmap, hPhat, hB, hδs, -, -, hint, hBB, hBB', -, -, -, -⟩ :=
    exists_smooth_projection_and_orthogonal_intertwiner P hP hidem hsymm hδ
  have hmem : ∀ s, Bmap s ∈ unitary (F →L[ℝ] F) := fun s => by
    rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint]
    exact ⟨hBB s, hBB' s⟩
  refine ⟨Phat, fun s => Unitary.linearIsometryEquiv ⟨Bmap s, hmem s⟩, hPhat, ?_, hδs,
    fun s v => congrArg (fun L : F →L[ℝ] F => L v) (hint s)⟩
  have hfun : (fun s => ((Unitary.linearIsometryEquiv ⟨Bmap s, hmem s⟩ : F ≃ₗᵢ[ℝ] F)
      |>.toContinuousLinearEquiv : F →L[ℝ] F)) = Bmap := by
    funext s
    ext v
    rfl
  rw [hfun]
  exact hB

end DifferentialGeometry.Geometry.FiniteSoul

module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Chebyshev
public import DifferentialGeometry.Analysis.InnerProductSpace.IsometryStability

@[expose] public section

set_option autoImplicit false

open scoped InnerProductSpace RealInnerProductSpace
open Finset Module

namespace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem exists_linearIsometryEquiv_anchor_alignment [FiniteDimensional ℝ E] {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 ≤ δ) (hδa : 20 * (finrank ℝ E : ℝ) * δ ≤ a) (f : E → E) (h0 : f 0 = 0)
    (hdist : ∀ v w, ‖v‖ < 2 * a → ‖w‖ < 2 * a → |‖f v - f w‖ - ‖v - w‖| ≤ δ) :
    ∃ Q : E ≃ₗᵢ[ℝ] E, ∀ v, ‖v‖ ≤ a → ‖f v - Q v‖ ≤ 24 * (finrank ℝ E : ℝ) * δ := by
  exact exists_linearIsometryEquiv_close_of_distortion_le ha hδ hδa f h0 hdist

theorem exists_linearIsometryEquiv_anchor_alignment_euclidean {n : ℕ} {a δ : ℝ} (ha : 0 < a)
    (hδ : 0 ≤ δ) (hδa : 20 * (n : ℝ) * δ ≤ a)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (h0 : f 0 = 0)
    (hdist : ∀ v w, ‖v‖ < 2 * a → ‖w‖ < 2 * a → |‖f v - f w‖ - ‖v - w‖| ≤ δ) :
    ∃ Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ v, ‖v‖ ≤ a → ‖f v - Q v‖ ≤ 24 * (n : ℝ) * δ := by
  have h := exists_linearIsometryEquiv_close_of_distortion_le ha hδ
    (by rwa [finrank_euclideanSpace_fin]) f h0 hdist
  rwa [finrank_euclideanSpace_fin] at h

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

theorem exists_coisometry_raw_factor_alignment {X : Type*} (u : X → F) (Ψ : X → G)
    (P : F →L[ℝ] G) (hP : P.comp (ContinuousLinearMap.adjoint P) = ContinuousLinearMap.id ℝ G)
    (c d : G) {a δ ec : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) (hδa : 20 * (finrank ℝ G : ℝ) * δ ≤ a)
    (f : G → G) (h0 : f 0 = 0)
    (hdist : ∀ v w, ‖v‖ < 2 * a → ‖w‖ < 2 * a → |‖f v - f w‖ - ‖v - w‖| ≤ δ)
    (hraw : ∀ x, ‖Ψ x - f (P (u x) - c) - d‖ ≤ ec) (hball : ∀ x, ‖P (u x) - c‖ ≤ a) :
    ∃ A : F →L[ℝ] G, ∃ b₀ : G,
      A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ G ∧
        ∀ x, ‖Ψ x - A (u x) - b₀‖ ≤ ec + 24 * (finrank ℝ G : ℝ) * δ := by
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_close_of_distortion_le ha hδ hδa f h0 hdist
  refine ⟨(Q : G →L[ℝ] G).comp P, d - Q c, ?_, fun x => ?_⟩
  · rw [ContinuousLinearMap.adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm]
    ext y
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    have := congrArg (fun T : G →L[ℝ] G => T (Q.symm y)) hP
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    change Q (P (ContinuousLinearMap.adjoint P (Q.symm y))) = y
    rw [this]
    exact Q.apply_symm_apply y
  · have hsplit : Ψ x - ((Q : G →L[ℝ] G).comp P) (u x) - (d - Q c) =
        (Ψ x - f (P (u x) - c) - d) + (f (P (u x) - c) - Q (P (u x) - c)) := by
      change Ψ x - Q (P (u x)) - (d - Q c) = _
      rw [map_sub]
      abel
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (hraw x) (hQ _ (hball x)))

theorem exists_coisometry_raw_factor_alignment_of_offset {X : Type*} (u : X → F) (Ψ : X → G)
    (P : F →L[ℝ] G) (hP : P.comp (ContinuousLinearMap.adjoint P) = ContinuousLinearMap.id ℝ G)
    (c d : G) {a δ ec : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) (hδa : 20 * (finrank ℝ G : ℝ) * δ ≤ a)
    (f : G → G) (hdist : ∀ v w, ‖v‖ < 2 * a → ‖w‖ < 2 * a → |‖f v - f w‖ - ‖v - w‖| ≤ δ)
    (hraw : ∀ x, ‖Ψ x - f (P (u x) - c) - d‖ ≤ ec) (hball : ∀ x, ‖P (u x) - c‖ ≤ a) :
    ∃ A : F →L[ℝ] G, ∃ b₀ : G,
      A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ G ∧
        ∀ x, ‖Ψ x - A (u x) - b₀‖ ≤ ec + 24 * (finrank ℝ G : ℝ) * δ := by
  refine exists_coisometry_raw_factor_alignment u Ψ P hP c (d + f 0) ha hδ hδa
    (fun v => f v - f 0) (sub_self _) (fun v w hv hw => ?_) (fun x => ?_) hball
  · simpa using hdist v w hv hw
  · have : Ψ x - (f (P (u x) - c) - f 0) - (d + f 0) = Ψ x - f (P (u x) - c) - d := by abel
    rw [this]; exact hraw x

end InnerProductSpace

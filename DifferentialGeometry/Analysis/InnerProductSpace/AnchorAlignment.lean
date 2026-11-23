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

theorem exists_linearIsometryEquiv_anchor_alignment_euclidean {n : ℕ} {a δ : ℝ} (ha : 0 < a)
    (hδ : 0 ≤ δ) (hδa : 20 * (n : ℝ) * δ ≤ a)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (h0 : f 0 = 0)
    (hdist : ∀ v w, ‖v‖ < 2 * a → ‖w‖ < 2 * a → |‖f v - f w‖ - ‖v - w‖| ≤ δ) :
    ∃ Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ v, ‖v‖ ≤ a → ‖f v - Q v‖ ≤ 24 * (n : ℝ) * δ := by
  have h := exists_linearIsometryEquiv_close_of_distortion_le ha hδ
    (by rwa [finrank_euclideanSpace_fin]) f h0 hdist
  rwa [finrank_euclideanSpace_fin] at h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_linearIsometryEquiv_eqOn_of_isometry_ball {a : ℝ} (ha : 0 < a) (f : E → E)
    (h0 : f 0 = 0) (hiso : ∀ v w, ‖v‖ < 2 * a → ‖w‖ < 2 * a → ‖f v - f w‖ = ‖v - w‖) :
    ∃ Q : E ≃ₗᵢ[ℝ] E, ∀ v, ‖v‖ ≤ a → f v = Q v := by
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_close_of_distortion_le ha le_rfl (by simpa using ha.le)
    f h0 (fun v w hv hw => by rw [hiso v w hv hw, sub_self, abs_zero])
  exact ⟨Q, fun v hv => sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hQ v hv))⟩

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

theorem exists_coisometry_eq_of_exact_raw_factor {X : Type*} (u : X → F) (Ψ : X → G)
    (P : F →L[ℝ] G) (hP : P.comp (ContinuousLinearMap.adjoint P) = ContinuousLinearMap.id ℝ G)
    (c d : G) {a : ℝ} (ha : 0 < a) (f : G → G) (h0 : f 0 = 0)
    (hiso : ∀ v w, ‖v‖ < 2 * a → ‖w‖ < 2 * a → ‖f v - f w‖ = ‖v - w‖)
    (hraw : ∀ x, Ψ x = f (P (u x) - c) + d) (hball : ∀ x, ‖P (u x) - c‖ ≤ a) :
    ∃ A : F →L[ℝ] G, ∃ b₀ : G,
      A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ G ∧
        ∀ x, Ψ x = A (u x) + b₀ := by
  obtain ⟨A, b₀, hA, hval⟩ := exists_coisometry_raw_factor_alignment u Ψ P hP c d (ec := 0) ha
    le_rfl (by simpa using ha.le) f h0
    (fun v w hv hw => by rw [hiso v w hv hw, sub_self, abs_zero])
    (fun x => by rw [hraw x]; simp) hball
  refine ⟨A, b₀, hA, fun x => ?_⟩
  have := hval x
  rw [mul_zero, zero_add] at this
  have h := norm_le_zero_iff.mp this
  rw [sub_sub, sub_eq_zero] at h
  exact h

theorem exists_sign_of_anchor_alignment_real {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ)
    (hδa : 20 * δ ≤ a) (f : ℝ → ℝ) (h0 : f 0 = 0)
    (hdist : ∀ v w, |v| < 2 * a → |w| < 2 * a → |(|f v - f w| - |v - w|)| ≤ δ) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ v, |v| ≤ a → |f v - σ * v| ≤ 24 * δ := by
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_close_of_distortion_le (E := ℝ) ha hδ
    (by simpa using hδa) f h0 (fun v w hv hw => by simpa using hdist v w hv hw)
  have hQv : ∀ v : ℝ, Q v = Q 1 * v := fun v => by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have hσ : |Q 1| = 1 := by
    have := Q.norm_map 1
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_one] at this
  refine ⟨Q 1, ?_, fun v hv => ?_⟩
  · rcases (abs_eq zero_le_one).mp hσ with h | h
    · exact Or.inl h
    · exact Or.inr h
  · have := hQ v (by simpa using hv)
    simpa [hQv v] using this

end InnerProductSpace

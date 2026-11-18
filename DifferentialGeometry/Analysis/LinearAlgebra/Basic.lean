module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis

theorem sign_row_comp_adjoint {a : ℝ} (ha : a = 1 ∨ a = -1) :
    (a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).comp
        (ContinuousLinearMap.adjoint (a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))) =
      ContinuousLinearMap.id ℝ _ := by
  rw [map_smul, ContinuousLinearMap.adjoint_id]
  ext v i
  rcases ha with rfl | rfl <;> simp

theorem adjoint_single {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin 1))
    (hA : A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _) :
    A (ContinuousLinearMap.adjoint A (EuclideanSpace.single 0 1)) = EuclideanSpace.single 0 1 ∧
      ‖ContinuousLinearMap.adjoint A (EuclideanSpace.single 0 1)‖ = 1 := by
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1 with he
  have h1 : A (ContinuousLinearMap.adjoint A e) = e := by
    have := congrArg (fun B : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) => B e) hA
    simpa using this
  refine ⟨h1, ?_⟩
  have hn : ‖ContinuousLinearMap.adjoint A e‖ ^ 2 = 1 := by
    have he1 : ‖e‖ = 1 := by simp [he]
    rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left, h1,
      real_inner_self_eq_norm_sq, he1, one_pow]
  have h0 := norm_nonneg (ContinuousLinearMap.adjoint A e)
  nlinarith

theorem mem_range_coe_of_bijective {L : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ]
    EuclideanSpace ℝ (Fin 3)} (h : Function.Bijective L) :
    L ∈ Set.range ((↑) : ((EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) →
      (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
  ⟨(LinearEquiv.ofBijective L.toLinearMap h).toContinuousLinearEquiv, rfl⟩

end DifferentialGeometry.Analysis

namespace LinearMap

theorem bijective_of_comp_eq {E F G' : Type*} [AddCommGroup E] [AddCommGroup F] [AddCommGroup G']
    [Module ℝ E] [Module ℝ F] [Module ℝ G'] (A : F →ₗ[ℝ] G') (V : E →ₗ[ℝ] F) (P : E →ₗ[ℝ] G')
    (h : A ∘ₗ V = P) (hV : Function.Bijective V) (hP : Function.Bijective P) :
    Function.Bijective A := by
  refine ⟨fun x x' hxx' => ?_, fun z => ?_⟩
  · obtain ⟨u, rfl⟩ := hV.2 x
    obtain ⟨u', rfl⟩ := hV.2 x'
    have h1 : P u = P u' := by
      rw [← h]
      exact hxx'
    rw [hP.1 h1]
  · obtain ⟨u, rfl⟩ := hP.2 z
    exact ⟨V u, by rw [← h]; rfl⟩

end LinearMap

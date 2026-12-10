module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Geometry.TensorField.SlotSubstitution.Defs

public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Geometry.TensorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [SigmaCompactSpace M]
    [T2Space M] in
lemma tangentSlotCLM_self (n : ℕ) {b : M}
    (k : Fin n) (Φ : TangentSpace I b →L[ℝ] TangentSpace I b) :
    SlotSubstitution.tangentSlotCLM (I := I) n k Φ k = Φ := by
  unfold SlotSubstitution.tangentSlotCLM
  simp

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [SigmaCompactSpace M]
    [T2Space M] in
lemma tangentSlotCLM_other (n : ℕ) {b : M}
    (k : Fin n) (Φ : TangentSpace I b →L[ℝ] TangentSpace I b)
    {i : Fin n} (h : i ≠ k) :
    SlotSubstitution.tangentSlotCLM (I := I) n k Φ i = ContinuousLinearMap.id ℝ (TangentSpace I b) := by
  unfold SlotSubstitution.tangentSlotCLM
  simp [h]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma tensorSlotSubstCLM_apply (n : ℕ) (b : M)
    (Φ : Fin n → (TangentSpace I b →L[ℝ] TangentSpace I b))
    (τ : Tensor0SSpace n I b) (m : Fin n → TangentSpace I b) :
    Tensor0SSpace.eval (SlotSubstitution.tensorSlotSubstCLM (I := I) n b Φ τ) m =
      Tensor0SSpace.eval τ (fun i => Φ i (m i)) := by
  classical
  unfold SlotSubstitution.tensorSlotSubstCLM SlotSubstitution.tangentSlotCompositionContinuousLinearMap
  rfl

end DifferentialGeometry.Geometry.TensorField

namespace DifferentialGeometry.Geometry.TensorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] in
lemma slotInsertEndoFib_apply_natural (s : ℕ) (k : Fin s) (x : M)
    (Λ : TangentSpace I x →L[ℝ] TangentSpace I x) (A : Tensor0SSpace s I x)
    (m : Fin s → TangentSpace I x) :
    Tensor0SSpace.eval (SlotSubstitution.slotInsertEndoFib (I := I) (M := M) s k x Λ A) m =
      Tensor0SSpace.eval A (Function.update m k (Λ (m k))) := by
  unfold SlotSubstitution.slotInsertEndoFib
  rw [TensorField.tensorSlotSubstCLM_apply]
  congr 1
  funext i
  by_cases h : i = k
  · subst i
    rw [TensorField.tangentSlotCLM_self, Function.update_self]
  · rw [TensorField.tangentSlotCLM_other (I := I) s k Λ h,
      ContinuousLinearMap.id_apply, Function.update_of_ne h]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] in
@[simp] lemma slotInsertEndoFib_apply (s : ℕ) (k : Fin s) (x : M)
    (Λ : TangentSpace I x →L[ℝ] TangentSpace I x) (A : Tensor0SSpace s I x) :
    SlotSubstitution.slotInsertEndoFib (I := I) (M := M) s k x Λ A =
      Tensor0SSpace.ofModel
        ((Tensor0SSpace.toModel A).compContinuousLinearMap
          (fun i : Fin s => if i = k then tangentLinearMapToModel Λ
            else ContinuousLinearMap.id ℝ E)) := by
  apply tensor0SSpace_ext (𝕜 := ℝ) s x
  intro v
  change Tensor0SSpace.eval (SlotSubstitution.slotInsertEndoFib (I := I) (M := M) s k x Λ A) v =
    Tensor0SSpace.eval
      (Tensor0SSpace.ofModel
        ((Tensor0SSpace.toModel A).compContinuousLinearMap
          (fun i : Fin s => if i = k then tangentLinearMapToModel Λ
            else ContinuousLinearMap.id ℝ E))) v
  rw [slotInsertEndoFib_apply_natural, Tensor0SSpace.eval_ofModel,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    Tensor0SSpace.toModel_apply_model_vector, Tensor0SSpace.eval_eq]
  congr 1
  funext i
  by_cases h : i = k
  · subst i
    simp only [ite_eq_left, Function.update_self, tangentLinearMapToModel_apply,
      ContinuousLinearEquiv.symm_apply_apply]
  · rw [ite_eq_right h, ContinuousLinearMap.id_apply, Function.update_of_ne h,
      ContinuousLinearEquiv.symm_apply_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] in
lemma slotInsertEndoFib_apply_eval (s : ℕ) (k : Fin s) (x : M)
    (Λ : TangentSpace I x →L[ℝ] TangentSpace I x) (A : Tensor0SSpace s I x)
    (m : Fin s → E) :
    Tensor0SSpace.toModel (SlotSubstitution.slotInsertEndoFib (I := I) (M := M) s k x Λ A) m =
      Tensor0SSpace.toModel A
        (Function.update m k (tangentLinearMapToModel Λ (m k))) := by
  rw [slotInsertEndoFib_apply, Tensor0SSpace.toModel_ofModel]
  have hfam : (fun i : Fin s =>
      (if i = k then tangentLinearMapToModel Λ else ContinuousLinearMap.id ℝ E) (m i)) =
      Function.update m k (tangentLinearMapToModel Λ (m k)) := by
    funext i
    by_cases h : i = k
    · subst h
      simp
    · rw [ite_eq_right h, Function.update_of_ne h]
      rfl
  exact congrArg (fun t => Tensor0SSpace.toModel A t) hfam

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] in
lemma slotInsertEndoFib_add_left (s : ℕ) (k : Fin s) (x : M)
    (Λ₁ Λ₂ : TangentSpace I x →L[ℝ] TangentSpace I x) :
    SlotSubstitution.slotInsertEndoFib (I := I) (M := M) s k x (Λ₁ + Λ₂) =
      SlotSubstitution.slotInsertEndoFib (I := I) (M := M) s k x Λ₁ +
        SlotSubstitution.slotInsertEndoFib (I := I) (M := M) s k x Λ₂ := by
  apply ContinuousLinearMap.ext
  intro A
  rw [add_apply]
  apply tensor0SSpace_ext (𝕜 := ℝ) s x
  intro v
  change Tensor0SSpace.eval (SlotSubstitution.slotInsertEndoFib (I := I) (M := M) s k x (Λ₁ + Λ₂) A) v =
    Tensor0SSpace.eval
      (SlotSubstitution.slotInsertEndoFib (I := I) (M := M) s k x Λ₁ A +
        SlotSubstitution.slotInsertEndoFib (I := I) (M := M) s k x Λ₂ A) v
  rw [slotInsertEndoFib_apply_natural, Tensor0SSpace.eval_add,
    slotInsertEndoFib_apply_natural, slotInsertEndoFib_apply_natural, add_apply]
  exact ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) s x) A).map_update_add
    v k (Λ₁ (v k)) (Λ₂ (v k))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] in
lemma slotInsertEndoFib_smul_left (s : ℕ) (k : Fin s) (x : M) (c : ℝ)
    (Λ : TangentSpace I x →L[ℝ] TangentSpace I x) :
    SlotSubstitution.slotInsertEndoFib (I := I) (M := M) s k x (c • Λ) =
      c • SlotSubstitution.slotInsertEndoFib (I := I) (M := M) s k x Λ := by
  apply ContinuousLinearMap.ext
  intro A
  rw [smul_apply]
  apply tensor0SSpace_ext (𝕜 := ℝ) s x
  intro v
  change Tensor0SSpace.eval (SlotSubstitution.slotInsertEndoFib (I := I) (M := M) s k x (c • Λ) A) v =
    Tensor0SSpace.eval (c • SlotSubstitution.slotInsertEndoFib (I := I) (M := M) s k x Λ A) v
  rw [slotInsertEndoFib_apply_natural, Tensor0SSpace.eval_smul,
    slotInsertEndoFib_apply_natural, smul_apply]
  exact ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) s x) A).map_update_smul
    v k c (Λ (v k))

end DifferentialGeometry.Geometry.TensorField

end

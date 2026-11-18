module

public import Mathlib.Tactic.FinCases
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Naturality.OpenRestriction
public import DifferentialGeometry.Geometry.Metric.Construction.TensorOpenExtension
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.CrossTensorPullback
public import DifferentialGeometry.Geometry.TensorField.Evaluation
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Opens
public import DifferentialGeometry.Topology.ThreeManifold.CapCore

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I 1 M]

noncomputable def tensor0SPullbackModelEquiv {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y) : E ≃L[Real] E :=
  ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm.trans
    e.toContinuousLinearEquiv).trans
      (tangentSpaceModelContinuousLinearEquiv (I := I) y)

noncomputable def tensor0SPullbackCLM (s : ℕ) {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y) :
    Tensor0SSpace s I y →L[Real] Tensor0SSpace s I x :=
  let L := ContinuousLinearEquiv.continuousMultilinearMapCongrLeft Real
    (fun _ : Fin s => tensor0SPullbackModelEquiv (I := I) e)
  let ex := tensor0SSpaceContinuousLinearEquiv (I := I) s x
  let ey := tensor0SSpaceContinuousLinearEquiv (I := I) s y
  ex.symm.toContinuousLinearMap.comp (L.toContinuousLinearMap.comp ey.toContinuousLinearMap)

private theorem tensor0SPullbackCLM_eq_continuousMultilinearMapCongrLeft (s : ℕ) {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y) :
    tensor0SPullbackCLM (I := I) (M := M) s e =
      (tensor0SSpaceContinuousLinearEquiv (I := I) s x).symm.toContinuousLinearMap.comp
        ((ContinuousLinearEquiv.continuousMultilinearMapCongrLeft Real
          (fun _ : Fin s => tensor0SPullbackModelEquiv (I := I) e)).toContinuousLinearMap.comp
          (tensor0SSpaceContinuousLinearEquiv (I := I) s y).toContinuousLinearMap) :=
  rfl

@[simp]
theorem tensor0SPullbackCLM_apply (s : ℕ) {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y)
    (A : Tensor0SSpace s I y) (v : Fin s → TangentSpace I x) :
    tensor0SPullbackCLM (I := I) (M := M) s e A v = A (fun i ↦ e (v i)) := by
  rw [tensor0SPullbackCLM_eq_continuousMultilinearMapCongrLeft]
  change (tensor0SSpaceContinuousLinearEquiv (I := I) s x).symm
      ((ContinuousLinearEquiv.continuousMultilinearMapCongrLeft Real
        (fun _ : Fin s => tensor0SPullbackModelEquiv (I := I) e))
        (Tensor0SSpace.toModel A)) v = A (fun i ↦ e (v i))
  rw [tensor0SSpace_continuousLinearEquiv_symm_apply_apply]
  rw [ContinuousLinearEquiv.continuousMultilinearMapCongrLeft_apply]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [Tensor0SSpace.toModel_apply_model_vector]
  refine congrArg A ?_
  funext i
  change (tangentSpaceModelContinuousLinearEquiv (I := I) y).symm
      ((tensor0SPullbackModelEquiv (I := I) e)
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x) (v i))) = e (v i)
  simp only [tensor0SPullbackModelEquiv, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

noncomputable def tensor0SPullbackCLE (s : ℕ) {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y) :
    Tensor0SSpace s I y ≃L[Real] Tensor0SSpace s I x :=
  let L := ContinuousLinearEquiv.continuousMultilinearMapCongrLeft Real
    (fun _ : Fin s => tensor0SPullbackModelEquiv (I := I) e)
  let ex := tensor0SSpaceContinuousLinearEquiv (I := I) s x
  let ey := tensor0SSpaceContinuousLinearEquiv (I := I) s y
  ey.trans (L.trans ex.symm)

@[simp]
theorem tensor0SPullbackCLE_apply (s : ℕ) {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y)
    (A : Tensor0SSpace s I y) :
    tensor0SPullbackCLE (I := I) (M := M) s e A =
      tensor0SPullbackCLM (I := I) (M := M) s e A :=
  rfl

@[simp]
theorem tensor0SPullbackCLE_symm_apply (s : ℕ) {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y)
    (A : Tensor0SSpace s I x) :
    (tensor0SPullbackCLE (I := I) (M := M) s e).symm A =
      tensor0SPullbackCLM (I := I) (M := M) s e.symm A :=
  rfl

noncomputable def tensor02PullbackCLM {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y) :
    Tensor0SSpace 2 I y →L[Real] Tensor0SSpace 2 I x :=
  tensor0SPullbackCLM (I := I) (M := M) 2 e

@[simp]
theorem tensor02PullbackCLM_eval {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y)
    (A : Tensor0SSpace 2 I y) (v w : TangentSpace I x) :
    tensorBilinearEval (I := I) (M := M) (tensor02PullbackCLM (I := I) (M := M) e A) v w =
      tensorBilinearEval (I := I) (M := M) A (e v) (e w) := by
  unfold tensor02PullbackCLM tensorBilinearEval
  rw [tensor0SPullbackCLM_apply]
  change A (fun i : Fin 2 ↦ e (if i = 0 then v else w)) = _
  congr 1
  funext i
  fin_cases i <;> simp

@[simp]
theorem tensor02PullbackCLM_quad {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y)
    (A : Tensor0SSpace 2 I y) (v : TangentSpace I x) :
    tensorQuadraticForm (I := I) (M := M) (tensor02PullbackCLM (I := I) (M := M) e A) v =
      tensorQuadraticForm (I := I) (M := M) A (e v) := by
  rw [← self, tensor02PullbackCLM_eval, self]

noncomputable def tensor02PullbackCLE {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y) :
    Tensor0SSpace 2 I y ≃L[Real] Tensor0SSpace 2 I x :=
  tensor0SPullbackCLE (I := I) (M := M) 2 e

@[simp]
theorem tensor02PullbackCLE_apply {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y) (A : Tensor0SSpace 2 I y) :
    tensor02PullbackCLE (I := I) (M := M) e A =
      tensor02PullbackCLM (I := I) (M := M) e A := by
  apply tensor0SSpace_ext 2 x
  intro m
  rfl

@[simp]
theorem tensor02PullbackCLE_symm_apply {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y) (A : Tensor0SSpace 2 I x) :
    (tensor02PullbackCLE (I := I) (M := M) e).symm A =
      tensor02PullbackCLM (I := I) (M := M) e.symm A := by
  apply tensor0SSpace_ext 2 y
  intro m
  rfl

section PartialPullback

variable {L : Type*} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ L] [T2Space L] [SigmaCompactSpace L]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ N] [T2Space N] [SigmaCompactSpace N]

omit [SigmaCompactSpace L] [T2Space N] [SigmaCompactSpace N] in
theorem exists_tensor0SField_eq_partialPullback (G : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel L N ∞)
    {K : Set L} (hK : IsCompact K) (hKG : K ⊆ G.source)
    (A : Tensor0SField (I := Topology.Manifold.ThreeSpaceModel) (M := N) (n := ∞) 2) :
    ∃ B : Tensor0SField (I := Topology.Manifold.ThreeSpaceModel) (M := L) (n := ∞) 2, ∀ y ∈ K,
      ∀ v : Fin 2 → TangentSpace Topology.Manifold.ThreeSpaceModel y,
        B y v = A (G y) (fun j => mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel G y (v j)) := by
  let U : TopologicalSpace.Opens L := ⟨G.source, G.open_source⟩
  let V : TopologicalSpace.Opens N :=
    ⟨G '' (U : Set L), DifferentialGeometry.image_opens_isOpen G (U := U) subset_rfl⟩
  let psi := DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo G (U := U) subset_rfl
  let C := Geometry.Metric.Convergence.pullbackTensor02FieldCross psi (restrictOpen0S (I := Topology.Manifold.ThreeSpaceModel) 2 (V := V) A)
  obtain ⟨B, hB⟩ := DifferentialGeometry.exists_tensor0SField_eqOn_openSubtype 2 U hK hKG C
  refine ⟨B, fun y hy v => ?_⟩
  refine (hB ⟨y, hKG hy⟩ hy v).trans ?_
  refine (Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply psi _ ⟨y, hKG hy⟩ v).trans ?_
  change A (G y) (fun j => mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel psi ⟨y, hKG hy⟩ (v j)) = _
  congr 1
  funext j
  exact DifferentialGeometry.PartialDiffeomorph.mfderiv_toOpensDiffeo G subset_rfl _ (v j)

end PartialPullback

end DifferentialGeometry

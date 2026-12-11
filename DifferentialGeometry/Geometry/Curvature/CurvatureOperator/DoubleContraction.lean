module

public import DifferentialGeometry.Geometry.Operator.Curvature.MonomialContraction

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Connection.Realization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]
variable [CompleteSpace E]

noncomputable def curvatureDoubleContraction
    (g : SmoothRiemannianMetric I M)
    (Gs : Π b : M, Tensor0SSpace 4 I b) (σ : Equiv.Perm (Fin 4)) (x : M) :
    Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x :=
  haveI : FiniteDimensional ℝ (Tensor0SSpace 2 I x) := inferInstance
  LinearMap.toContinuousLinearMap
    { toFun := fun D =>
        Operator.Curvature.curvatureActionMonomialTrace (I := I) (M := M) g (fun _ : M => D) σ x (Gs x)
      map_add' := by
        intro D D'
        ext G
        simp [Operator.Curvature.curvatureActionMonomialTrace, Operator.Curvature.curvatureActionMonomialFrameTrace,
          Operator.Curvature.curvatureActionMonomialCLM, Tensor0SSpace.eval_add, add_smul,
          Finset.sum_add_distrib, smul_eq_mul]
      map_smul' := by
        intro c D
        ext G
        simp [Operator.Curvature.curvatureActionMonomialTrace, Operator.Curvature.curvatureActionMonomialFrameTrace,
          Operator.Curvature.curvatureActionMonomialCLM, Tensor0SSpace.eval_smul, smul_smul,
          Finset.smul_sum, smul_eq_mul] }

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] [CompleteSpace E] in
theorem contMDiff_curvatureDoubleContraction
    (g : SmoothRiemannianMetric I M)
    (Gs : Π b : M, Tensor0SSpace 4 I b)
    (hGs : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 4 ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (Tensor0SModel 4 ℝ E)
        (E := fun z : M => Tensor0SSpace 4 I z) b (Gs b)))
    (σ : Equiv.Perm (Fin 4)) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 2 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel 2 2 ℝ E)
        (E := fun z : M => TensorRSSpace 2 2 I z) x
        (TensorRSSpace.ofCLM (curvatureDoubleContraction (I := I) (M := M) g Gs σ x))) := by
  classical
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SModel 2 ℝ E) (V₁ := fun z : M => Tensor0SSpace 2 I z)
    (F₂ := Tensor0SModel 2 ℝ E) (V₂ := fun z : M => Tensor0SSpace 2 I z)
    (φ := fun x : M => curvatureDoubleContraction (I := I) (M := M) g Gs σ x)
  intro Y
  have hY : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) b (Y b)) := Y.contMDiff
  have htrace := Operator.Curvature.curvatureDecompositionMonomialBiContrFib_contMDiff (I := I) (M := M)
    g Y hY σ
  have happ := ContMDiff.clm_bundle_apply (𝕜 := ℝ) (n := (∞ : WithTop ℕ∞))
    (F₁ := Tensor0SModel 4 ℝ E) (F₂ := Tensor0SModel 2 ℝ E)
    (E₁ := fun z : M => Tensor0SSpace 4 I z)
    (E₂ := fun z : M => Tensor0SSpace 2 I z)
    (IM := I) (IB := I) (b := id)
    (ϕ := fun y : M =>
      (show Tensor0SSpace 4 I y →L[ℝ] Tensor0SSpace 2 I y from
        TensorRSSpace.ofCLM (Operator.Curvature.curvatureActionMonomialTrace (I := I) (M := M) g Y σ y)))
    (v := fun y : M => Gs y)
    htrace hGs
  refine happ.congr ?_
  intro x
  rfl

end DifferentialGeometry.Geometry.Curvature

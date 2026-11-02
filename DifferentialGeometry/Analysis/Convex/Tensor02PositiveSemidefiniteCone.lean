import DifferentialGeometry.Analysis.Convex.ProperConeFace
import DifferentialGeometry.Geometry.Metric.QuadraticBounds.Nullspace
import DifferentialGeometry.Geometry.TensorField.Functoriality.Pullback

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Convex
open DifferentialGeometry.Analysis.InnerProductSpace
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I 1 M]

noncomputable def tensor02SymmetricCone {x : M} :
    ProperCone Real
      (Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :=
  ⨅ v : TangentSpace I x, ⨅ w : TangentSpace I x,
    (⊥ : ProperCone Real Real).comap
      (tensor02EvalCLM (I := I) (M := M) v w -
        tensor02EvalCLM (I := I) (M := M) w v)

@[simp]
theorem mem_tensor02SymmetricCone {x : M}
    {A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x} :
    A ∈ tensor02SymmetricCone (I := I) (M := M) ↔
      ∀ v w : TangentSpace I x,
        tensorBilinearEval (I := I) (M := M) A v w = tensorBilinearEval (I := I) (M := M) A w v := by
  simp [tensor02SymmetricCone, sub_eq_zero]

noncomputable def tensor02QuadraticNonnegativeCone {x : M} :
    ProperCone Real
      (Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :=
  ⨅ v : TangentSpace I x,
    (ProperCone.positive Real Real).comap (tensor02EvalSelfCLM (I := I) (M := M) v)

@[simp]
theorem mem_tensor02QuadraticNonnegativeCone {x : M}
    {A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x} :
    A ∈ tensor02QuadraticNonnegativeCone (I := I) (M := M) ↔
      ∀ v : TangentSpace I x, 0 ≤ tensorQuadraticForm (I := I) (M := M) A v := by
  simp [tensor02QuadraticNonnegativeCone]

noncomputable def tensor02PositiveSemidefiniteCone {x : M} :
    ProperCone Real
      (Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :=
  tensor02SymmetricCone (I := I) (M := M) ⊓
    tensor02QuadraticNonnegativeCone (I := I) (M := M)

@[simp]
theorem mem_tensor02PositiveSemidefiniteCone {x : M}
    {A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x} :
    A ∈ tensor02PositiveSemidefiniteCone (I := I) (M := M) ↔
      (∀ v w : TangentSpace I x,
        tensorBilinearEval (I := I) (M := M) A v w = tensorBilinearEval (I := I) (M := M) A w v) ∧
      ∀ v : TangentSpace I x, 0 ≤ tensorQuadraticForm (I := I) (M := M) A v := by
  simp [tensor02PositiveSemidefiniteCone]

theorem tensor02EvalSelfCLM_isDualElement {x : M} (v : TangentSpace I x) :
    ProperCone.IsDualElement
      (C := tensor02PositiveSemidefiniteCone (I := I) (M := M))
      (tensor02EvalSelfCLM (I := I) (M := M) v :
        StrongDual Real
          (Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)) := by
  intro A hA
  exact (mem_tensor02PositiveSemidefiniteCone.mp hA).2 v

theorem mem_tensor02PositiveSemidefinite_dualZeroFace {x : M}
    {A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x}
    {v : TangentSpace I x} :
    A ∈ (tensor02PositiveSemidefiniteCone (I := I) (M := M)).dualZeroFace
        (tensor02EvalSelfCLM (I := I) (M := M) v :
          StrongDual Real
            (Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)) ↔
      A ∈ tensor02PositiveSemidefiniteCone (I := I) (M := M) ∧
        v ∈ twoTensorLeftKernel (I := I) (M := M) A := by
  rw [ProperCone.mem_dualZeroFace]
  constructor
  · rintro ⟨hA, hv⟩
    refine ⟨hA, ?_⟩
    exact (eq_zero_iff_mem_twoTensorLeftKernel
      (I := I) (M := M) A
      (mem_tensor02PositiveSemidefiniteCone.mp hA).1
      (mem_tensor02PositiveSemidefiniteCone.mp hA).2).mp hv
  · rintro ⟨hA, hv⟩
    refine ⟨hA, ?_⟩
    exact (eq_zero_iff_mem_twoTensorLeftKernel
      (I := I) (M := M) A
      (mem_tensor02PositiveSemidefiniteCone.mp hA).1
      (mem_tensor02PositiveSemidefiniteCone.mp hA).2).mpr hv

theorem tensor02PositiveSemidefiniteCone_map_pullback {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y) :
    (tensor02PositiveSemidefiniteCone (I := I) (M := M) :
      ProperCone Real (Tensor0SSpace 2 I y)).map
        (tensor02PullbackCLE (I := I) (M := M) e).toContinuousLinearMap =
      (tensor02PositiveSemidefiniteCone (I := I) (M := M) :
        ProperCone Real (Tensor0SSpace 2 I x)) := by
  apply ProperCone.ext
  intro A
  rw [ProperCone.mem_map_continuousLinearEquiv_iff]
  constructor
  · intro hA
    obtain ⟨hsym, hnonneg⟩ := mem_tensor02PositiveSemidefiniteCone.mp hA
    apply mem_tensor02PositiveSemidefiniteCone.mpr
    constructor
    · intro v w
      have h := hsym (e v) (e w)
      simpa using h
    · intro v
      have h := hnonneg (e v)
      simpa using h
  · intro hA
    obtain ⟨hsym, hnonneg⟩ := mem_tensor02PositiveSemidefiniteCone.mp hA
    apply mem_tensor02PositiveSemidefiniteCone.mpr
    constructor
    · intro v w
      have h := hsym (e.symm v) (e.symm w)
      simpa using h
    · intro v
      have h := hnonneg (e.symm v)
      simpa using h

theorem tensor02PullbackCLE_mem_positiveSemidefiniteCone_iff {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y) (A : Tensor0SSpace 2 I y) :
    tensor02PullbackCLE (I := I) (M := M) e A ∈
        tensor02PositiveSemidefiniteCone (I := I) (M := M) ↔
      A ∈ tensor02PositiveSemidefiniteCone (I := I) (M := M) := by
  rw [← tensor02PositiveSemidefiniteCone_map_pullback (I := I) (M := M) e]
  rw [ProperCone.mem_map_continuousLinearEquiv_iff]
  simp

theorem tensor02PositiveSemidefinite_dualZeroFace_map_pullback {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y) (v : TangentSpace I x) :
    ((tensor02PositiveSemidefiniteCone (I := I) (M := M) :
      ProperCone Real (Tensor0SSpace 2 I y)).dualZeroFace
        (tensor02EvalSelfCLM (I := I) (M := M) (e v))).map
          (tensor02PullbackCLE (I := I) (M := M) e).toContinuousLinearMap =
      ((tensor02PositiveSemidefiniteCone (I := I) (M := M) :
        ProperCone Real (Tensor0SSpace 2 I x)).dualZeroFace
          (tensor02EvalSelfCLM (I := I) (M := M) v)) := by
  rw [ProperCone.dualZeroFace_map_continuousLinearEquiv]
  rw [tensor02PositiveSemidefiniteCone_map_pullback]
  congr 1
  apply ContinuousLinearMap.ext
  intro A
  simp

end DifferentialGeometry

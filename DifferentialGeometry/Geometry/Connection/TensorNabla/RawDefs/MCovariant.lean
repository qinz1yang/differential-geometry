module

public import DifferentialGeometry.Geometry.Connection.TensorNabla.FixedChart.Models
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Model.Tensor0S

public section

namespace DifferentialGeometry.Geometry.Connection.TensorNabla.RawDefs


noncomputable section

open _root_.Bundle Set IsManifold ContinuousLinearMap VectorField Filter
    DifferentialGeometry.Geometry.TensorField Function
open scoped Manifold Topology _root_.Bundle ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable (n : WithTop ℕ∞ := ∞) [IsManifold I n M]
variable {x x₀ : M} {s : Set M}

variable [CompleteSpace 𝕜]

section SmoothVectorFieldRSNabla

variable [IsManifold I 1 M] [IsManifold I (n + 1) M]

omit [IsManifold I n M] [IsManifold I (n + 1) M] in
theorem modelAt_mcovariantDeriv {r s : ℕ}
    (X : ContMDiffSection I E n (TangentSpace I : M → Type _))
    (ΓX : E → E →L[𝕜] E)
    (T : Coordinates.Field.TensorRSField (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := n) r s)
    (u : Set M) (x₀ : M) :
    FixedChart.tensorRSModelAt (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        r s x₀ x₀
        (mcovariantDerivTensorRSWithin (𝕜 := 𝕜) (E := E) (H := H)
          (I := I) (M := M) (n := n) r s X ΓX T u x₀) =
      covariantDerivTensorRSModelWithin (𝕜 := 𝕜) (E := E) r s
        (fun z => tangentSpaceModelContinuousLinearEquiv z
          (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm
            X (Set.range I) z))
        ΓX
        (FixedChart.tensorRSModelInChart (𝕜 := 𝕜) (E := E) (H := H) (I := I)
          (M := M) r s x₀ (fun x => T x))
        ((extChartAt I x₀).symm ⁻¹' u ∩ Set.range I)
        (extChartAt I x₀ x₀) := by
  unfold mcovariantDerivTensorRSWithin
  have hsymm : (letI := tensorRSBundleTopology (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r s
      ∀ T : TensorRSModel r s 𝕜 E,
      FixedChart.tensorRSModelAt (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        r s x₀ x₀
        ((trivializationAt (TensorRSModel r s 𝕜 E)
          (fun x => TensorRSSpace r s I x) x₀).symm x₀ T) = T) := by
    let inst := tensorRSBundleTopology (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) r s
    intro T
    unfold FixedChart.tensorRSModelAt
    exact congrArg Prod.snd
      ((trivializationAt (TensorRSModel r s 𝕜 E)
        (fun x => TensorRSSpace r s I x) x₀).apply_mk_symm
          (mem_baseSet_trivializationAt (TensorRSModel r s 𝕜 E)
            (fun x => TensorRSSpace r s I x) x₀)
          T)
  rw [hsymm]
  rfl

omit [IsManifold I n M] [IsManifold I (n + 1) M] in
omit [CompleteSpace 𝕜] in
theorem mcovariantDeriv_tensor0SWithin_apply_slots {s : ℕ}
    (X : ContMDiffSection I E n (TangentSpace I : M → Type _))
    (ΓX : E → E →L[𝕜] E)
    (α : Coordinates.Field.Tensor0SField (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := n) s)
    (u : Set M) (x₀ : M) (slots : Fin s → E) :
    (tensor0SModelAt (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        s x₀ x₀
        (mcovariantDerivTensor0SWithin (𝕜 := 𝕜) (E := E) (H := H)
          (I := I) (M := M) (n := n) s X ΓX α u x₀))
        slots =
      fderivWithin 𝕜
          (fun y =>
            tensor0SModelInChart (𝕜 := 𝕜) (E := E) (H := H)
              (I := I) (M := M) s x₀ (fun x => α x) y)
          (((extChartAt I x₀).symm ⁻¹' u) ∩ range I)
          (extChartAt I x₀ x₀)
          (tangentSpaceModelContinuousLinearEquiv (extChartAt I x₀ x₀)
            (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm
              X (range I) (extChartAt I x₀ x₀)))
          slots -
        ∑ a : Fin s,
          (tensor0SModelAt (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
            s x₀ x₀ (α x₀))
            (Function.update slots a (ΓX (extChartAt I x₀ x₀) (slots a))) := by
  unfold mcovariantDerivTensor0SWithin
  rw [tensor0SModelAt_trivializationAt_symm]
  rw [TensorNabla.Model.covariantDeriv_tensor0SModelWithin_apply_slots]
  simp only [tensor0SModelInChart]
  rw [extChartAt_to_inv]
  rfl

section ExtractedConnection

variable [IsManifold I 2 M]

end ExtractedConnection

end SmoothVectorFieldRSNabla

end


end DifferentialGeometry.Geometry.Connection.TensorNabla.RawDefs

module

public import DifferentialGeometry.Geometry.Bundle.SmoothSubbundle.Kernel
public import DifferentialGeometry.Geometry.Metric.QuadraticBounds.Nullspace

public section

set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric.QuadraticBounds


universe uE uH uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

theorem exists_smooth_twoTensorLeftKernel {k : ℕ}
    (A : ∀ x : M, TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 x)
    (hA : ContMDiff I (I.prod 𝓘(Real, E →L[Real] TensorField.Tensor0SModel 1 Real E)) ∞
      (fun x => TotalSpace.mk' (E →L[Real] TensorField.Tensor0SModel 1 Real E) x
        (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x (A x))))
    (hker : ∀ x : M, Module.finrank Real
      (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x (A x)).toLinearMap.ker = k) :
    ∃ S : ContMDiffVectorSubbundle (I := I) (F := E) (V := TangentSpace I)
      (n := (∞ : WithTop ℕ∞)),
      S.rank = k ∧ ∀ x, S.fiber x = twoTensorLeftKernel (I := I) (M := M) (A x) := by
  let B : ∀ x : M, TangentSpace I x →L[Real] TensorField.Tensor0SSpace (I := I) (M := M) 1 x :=
    fun x => TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x (A x)
  have hB : ContMDiff I (I.prod 𝓘(Real, E →L[Real] TensorField.Tensor0SModel 1 Real E)) ∞
      (fun x => TotalSpace.mk' (E →L[Real] TensorField.Tensor0SModel 1 Real E) x (B x)) := by
    simpa [B] using hA
  have hker' : ∀ x : M, Module.finrank Real (B x).ker = k := by
    intro x
    simpa [B, twoTensorLeftKernel] using hker x
  obtain ⟨S, hSrank, hSf⟩ := ContMDiffVectorSubbundle.exists_smooth_kernel
    (I := I) (M := M) B hB k hker'
  refine ⟨S, hSrank, ?_⟩
  intro x
  simpa [B, twoTensorLeftKernel] using hSf x


end DifferentialGeometry.Geometry.Metric.QuadraticBounds

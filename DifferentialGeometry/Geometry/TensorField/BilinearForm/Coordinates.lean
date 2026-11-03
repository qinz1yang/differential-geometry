module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.BilinearForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

theorem trivializationAt_apply (x₀ : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (φ : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (v w : E) :
    ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
          (fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₀)
        ⟨x, φ⟩).2 v w
      = φ ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x v)
          ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x w) := by
  let : TopologicalSpace
      (TotalSpace (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ)) :=
    Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace
      (RingHom.id ℝ) E (TangentSpace I) ℝ (fun _ : M ↦ ℝ)
  rw [hom_trivializationAt_apply (RingHom.id ℝ) (F₁ := E) (E₁ := TangentSpace I)
    (F₂ := E →L[ℝ] ℝ) (E₂ := fun y => TangentSpace I y →L[ℝ] ℝ)]
  rw [inCoordinates_apply_eq₂ (𝕜 := ℝ) (F₁ := E) (E₁ := TangentSpace I)
    (F₂ := E) (E₂ := TangentSpace I) (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ)
    (x₀ := x₀) (x := x) (ϕ := φ) (v := v) (w := w) hx hx (Set.mem_univ x)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq, Trivialization.symmL_apply _ hx]

end DifferentialGeometry.BilinearForm

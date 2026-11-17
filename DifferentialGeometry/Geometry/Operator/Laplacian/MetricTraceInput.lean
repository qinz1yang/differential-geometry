module

public import DifferentialGeometry.Geometry.Operator.Laplacian.Rough

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Operator

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional Real E] [IsManifold I ∞ M] in
theorem fin6_eq_metricTraceInput {x : M} (W : Fin 6 → TangentSpace I x) :
    W =
      metricTraceInput (I := I) (W 0) (W 1)
        (fun q : Fin 4 => W (Fin.succ (Fin.succ q))) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · rfl

omit [FiniteDimensional Real E] [IsManifold I ∞ M] in
theorem fin6_comp_swap_eq_metricTraceInput {x : M} (W : Fin 6 → TangentSpace I x) :
    W ∘ Equiv.swap (0 : Fin 6) 1 =
      metricTraceInput (I := I) (W 1) (W 0)
        (fun q : Fin 4 => W (Fin.succ (Fin.succ q))) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · change W (Equiv.swap (0 : Fin 6) 1 0) = _
    rw [Equiv.swap_apply_left]; rfl
  · refine Fin.cases ?_ (fun j => ?_) j
    · change W (Equiv.swap (0 : Fin 6) 1 1) = _
      rw [Equiv.swap_apply_right]; rfl
    · have hne0 : Fin.succ (Fin.succ j) ≠ (0 : Fin 6) := Fin.succ_ne_zero _
      have hne1 : Fin.succ (Fin.succ j) ≠ (1 : Fin 6) := by
        rw [show (1 : Fin 6) = Fin.succ 0 from rfl]
        exact fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h)
      change W (Equiv.swap (0 : Fin 6) 1 (Fin.succ (Fin.succ j))) = _
      rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]; rfl

end DifferentialGeometry.Geometry.Operator

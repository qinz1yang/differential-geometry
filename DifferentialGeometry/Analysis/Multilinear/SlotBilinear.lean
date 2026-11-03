module

public import DifferentialGeometry.Analysis.Multilinear.Curry

@[expose] public section

noncomputable section

namespace ContinuousMultilinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def slotBilinear {n : ℕ}
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F)
    (i j : Fin n) (hij : i ≠ j) (base : Fin n → E) :
    E →L[ℝ] E →L[ℝ] F :=
  currySlots f i j hij base

@[simp]
theorem slotBilinear_apply {n : ℕ}
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F)
    (i j : Fin n) (hij : i ≠ j) (base : Fin n → E) (c v : E) :
    slotBilinear f i j hij base c v =
      f (Function.update (Function.update base i c) j v) := rfl

end ContinuousMultilinearMap

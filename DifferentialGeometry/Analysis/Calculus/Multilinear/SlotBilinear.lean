module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

noncomputable section

namespace ContinuousMultilinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

noncomputable def slotBilin {n : ℕ}
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ)
    (i j : Fin n) (hij : i ≠ j) (base : Fin n → E) : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c => LinearMap.toContinuousLinearMap
        { toFun := fun v => f (Function.update (Function.update base i c) j v)
          map_add' := fun v1 v2 => by
            rw [f.map_update_add (Function.update base i c) j v1 v2]
          map_smul' := fun r v => by
            rw [f.map_update_smul (Function.update base i c) j r v]
            rfl }
      map_add' := fun c1 c2 => by
        ext v
        change f (Function.update (Function.update base i (c1 + c2)) j v) =
          f (Function.update (Function.update base i c1) j v) +
          f (Function.update (Function.update base i c2) j v)
        rw [Function.update_comm hij c1 v base, Function.update_comm hij c2 v base,
          Function.update_comm hij (c1 + c2) v base]
        rw [f.map_update_add (Function.update base j v) i c1 c2]
      map_smul' := fun r c => by
        ext v
        change f (Function.update (Function.update base i (r • c)) j v) =
          r • f (Function.update (Function.update base i c) j v)
        rw [Function.update_comm hij (r • c) v base, Function.update_comm hij c v base,
          f.map_update_smul (Function.update base j v) i r c] }

@[simp] lemma slotBilin_apply {n : ℕ}
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ)
    (i j : Fin n) (hij : i ≠ j) (base : Fin n → E) (c v : E) :
    slotBilin f i j hij base c v =
      f (Function.update (Function.update base i c) j v) := rfl

end ContinuousMultilinearMap

end

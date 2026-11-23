module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

@[expose] public section

section Curry

noncomputable section

open scoped BigOperators

namespace ContinuousMultilinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def currySlots {n : ℕ}
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F)
    (i j : Fin n) (hij : i ≠ j) (base : Fin n → E) :
    E →L[ℝ] E →L[ℝ] F :=
  ({ toFun := fun c =>
       { toFun := fun v => f (Function.update (Function.update base i c) j v)
         map_add' := fun v₁ v₂ => f.map_update_add (Function.update base i c) j v₁ v₂
         map_smul' := fun r v => f.map_update_smul (Function.update base i c) j r v }
     map_add' := fun c₁ c₂ => by
       ext v
       change f (Function.update (Function.update base i (c₁ + c₂)) j v) =
         f (Function.update (Function.update base i c₁) j v) +
         f (Function.update (Function.update base i c₂) j v)
       rw [Function.update_comm hij c₁ v base, Function.update_comm hij c₂ v base,
         Function.update_comm hij (c₁ + c₂) v base]
       rw [f.map_update_add (Function.update base j v) i c₁ c₂]
     map_smul' := fun r c => by
       ext v
       change f (Function.update (Function.update base i (r • c)) j v) =
         r • f (Function.update (Function.update base i c) j v)
       rw [Function.update_comm hij c v base, Function.update_comm hij (r • c) v base]
       rw [f.map_update_smul (Function.update base j v) i r c] } :
    E →ₗ[ℝ] E →ₗ[ℝ] F).mkContinuous₂
    (‖f‖ * ∏ k ∈ (Finset.univ.erase i).erase j, ‖base k‖)
    (by
      intro c v
      let m : Fin n → E := Function.update (Function.update base i c) j v
      have hmi : m i = c := by simp [m, hij]
      have hmj : m j = v := by simp [m]
      have hmk : ∀ k ∈ (Finset.univ.erase i).erase j, m k = base k := by
        intro k hk
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [m, Function.update, hki, hkj]
      have hprod : (∏ k : Fin n, ‖m k‖) =
          (∏ k ∈ (Finset.univ.erase i).erase j, ‖base k‖) * ‖v‖ * ‖c‖ := by
        rw [← Finset.prod_erase_mul (Finset.univ) (fun k => ‖m k‖) (Finset.mem_univ i)]
        rw [← Finset.prod_erase_mul (Finset.univ.erase i) (fun k => ‖m k‖)
          (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        rw [hmj, hmi]
        have hPQ : (∏ k ∈ (Finset.univ.erase i).erase j, ‖m k‖) =
            ∏ k ∈ (Finset.univ.erase i).erase j, ‖base k‖ := by
          refine Finset.prod_congr rfl (fun k hk => ?_)
          rw [hmk k hk]
        rw [hPQ]
      calc
        ‖f (Function.update (Function.update base i c) j v)‖ = ‖f m‖ := rfl
        _ ≤ ‖f‖ * ∏ k : Fin n, ‖m k‖ := f.le_opNorm m
        _ = ‖f‖ * ((∏ k ∈ (Finset.univ.erase i).erase j, ‖base k‖) * ‖v‖ * ‖c‖) := by
          rw [hprod]
        _ = (‖f‖ * ∏ k ∈ (Finset.univ.erase i).erase j, ‖base k‖) * ‖c‖ * ‖v‖ := by
          ring)

@[simp]
theorem currySlots_apply {n : ℕ}
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F)
    (i j : Fin n) (hij : i ≠ j) (base : Fin n → E) (c v : E) :
    currySlots f i j hij base c v =
      f (Function.update (Function.update base i c) j v) := rfl

end ContinuousMultilinearMap

end

end Curry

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

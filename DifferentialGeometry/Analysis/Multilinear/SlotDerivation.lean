module

public import Mathlib.Topology.Algebra.Module.Multilinear.Topology
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ContinuousMultilinearMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

noncomputable def slotDerivationL (Λ : E →L[𝕜] E) (s : ℕ) :
    (E [×s]→L[𝕜] 𝕜) →L[𝕜] (E [×s]→L[𝕜] 𝕜) :=
  -∑ k : Fin s,
    ContinuousMultilinearMap.compContinuousLinearMapL
      (fun i : Fin s => if i = k then Λ else 1)

noncomputable def slotDerivation (Λ : E →L[𝕜] E) {s : ℕ} (A : E [×s]→L[𝕜] 𝕜) :
    E [×s]→L[𝕜] 𝕜 :=
  slotDerivationL Λ s A

theorem slotDerivationL_apply (Λ : E →L[𝕜] E) (s : ℕ) (A : E [×s]→L[𝕜] 𝕜) :
    slotDerivationL Λ s A = slotDerivation Λ A :=
  rfl

@[simp]
theorem slotDerivation_apply (Λ : E →L[𝕜] E) {s : ℕ} (A : E [×s]→L[𝕜] 𝕜)
    (u : Fin s → E) :
    slotDerivation Λ A u = -∑ k : Fin s, A (Function.update u k (Λ (u k))) := by
  simp only [slotDerivation, slotDerivationL, neg_apply, sum_apply,
    compContinuousLinearMapL_apply, compContinuousLinearMap_apply, neg_inj]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  funext j
  by_cases h : j = k <;> simp [h]

@[simp]
theorem slotDerivation_zero (Λ : E →L[𝕜] E) (s : ℕ) :
    slotDerivation Λ (0 : E [×s]→L[𝕜] 𝕜) = 0 := by
  simp [slotDerivation]

@[simp]
theorem slotDerivation_add (Λ : E →L[𝕜] E) {s : ℕ} (A B : E [×s]→L[𝕜] 𝕜) :
    slotDerivation Λ (A + B) = slotDerivation Λ A + slotDerivation Λ B := by
  simp [slotDerivation]

@[simp]
theorem slotDerivation_smul (Λ : E →L[𝕜] E) {s : ℕ} (c : 𝕜) (A : E [×s]→L[𝕜] 𝕜) :
    slotDerivation Λ (c • A) = c • slotDerivation Λ A := by
  simp [slotDerivation]

@[simp]
theorem slotDerivation_neg (Λ : E →L[𝕜] E) {s : ℕ} (A : E [×s]→L[𝕜] 𝕜) :
    slotDerivation Λ (-A) = -slotDerivation Λ A := by
  simp [slotDerivation]

theorem slotDerivationL_add_endo (Λ Λ' : E →L[𝕜] E) (s : ℕ) :
    slotDerivationL (Λ + Λ') s = slotDerivationL Λ s + slotDerivationL Λ' s := by
  ext A u
  simp only [add_apply, slotDerivationL_apply]
  rw [slotDerivation_apply, slotDerivation_apply, slotDerivation_apply]
  simp only [add_apply, map_update_add, Finset.sum_add_distrib, neg_add]

theorem slotDerivationL_smul_endo (c : 𝕜) (Λ : E →L[𝕜] E) (s : ℕ) :
    slotDerivationL (c • Λ) s = c • slotDerivationL Λ s := by
  ext A u
  simp only [smul_apply, slotDerivationL_apply]
  rw [slotDerivation_apply, slotDerivation_apply]
  simp only [smul_apply, map_update_smul, Finset.smul_sum, smul_neg]

theorem contDiff_slotDerivation_apply {s : ℕ} (A : E [×s]→L[𝕜] 𝕜)
    (u : Fin s → E) :
    ContDiff 𝕜 ⊤ (fun Λ : E →L[𝕜] E => slotDerivation Λ A u) := by
  simp only [slotDerivation_apply]
  apply ContDiff.neg
  apply ContDiff.sum
  intro k _
  exact (ContinuousMultilinearMap.contDiff A).comp
    ((contDiff_update (𝕜 := 𝕜) ⊤ u k).comp
      (ContinuousLinearMap.apply 𝕜 E (u k)).contDiff)

end ContinuousMultilinearMap

module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis.Calculus

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem norm_iteratedFDeriv_comp_continuousLinearEquiv_le
    (L : G ≃L[ℝ] E) (f : E → F) (n : ℕ) (x : G) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ * ‖(L : G →L[ℝ] E)‖ ^ n := by
  have hcomp : iteratedFDeriv ℝ n (f ∘ L) x =
      (iteratedFDeriv ℝ n f (L x)).compContinuousLinearMap
        (fun _ : Fin n => (L : G →L[ℝ] E)) := by
    simpa only [preimage_univ, iteratedFDerivWithin_univ] using
      L.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (mem_univ (L x)) n
  rw [hcomp]
  calc
    ‖(iteratedFDeriv ℝ n f (L x)).compContinuousLinearMap
        (fun _ : Fin n => (L : G →L[ℝ] E))‖ ≤
        ‖iteratedFDeriv ℝ n f (L x)‖ * ∏ _i : Fin n, ‖(L : G →L[ℝ] E)‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ n f (L x)‖ * ‖(L : G →L[ℝ] E)‖ ^ n := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem norm_iteratedFDeriv_comp_continuousLinearMap_le
    (L : G →L[ℝ] E) {f : E → F} {n : ℕ} {x : G}
    (hf : ContDiffAt ℝ n f (L x)) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤
      ‖iteratedFDeriv ℝ n f (L x)‖ * ‖(L : G →L[ℝ] E)‖ ^ n := by
  obtain ⟨U, hU_nhds, hU⟩ := hf.contDiffOn (m := (n : ℕ∞)) le_rfl (by simp)
  obtain ⟨V, hVU, hV_open, hLV⟩ := mem_nhds_iff.mp hU_nhds
  have hU_open : IsOpen V := hV_open
  have hU_cont : ContDiffOn ℝ n f V := hU.mono hVU
  have hpre_open : IsOpen (L ⁻¹' V) := hU_open.preimage L.continuous
  have hx_pre : x ∈ L ⁻¹' V := hLV
  have hcomp : iteratedFDeriv ℝ n (f ∘ L) x =
      (iteratedFDeriv ℝ n f (L x)).compContinuousLinearMap
        (fun _ : Fin n => L) := by
    rw [← iteratedFDerivWithin_of_isOpen n hpre_open hx_pre]
    rw [L.iteratedFDerivWithin_comp_right (s := V) (x := x) (i := n)
      hU_cont hU_open.uniqueDiffOn hpre_open.uniqueDiffOn hLV le_rfl]
    rw [iteratedFDerivWithin_of_isOpen n hU_open hLV]
  rw [hcomp]
  calc
    ‖(iteratedFDeriv ℝ n f (L x)).compContinuousLinearMap
        (fun _ : Fin n => L)‖ ≤
        ‖iteratedFDeriv ℝ n f (L x)‖ * ∏ _i : Fin n, ‖L‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ n f (L x)‖ * ‖(L : G →L[ℝ] E)‖ ^ n := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end DifferentialGeometry.Analysis.Calculus

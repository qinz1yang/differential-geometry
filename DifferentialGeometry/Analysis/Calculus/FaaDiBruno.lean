module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

set_option autoImplicit false

open scoped Topology ContDiff Nat

namespace DifferentialGeometry.Analysis

theorem norm_iteratedFDeriv_comp_prod_fderiv_le
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {N : F × (E →L[ℝ] F) → G} {f : E → F} {s : Set E}
    {t : Set (F × (E →L[ℝ] F))} {x : E} {n : ℕ} {C D : ℝ}
    (hs : IsOpen s) (ht : IsOpen t) (hN : ContDiffOn ℝ ∞ N t)
    (hf : ContDiffOn ℝ ∞ f s)
    (hst : ∀ y ∈ s, (f y, fderiv ℝ f y) ∈ t) (hx : x ∈ s)
    (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i N (f x, fderiv ℝ f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i f x‖ + ‖iteratedFDeriv ℝ (i + 1) f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (fun y => N (f y, fderiv ℝ f y)) x‖ ≤ n ! * C * D ^ n := by
  have hdf : ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y) s :=
    hf.fderiv_of_isOpen hs (by exact_mod_cast le_rfl)
  have hg : ContDiffOn ℝ ∞ (fun y => (f y, fderiv ℝ f y)) s := hf.prodMk hdf
  have hfx : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hs.mem_nhds hx)
  have hdfx : ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y) x := hdf.contDiffAt (hs.mem_nhds hx)
  have hcomp := norm_iteratedFDerivWithin_comp_le (g := N)
    (f := fun y => (f y, fderiv ℝ f y)) (n := n) (s := s) (t := t)
    (x := x) (C := C) (D := D)
    hN hg (by exact_mod_cast le_top) ht.uniqueDiffOn hs.uniqueDiffOn hst hx
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i ht (hst x hx)]
      exact hC i hi)
    (fun i hi1 hin => by
      rw [iteratedFDerivWithin_of_isOpen i hs hx,
        iteratedFDeriv_prodMk hfx hdfx (by exact_mod_cast le_top),
        ContinuousMultilinearMap.opNorm_prod]
      have h1 : ‖iteratedFDeriv ℝ i (fun y => fderiv ℝ f y) x‖ =
          ‖iteratedFDeriv ℝ (i + 1) f x‖ := norm_iteratedFDeriv_fderiv
      rw [h1]
      exact (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hD i hi1 hin))
  rw [iteratedFDerivWithin_of_isOpen n hs hx] at hcomp
  exact hcomp

end DifferentialGeometry.Analysis

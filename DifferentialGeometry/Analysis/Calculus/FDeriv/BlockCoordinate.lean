module

public import DifferentialGeometry.Analysis.Normed.FiniteBlock
public import DifferentialGeometry.Analysis.Calculus.FDeriv.Fixed

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology Manifold

namespace DifferentialGeometry.Analysis

open DifferentialGeometry.Geometry.Collapse

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem fderiv_apply_block_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : Type*} [Finite τ] {Φ : E → BlockSpace (fun _ : τ => ℝ²)} (t : τ)
    (h : ∀ u, Φ u t = 0) {z : E} (hΦ : DifferentiableAt ℝ Φ z) (v : E) :
    fderiv ℝ Φ z v t = 0 := by
  classical
  have _ := hΦ
  have := Fintype.ofFinite τ
  have hfix : ∀ u, blockRestrict (Finset.univ.erase t) (Φ u) = Φ u := fun u =>
    PiLp.ext fun i => by
      rw [blockRestrict_apply]
      by_cases hi : i = t
      · subst hi
        rw [ite_eq_right (Finset.notMem_erase i Finset.univ), h u]
      · rw [ite_eq_left (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)]
  have h1 : blockRestrict (Finset.univ.erase t) (fderiv ℝ Φ z v) = fderiv ℝ Φ z v := by
    have h := DifferentialGeometry.Analysis.clm_mvfderiv_eq_of_eventually_eq
      (I := 𝓘(ℝ, E)) (M := E) (blockRestrict (Finset.univ.erase t))
      (f := Φ) (x := z) (Filter.Eventually.of_forall hfix) v
    rw [mvfderiv_eq_fderiv] at h
    change blockRestrict (Finset.univ.erase t) ((fderiv ℝ Φ z) v) = (fderiv ℝ Φ z) v at h
    exact h
  rw [← h1, blockRestrict_apply, ite_eq_right (Finset.notMem_erase t Finset.univ)]

end DifferentialGeometry.Analysis

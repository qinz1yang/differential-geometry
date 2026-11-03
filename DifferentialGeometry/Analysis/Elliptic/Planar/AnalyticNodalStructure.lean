module

public import DifferentialGeometry.Analysis.Elliptic.Planar.AnalyticNodalArcs
public import DifferentialGeometry.Analysis.Elliptic.Planar.AnalyticNodalPrincipal

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

theorem two_sheet_nodal_structure_analytic {O : Set ℂ} (hO : IsOpen O) {w : ℂ → ℝ}
    {a : Fin 2 → Fin 2 → ℂ → ℝ} {β : Fin 2 → ℂ → ℝ} {c : ℂ → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) O) (hβ : ∀ i, ContDiffOn ℝ ∞ (β i) O)
    (hc : ContDiffOn ℝ ∞ c O) (hsymm : ∀ i j y, a i j y = a j i y)
    (hell : ∀ y ∈ O, ∀ ξ : Fin 2 → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, a i j y * ξ i * ξ j)
    (hwa : AnalyticOnNhd ℝ w O)
    (heq : ∀ y ∈ O, ∑ i, ∑ j, a i j y *
        iteratedFDeriv ℝ 2 w y ![complexPlaneBasis i, complexPlaneBasis j] +
      ∑ i, β i y * fderiv ℝ w y (complexPlaneBasis i) + c y * w y = 0)
    {p : ℂ} (hp : p ∈ O) (hz : w p = 0) (hnz : ¬ (w =ᶠ[𝓝 p] 0)) :
    IsNodalHalfArcsAtWithC1Arcs O a w p := by
  obtain ⟨k, hk, hjet, hjk⟩ := analytic_finite_order (hwa p hp) hz hnz
  have hA : ∀ i j, ContDiffAt ℝ ∞ (a i j) p := fun i j => (ha i j).contDiffAt (hO.mem_nhds hp)
  have hβ' : ∀ i, ContDiffAt ℝ ∞ (β i) p := fun i => (hβ i).contDiffAt (hO.mem_nhds hp)
  have hc' : ContDiffAt ℝ ∞ c p := hc.contDiffAt (hO.mem_nhds hp)
  have heq' := Filter.eventually_of_mem (hO.mem_nhds hp) heq
  have h00 : 0 < a 0 0 p := by
    have := hell p hp ![1, 0] (by
      intro h
      have := congrFun h 0
      simp at this)
    simpa [Fin.sum_univ_two] using this
  have hdet : 0 < a 0 0 p * a 1 1 p - a 0 1 p ^ 2 := by
    have hξ : (![-(a 0 1 p), a 0 0 p] : Fin 2 → ℝ) ≠ 0 := by
      intro h
      exact h00.ne' (by simpa using congrFun h 1)
    have h1 := hell p hp _ hξ
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    rw [hsymm 1 0 p] at h1
    have h2 : a 0 0 p * (a 0 0 p * a 1 1 p - a 0 1 p ^ 2) > 0 := by nlinarith [h1]
    exact (mul_pos_iff_of_pos_left h00).mp h2
  obtain ⟨T, hT1, hT2⟩ := exists_normalizing_equiv (fun i j => a i j p) (hsymm 1 0 p) h00 hdet
  obtain ⟨θ₀, A₀, hA₀, hsin⟩ := principal_part_harmonic hk (hwa p hp) hA hβ' hc' heq' hjet
    hjk T hT1
  exact nodal_half_arcs hO hwa hp hk hjet hjk T hT2 hA₀ hsin

end DifferentialGeometry.Analysis

end

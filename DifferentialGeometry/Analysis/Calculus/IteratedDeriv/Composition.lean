module

public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

open scoped ContDiff

namespace DifferentialGeometry.Analysis

theorem iteratedDeriv_comp_eq_zero_of_flat {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ → F} {ψ : ℝ → ℝ} {x₀ : ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hflat : ∀ m, 0 < m → iteratedDeriv m ψ x₀ = 0) {m : ℕ} (hm : 0 < m) :
    iteratedDeriv m (φ ∘ ψ) x₀ = 0 := by
  rw [iteratedDeriv_vcomp_eq_sum_orderedFinpartition hφ.contDiffAt hψ.contDiffAt
    (by exact_mod_cast le_top : (m : ℕ∞ω) ≤ ∞)]
  refine Finset.sum_eq_zero fun c _ => ?_
  obtain ⟨j, -⟩ := c.cover (⟨0, hm⟩ : Fin m)
  have hzero : (fun j : Fin c.length => iteratedDeriv (c.partSize j) ψ x₀) = 0 := by
    funext j
    exact hflat (c.partSize j) (c.partSize_pos j)
  rw [hzero]
  exact ContinuousMultilinearMap.map_coord_zero _ j (by simp)

theorem iteratedDeriv_comp_eq_zero_of_flat_of_contDiffAt {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ → F} {ψ : ℝ → ℝ} {x₀ : ℝ} (hφ : ContDiffAt ℝ ∞ φ (ψ x₀))
    (hψ : ContDiffAt ℝ ∞ ψ x₀) (hflat : ∀ m, 0 < m → iteratedDeriv m ψ x₀ = 0)
    {m : ℕ} (hm : 0 < m) : iteratedDeriv m (φ ∘ ψ) x₀ = 0 := by
  rw [iteratedDeriv_vcomp_eq_sum_orderedFinpartition hφ hψ
    (by exact_mod_cast le_top : (m : ℕ∞ω) ≤ (∞ : ℕ∞ω))]
  refine Finset.sum_eq_zero fun c _ => ?_
  obtain ⟨j, -⟩ := c.cover (⟨0, hm⟩ : Fin m)
  have hzero : (fun j : Fin c.length => iteratedDeriv (c.partSize j) ψ x₀) = 0 := by
    funext j
    exact hflat (c.partSize j) (c.partSize_pos j)
  rw [hzero]
  exact ContinuousMultilinearMap.map_coord_zero _ j (by simp)

theorem iteratedDeriv_comp_const_mul_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {m : ℕ} (hf : ContDiff ℝ m f) (N i x : ℝ) :
    iteratedDeriv m (fun y : ℝ => f (N * y - i)) x = N ^ m • iteratedDeriv m f (N * x - i) := by
  set c : ℝ := N * x - i with hc
  have hfun : (fun y : ℝ => f (N * y - i)) =
      fun y : ℝ => (fun z : ℝ => f (N * z + c)) (y - x) := by
    funext y
    congr 1
    rw [hc]; ring
  rw [hfun, iteratedDeriv_comp_sub_const m (fun z : ℝ => f (N * z + c)) x]
  simp only
  have hcomp := iteratedDeriv_comp_const_smul
    (f := fun w : ℝ => f (w + c)) (hf.comp (contDiff_id.add contDiff_const)) N
  rw [hcomp]
  simp only
  have h2 : iteratedDeriv m (fun w : ℝ => f (w + c)) 0 = iteratedDeriv m f c := by
    rw [iteratedDeriv_comp_add_const m f c]
    simp only [zero_add]
  have hNz : N * (x - x) = (0 : ℝ) := by rw [sub_self, mul_zero]
  rw [hNz, h2, hc]

end DifferentialGeometry.Analysis

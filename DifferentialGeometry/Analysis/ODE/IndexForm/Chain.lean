module

public import DifferentialGeometry.Analysis.ODE.IndexForm.Basic

@[expose] public section

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

noncomputable section

namespace DifferentialGeometry.Analysis.ODE

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem IsJacobiFieldOn.indexForm_chain_eq_sub {n : ℕ} {c : ℕ → ℝ}
    (hn : 0 < n) (hc : ∀ k < n, c k ≤ c (k + 1))
    (R : ℕ → ℝ → F →L[ℝ] F) (J J' X X' : ℕ → ℝ → F)
    (hR : ∀ k < n, ContinuousOn (R k) (Icc (c k) (c (k + 1))))
    (hJ : ∀ k < n, IsJacobiFieldOn (R k) (c k) (c (k + 1)) (J k) (J' k))
    (hX : ∀ k < n, ∀ t ∈ Icc (c k) (c (k + 1)),
      HasDerivWithinAt (X k) (X' k t) (Icc (c k) (c (k + 1))) t)
    (hX' : ∀ k < n, ContinuousOn (X' k) (Icc (c k) (c (k + 1))))
    (hglue' : ∀ k, k + 1 < n → J' k (c (k + 1)) = J' (k + 1) (c (k + 1)))
    (hXglue : ∀ k, k + 1 < n → X k (c (k + 1)) = X (k + 1) (c (k + 1))) :
    ∑ k ∈ Finset.range n, indexForm (R k) (c k) (c (k + 1)) (J k) (J' k) (X k) (X' k) =
      ⟪J' (n - 1) (c n), X (n - 1) (c n)⟫ - ⟪J' 0 (c 0), X 0 (c 0)⟫ := by
  let B : ℕ → ℝ := fun k => ⟪J' k (c k), X k (c k)⟫
  have hpiece : ∀ k < n - 1,
      indexForm (R k) (c k) (c (k + 1)) (J k) (J' k) (X k) (X' k) =
        B (k + 1) - B k := by
    intro k hk
    have hk' : k < n := by omega
    have hk1 : k + 1 < n := by omega
    rw [(hJ k hk').indexForm_eq_sub (hc k hk') (hR k hk') (hX k hk') (hX' k hk'),
      hglue' k hk1, hXglue k hk1]
  have hlast :
      indexForm (R (n - 1)) (c (n - 1)) (c ((n - 1) + 1)) (J (n - 1)) (J' (n - 1))
        (X (n - 1)) (X' (n - 1)) =
        ⟪J' (n - 1) (c n), X (n - 1) (c n)⟫ - B (n - 1) := by
    have hk : n - 1 < n := by omega
    rw [(hJ (n - 1) hk).indexForm_eq_sub (hc (n - 1) hk) (hR (n - 1) hk)
      (hX (n - 1) hk) (hX' (n - 1) hk)]
    rw [show (n - 1) + 1 = n by omega]
  rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ,
    Finset.sum_congr rfl (fun k hk => hpiece k (Finset.mem_range.1 hk)), hlast,
    Finset.sum_range_sub B]
  rw [show n - 1 + 1 = n by omega]
  simp only [B]
  ring


theorem sum_range_eq_half_sub_of_piece {A B : ℕ → ℝ} {m : ℕ}
    (h : ∀ k < m, A k = (1 / 2) * (B (k + 1) - B k)) :
    ∑ k ∈ Finset.range m, A k = (1 / 2) * (B m - B 0) := by
  rw [Finset.sum_congr rfl (fun k hk => h k (Finset.mem_range.1 hk)),
    ← Finset.mul_sum, Finset.sum_range_sub]

end DifferentialGeometry.Analysis.ODE

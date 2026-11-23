module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaFineEndToEnd

@[expose] public section

open DifferentialGeometry.RicciFlow.Surgery.Topology

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

private theorem mem_lookahead_of_seed {t r s : ℝ} (hr : 2 * r ^ 2 < t) (hlo : t - r ^ 2 ≤ s)
    (hst : s ≤ t) : t ∈ Icc s (2 * s) :=
  ⟨hst, by nlinarith [sq_nonneg r]⟩

private theorem nodeR_le_of_lookahead {nr : ℝ → ℝ} {rad s t r ϱ₀ : ℝ}
    (hcov : ∀ T ∈ Icc s (2 * s), rad ≤ nr T) (ht : t ∈ Icc s (2 * s))
    (hscale : nr t / 100 ≤ r) (hϱ₀ : nr t / 100 ≤ ϱ₀) :
    rad / 100 ≤ nr t / 100 ∧ rad / 100 ≤ r ∧ rad / 100 ≤ ϱ₀ := by
  have h := hcov t ht
  refine ⟨by linarith, by linarith, by linarith⟩

private theorem nodeR_le_of_seed {nr : ℝ → ℝ} {rad s t r ϱ₀ : ℝ}
    (hcov : ∀ T ∈ Icc s (2 * s), rad ≤ nr T) (hr : 2 * r ^ 2 < t) (hlo : t - r ^ 2 ≤ s)
    (hst : s ≤ t) (hscale : nr t / 100 ≤ r) (hϱ₀ : nr t / 100 ≤ ϱ₀) :
    rad / 100 ≤ nr t / 100 ∧ rad / 100 ≤ r ∧ rad / 100 ≤ ϱ₀ :=
  nodeR_le_of_lookahead hcov (mem_lookahead_of_seed hr hlo hst) hscale hϱ₀

theorem queryBlockRadius_le {nr : ℝ → ℝ} (hanti : AntitoneOn nr (Ici 0)) {t : ℝ}
    (ht : 0 ≤ t) : nr (blockTime (blockIndex t)) / 100 ≤ nr t / 100 := by
  have h := hanti (Set.mem_Ici.mpr ht) (Set.mem_Ici.mpr ((fun k : ℤ => (show 0 < blockTime k from zpow_pos (by norm_num) k)) _).le)
    (le_blockTime t)
  linarith

theorem queryBlockNode_le {nr : ℝ → ℝ} (hanti : AntitoneOn nr (Ici 0)) {t r ϱ₀ : ℝ}
    (ht : 0 ≤ t) (hscale : nr t / 100 ≤ r) (hϱ₀ : nr t / 100 ≤ ϱ₀) :
    nr (blockTime (blockIndex t)) / 100 ≤ r ∧
      nr (blockTime (blockIndex t)) / 100 ≤ ϱ₀ := by
  have h := queryBlockRadius_le hanti ht
  exact ⟨h.trans hscale, h.trans hϱ₀⟩

theorem queryBlock_two {s t : ℝ} (hs : 0 < s) (ht : t ∈ Icc s (2 * s)) :
    blockIndex t = blockIndex s ∨ blockIndex t = blockIndex s + 1 := by
  have h1 := blockIndex_le hs ht.1
  have h2 := blockIndex_le_succ (hs.trans_le ht.1) ht.2
  omega

theorem queryBlock_adjacent :
    ∃ s t : ℝ, 0 < s ∧ t ∈ Icc s (2 * s) ∧ blockIndex t = blockIndex s + 1 := by
  have h0 := Int.clog_zpow (R := ℝ) (b := 2) (by norm_num) 0
  have h1 := Int.clog_zpow (R := ℝ) (b := 2) (by norm_num) 1
  simp only [Nat.cast_ofNat, zpow_zero, zpow_one] at h0 h1
  refine ⟨1, 2, one_pos, ⟨by norm_num, by norm_num⟩, ?_⟩
  unfold blockIndex
  rw [h0, h1]
  norm_num

theorem queryBlock_ge_lookahead {nr : ℝ → ℝ} (hanti : AntitoneOn nr (Ici 0)) {s t : ℝ}
    (hs : 0 < s) (ht : t ∈ Icc s (2 * s)) :
    nr (blockTime (blockIndex s + 1)) ≤ nr (blockTime (blockIndex t)) := by
  have h2 := blockIndex_le_succ (hs.trans_le ht.1) ht.2
  have hle : blockTime (blockIndex t) ≤ blockTime (blockIndex s + 1) :=
    zpow_le_zpow_right₀ (by norm_num) h2
  exact hanti (Set.mem_Ici.mpr ((fun k : ℤ => (show 0 < blockTime k from zpow_pos (by norm_num) k)) _).le)
    (Set.mem_Ici.mpr ((fun k : ℤ => (show 0 < blockTime k from zpow_pos (by norm_num) k)) _).le) hle

theorem dyadicLookahead_covers {nr : ℝ → ℝ} (hanti : AntitoneOn nr (Ici 0)) {s : ℝ}
    (hs : 0 < s) : ∀ T ∈ Icc s (2 * s), nr (blockTime (blockIndex s + 1)) ≤ nr T := by
  intro T hT
  have h1 := le_blockTime s
  have h2 : blockTime (blockIndex s + 1) =
      2 * blockTime (blockIndex s) := by
    unfold blockTime
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  have hT0 : 0 ≤ T := by linarith [hT.1]
  exact hanti (Set.mem_Ici.mpr hT0) (Set.mem_Ici.mpr ((fun k : ℤ => (show 0 < blockTime k from zpow_pos (by norm_num) k)) _).le)
    (by linarith [hT.2])

private theorem seedGuard_of_test {nr : ℝ → ℝ} (hanti : AntitoneOn nr (Ici 0)) {v t ρ r : ℝ}
    (hv : 0 ≤ v) (hvt : v ≤ t) (hρ : 0 < ρ) (hlow : nr v / 100 ≤ ρ) (hup : ρ < r / 100) :
    nr t / 100 ≤ r := by
  have h := hanti (Set.mem_Ici.mpr hv) (Set.mem_Ici.mpr (hv.trans hvt)) hvt
  linarith

end DifferentialGeometry.RicciFlow.LongTime

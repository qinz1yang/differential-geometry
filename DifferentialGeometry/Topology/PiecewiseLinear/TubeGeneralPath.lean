/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.TubeGeneralPosition
public import DifferentialGeometry.Topology.GeneralPosition
public import DifferentialGeometry.Topology.Order.FirstExit
public import DifferentialGeometry.Topology.Order.LastHit
public import DifferentialGeometry.Topology.PiecewiseLinear.BallRegularClosed

@[expose] public section

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_generic_polygonal_path {K O₀ O₁ : Set E3} (hK : IsClosed K) (hO₀ : IsOpen O₀)
    (hO₁ : IsOpen O₁) {p q : E3} (hp : p ∈ O₀) (hq : q ∈ O₁) (hpq : JoinedIn Kᶜ p q)
    (F : Finset E3) {ℋ : Set (Set E3)} (hℋ : ℋ.Finite) (hℋc : ∀ B ∈ ℋ, IsClosed B)
    (hℋi : ∀ B ∈ ℋ, interior B = ∅) :
    ∃ (N : ℕ) (w : ℕ → E3), 0 < N ∧ w 0 ∈ O₀ ∧ w N ∈ O₁ ∧
      (∀ k < N, segment ℝ (w k) (w (k + 1)) ⊆ Kᶜ) ∧
      (∀ k ≤ N, ∀ B ∈ ℋ, w k ∉ B) ∧
      ∀ k ≤ N, ∀ s : Finset E3, s ⊆ F ∪ (Finset.range k).image w → s.card ≤ 3 →
        w k ∉ affineSpan ℝ (s : Set E3) := by
  simpa only [finrank_euclideanSpace_fin] using
    DifferentialGeometry.Topology.exists_generic_polygonal_path_of_closed
      (E := E3) hK hO₀ hO₁ hp hq hpq F hℋ hℋc hℋi

theorem inter_segment_subset_of_notMem_affineSpan {a b c : E3}
    (hc : c ∉ affineSpan ℝ ({a, b} : Set E3)) : segment ℝ a b ∩ segment ℝ b c ⊆ {b} := by
  rintro x ⟨hxab, hxbc⟩
  rw [segment_eq_image'] at hxbc
  obtain ⟨t, ⟨ht0, -⟩, rfl⟩ := hxbc
  rcases ht0.lt_or_eq with htpos | htz
  · exfalso
    apply hc
    have hxA : b + t • (c - b) ∈ affineSpan ℝ ({a, b} : Set E3) :=
      convexHull_subset_affineSpan _ (by rw [convexHull_pair]; exact hxab)
    have hbA : b ∈ affineSpan ℝ ({a, b} : Set E3) := mem_affineSpan ℝ (mem_insert_of_mem _ rfl)
    have hc' : c = AffineMap.lineMap b (b + t • (c - b)) (1 / t) := by
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, smul_smul, one_div,
        inv_mul_cancel₀ htpos.ne', one_smul]
      abel
    rw [hc']
    exact AffineMap.lineMap_mem _ hbA hxA
  · subst htz
    simp

theorem generic_polygonal_path_facts {w : ℕ → E3} {N : ℕ} {F : Finset E3}
    (hgen : ∀ k ≤ N, ∀ s : Finset E3, s ⊆ F ∪ (Finset.range k).image w → s.card ≤ 3 →
      w k ∉ affineSpan ℝ (s : Set E3)) :
    (∀ k < N, ∀ e₁ ∈ F, ∀ e₂ ∈ F,
      Disjoint (segment ℝ (w k) (w (k + 1))) (segment ℝ e₁ e₂)) ∧
    (∀ i k, k < N → i + 1 < k →
      Disjoint (segment ℝ (w i) (w (i + 1))) (segment ℝ (w k) (w (k + 1)))) ∧
    (∀ k, k + 1 < N →
      segment ℝ (w k) (w (k + 1)) ∩ segment ℝ (w (k + 1)) (w (k + 2)) ⊆ {w (k + 1)}) ∧
    (∀ k, 0 < k → k < N → w (k + 1) ∉ affineSpan ℝ ({w (k - 1), w k} : Set E3)) := by
  simpa using DifferentialGeometry.Topology.generic_polygonal_path_facts_of_three_le
    (E := E3) (m := 3) le_rfl hgen

theorem exists_last_mem_segment {X : Set E3} (hX : IsClosed X) {u v : E3}
    (h : ∃ t ∈ Icc (0 : ℝ) 1, u + t • (v - u) ∈ X) :
    ∃ t ∈ Icc (0 : ℝ) 1, u + t • (v - u) ∈ X ∧ ∀ t' ∈ Ioc t 1, u + t' • (v - u) ∉ X := by
  exact DifferentialGeometry.Topology.exists_last_mem_of_isClosed hX (by fun_prop) h

theorem exists_first_notMem_segment {O : Set E3} (hO : IsOpen O) {u v : E3} (hu : u ∈ O)
    (hv : ∃ t ∈ Icc (0 : ℝ) 1, u + t • (v - u) ∉ O) :
    ∃ t ∈ Ioc (0 : ℝ) 1, u + t • (v - u) ∉ O ∧ ∀ t' ∈ Ico 0 t, u + t' • (v - u) ∈ O := by
  exact DifferentialGeometry.Topology.exists_first_notMem_of_isOpen hO (by fun_prop)
    (by simpa using hu) hv

theorem inter_ball_eq_of_frontier_subset_plane_of_mem_interior {X : Set E3} {a n q : E3}
    {ρ : ℝ} (hXc : IsClosed X) (ha : a ∈ frontier X) (hn : n ≠ 0)
    (hfr : frontier X ∩ ball a ρ ⊆ {x | inner ℝ n (x - a) = 0}) (hq : q ∈ ball a ρ)
    (hqn : inner ℝ n (q - a) < 0) (hqX : q ∈ interior X) :
    X ∩ ball a ρ = {x | inner ℝ n (x - a) ≤ 0} ∩ ball a ρ := by
  exact DifferentialGeometry.Topology.Metric.inter_ball_eq_of_frontier_subset_plane_of_mem_interior
    hXc ha hn hfr hq hqn hqX

theorem exists_flat_of_mem_frontier_of_mem_segment {X : Set E3} (hX : IsPLBall 3 X)
    (L : Geometry.SimplicialComplex ℝ E3) [Finite L.faces] (hL : L.space = frontier X)
    {nrm g : Finset E3 → E3}
    (hnrm : ∀ τ ∈ L.faces, τ.card = 3 → nrm τ ≠ 0 ∧
      ∀ x ∈ convexHull ℝ (τ : Set E3), inner ℝ (nrm τ) (x - g τ) = 0)
    {u v : E3} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (haX : u + t • (v - u) ∈ frontier X)
    (hedge : ∀ σ ∈ L.faces, σ.card ≤ 2 →
      Disjoint (segment ℝ u v) (convexHull ℝ (σ : Set E3)))
    (hu : ∀ τ ∈ L.faces, τ.card = 3 → inner ℝ (nrm τ) (u - g τ) ≠ 0)
    (hside : (∃ ε > 0, ∀ s, t < s → s < t + ε → u + s • (v - u) ∉ X) ∨
      (∃ ε > 0, ∀ s, t - ε < s → s < t → u + s • (v - u) ∈ interior X)) :
    ∃ ρ > 0, ∃ n : E3, 0 < inner ℝ n (v - u) ∧
      X ∩ ball (u + t • (v - u)) ρ =
        {x | inner ℝ n (x - (u + t • (v - u))) ≤ 0} ∩ ball (u + t • (v - u)) ρ := by
  set a := u + t • (v - u) with hadef
  have hXc : IsClosed X := hX.isPolyhedron.isClosed
  have hint : interior L.space = ∅ := by rw [hL]; exact interior_frontier hXc
  have haseg : a ∈ segment ℝ u v := by
    rw [segment_eq_image']
    exact ⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩
  obtain ⟨τ, hτ, hτ3, haτ, ρ, hρ, hsub⟩ :=
    exists_card_eq_three_inter_ball_subset L hint (hL ▸ haX) haseg hedge
  obtain ⟨hn0, hplane⟩ := hnrm τ hτ hτ3
  have hfr : frontier X ∩ ball a ρ ⊆ {x | inner ℝ (nrm τ) (x - a) = 0} := by
    rintro x ⟨hxF, hxb⟩
    have hx := hplane x (hsub ⟨hL ▸ hxF, hxb⟩)
    have ha := hplane a haτ
    change inner ℝ (nrm τ) (x - a) = 0
    have : x - a = (x - g τ) - (a - g τ) := by abel
    rw [this, inner_sub_right, hx, ha, sub_zero]
  have hc : inner ℝ (nrm τ) (v - u) ≠ 0 := by
    intro hc0
    apply hu τ hτ hτ3
    have ha := hplane a haτ
    have : a - g τ = (u - g τ) + t • (v - u) := by rw [hadef]; abel
    rw [this, inner_add_right, real_inner_smul_right, hc0, mul_zero, add_zero] at ha
    exact ha
  set n := if 0 < inner ℝ (nrm τ) (v - u) then nrm τ else -nrm τ with hndef
  have hnpos : 0 < inner ℝ n (v - u) := by
    rw [hndef]
    split_ifs with h
    · exact h
    · rw [inner_neg_left]
      push Not at h
      exact neg_pos.mpr (lt_of_le_of_ne h hc)
  have hn0' : n ≠ 0 := by
    rw [hndef]
    split_ifs
    · exact hn0
    · exact neg_ne_zero.mpr hn0
  have hfr' : frontier X ∩ ball a ρ ⊆ {x | inner ℝ n (x - a) = 0} := by
    intro x hx
    have h0 : inner ℝ (nrm τ) (x - a) = 0 := hfr hx
    change inner ℝ n (x - a) = 0
    rw [hndef]
    split_ifs
    · exact h0
    · rw [inner_neg_left, h0, neg_zero]
  have hvu : 0 < ‖v - u‖ := norm_pos_iff.mpr (by
    intro h0
    rw [h0, inner_zero_right] at hnpos
    exact lt_irrefl _ hnpos)
  set δ := ρ / (2 * (‖v - u‖ + 1)) with hδ
  have hδ0 : 0 < δ := div_pos hρ (by positivity)
  have hdist : ∀ s : ℝ, |s - t| ≤ δ → u + s • (v - u) ∈ ball a ρ := by
    intro s hs
    rw [mem_ball, dist_eq_norm, hadef]
    have : u + s • (v - u) - (u + t • (v - u)) = (s - t) • (v - u) := by rw [sub_smul]; abel
    rw [this, norm_smul, Real.norm_eq_abs]
    calc |s - t| * ‖v - u‖ ≤ δ * ‖v - u‖ := by gcongr
      _ < ρ := by
        rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
  have hinner : ∀ s : ℝ, inner ℝ n (u + s • (v - u) - a) = (s - t) * inner ℝ n (v - u) := by
    intro s
    have : u + s • (v - u) - a = (s - t) • (v - u) := by rw [hadef, sub_smul]; abel
    rw [this, real_inner_smul_right]
  refine ⟨ρ, hρ, n, hnpos, ?_⟩
  rcases hside with ⟨ε, hε, hside⟩ | ⟨ε, hε, hside⟩
  · set s := t + min (ε / 2) δ with hs
    have hm : 0 < min (ε / 2) δ := lt_min (half_pos hε) hδ0
    have hs1 : t < s := by rw [hs]; linarith
    have hs2 : s < t + ε := by rw [hs]; linarith [min_le_left (ε / 2) δ]
    refine inter_ball_eq_of_frontier_subset_plane hXc (hX.closure_interior_of_finrank (by simp))
      haX hn0' hfr' (hdist s ?_) ?_ (hside s hs1 hs2)
    · rw [hs, add_sub_cancel_left, abs_of_pos hm]
      exact min_le_right _ _
    · rw [hinner]
      exact mul_pos (by linarith) hnpos
  · set s := t - min (ε / 2) δ with hs
    have hm : 0 < min (ε / 2) δ := lt_min (half_pos hε) hδ0
    have hs1 : t - ε < s := by rw [hs]; linarith [min_le_left (ε / 2) δ]
    have hs2 : s < t := by rw [hs]; linarith
    refine inter_ball_eq_of_frontier_subset_plane_of_mem_interior hXc haX hn0' hfr'
      (hdist s ?_) ?_ (hside s hs1 hs2)
    · rw [hs, sub_sub_cancel_left, abs_neg, abs_of_pos hm]
      exact min_le_right _ _
    · rw [hinner]
      exact mul_neg_of_neg_of_pos (by linarith) hnpos

end DifferentialGeometry.Topology.PiecewiseLinear

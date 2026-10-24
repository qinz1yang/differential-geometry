/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.Topology.PiecewiseLinear.SubdivisionEndPoints
import DifferentialGeometry.Topology.PiecewiseLinear.SubdivisionEdgePath

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

theorem eq_of_neighbors_on_segment (K : Geometry.SimplicialComplex ℝ E) {a b c d : E}
    (hca : c ≠ a) (hda : d ≠ a) (hac : ({a, c} : Finset E) ∈ K.faces)
    (had : ({a, d} : Finset E) ∈ K.faces) (hc : c ∈ segment ℝ a b)
    (hd : d ∈ segment ℝ a b) : c = d := by
  classical
  have hlink : ∀ z : E, z ≠ a → ({a, z} : Finset E) ∈ K.faces →
      z ∈ (SimplicialComplex.geometricLink K {a}).space := by
    intro z hza haz
    have hz : ({z} : Finset E) ∈ (SimplicialComplex.geometricLink K {a}).faces := by
      apply (SimplicialComplex.mem_geometricLink_singleton K a {z}).mpr
      exact ⟨by simp, by simpa using hza.symm, by simpa using haz⟩
    exact (SimplicialComplex.geometricLink K {a}).convexHull_subset_space hz
      (subset_convexHull ℝ _ (by simp))
  rw [segment_eq_image'] at hc hd
  obtain ⟨α, hα, hc⟩ := hc
  obtain ⟨β, hβ, hd⟩ := hd
  beta_reduce at hc hd
  have hαpos : 0 < α := by
    rcases hα.1.eq_or_lt with h0 | h0
    · exact (hca (by rw [← hc, ← h0, zero_smul, add_zero])).elim
    · exact h0
  have hβpos : 0 < β := by
    rcases hβ.1.eq_or_lt with h0 | h0
    · exact (hda (by rw [← hd, ← h0, zero_smul, add_zero])).elim
    · exact h0
  apply (isRadiallyInjective_geometricLink K).eq_of_add_smul_eq
    (hlink c hca hac) (hlink d hda had) hβpos hαpos
  rw [← hc, ← hd, add_sub_cancel_left, add_sub_cancel_left, smul_smul, smul_smul, mul_comm]

theorem IsSubdivision.exists_unique_neighbor_in_segment
    {K K' : Geometry.SimplicialComplex ℝ E} [Finite K'.faces] (hsub : IsSubdivision K' K)
    {a b : E} (hab : a ≠ b) (he : ({a, b} : Finset E) ∈ K.faces)
    (ha : ({a} : Finset E) ∈ K'.faces) :
    ∃ c, c ≠ a ∧ ({a, c} : Finset E) ∈ K'.faces ∧ c ∈ segment ℝ a b ∧
      ∀ d, d ≠ a → ({a, d} : Finset E) ∈ K'.faces → d ∈ segment ℝ a b → d = c := by
  classical
  have _ : ({a} : Finset E) ∈ K'.faces := ha
  obtain ⟨n, c, hn, hc0, hcn, hmono, -, hedge, -, -⟩ :=
    hsub.exists_path_of_edge (Set.toFinite K'.faces) hab he
  have h1n : 1 ≤ n := hn
  have hc1pos : 0 < c 1 := by
    have h := hmono (show (0 : ℕ) ∈ Iic n by simp)
      (show (1 : ℕ) ∈ Iic n by simpa using h1n) (by norm_num)
    simpa [hc0] using h
  have hc1le : c 1 ≤ 1 := by
    rcases lt_or_eq_of_le h1n with hlt | heq
    · calc c 1 ≤ c n := (hmono (show (1 : ℕ) ∈ Iic n by simpa using hlt.le)
          (show n ∈ Iic n by simp) hlt).le
        _ = 1 := hcn
    · simpa [heq] using hcn.le
  have hc1Icc : c 1 ∈ Icc (0 : ℝ) 1 := ⟨hc1pos.le, hc1le⟩
  have hseg : AffineMap.lineMap a b (c 1) ∈ segment ℝ a b := by
    rw [segment_eq_image_lineMap ℝ a b]
    exact ⟨c 1, hc1Icc, rfl⟩
  have hac : ({a, AffineMap.lineMap a b (c 1)} : Finset E) ∈ K'.faces := by
    simpa [hc0, AffineMap.lineMap_apply_zero] using hedge 0 hn
  have hca : AffineMap.lineMap a b (c 1) ≠ a := by
    intro h
    have hc10 : c 1 = 0 :=
      (AffineMap.lineMap_injective ℝ hab) (by simpa [AffineMap.lineMap_apply_zero] using h)
    linarith
  refine ⟨AffineMap.lineMap a b (c 1), hca, hac, hseg, ?_⟩
  intro d hda had hd
  exact (eq_of_neighbors_on_segment K' hca hda hac had hseg hd).symm

end DifferentialGeometry.Topology.PiecewiseLinear

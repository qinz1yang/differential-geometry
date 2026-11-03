module

public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

set_option autoImplicit false

open Set Metric

namespace Metric

theorem infDist_sub_of_isGeodesicOn {X : Type*} [MetricSpace X] {B : Set X} {γ : ℝ → X} {l : ℝ}
    (hl : 0 ≤ l)
    (hγ : ∀ s ∈ Icc 0 l, ∀ t ∈ Icc 0 l, dist (γ s) (γ t) = |s - t|)
    (hBl : γ l ∈ B) (hmin : dist (γ 0) (γ l) = infDist (γ 0) B) :
    ∀ t ∈ Icc 0 l, infDist (γ t) B = l - t := by
  intro t ht
  have h0l : dist (γ 0) (γ l) = l := by
    rw [hγ 0 ⟨le_rfl, hl⟩ l ⟨hl, le_rfl⟩, zero_sub, abs_neg, abs_of_nonneg hl]
  have h0t : dist (γ 0) (γ t) = t := by
    rw [hγ 0 ⟨le_rfl, hl⟩ t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
  apply le_antisymm
  · have h := infDist_le_dist_of_mem (x := γ t) hBl
    have htl : dist (γ t) (γ l) = l - t := by
      rw [hγ t ht l ⟨hl, le_rfl⟩, abs_of_nonpos (sub_nonpos.mpr ht.2)]
      ring
    exact h.trans_eq htl
  · have h := infDist_le_infDist_add_dist (x := γ 0) (y := γ t) (s := B)
    rw [← hmin, h0l, h0t] at h
    linarith

theorem ball_infDist_frontier_subset_interior_of_geodesic
    {X : Type*} [MetricSpace X] {C : Set X} {y : X} (hy : y ∈ C)
    (hseg : ∀ z ∈ ball y (infDist y (frontier C)),
      ∃ γ : ℝ → X, γ 0 = y ∧ γ (dist y z) = z ∧
        ∀ s ∈ Icc 0 (dist y z), ∀ t ∈ Icc 0 (dist y z),
          dist (γ s) (γ t) = |s - t|) :
    ball y (infDist y (frontier C)) ⊆ interior C := by
  intro z hz
  obtain ⟨γ, hγ0, hγz, hγ⟩ := hseg z hz
  set l : ℝ := dist y z with hl
  have hl0 : 0 ≤ l := dist_nonneg
  have hcont : ContinuousOn γ (Icc 0 l) := by
    refine Metric.continuousOn_iff.2 fun s hs ε hε => ⟨ε, hε, fun t ht hts => ?_⟩
    rw [hγ t ht s hs, ← Real.dist_eq]
    exact hts
  have hnf : ∀ s ∈ Icc 0 l, γ s ∉ frontier C := by
    intro s hs hf
    have hys : dist y (γ s) = s := by
      have h := hγ s hs 0 ⟨le_rfl, hl0⟩
      rw [hγ0, sub_zero, abs_of_nonneg hs.1] at h
      simpa only [dist_comm] using h
    have hle : infDist y (frontier C) ≤ s := by
      calc
        infDist y (frontier C) ≤ dist y (γ s) := infDist_le_dist_of_mem hf
        _ = s := hys
    rw [mem_ball, dist_comm] at hz
    linarith [hs.2]
  have hpre : IsPreconnected (γ '' Icc 0 l) := isPreconnected_Icc.image γ hcont
  have hcover : γ '' Icc 0 l ⊆ interior C ∪ (closure C)ᶜ := by
    rintro _ ⟨s, hs, rfl⟩
    by_cases hi : γ s ∈ interior C
    · exact Or.inl hi
    · exact Or.inr fun hcl => hnf s hs ⟨hcl, hi⟩
  have hdisj : γ '' Icc 0 l ∩ (interior C ∩ (closure C)ᶜ) = ∅ := by
    ext w
    simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and, not_not]
    intro _ hw
    exact interior_subset_closure hw
  rcases (isPreconnected_iff_subset_of_disjoint.1 hpre) _ _ isOpen_interior
      isClosed_closure.isOpen_compl hcover hdisj with hsub | hsub
  · exact hsub ⟨l, ⟨hl0, le_rfl⟩, hγz⟩
  · exfalso
    exact hsub ⟨0, ⟨le_rfl, hl0⟩, hγ0⟩ (subset_closure hy)

theorem ball_infDist_frontier_subset_interior
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {y : E} (hy : y ∈ C) :
    ball y (infDist y (frontier C)) ⊆ interior C := by
  refine ball_infDist_frontier_subset_interior_of_geodesic hy ?_
  intro z hz
  by_cases hzy : z = y
  · subst z
    refine ⟨fun _ => y, rfl, by simp, ?_⟩
    intro s hs t ht
    have hs0 : s = 0 := by
      have hle : s ≤ 0 := by simpa using hs.2
      exact le_antisymm hle hs.1
    have ht0 : t = 0 := by
      have hle : t ≤ 0 := by simpa using ht.2
      exact le_antisymm hle ht.1
    simp [hs0, ht0]
  · set l : ℝ := dist y z with hl
    have hlpos : 0 < l := dist_pos.mpr (Ne.symm hzy)
    refine ⟨fun t => AffineMap.lineMap y z (t / l), ?_, ?_, ?_⟩
    · simp
    · simp [div_self hlpos.ne']
    · intro s hs t ht
      rw [dist_lineMap_lineMap]
      have hdiv : dist (s / l) (t / l) = |s - t| / l := by
        rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hlpos]
      rw [hdiv]
      exact div_mul_cancel₀ |s - t| hlpos.ne'

end Metric

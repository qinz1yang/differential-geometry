module

public import DifferentialGeometry.Topology.Ends.EscapingComponent
public import DifferentialGeometry.Topology.Ends.FiniteEnds
public import DifferentialGeometry.Geometry.Comparison.Splitting.MetricLineLimit

public section

set_option autoImplicit false

noncomputable section

open Set Filter Metric
open scoped Topology

open DifferentialGeometry.Topology.Ends

namespace DifferentialGeometry

theorem exists_isometry_of_two_ends_of_segments
    {X : Type*} [MetricSpace X] [ProperSpace X] [ConnectedSpace X]
    (hsegments : ∀ p q : X, p ≠ q → ∃ f : ℝ → X,
      LipschitzWith 1 f ∧ f 0 = p ∧ f (dist p q) = q)
    (hends : HasAtLeastEnds X 2) : ∃ gamma : ℝ → X, Isometry gamma := by
  classical
  obtain ⟨K, hK, x, _, hinj, hnc⟩ := hends
  have hne : connectedComponentIn Kᶜ (x 0) ≠ connectedComponentIn Kᶜ (x 1) :=
    fun h => (by norm_num : (0 : Fin 2) ≠ 1) (hinj h)
  have hKne : K.Nonempty := by
    by_contra hnone
    have hKe : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hnone
    have hcc (y : X) : connectedComponentIn Kᶜ y = univ := by
      rw [hKe, compl_empty]
      exact isPreconnected_univ.connectedComponentIn trivial
    exact hne ((hcc (x 0)).trans (hcc (x 1)).symm)
  choose p hp hpFar using fun n : ℕ =>
    exists_infDist_gt_of_not_isCompact_closure hK hKne (hnc 0) (n : ℝ)
  choose q hq hqFar using fun n : ℕ =>
    exists_infDist_gt_of_not_isCompact_closure hK hKne (hnc 1) (n : ℝ)
  have hpq (n : ℕ) : p n ≠ q n := by
    intro heq
    apply hne
    have hleft := connectedComponentIn_eq (hp n)
    have hright := connectedComponentIn_eq (hq n)
    rw [heq] at hleft
    exact hleft.trans hright.symm
  choose g hLip hstart hend using fun n => hsegments (p n) (q n) (hpq n)
  let d : ℕ → ℝ := fun n => dist (p n) (q n)
  have hfull (n : ℕ) : dist (g n 0) (g n (d n)) = d n - 0 := by
    rw [hstart n, hend n, sub_zero]
  have hcross (n : ℕ) : ∃ c ∈ Icc (0 : ℝ) (d n), g n c ∈ K := by
    by_contra hnone
    have hsub : g n '' Icc (0 : ℝ) (d n) ⊆ Kᶜ := by
      rintro y ⟨t, ht, rfl⟩ hy
      exact hnone ⟨t, ht, hy⟩
    have hconn : IsPreconnected (g n '' Icc (0 : ℝ) (d n)) :=
      isPreconnected_Icc.image (g n) (hLip n).continuous.continuousOn
    have hpImage : p n ∈ g n '' Icc (0 : ℝ) (d n) :=
      ⟨0, ⟨le_rfl, dist_nonneg⟩, hstart n⟩
    have hqImage : q n ∈ g n '' Icc (0 : ℝ) (d n) :=
      ⟨d n, ⟨dist_nonneg, le_rfl⟩, hend n⟩
    have hqComp := hconn.subset_connectedComponentIn hpImage hsub hqImage
    exact hne ((connectedComponentIn_eq (hp n)).trans
      ((connectedComponentIn_eq hqComp).trans (connectedComponentIn_eq (hq n)).symm))
  choose c hc hcK using hcross
  have hleft (n : ℕ) : (n : ℝ) < c n := by
    have hdist : dist (p n) (g n (c n)) = c n := by
      have h := DifferentialGeometry.Geometry.Comparison.Splitting.dist_eq_sub_of_lipschitzWith_one_of_endpoints (hLip n)
        (a := 0) (s := 0) (t := c n) (b := d n) le_rfl (hc n).1 (hc n).2 (hfull n)
      simpa only [hstart n, sub_zero] using h
    have hbound := infDist_le_dist_of_mem (x := p n) (hcK n)
    rw [hdist] at hbound
    exact (hpFar n).trans_le hbound
  have hright (n : ℕ) : (n : ℝ) < d n - c n := by
    have hdist : dist (q n) (g n (c n)) = d n - c n := by
      have h := DifferentialGeometry.Geometry.Comparison.Splitting.dist_eq_sub_of_lipschitzWith_one_of_endpoints (hLip n)
        (a := 0) (s := c n) (t := d n) (b := d n) (hc n).1 (hc n).2 le_rfl (hfull n)
      rw [hend n] at h
      exact (dist_comm _ _).trans h
    have hbound := infDist_le_dist_of_mem (x := q n) (hcK n)
    rw [hdist] at hbound
    exact (hqFar n).trans_le hbound
  have hdiv (w : ℕ → ℝ) (hw : ∀ n : ℕ, (n : ℝ) < w n) : Tendsto w atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro R
    obtain ⟨N, hN⟩ := exists_nat_gt R
    filter_upwards [eventually_ge_atTop N] with n hn
    have hcast : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    exact (hN.trans_le hcast).le.trans (hw n).le
  let f : ℕ → ℝ → X := fun n t => g n (t + c n)
  have hshift (n : ℕ) : LipschitzWith 1 (f n) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    have hdist : dist (s + c n) (t + c n) = dist s t := by simp [Real.dist_eq]
    simpa only [f, hdist] using (hLip n).dist_le_mul (s + c n) (t + c n)
  have hmarked (n : ℕ) : f n 0 ∈ K := by simpa only [f, zero_add] using hcK n
  have hends (n : ℕ) : dist (f n (-c n)) (f n (d n - c n)) = c n + (d n - c n) := by
    dsimp only [f]
    rw [neg_add_cancel, sub_add_cancel, hstart n, hend n]
    dsimp only [d]
    ring
  obtain ⟨gamma, hgamma, _⟩ := DifferentialGeometry.Geometry.Comparison.Splitting.exists_isometry_of_two_sided_minimizing_segments
    f hshift hK hmarked c (fun n => d n - c n) (hdiv c hleft)
      (hdiv (fun n => d n - c n) hright) hends
  exact ⟨gamma, hgamma⟩

end DifferentialGeometry

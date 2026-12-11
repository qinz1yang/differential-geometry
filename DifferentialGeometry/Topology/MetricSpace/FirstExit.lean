module

public import DifferentialGeometry.Topology.Order.FirstExitFrontier

public section

set_option autoImplicit false

open Set
open scoped ENNReal NNReal Topology

namespace Metric

theorem eball_subset_interior_of_le_frontier_edist_of_path_length
    {X : Type*} [TopologicalSpace X] [EDist X]
    (hX : ∀ x y : X, edist y x ≠ ⊤ → ∀ ε : ℝ≥0, 0 < ε →
      ∃ γ : ℝ → X, ContinuousOn γ (Icc (0 : ℝ) 1) ∧ γ 0 = x ∧ γ 1 = y ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          edist (γ t) x + edist (γ t) y ≤ edist y x + ε)
    {A : Set X} {p : X} (hp : p ∈ interior A) {r : ℝ≥0∞}
    (hfront : ∀ q ∈ frontier A, r ≤ edist q p) :
    Metric.eball p r ⊆ interior A := by
  intro y hy
  by_contra hyA
  have hyp : edist y p < r := hy
  obtain ⟨ε, hε, hlt⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hyp
  obtain ⟨γ, hγ, hγ0, hγ1, hseg⟩ := hX p y (ne_top_of_lt hyp) ε hε
  obtain ⟨t, ht, _, hfrontier⟩ :=
    DifferentialGeometry.exists_first_exit_frontier_of_not_mem_interior
      zero_lt_one hγ (hγ0 ▸ hp) (hγ1 ▸ hyA)
  have hseg' := hseg t ⟨le_of_lt ht.1, ht.2⟩
  have hprefix : edist (γ t) p ≤ edist y p + ε :=
    (le_add_of_nonneg_right (bot_le : (0 : ℝ≥0∞) ≤ edist (γ t) y)).trans hseg'
  exact (not_lt_of_ge (hfront (γ t) hfrontier)) (hprefix.trans_lt hlt)

theorem closedEBall_subset_of_le_frontier_edist_of_path_length
    {X : Type*} [TopologicalSpace X] [EDist X]
    (hbasis : ∀ y : X, (𝓝 y).HasBasis (fun ε : ℝ≥0∞ => 0 < ε) (Metric.eball y))
    (hX : ∀ x y : X, edist y x ≠ ⊤ → ∀ ε : ℝ≥0, 0 < ε →
      ∃ γ : ℝ → X, ContinuousOn γ (Icc (0 : ℝ) 1) ∧ γ 0 = x ∧ γ 1 = y ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          edist (γ t) x + edist (γ t) y ≤ edist y x + ε)
    {A : Set X} (hA : IsClosed A) {p : X} (hp : p ∈ interior A) {r : ℝ≥0∞}
    (hr : r ≠ ⊤) (hfront : ∀ q ∈ frontier A, r ≤ edist q p) :
    Metric.closedEBall p r ⊆ A := by
  intro y hy
  by_contra hyA
  have hcompl : Aᶜ ∈ 𝓝 y := hA.isOpen_compl.mem_nhds hyA
  obtain ⟨c, hcpos, hcsub⟩ : ∃ c : ℝ≥0∞, 0 < c ∧ Metric.eball y c ⊆ Aᶜ := by
    rcases (hbasis y).mem_iff.mp hcompl with ⟨c, hcpos, hcsub⟩
    exact ⟨c, hcpos, hcsub⟩
  have hyp : edist y p ≤ r := hy
  have hfin : edist y p ≠ ⊤ := ne_top_of_le_ne_top hr hyp
  have hltop : edist y p < r + c := hyp.trans_lt (ENNReal.lt_add_right hr hcpos.ne')
  obtain ⟨ε, hε, hlt⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hltop
  obtain ⟨γ, hγ, hγ0, hγ1, hseg⟩ := hX p y hfin ε hε
  obtain ⟨t, ht, _, hfrontier⟩ :=
    DifferentialGeometry.exists_first_exit_frontier hA zero_lt_one hγ (hγ0 ▸ hp) (hγ1 ▸ hyA)
  have hqA : γ t ∈ A := hA.closure_eq ▸ frontier_subset_closure hfrontier
  have hc_le : c ≤ edist (γ t) y := by
    by_contra hltc
    exact hcsub (show γ t ∈ Metric.eball y c from not_le.mp hltc) hqA
  have hlower : r + c ≤ edist (γ t) p + edist (γ t) y :=
    add_le_add (hfront (γ t) hfrontier) hc_le
  have hupper := hseg t ⟨le_of_lt ht.1, ht.2⟩
  exact (not_lt_of_ge hlower) (hupper.trans_lt hlt)

theorem eball_subset_interior_of_le_frontier_edist
    {X : Type*} [PseudoEMetricSpace X]
    (hX : ∀ x y : X, ∀ ε : ℝ, 0 < ε →
      ∃ γ : ℝ → X, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
        ∀ a, a ∈ Icc (0 : ℝ) 1 → ∀ b, b ∈ Icc (0 : ℝ) 1 → a ≤ b →
          edist (γ a) (γ b) ≤ ENNReal.ofReal (b - a) * (edist x y + ENNReal.ofReal ε))
    {A : Set X} {p : X} (hp : p ∈ interior A) {r : ℝ≥0∞}
    (hfront : ∀ q ∈ frontier A, r ≤ edist p q) :
    Metric.eball p r ⊆ interior A := by
  refine eball_subset_interior_of_le_frontier_edist_of_path_length ?_ hp ?_
  · intro x y hfin ε hε
    obtain ⟨γ, hγ, hγ0, hγ1, hseg⟩ := hX x y ε (by exact_mod_cast hε)
    refine ⟨γ, hγ.continuousOn, hγ0, hγ1, ?_⟩
    intro t ht
    have hleft := hseg 0 (by norm_num) t ht ht.1
    have hright := hseg t ht 1 (by norm_num) ht.2
    rw [hγ0] at hleft
    rw [hγ1] at hright
    have hleft' : edist x (γ t) ≤ ENNReal.ofReal t * (edist x y + ENNReal.ofReal ε) := by
      simpa only [sub_zero] using hleft
    have hsum := add_le_add hleft' hright
    have hcoef : ENNReal.ofReal t + ENNReal.ofReal (1 - t) = 1 := by
      rw [← ENNReal.ofReal_add ht.1 (by linarith [ht.2])]
      norm_num
    calc
      edist (γ t) x + edist (γ t) y =
          edist x (γ t) + edist (γ t) y := by rw [edist_comm (γ t) x]
      _ ≤ (ENNReal.ofReal t + ENNReal.ofReal (1 - t)) *
          (edist x y + ENNReal.ofReal ε) := by
        rw [add_mul]
        exact hsum
      _ = edist x y + ENNReal.ofReal ε := by rw [hcoef, one_mul]
      _ = edist y x + ε := by rw [edist_comm x y, ENNReal.coe_nnreal_eq]
  · intro q hq
    simpa only [edist_comm p q] using hfront q hq

end Metric

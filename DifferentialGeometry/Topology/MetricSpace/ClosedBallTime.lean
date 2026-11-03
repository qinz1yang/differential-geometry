module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Topology

open Set Metric

universe u

theorem exists_closedBall_time_mapsTo {X : Type u} [PseudoMetricSpace X] [ProperSpace X]
    (x0 : X) {rho0 tmin tmax t0 : ℝ} (hrho0 : 0 < rho0)
    (ht0 : t0 ∈ Set.Ioo tmin tmax) {Psi : X × ℝ → X}
    (hcont : ContinuousOn Psi (Metric.closedBall x0 rho0 ×ˢ Set.Icc tmin tmax))
    (hfix : ∀ x ∈ Metric.closedBall x0 rho0, Psi (x, t0) = x)
    {rho_b : ℝ} (hrhob : 0 < rho_b) :
    ∃ rho_c > 0, rho_c ≤ rho0 ∧ ∃ T_c > 0,
      ∀ x ∈ Metric.closedBall x0 rho_c, ∀ t, |t - t0| < T_c →
        Psi (x, t) ∈ Metric.closedBall x0 rho_b := by
  have hcompact : IsCompact (Metric.closedBall x0 rho0 ×ˢ Set.Icc tmin tmax) :=
    (ProperSpace.isCompact_closedBall x0 rho0).prod isCompact_Icc
  have huc : UniformContinuousOn Psi (Metric.closedBall x0 rho0 ×ˢ Set.Icc tmin tmax) :=
    hcompact.uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (rho_b / 2) (by positivity)
  set rho_c : ℝ := min rho0 (rho_b / 2) with hrho_c_def
  have hrho_c_pos : 0 < rho_c := lt_min hrho0 (by positivity)
  have hrho_c_le : rho_c ≤ rho0 := min_le_left _ _
  have hrho_c_le_b : rho_c ≤ rho_b / 2 := min_le_right _ _
  set d : ℝ := min (t0 - tmin) (tmax - t0) with hd_def
  have hd_pos : 0 < d := lt_min (by linarith [ht0.1]) (by linarith [ht0.2])
  set T_c : ℝ := min (δ / 2) (d / 2) with hT_c_def
  have hT_c_pos : 0 < T_c := lt_min (by linarith) (by linarith)
  have hT_c_lt_δ : T_c < δ := by
    calc T_c ≤ δ / 2 := min_le_left _ _
      _ < δ := by linarith
  have hT_c_le_d : T_c ≤ d / 2 := min_le_right _ _
  have hd_le_left : d ≤ t0 - tmin := by
    rw [hd_def]
    exact min_le_left _ _
  have hd_le_right : d ≤ tmax - t0 := by
    rw [hd_def]
    exact min_le_right _ _
  have ht_sub : ∀ t : ℝ, |t - t0| < T_c → t ∈ Set.Icc tmin tmax := by
    intro t ht
    have h1 : T_c ≤ t0 - tmin := by linarith
    have h2 : T_c ≤ tmax - t0 := by linarith
    rw [abs_lt] at ht
    exact ⟨by linarith [ht.1, h1], by linarith [ht.2, h2]⟩
  refine ⟨rho_c, hrho_c_pos, hrho_c_le, T_c, hT_c_pos, ?_⟩
  intro x hx t ht
  have hx₀ : x ∈ Metric.closedBall x0 rho0 :=
    Metric.closedBall_subset_closedBall hrho_c_le hx
  have ht_Icc : t ∈ Set.Icc tmin tmax := ht_sub t ht
  have ht0_Icc : t0 ∈ Set.Icc tmin tmax := ⟨le_of_lt ht0.1, le_of_lt ht0.2⟩
  have hmem1 : ((x, t) : X × ℝ) ∈ Metric.closedBall x0 rho0 ×ˢ Set.Icc tmin tmax :=
    ⟨hx₀, ht_Icc⟩
  have hmem2 : ((x, t0) : X × ℝ) ∈ Metric.closedBall x0 rho0 ×ˢ Set.Icc tmin tmax :=
    ⟨hx₀, ht0_Icc⟩
  have hdist_xt : dist ((x, t) : X × ℝ) (x, t0) < δ := by
    rw [Prod.dist_eq]
    simp only [dist_self, max_eq_right (dist_nonneg)]
    rw [Real.dist_eq, abs_lt]
    have ht_abs := abs_lt.mp ht
    exact ⟨by linarith [ht_abs.1, hT_c_lt_δ], by linarith [ht_abs.2, hT_c_lt_δ]⟩
  have hclose : dist (Psi (x, t)) (Psi (x, t0)) < rho_b / 2 :=
    hδ _ hmem1 _ hmem2 hdist_xt
  rw [hfix x hx₀] at hclose
  rw [mem_closedBall]
  have hx_dist : dist x x0 ≤ rho_b / 2 := le_trans (mem_closedBall.mp hx) hrho_c_le_b
  calc dist (Psi (x, t)) x0 ≤ dist (Psi (x, t)) x + dist x x0 := dist_triangle _ _ _
    _ ≤ rho_b / 2 + rho_b / 2 := add_le_add (le_of_lt hclose) hx_dist
    _ = rho_b := by ring

end DifferentialGeometry.Topology

end

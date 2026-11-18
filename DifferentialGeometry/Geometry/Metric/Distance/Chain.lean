module

public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Topology.EMetricSpace.BallChain

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem riemannianEDistOf_lt_of_mem_ball_chain (g : SmoothRiemannianMetric I M)
    {p : ℕ → M} {δ : ℕ → ℝ} {N : ℕ} (hδ : ∀ k ≤ N, 0 < δ k)
    (hch : ∀ k < N, p (k + 1) ∈ riemannianBallOf g (p k) (δ k)) :
    ∀ k ≤ N, ∀ w ∈ riemannianBallOf g (p k) (δ k),
      riemannianEDistOf g (p 0) w < ENNReal.ofReal (∑ i ∈ Finset.range (N + 1), δ i) := by
  exact @DifferentialGeometry.Topology.edist_lt_sum_of_mem_ball_chain M
    { edist := riemannianEDistOf g
      edist_self := riemannianEDistOf_self g
      edist_comm := riemannianEDistOf_comm g
      edist_triangle := riemannianEDistOf_triangle g }
    p δ N hδ hch

theorem isPreconnected_biUnion_riemannianBallOf_chain (g : SmoothRiemannianMetric I M)
    {p : ℕ → M} {δ : ℕ → ℝ} {N : ℕ} (hδ : ∀ k ≤ N, 0 < δ k)
    (hch : ∀ k < N, p (k + 1) ∈ riemannianBallOf g (p k) (δ k)) :
    IsPreconnected (⋃ j ∈ Iic N, riemannianBallOf g (p j) (δ j)) := by
  refine IsPreconnected.biUnion_of_chain ordConnected_Iic (fun j hj =>
    (DifferentialGeometry.isPathConnected_riemannianBallOf g (p j)
      (hδ j hj)).isConnected.isPreconnected) fun j _ hj1 => ?_
  rw [Order.succ_eq_add_one] at hj1 ⊢
  have hj1' : j + 1 ≤ N := hj1
  refine ⟨p (j + 1), hch j (by omega), ?_⟩
  change riemannianEDistOf g (p (j + 1)) (p (j + 1)) < ENNReal.ofReal (δ (j + 1))
  rw [riemannianEDistOf_self]
  exact ENNReal.ofReal_pos.mpr (hδ (j + 1) hj1')

end DifferentialGeometry.Geometry.Metric

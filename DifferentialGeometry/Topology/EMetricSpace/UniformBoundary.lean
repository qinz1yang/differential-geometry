module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

noncomputable section

open Set Filter

open scoped Topology

theorem exists_isOpen_superset_forall_norm_le_of_continuous_eq_zero_on_isClosed
    {X F : Type*} [MetricSpace X] [CompactSpace X] [NormedAddCommGroup F]
    {f : X → F} (hf : Continuous f) {K : Set X} (hK : IsClosed K)
    (h0 : ∀ x ∈ K, f x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ ∀ x ∈ U, ‖f x‖ ≤ ε := by
  classical
  have hpoint : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧
      ∀ y : X, dist y x < r → ‖f y‖ < ε := by
    intro x hx
    have hpre : f ⁻¹' Metric.ball (f x) ε ∈ 𝓝 x :=
      hf.continuousAt (Metric.ball_mem_nhds (f x) hε)
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hpre
    refine ⟨r, hr, ?_⟩
    intro y hy
    have hy' := hsub hy
    rw [h0 x hx] at hy'
    simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] using hy'
  choose R hRpos hRmem using hpoint
  have hcover : K ⊆ ⋃ x : K, Metric.ball (x : X) (R x x.2) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hRpos x hx)⟩
  obtain ⟨t, ht⟩ := hK.isCompact.elim_finite_subcover
    (fun x : K => Metric.ball (x : X) (R x x.2))
    (fun _ => Metric.isOpen_ball) hcover
  refine ⟨⋃ x ∈ t, Metric.ball (x : X) (R x x.2), ?_, ?_, ?_⟩
  · exact isOpen_biUnion fun x _ => Metric.isOpen_ball
  · intro x hx
    obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion₂.mpr ⟨y, hyt, hxy⟩
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp hy
    exact (hRmem x x.2 y (Metric.mem_ball.mp hxy)).le

end

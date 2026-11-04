module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.ContinuousOn

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Topology

open Set Filter

theorem exists_control_neighborhood {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    {U : Set X} (hU : IsOpen U) {h : X → Y} (hinj : InjOn h U)
    (himOpen : ∀ V : Set X, V ⊆ U → IsOpen V → IsOpen (h '' V))
    {η : X → ℝ} (hηc : ContinuousOn η U) (hηpos : ∀ x ∈ U, 0 < η x) :
    ∃ N : Y → Set Y, ∀ y ∈ h '' U, N y ∈ nhds y ∧
      ∀ w ∈ N y, ∀ z ∈ N y, ∀ x ∈ U, h x ∈ N y → dist w z < η x := by
  classical
  have key : ∀ y : Y, ∃ Ny : Set Y, y ∈ h '' U → Ny ∈ nhds y ∧
      ∀ w ∈ Ny, ∀ z ∈ Ny, ∀ x ∈ U, h x ∈ Ny → dist w z < η x := by
    intro y
    by_cases hy : y ∈ h '' U
    · obtain ⟨x₀, hx₀, rfl⟩ := hy
      have hpos : 0 < η x₀ := hηpos x₀ hx₀
      refine ⟨Metric.ball (h x₀) (η x₀ / 8) ∩ h '' (U ∩ η ⁻¹' Set.Ioi (η x₀ / 2)),
        fun _ => ⟨?_, ?_⟩⟩
      · exact (Metric.isOpen_ball.inter (himOpen _ inter_subset_left
          (hηc.isOpen_inter_preimage hU isOpen_Ioi))).mem_nhds
          ⟨Metric.mem_ball_self (by linarith),
            ⟨x₀, ⟨hx₀, show η x₀ / 2 < η x₀ by linarith⟩, rfl⟩⟩
      · intro w hw z hz x hx hhx
        have hwd : dist w (h x₀) < η x₀ / 8 := Metric.mem_ball.mp hw.1
        have hzd : dist (h x₀) z < η x₀ / 8 := by
          rw [dist_comm]
          exact Metric.mem_ball.mp hz.1
        have htri := dist_triangle w (h x₀) z
        obtain ⟨x', hx', hx'eq⟩ := hhx.2
        have hxx : x' = x := hinj hx'.1 hx hx'eq
        have hηx : η x₀ / 2 < η x := by
          rw [← hxx]
          exact hx'.2
        linarith
    · exact ⟨univ, fun hy' => absurd hy' hy⟩
  choose N hN using key
  exact ⟨N, fun y hy => hN y hy⟩

end DifferentialGeometry.Topology

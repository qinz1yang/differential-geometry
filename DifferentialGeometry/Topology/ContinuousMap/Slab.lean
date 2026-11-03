module

public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false

open scoped Topology

namespace DifferentialGeometry.Topology

open Set Filter

theorem exists_pos_on_terminal_cylinder {X : Type*} [TopologicalSpace X] {T : ℝ}
    (hT : 0 ≤ T) {u : ℝ → X → ℝ}
    (hu : ContinuousOn (fun p : ℝ × X => u p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.univ))
    {c : X} (hc : 0 < u T c) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ ∃ V ∈ 𝓝 c,
      ∀ t ∈ Set.Icc 0 T, T - δ < t → ∀ x ∈ V, η ≤ u t x := by
  let η : ℝ := u T c / 2
  have hη : 0 < η := by
    change 0 < u T c / 2
    linarith
  have hp : (T, c) ∈ Set.Icc 0 T ×ˢ (Set.univ : Set X) :=
    ⟨⟨hT, le_rfl⟩, Set.mem_univ c⟩
  have htarget : Set.Ioi η ∈ 𝓝 (u T c) :=
    Ioi_mem_nhds (by change u T c / 2 < u T c; linarith)
  have hpre : (fun p : ℝ × X => u p.1 p.2) ⁻¹' Set.Ioi η ∈
      𝓝[Set.Icc 0 T ×ˢ (Set.univ : Set X)] (T, c) :=
    (hu (T, c) hp).preimage_mem_nhdsWithin htarget
  rcases mem_nhdsWithin_prod_iff.mp hpre with ⟨U, hU, V, hV, hUV⟩
  rcases Metric.mem_nhdsWithin_iff.mp hU with ⟨δ, hδ, hball⟩
  have hV' : V ∈ 𝓝 c := by simpa using hV
  refine ⟨δ, η, hδ, hη, V, hV', ?_⟩
  intro t ht htclose x hx
  have htball : t ∈ Metric.ball T δ := by
    change dist t T < δ
    rw [Real.dist_eq]
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
    linarith
  have htU : t ∈ U := hball ⟨htball, ht⟩
  have htx : (t, x) ∈ U ×ˢ V := ⟨htU, hx⟩
  exact le_of_lt (hUV htx)

theorem exists_pos_time_of_pos_at_zero {X : Type*} [TopologicalSpace X] {T : ℝ}
    (hT : 0 < T) {u : ℝ → X → ℝ}
    (hu : ContinuousOn (fun p : ℝ × X => u p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.univ))
    {x : X} (hx : 0 < u 0 x) :
    ∃ t ∈ Set.Ioc 0 T, 0 < u t x := by
  let η : ℝ := u 0 x / 2
  have hη : 0 < η := by
    change 0 < u 0 x / 2
    linarith
  have hmap : Set.MapsTo (fun t : ℝ => (t, x)) (Set.Icc 0 T)
      (Set.Icc 0 T ×ˢ (Set.univ : Set X)) := by
    intro t ht
    exact ⟨ht, Set.mem_univ x⟩
  have hcurve : ContinuousOn (fun t : ℝ => u t x) (Set.Icc 0 T) := by
    rw [show (fun t : ℝ => u t x) =
        (fun p : ℝ × X => u p.1 p.2) ∘ fun t : ℝ => (t, x) by
      funext t
      rfl]
    exact hu.comp (continuous_id.prodMk continuous_const).continuousOn hmap
  have htarget : Set.Ioi η ∈ 𝓝 (u 0 x) :=
    Ioi_mem_nhds (by change u 0 x / 2 < u 0 x; linarith)
  have hpre : (fun t : ℝ => u t x) ⁻¹' Set.Ioi η ∈ 𝓝[Set.Icc 0 T] 0 :=
    (hcurve 0 ⟨le_rfl, hT.le⟩).preimage_mem_nhdsWithin htarget
  rcases Metric.mem_nhdsWithin_iff.mp hpre with ⟨ε, hε, hball⟩
  let t : ℝ := min (T / 2) (ε / 2)
  have ht : 0 < t := lt_min (half_pos hT) (half_pos hε)
  have htT : t ≤ T := (min_le_left _ _).trans (half_le_self hT.le)
  have htball : t ∈ Metric.ball (0 : ℝ) ε := by
    change dist t 0 < ε
    rw [Real.dist_eq, sub_zero]
    rw [abs_of_nonneg ht.le]
    exact (min_le_right _ _).trans_lt (half_lt_self hε)
  have hpos := hball ⟨htball, ⟨ht.le, htT⟩⟩
  exact ⟨t, ⟨ht, htT⟩, hη.trans hpos⟩

end DifferentialGeometry.Topology

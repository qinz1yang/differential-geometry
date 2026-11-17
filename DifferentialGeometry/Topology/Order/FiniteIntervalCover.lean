module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.UnitInterval
public import DifferentialGeometry.Topology.Order.IntervalContinuation

@[expose] public section

set_option autoImplicit false
open Set Metric

namespace DifferentialGeometry.Topology

theorem exists_finite_Icc_cover_avoiding {K U F : Set ℝ} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hF : F.Finite) :
    ∃ s : Finset (ℝ × ℝ), (∀ ab ∈ s, ab.1 < ab.2 ∧ Icc ab.1 ab.2 ⊆ U ∧ ab.1 ∉ F ∧ ab.2 ∉ F) ∧
      K ⊆ ⋃ ab ∈ s, Ioo ab.1 ab.2 := by
  have hloc : ∀ x ∈ K, ∃ ab : ℝ × ℝ, (ab.1 < ab.2 ∧ Icc ab.1 ab.2 ⊆ U ∧ ab.1 ∉ F ∧ ab.2 ∉ F) ∧
      x ∈ Ioo ab.1 ab.2 := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x (hKU hx)
    obtain ⟨a, ⟨ha1, ha2⟩, haF⟩ :=
      ((Ioo_infinite (by linarith : x - ε / 2 < x)).sdiff hF).nonempty
    obtain ⟨b, ⟨hb1, hb2⟩, hbF⟩ :=
      ((Ioo_infinite (by linarith : x < x + ε / 2)).sdiff hF).nonempty
    refine ⟨(a, b), ⟨by simp only; linarith, ?_, haF, hbF⟩, ⟨ha2, hb1⟩⟩
    intro y hy
    apply hball
    rw [mem_ball, Real.dist_eq, abs_lt]
    simp only at hy
    constructor <;> linarith [hy.1, hy.2]
  choose! p hp using hloc
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => Ioo (p x).1 (p x).2)
    (fun _ => isOpen_Ioo) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, (hp x hx).2⟩)
  classical
  refine ⟨t.image (fun x : K => p x), ?_, ?_⟩
  · intro ab hab
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hab
    exact (hp x x.2).1
  · intro y hy
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.mp (ht hy)
    exact mem_iUnion₂.mpr ⟨p x, Finset.mem_image_of_mem _ hxt, hyx⟩

theorem exists_finite_Icc_cover_of_length_le {T delta : ℝ} (hT : 0 < T) (hdelta : 0 < delta) :
    ∃ (n : ℕ) (c d : Fin (n + 1) → ℝ),
      (∀ i, 0 ≤ c i) ∧ (∀ i, d i ≤ T) ∧ (∀ i, c i ≤ d i) ∧
      (∀ i, d i - c i ≤ delta) ∧
      Set.Icc 0 T ⊆ ⋃ i : Fin (n + 1), Set.Icc (c i) (d i) := by
  let grid (i : ℕ) : ℝ := Set.Icc.addNSMul hT.le delta i
  have hgrid0 : grid 0 = 0 := Set.Icc.addNSMul_zero hT.le
  have hmono : Monotone grid := Set.Icc.monotone_addNSMul hT.le hdelta.le
  obtain ⟨n, hn⟩ := Set.Icc.addNSMul_eq_right hT.le hdelta
  have hgridN : grid (n + 1) = T := hn _ (Nat.le_succ n)
  let c (i : Fin (n + 1)) := grid i.val
  let d (i : Fin (n + 1)) := grid (i.val + 1)
  have hc0 (i : Fin (n + 1)) : 0 ≤ c i :=
    (Set.Icc.addNSMul hT.le delta i.val).property.1
  have hdT (i : Fin (n + 1)) : d i ≤ T :=
    (Set.Icc.addNSMul hT.le delta (i.val + 1)).property.2
  have hcd (i : Fin (n + 1)) : c i ≤ d i := hmono (Nat.le_succ i.val)
  have hlength (i : Fin (n + 1)) : d i - c i ≤ delta := by
    have h := Set.Icc.abs_sub_addNSMul_le hT.le hdelta.le
      (t := Set.Icc.addNSMul hT.le delta (i.val + 1)) i.val
      ⟨hmono (Nat.le_succ i.val), le_rfl⟩
    exact (le_abs_self (d i - c i)).trans h
  refine ⟨n, c, d, hc0, hdT, hcd, hlength, ?_⟩
  intro t ht
  have ht' : t ∈ Icc (grid 0) (grid (n + 1)) := by
    simpa only [hgrid0, hgridN] using ht
  obtain ⟨i, hi, hti⟩ :=
    (Set.mem_Icc_iff_exists_mem_Icc_adjacent hmono (Nat.succ_pos n)).mp ht'
  exact mem_iUnion.mpr ⟨⟨i, hi⟩, hti⟩

theorem exists_slim_base_interval_union {α β α' β' : ℝ} (hα : α' < α) (hβ : β < β')
    {F : Set ℝ} (hF : F.Finite) :
    ∃ I : Finset (ℝ × ℝ), (∀ ab ∈ I, ab.1 < ab.2) ∧
      IsCompact (⋃ ab ∈ I, Icc ab.1 ab.2) ∧ (⋃ ab ∈ I, Icc ab.1 ab.2) ⊆ Ioo α' β' ∧
      Icc α β ⊆ interior (⋃ ab ∈ I, Icc ab.1 ab.2) ∧
      Disjoint (frontier (⋃ ab ∈ I, Icc ab.1 ab.2)) F := by
  obtain ⟨I, hI, hcov⟩ :=
    DifferentialGeometry.Topology.exists_finite_Icc_cover_avoiding isCompact_Icc isOpen_Ioo
      (fun _ hx => ⟨hα.trans_le hx.1, hx.2.trans_lt hβ⟩) hF
  set K := ⋃ ab ∈ I, Icc ab.1 ab.2 with hK
  have hIooK : ∀ ab ∈ I, Ioo ab.1 ab.2 ⊆ interior K := fun ab hab =>
    interior_maximal ((Ioo_subset_Icc_self).trans (subset_biUnion_of_mem (u := fun ab : ℝ × ℝ =>
      Icc ab.1 ab.2) hab)) isOpen_Ioo
  refine ⟨I, fun ab hab => (hI ab hab).1, I.isCompact_biUnion fun _ _ => isCompact_Icc,
    iUnion₂_subset fun ab hab => (hI ab hab).2.1, fun x hx => ?_, ?_⟩
  · obtain ⟨ab, hab, hxab⟩ := mem_iUnion₂.mp (hcov hx)
    exact hIooK ab hab hxab
  · rw [Set.disjoint_left]
    intro x hx hxF
    have hclosed : IsClosed K := isClosed_biUnion_finset fun _ _ => isClosed_Icc
    have hxK : x ∈ K := hclosed.closure_subset hx.1
    obtain ⟨ab, hab, hxab⟩ := mem_iUnion₂.mp hxK
    rcases eq_or_lt_of_le hxab.1 with h1 | h1
    · exact (hI ab hab).2.2.1 (h1 ▸ hxF)
    rcases eq_or_lt_of_le hxab.2 with h2 | h2
    · exact (hI ab hab).2.2.2 (h2 ▸ hxF)
    exact hx.2 (hIooK ab hab ⟨h1, h2⟩)

end DifferentialGeometry.Topology

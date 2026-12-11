module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

def IsHomeomorphOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (s : Set X) (t : Set Y) : Prop :=
  ∃ e : s ≃ₜ t, ∀ x : s, (e x : Y) = f x

theorem sdiff_subset_endpoints_of_isConnected_of_closure_eq_of_isHomeomorphOn
    {E : Type*} [TopologicalSpace E]
    {J W : Set E} {θ : ℝ → E} (hθ : IsHomeomorphOn θ (Icc (0 : ℝ) 1) J)
    (hconn : IsConnected W) (hcl : closure W = J) : J \ W ⊆ {θ 0, θ 1} := by
  classical
  obtain ⟨e, he⟩ := hθ
  set g : E → ℝ := fun y => if h : y ∈ J then (e.symm ⟨y, h⟩ : ℝ) else 0 with hg
  have hg_eq : ∀ (y : E) (hy : y ∈ J), g y = (e.symm ⟨y, hy⟩ : ℝ) := by
    intro y hy
    simp only [hg, dite_eq_left hy]
  have hsymm : ∀ (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hxJ : θ x ∈ J),
      e.symm ⟨θ x, hxJ⟩ = ⟨x, hx⟩ := by
    intro x hx hxJ
    have h1 : (⟨θ x, hxJ⟩ : J) = e ⟨x, hx⟩ := Subtype.ext (he ⟨x, hx⟩).symm
    rw [h1, e.symm_apply_apply]
  have hθ0J : θ 0 ∈ J := he ⟨0, ⟨le_rfl, zero_le_one⟩⟩ ▸ (e ⟨0, ⟨le_rfl, zero_le_one⟩⟩).2
  have hθ1J : θ 1 ∈ J := he ⟨1, ⟨zero_le_one, le_rfl⟩⟩ ▸ (e ⟨1, ⟨zero_le_one, le_rfl⟩⟩).2
  have hgmem : ∀ y ∈ J, g y ∈ Icc (0 : ℝ) 1 := by
    intro y hy
    rw [hg_eq y hy]
    exact (e.symm ⟨y, hy⟩).2
  have hg0 : g (θ 0) = 0 := by
    rw [hg_eq (θ 0) hθ0J, hsymm 0 ⟨le_rfl, zero_le_one⟩ hθ0J]
  have hg1 : g (θ 1) = 1 := by
    rw [hg_eq (θ 1) hθ1J, hsymm 1 ⟨zero_le_one, le_rfl⟩ hθ1J]
  have hginj : InjOn g J := by
    intro x hx y hy hxy
    rw [hg_eq x hx, hg_eq y hy] at hxy
    have h1 : e.symm ⟨x, hx⟩ = e.symm ⟨y, hy⟩ := Subtype.ext hxy
    exact congrArg Subtype.val (e.symm.injective h1)
  have hgcont : ContinuousOn g J := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : J.domRestrict g = fun y : J => (e.symm y : ℝ) := by
      funext y
      exact hg_eq y y.2
    rw [hfun]
    exact continuous_subtype_val.comp e.symm.continuous
  have hWJ : W ⊆ J := hcl ▸ subset_closure
  rintro z ⟨hzJ, hzW⟩
  by_contra hcon
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hcon
  obtain ⟨hz0, hz1⟩ := hcon
  have htz : g z ∈ Icc (0 : ℝ) 1 := hgmem z hzJ
  have ht0 : g z ≠ 0 := by
    intro h
    exact hz0 (hginj hzJ hθ0J (by rw [h, hg0]))
  have ht1 : g z ≠ 1 := by
    intro h
    exact hz1 (hginj hzJ hθ1J (by rw [h, hg1]))
  have hWne : ∀ x ∈ W, g x ≠ g z := by
    intro x hx hxz
    exact hzW (hginj (hWJ hx) hzJ hxz ▸ hx)
  have himg : IsConnected (g '' W) := hconn.image _ (hgcont.mono hWJ)
  have hdisj : Disjoint (Iio (g z)) (Ioi (g z)) :=
    Set.disjoint_left.mpr fun x hx hx' => absurd (lt_trans hx hx') (lt_irrefl x)
  have hcover : g '' W ⊆ Iio (g z) ∪ Ioi (g z) := by
    rintro _ ⟨x, hx, rfl⟩
    rcases lt_or_gt_of_ne (hWne x hx) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hbound_le (x : E) (hx : x ∈ J) (hside : ∀ y ∈ W, g y < g z) : g x ≤ g z := by
    have hmem : g x ∈ closure (g '' W) :=
      (hgcont x hx).mono hWJ |>.mem_closure_image (hcl ▸ hx)
    refine mem_Iic.mp (closure_minimal ?_ isClosed_Iic hmem)
    rintro _ ⟨y, hy, rfl⟩
    exact mem_Iic.mpr (le_of_lt (hside y hy))
  have hbound_ge (x : E) (hx : x ∈ J) (hside : ∀ y ∈ W, g z < g y) : g z ≤ g x := by
    have hmem : g x ∈ closure (g '' W) :=
      (hgcont x hx).mono hWJ |>.mem_closure_image (hcl ▸ hx)
    refine mem_Ici.mp (closure_minimal ?_ isClosed_Ici hmem)
    rintro _ ⟨y, hy, rfl⟩
    exact mem_Ici.mpr (le_of_lt (hside y hy))
  rcases himg.isPreconnected.subset_or_subset isOpen_Iio isOpen_Ioi hdisj hcover with hlt | hgt
  · have hle := hbound_le (θ 1) hθ1J (fun y hy => hlt ⟨y, hy, rfl⟩)
    rw [hg1] at hle
    exact ht1 (le_antisymm htz.2 hle)
  · have hge := hbound_ge (θ 0) hθ0J (fun y hy => hgt ⟨y, hy, rfl⟩)
    rw [hg0] at hge
    exact ht0 (le_antisymm hge htz.1)

end DifferentialGeometry.Topology

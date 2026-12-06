module

public import DifferentialGeometry.Topology.Manifold.ConnectedInterior
public import DifferentialGeometry.Topology.Morse.RegularLevel.Components

public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Morse

private theorem isOpen_superlevelComponents {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {g : X → ℝ} (hg : Continuous g) (hgpos : ∀ y, 0 < g y) (p : X) :
    IsClopen {q | ∃ t, 0 < t ∧ q ∈ connectedComponentIn {z | t ≤ g z} p} := by
  set W := {q | ∃ t, 0 < t ∧ q ∈ connectedComponentIn {z | t ≤ g z} p}
  have hN (q : X) : IsOpen (connectedComponentIn {z | g q / 2 < g z} q) ∧
      q ∈ connectedComponentIn {z | g q / 2 < g z} q := by
    refine ⟨(isOpen_lt continuous_const hg).connectedComponentIn, mem_connectedComponentIn ?_⟩
    change g q / 2 < g q
    linarith [hgpos q]
  have hstep (q z : X) (hz : z ∈ connectedComponentIn {z | g q / 2 < g z} q) (t : ℝ)
      (ht : 0 < t) (hzt : z ∈ connectedComponentIn {z | t ≤ g z} p) :
      ∃ s, 0 < s ∧ q ∈ connectedComponentIn {z | s ≤ g z} p ∧
        connectedComponentIn {z | g q / 2 < g z} q ⊆ connectedComponentIn {z | s ≤ g z} p := by
    set s := min t (g q / 2)
    have hs : 0 < s := lt_min ht (half_pos (hgpos q))
    have hsub : connectedComponentIn {z | g q / 2 < g z} q ⊆ {z | s ≤ g z} := fun y hy =>
      show s ≤ g y from (min_le_right _ _).trans
        (show y ∈ {z | g q / 2 < g z} from connectedComponentIn_subset _ _ hy).le
    have hzs : z ∈ connectedComponentIn {z | s ≤ g z} p :=
      connectedComponentIn_mono p (F := {z | t ≤ g z}) (G := {z | s ≤ g z})
        (fun y (hy : t ≤ g y) => show s ≤ g y from (min_le_left _ _).trans hy) hzt
    have hNs : connectedComponentIn {z | g q / 2 < g z} q ⊆ connectedComponentIn {z | s ≤ g z} z :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn hz hsub
    rw [← connectedComponentIn_eq hzs] at hNs
    exact ⟨s, hs, hNs (hN q).2, hNs⟩
  refine ⟨isOpen_compl_iff.mp ?_, ?_⟩
  · refine isOpen_iff_forall_mem_open.mpr fun q hq => ⟨_, ?_, (hN q).1, (hN q).2⟩
    rintro z hz ⟨t, ht, hzt⟩
    obtain ⟨s, hs, hqs, -⟩ := hstep q z hz t ht hzt
    exact hq ⟨s, hs, hqs⟩
  · refine isOpen_iff_forall_mem_open.mpr fun q hq => ⟨_, ?_, (hN q).1, (hN q).2⟩
    obtain ⟨t, ht, hqt⟩ := hq
    obtain ⟨s, hs, -, hsub⟩ := hstep q q (hN q).2 t ht hqt
    exact fun z hz => ⟨s, hs, hsub hz⟩

theorem isConnected_superlevel_of_boundaryDefining
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    {r : M → ℝ} (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hnonneg : ∀ x, 0 ≤ r x) (hzero : ∀ x, r x = 0 ↔ I.IsBoundaryPoint x)
    {a : ℝ} (ha : 0 < a)
    (hreg : ∀ x, 0 < r x → r x ≤ a → mfderiv I 𝓘(ℝ, ℝ) r x ≠ 0)
    (hex : ∃ x, a < r x) :
    IsConnected {x | a ≤ r x} := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞ (by simp) (M := M)
  let _ : ChartedSpace E U := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  have _ : IsManifold 𝓘(ℝ, E) ∞ U :=
    DifferentialGeometry.Manifold.interiorIsManifold I ∞
  have : LocallyConnectedSpace U := ChartedSpace.locallyConnectedSpace E U
  have : LocallyCompactSpace U := ChartedSpace.locallyCompactSpace E U
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp
    (DifferentialGeometry.Topology.Manifold.isPreconnected_manifold_interior (I := I))
  let g : U → ℝ := fun y => r y
  have hgold : ContMDiff I 𝓘(ℝ, ℝ) ∞ g := hr.comp contMDiff_subtype_val
  have hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g :=
    hr.comp (DifferentialGeometry.Manifold.contMDiff_intrinsicInterior_val I ∞ (by simp))
  have hgpos (y : U) : 0 < g y := by
    apply lt_of_le_of_ne (hnonneg y)
    intro hzero_y
    have hb : I.IsBoundaryPoint y := (hzero y).mp hzero_y.symm
    exact ((I.isBoundaryPoint_iff_not_isInteriorPoint y).mp hb) y.2
  have hgreg (y : U) (hy : g y ≤ a) : ¬ IsCriticalPointAt 𝓘(ℝ, E) g y := by
    intro hcrit
    have ho : (show E →L[ℝ] ℝ from
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g y) =
        (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ, ℝ) g y) :=
      DifferentialGeometry.Manifold.mfderiv_interiorAtlas I hgold y
    have hu := DifferentialGeometry.Manifold.mfderiv_openRestriction I hr y y.2
    exact hreg y (hgpos y) hy (hu.symm.trans (ho.symm.trans hcrit))
  have himage : {x : M | a ≤ r x} = Subtype.val '' {y : U | a ≤ g y} := by
    ext x
    constructor
    · intro hx
      have hxint : I.IsInteriorPoint x := by
        by_contra hb
        have hxb : I.IsBoundaryPoint x := (I.isBoundaryPoint_iff_not_isInteriorPoint x).mpr hb
        have hx0 : r x = 0 := (hzero x).mpr hxb
        have hx' : a ≤ r x := hx
        rw [hx0] at hx'
        linarith
      exact ⟨⟨x, hxint⟩, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
  constructor
  · obtain ⟨x, hx⟩ := hex
    have hxint : I.IsInteriorPoint x := by
      by_contra hb
      have hxb : I.IsBoundaryPoint x := (I.isBoundaryPoint_iff_not_isInteriorPoint x).mpr hb
      have hx0 : r x = 0 := (hzero x).mpr hxb
      have hx' : a ≤ r x := le_of_lt hx
      rw [hx0] at hx'
      linarith
    exact ⟨x, le_of_lt hx⟩
  · rw [himage]
    refine IsPreconnected.image ?_ _ continuous_subtype_val.continuousOn
    rcases eq_empty_or_nonempty {y : U | a ≤ g y} with he | ⟨p, hp⟩
    · rw [he]
      exact isPreconnected_empty
    have hW := (isOpen_superlevelComponents hg.continuous hgpos p).eq_univ
      ⟨p, a, ha, mem_connectedComponentIn hp⟩
    have hsub : {y : U | a ≤ g y} ⊆ connectedComponentIn {y : U | a ≤ g y} p := by
      intro q hq
      obtain ⟨t, ht, hqt⟩ : ∃ t, 0 < t ∧ q ∈ connectedComponentIn {z | t ≤ g z} p := by
        have h := hW ▸ mem_univ q
        exact h
      set s := min t a
      have hs : 0 < s := lt_min ht ha
      have hqs : q ∈ connectedComponentIn {z | s ≤ g z} p :=
        connectedComponentIn_mono p (F := {z | t ≤ g z}) (G := {z | s ≤ g z})
          (fun y (hy : t ≤ g y) => show s ≤ g y from (min_le_left _ _).trans hy) hqt
      have hcompact : IsCompact (g ⁻¹' Icc s a) := by
        refine Subtype.isCompact_iff.mpr ?_
        have heq : Subtype.val '' (g ⁻¹' Icc s a) = r ⁻¹' Icc s a := by
          ext x
          constructor
          · rintro ⟨y, hy, rfl⟩
            exact hy
          · intro hx
            have hxint : I.IsInteriorPoint x := by
              by_contra hb
              have hxb : I.IsBoundaryPoint x := (I.isBoundaryPoint_iff_not_isInteriorPoint x).mpr hb
              have hx0 : r x = 0 := (hzero x).mpr hxb
              linarith [hx.1]
            exact ⟨⟨x, hxint⟩, hx, rfl⟩
        rw [heq]
        exact (isClosed_Icc.preimage hr.continuous).isCompact
      have h := connectedComponentIn_superlevel_inter_eq_of_no_critical_values hg (min_le_right t a)
        hcompact (fun y hy => hgreg y hy.2) hp
      rw [← h]
      exact ⟨hqs, hq⟩
    rw [subset_antisymm hsub (connectedComponentIn_subset _ _)]
    exact isPreconnected_connectedComponentIn

end DifferentialGeometry.Topology.Morse

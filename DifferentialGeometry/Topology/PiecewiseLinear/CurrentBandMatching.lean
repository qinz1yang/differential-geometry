module

public import DifferentialGeometry.Topology.PiecewiseLinear.AlternatingPathMatchings
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleArcTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.LateralBandReversal
public import DifferentialGeometry.Topology.PiecewiseLinear.OrderedBandAlternation
public import DifferentialGeometry.Topology.PiecewiseLinear.OrderedBandSideParity
public import DifferentialGeometry.Topology.PiecewiseLinear.AnnularBandSide

@[expose] public section

section
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.opposite_lateral_band_sides_of_chart_crossing
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {X S Y B : Set M}
    (hX : IsPLCellOn 3 X S) (hY : IsPLCellOn 3 Y B)
    {f g : (Fin 3 → ℝ) × ℝ → M}
    (hf : ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfi : InjOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hgi : InjOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) {J L : Set M}
    (hann : IsAnnulusOn (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∪
      g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) J L)
    (hB : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∪
      g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ B)
    (hfends : f '' (stdSimplexBoundary 2 ×ˢ {0}) ∪
      f '' (stdSimplexBoundary 2 ×ˢ {1}) ⊆ S)
    (hgends : g '' (stdSimplexBoundary 2 ×ˢ {0}) ∪
      g '' (stdSimplexBoundary 2 ×ˢ {1}) ⊆ S)
    (hfempty : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) S)
    (hgempty : Disjoint (g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) S)
    {x : M} (hxS : x ∈ S)
    (hx : x ∈ f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∪
      g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) (hxend : x ∉ J ∪ L)
    (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) (hxc : x ∈ c.source)
    (hcross : HasPLCrossingAt (c '' (B ∩ c.source)) (c '' (S ∩ c.source)) (c x)) :
    (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ interior X ∧
      g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ Xᶜ) ∨
    (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ Xᶜ ∧
      g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ interior X) := by
  obtain ⟨hchart⟩ := hY.nonempty_chartedSpace_boundary
  let _ := hchart
  have hball (N : Set M) (hN : N ∈ 𝓝 x) :=
    exists_ball_chart_of_mem_nhdsWithin_surface (hB hx) self_mem_nhdsWithin hN
  have hreg : closure (interior X) = X := by
    rw [← hX.sdiff_boundary_eq_interior]
    exact hX.closure_sdiff_boundary
  have hcross' : HasPLCrossingAt (c '' (B ∩ c.source))
      (c '' (frontier X ∩ c.source)) (c x) := hX.boundary_eq_frontier ▸ hcross
  have hxF : x ∈ frontier X := hX.boundary_eq_frontier ▸ hxS
  have hxreg : x ∈ closure (interior X) := by
    rw [hreg]
    exact hX.boundary_subset hxS
  obtain ⟨V₀, -, -, -, hin⟩ := exists_connected_inside_slice_of_chart_crossing
    hX.isCompact.isClosed hxreg c hxc hcross' hball
  obtain ⟨V₁, -, -, -, hout⟩ := exists_connected_outside_slice_of_chart_crossing
    hX.isCompact.isClosed hreg c hxc hcross' hxF hball
  obtain ⟨V, hV, hcover⟩ := exists_neighborhood_lateral_pair_cover hfi hgi hann hB
    hfends hgends hx hxend
  have hconn := (isConnected_stdSimplexBoundary 0).prod
    (isConnected_Ioo (zero_lt_one : (0 : ℝ) < 1))
  rw [hX.boundary_eq_frontier] at hfempty hgempty hcover
  exact opposite_sides_of_local_two_set_cover hX.isCompact.isClosed
    (hconn.image f (hf.mono (prod_mono_right Ioo_subset_Icc_self))).isPreconnected
    (hconn.image g (hg.mono (prod_mono_right Ioo_subset_Icc_self))).isPreconnected
    hfempty hgempty (closure_mono inter_subset_left hin)
    (closure_mono inter_subset_left hout) hV hcover

theorem IsPLCellOn.opposite_ordered_band_sides_of_chart_crossings
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [Preorder ι]
    {X S Y B : Set M} (hX : IsPLCellOn 3 X S) (hY : IsPLCellOn 3 Y B)
    {J D₀ D₁ : ι → Set M}
    (hcap : ∀ r, IsPLCellOn 2 (D₀ r) (J r) ∧ IsPLCellOn 2 (D₁ r) (J r) ∧
      D₀ r ∪ D₁ r = B ∧ D₀ r ∩ D₁ r = J r)
    (hmono : Monotone D₀) (hanti : Antitone D₁)
    (hdis : ∀ r s, r < s → Disjoint (D₀ r) (D₁ s))
    (hJ : ∀ r, J r ⊆ S) (hJdis : Pairwise fun i j => Disjoint (J i) (J j))
    {i j k : ι} (hij : i < j) (hjk : j < k)
    {f g : (Fin 3 → ℝ) × ℝ → M}
    (hf : ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfi : InjOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hgi : InjOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (himagef : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) = D₁ i ∩ D₀ j)
    (himageg : g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) = D₁ j ∩ D₀ k)
    (hfzero : f '' (stdSimplexBoundary 2 ×ˢ {0}) = J i)
    (hfone : f '' (stdSimplexBoundary 2 ×ˢ {1}) = J j)
    (hgzero : g '' (stdSimplexBoundary 2 ×ˢ {0}) = J j)
    (hgone : g '' (stdSimplexBoundary 2 ×ˢ {1}) = J k)
    (hfempty : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) S)
    (hgempty : Disjoint (g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) S)
    (hcross : ∀ x ∈ J j, ∃ c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
      x ∈ c.source ∧
        HasPLCrossingAt (c '' (B ∩ c.source)) (c '' (S ∩ c.source)) (c x)) :
    (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ interior X ∧
      g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ Xᶜ) ∨
    (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ Xᶜ ∧
      g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ interior X) := by
  have hann : IsAnnulusOn (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∪
      g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) (J i) (J k) := by
    rw [himagef, himageg]
    exact hY.isAnnulusOn_union_of_ordered_caps hcap hmono hanti hdis hij hjk
  have hB : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∪
      g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ B := by
    rw [himagef, himageg]
    exact union_subset (inter_subset_left.trans (subset_union_right.trans (hcap i).2.2.1.subset))
      (inter_subset_left.trans (subset_union_right.trans (hcap j).2.2.1.subset))
  obtain ⟨x, hx⟩ : (J j).Nonempty := hfone ▸
    ((isConnected_stdSimplexBoundary 0).nonempty.prod (singleton_nonempty (1 : ℝ))).image f
  have hxf : x ∈ f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) :=
    image_mono (prod_mono_right (by simp)) (hfone.symm ▸ hx)
  have hxend : x ∉ J i ∪ J k := by
    rintro (hxi | hxk)
    · exact disjoint_left.mp (hJdis hij.ne') hx hxi
    · exact disjoint_left.mp (hJdis hjk.ne) hx hxk
  obtain ⟨c, hxc, hcross⟩ := hcross x hx
  apply hX.opposite_lateral_band_sides_of_chart_crossing hY hf hfi hg hgi hann hB
    (by rw [hfzero, hfone]; exact union_subset (hJ i) (hJ j))
    (by rw [hgzero, hgone]; exact union_subset (hJ j) (hJ k))
    hfempty hgempty (hJ j hx) (Or.inl hxf) hxend c hxc hcross

end DifferentialGeometry.Topology.PiecewiseLinear
end

section
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.current_band_sides_eq_of_parity
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
    {X S Y B : Set M} (hX : IsPLCellOn 3 X S) (hY : IsPLCellOn 3 Y B)
    {J D₀ D₁ : Fin n → Set M}
    (hcap : ∀ r, IsPLCellOn 2 (D₀ r) (J r) ∧ IsPLCellOn 2 (D₁ r) (J r) ∧
      D₀ r ∪ D₁ r = B ∧ D₀ r ∩ D₁ r = J r)
    (hmono : Monotone D₀) (hanti : Antitone D₁)
    (hdis : ∀ r s, r < s → Disjoint (D₀ r) (D₁ s))
    (hJ : ∀ r, J r ⊆ S) (hJdis : Pairwise fun i j => Disjoint (J i) (J j))
    (hcross : ∀ r, ∀ x ∈ J r,
      ∃ c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), x ∈ c.source ∧
        HasPLCrossingAt (c '' (B ∩ c.source)) (c '' (S ∩ c.source)) (c x))
    {f : ℕ → (Fin 3 → ℝ) × ℝ → M}
    (hbands : ∀ r (hr : r + 1 < n),
      ContinuousOn (f r) (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∧
      InjOn (f r) (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∧
      f r '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) =
        D₁ ⟨r, by omega⟩ ∩ D₀ ⟨r + 1, hr⟩ ∧
      f r '' (stdSimplexBoundary 2 ×ˢ {0}) = J ⟨r, by omega⟩ ∧
      f r '' (stdSimplexBoundary 2 ×ˢ {1}) = J ⟨r + 1, hr⟩ ∧
      Disjoint (f r '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) S)
    {i j : ℕ} (hi : i + 1 < n) (hj : j + 1 < n) (hpar : i % 2 = j % 2) :
    (f i '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ interior X ∧
      f j '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ interior X) ∨
    (f i '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ Xᶜ ∧
      f j '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ Xᶜ) := by
  apply Set.same_side_of_local_alternation (n := n - 1)
    (disjoint_compl_right.mono_left interior_subset) ?_ ?_ ?_ (by omega) (by omega) hpar
  · intro r _
    exact ((isConnected_stdSimplexBoundary 0).nonempty.prod
      (nonempty_Ioo.mpr (zero_lt_one : (0 : ℝ) < 1))).image (f r)
  · intro r hr
    obtain ⟨hf, -, -, -, -, hempty⟩ := hbands r (by omega)
    exact lateral_open_subset_one_side hX.isCompact.isClosed hf
      (hX.boundary_eq_frontier ▸ hempty)
  · intro r hr
    obtain ⟨hf, hfi, himagef, hfzero, hfone, hfempty⟩ := hbands r (by omega)
    obtain ⟨hg, hgi, himageg, hgzero, hgone, hgempty⟩ := hbands (r + 1) (by omega)
    exact hX.opposite_ordered_band_sides_of_chart_crossings hY hcap hmono hanti hdis hJ hJdis
      (i := ⟨r, by omega⟩) (j := ⟨r + 1, by omega⟩) (k := ⟨r + 1 + 1, by omega⟩)
      (by exact_mod_cast Nat.lt_succ_self r) (by exact_mod_cast Nat.lt_succ_self (r + 1))
      hf hfi hg hgi himagef himageg hfzero hfone hgzero hgone hfempty hgempty (hcross _)

end DifferentialGeometry.Topology.PiecewiseLinear
end

section
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.lateral_band_subset_of_same_side_of_chart_crossings
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {X S Y B : Set M}
    (hX : IsPLCellOn 3 X S) (hY : IsPLCellOn 3 Y B)
    (hcross : ∀ x ∈ S ∩ B, ∃ c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
      x ∈ c.source ∧
        HasPLCrossingAt (c '' (B ∩ c.source)) (c '' (S ∩ c.source)) (c x))
    {C D F : Set M} (hC : closure (interior C) = C) (hD : IsClosed D)
    (hfront : frontier C = D ∪ F) (hfirst : S ∩ C = F)
    {f : (Fin 3 → ℝ) × ℝ → M}
    (hf : ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfB : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ B)
    (hempty : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) S)
    (hdis : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) D)
    (hside : (C ⊆ X ∧ f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ interior X) ∨
      (C ∩ X ⊆ S ∧ f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ Xᶜ))
    (hmeet : (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∩ F).Nonempty) :
    f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ C ∧
      S ∩ f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ F := by
  obtain ⟨x, hxf, hxF⟩ := hmeet
  have hxfirst : x ∈ S ∩ C := hfirst.symm ▸ hxF
  have hxD : x ∉ D := fun hxD => disjoint_left.mp hdis hxf hxD
  obtain ⟨hchart⟩ := hY.nonempty_chartedSpace_boundary
  let _ := hchart
  have hball (N : Set M) (hN : N ∈ 𝓝 x) :=
    exists_ball_chart_of_mem_nhdsWithin_surface (hfB hxf) self_mem_nhdsWithin hN
  obtain ⟨c, hxc, hcross⟩ := hcross x ⟨hxfirst.1, hfB hxf⟩
  have hcross' : HasPLCrossingAt (c '' (B ∩ c.source))
      (c '' (frontier X ∩ c.source)) (c x) := hX.boundary_eq_frontier ▸ hcross
  have hreg : closure (interior X) = X := by
    rw [← hX.sdiff_boundary_eq_interior]
    exact hX.closure_sdiff_boundary
  obtain ⟨V, hV, hxV, hVD, hin, hout⟩ := exists_connected_ambient_sides_of_chart_crossing
    hX.isCompact.isClosed (hreg.symm ▸ hX.boundary_subset hxfirst.1)
    c hxc hcross' hball (hD.isOpen_compl.mem_nhds hxD)
  have hFsub : F ⊆ S := fun _ hy => (hfirst.symm ▸ hy).1
  have hlocal : V ∩ frontier C ⊆ frontier X := by
    rintro y ⟨hyV, hyC⟩
    rw [hfront] at hyC
    rcases hyC with hyD | hyF
    · exact False.elim (hVD hyV hyD)
    · exact hX.boundary_eq_frontier ▸ hFsub hyF
  have havoid : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) (frontier C) := by
    rw [hfront]
    exact disjoint_union_right.mpr
      ⟨hdis.mono_left (image_mono (prod_mono_right Ioo_subset_Icc_self)),
        hempty.mono_right hFsub⟩
  have hsub : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ C := by
    apply image_lateral_subset_of_same_side hf (hC ▸ isClosed_closure) hreg
      (hC.symm ▸ hxfirst.2) hxf (hV.mem_nhds hxV) hin hout hlocal havoid
    rcases hside with hside | ⟨hCX, hfX⟩
    · exact Or.inl hside
    · exact Or.inr ⟨fun y hy => hX.boundary_eq_frontier ▸ hCX hy, hfX⟩
  exact ⟨hsub, fun _ hy => hfirst ▸ ⟨hy.1, hsub hy.2⟩⟩

theorem IsPLCellOn.not_interleaved_of_current_matching_bands
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [Preorder ι]
    {X S Y B : Set M} (hX : IsPLCellOn 3 X S) (hY : IsPLCellOn 3 Y B)
    (hcross : ∀ x ∈ S ∩ B, ∃ c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
      x ∈ c.source ∧
        HasPLCrossingAt (c '' (B ∩ c.source)) (c '' (S ∩ c.source)) (c x))
    {J : ι → Set M} (hJ : ∀ r, J r ⊆ S)
    (hJdis : Pairwise fun i j => Disjoint (J i) (J j)) {i j k l : ι}
    {f g : (Fin 3 → ℝ) × ℝ → M}
    (hf : ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfi : InjOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hgi : InjOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfB : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ B)
    (hgB : g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ B)
    (hfzero : f '' (stdSimplexBoundary 2 ×ˢ {0}) = J k)
    (hfone : f '' (stdSimplexBoundary 2 ×ˢ {1}) = J l)
    (hgzero : g '' (stdSimplexBoundary 2 ×ˢ {0}) = J i)
    (hgone : g '' (stdSimplexBoundary 2 ×ˢ {1}) = J j)
    (hfempty : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) S)
    (hgempty : Disjoint (g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) S)
    {C F : Set M} (hC : closure (interior C) = C)
    (hfront : frontier C = g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∪ F)
    (hfirst : S ∩ C = F) (hCside : C ⊆ X ∨ C ∩ X ⊆ S)
    (hinterval : ∀ r, J r ⊆ F ↔ i ≤ r ∧ r ≤ j)
    (hbands : (g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ interior X ∧
      f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ interior X) ∨
      (g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ Xᶜ ∧
        f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ Xᶜ)) :
    ¬ (i < k ∧ k < j ∧ j < l) := by
  rintro ⟨hik, hkj, hjl⟩
  have hendsF : f '' (stdSimplexBoundary 2 ×ˢ {0}) ∪
      f '' (stdSimplexBoundary 2 ×ˢ {1}) ⊆ S := by
    rw [hfzero, hfone]
    exact union_subset (hJ k) (hJ l)
  have hendsG : g '' (stdSimplexBoundary 2 ×ˢ {0}) ∪
      g '' (stdSimplexBoundary 2 ×ˢ {1}) ⊆ S := by
    rw [hgzero, hgone]
    exact union_subset (hJ i) (hJ j)
  have hendsDis : Disjoint (g '' (stdSimplexBoundary 2 ×ˢ {0}) ∪
      g '' (stdSimplexBoundary 2 ×ˢ {1}))
      (f '' (stdSimplexBoundary 2 ×ˢ {0}) ∪ f '' (stdSimplexBoundary 2 ×ˢ {1})) := by
    rw [hgzero, hgone, hfzero, hfone, disjoint_union_left, disjoint_union_right,
      disjoint_union_right]
    exact ⟨⟨hJdis hik.ne, hJdis ((hik.trans hkj).trans hjl).ne⟩,
      ⟨hJdis hkj.ne', hJdis hjl.ne⟩⟩
  have hdis := hY.disjoint_lateral_bands_of_disjoint_ends hg hgi hf hfi hgB hfB
    hendsG hendsF hgempty hfempty hendsDis
  have hDclosed : IsClosed (g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) :=
    (isAnnulusOn_stdSimplex_lateral.isCompact.image_of_continuousOn hg).isClosed
  have hODC : g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ C := by
    intro x hx
    apply (hC ▸ isClosed_closure).frontier_subset
    rw [hfront]
    exact Or.inl (image_mono (prod_mono_right Ioo_subset_Icc_self) hx)
  have hOD := ((isConnected_stdSimplexBoundary 0).nonempty.prod
    (nonempty_Ioo.mpr (zero_lt_one : (0 : ℝ) < 1))).image g
  have hside := same_side_of_nonempty_subset
    (hCside.imp id (fun h => h.trans hX.boundary_eq_frontier.subset)) hOD hODC hbands
  have hside' : (C ⊆ X ∧ f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ interior X) ∨
      (C ∩ X ⊆ S ∧ f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ Xᶜ) :=
    hside.imp id (fun h => ⟨h.1.trans hX.boundary_eq_frontier.symm.subset, h.2⟩)
  obtain ⟨x, hx⟩ : (J k).Nonempty := hfzero ▸
    ((isConnected_stdSimplexBoundary 0).nonempty.prod (singleton_nonempty (0 : ℝ))).image f
  have hxf : x ∈ f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) :=
    image_mono (prod_mono_right (by simp)) (hfzero.symm ▸ hx)
  have hsub := (hX.lateral_band_subset_of_same_side_of_chart_crossings hY hcross hC
    hDclosed hfront hfirst hf hfB hfempty hdis.symm hside'
      ⟨x, hxf, (hinterval k).mpr ⟨hik.le, hkj.le⟩ hx⟩).2
  have hLF : J l ⊆ F := by
    intro y hy
    exact hsub ⟨hJ l hy, image_mono (prod_mono_right (by simp)) (hfone.symm ▸ hy)⟩
  exact hjl.not_ge ((hinterval l).mp hLF).2

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem exists_ordered_lateral_ends {M ι : Type*} [TopologicalSpace M] [LinearOrder ι]
    {f : (Fin 3 → ℝ) × ℝ → M} {J : ι → Set M} {i j : ι}
    (hf : ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfi : InjOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hzero : f '' (stdSimplexBoundary 2 ×ˢ {0}) = J i)
    (hone : f '' (stdSimplexBoundary 2 ×ˢ {1}) = J j) :
    ∃ f' : (Fin 3 → ℝ) × ℝ → M,
      ContinuousOn f' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∧
      InjOn f' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∧
      f' '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) =
        f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∧
      f' '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) =
        f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ∧
      f' '' (stdSimplexBoundary 2 ×ˢ {0}) = J (min i j) ∧
      f' '' (stdSimplexBoundary 2 ×ˢ {1}) = J (max i j) := by
  rcases le_total i j with hij | hji
  · exact ⟨f, hf, hfi, rfl, rfl, by simpa only [min_eq_left hij] using hzero,
      by simpa only [max_eq_right hij] using hone⟩
  · obtain ⟨f', hf', hfi', hfc, hfo, hfz, hfon⟩ := exists_lateral_band_reversal hf hfi
    exact ⟨f', hf', hfi', hfc, hfo,
      by simpa only [min_eq_right hji] using hfz.trans hone,
      by simpa only [max_eq_left hji] using hfon.trans hzero⟩

theorem IsPLCellOn.not_interleaved_of_sorted_current_bands
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [LinearOrder ι]
    {X S Y B : Set M} (hX : IsPLCellOn 3 X S) (hY : IsPLCellOn 3 Y B)
    (hcross : ∀ x ∈ S ∩ B, ∃ c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
      x ∈ c.source ∧
        HasPLCrossingAt (c '' (B ∩ c.source)) (c '' (S ∩ c.source)) (c x))
    {J : ι → Set M} (hJ : ∀ r, J r ⊆ S)
    (hJdis : Pairwise fun i j => Disjoint (J i) (J j)) {i j k l : ι}
    {f g : (Fin 3 → ℝ) × ℝ → M}
    (hf : ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfi : InjOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hgi : InjOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfB : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ B)
    (hgB : g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ B)
    (hfzero : f '' (stdSimplexBoundary 2 ×ˢ {0}) = J k)
    (hfone : f '' (stdSimplexBoundary 2 ×ˢ {1}) = J l)
    (hgzero : g '' (stdSimplexBoundary 2 ×ˢ {0}) = J i)
    (hgone : g '' (stdSimplexBoundary 2 ×ˢ {1}) = J j)
    (hfempty : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) S)
    (hgempty : Disjoint (g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) S)
    {C F : Set M} (hC : closure (interior C) = C)
    (hfront : frontier C = g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∪ F)
    (hfirst : S ∩ C = F) (hCside : C ⊆ X ∨ C ∩ X ⊆ S)
    (hinterval : ∀ r, J r ⊆ F ↔ min i j ≤ r ∧ r ≤ max i j)
    (hbands : (g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ interior X ∧
      f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ interior X) ∨
      (g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ Xᶜ ∧
        f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ Xᶜ)) :
    ¬ (min i j < min k l ∧ min k l < max i j ∧ max i j < max k l) := by
  obtain ⟨f', hf', hfi', hfc, hfo, hfz, hfon⟩ := exists_ordered_lateral_ends hf hfi hfzero hfone
  obtain ⟨g', hg', hgi', hgc, hgo, hgz, hgon⟩ := exists_ordered_lateral_ends hg hgi hgzero hgone
  exact hX.not_interleaved_of_current_matching_bands hY hcross hJ hJdis hf' hfi' hg' hgi'
    (hfc.subset.trans hfB) (hgc.subset.trans hgB) hfz hfon hgz hgon
    (by rwa [hfo]) (by rwa [hgo]) hC (by rwa [hgc]) hfirst hCside hinterval
    (by rwa [hgo, hfo])

theorem IsPLCellOn.exists_common_adjacent_pair_of_current_bands
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} (hn : 1 < n)
    {X S Y B : Set M} (hX : IsPLCellOn 3 X S) (hY : IsPLCellOn 3 Y B)
    (hcross : ∀ x ∈ S ∩ B, ∃ c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
      x ∈ c.source ∧
        HasPLCrossingAt (c '' (B ∩ c.source)) (c '' (S ∩ c.source)) (c x))
    {J D₀ D₁ : Fin n → Set M} (p : Fin n ≃ Fin n)
    (hJ : ∀ r, J r ⊆ S) (hJdis : Pairwise fun i j => Disjoint (J i) (J j))
    (hcap : ∀ r, IsPLCellOn 2 (D₀ r) (J (p r)) ∧
      IsPLCellOn 2 (D₁ r) (J (p r)) ∧ D₀ r ∪ D₁ r = B ∧ D₀ r ∩ D₁ r = J (p r))
    (hmono : Monotone D₀) (hanti : Antitone D₁)
    (hdis : ∀ r s, r < s → Disjoint (D₀ r) (D₁ s))
    {f : ℕ → (Fin 3 → ℝ) × ℝ → M}
    (hbands : ∀ r (hr : r + 1 < n),
      ContinuousOn (f r) (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∧
      InjOn (f r) (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∧
      f r '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) =
        D₁ ⟨r, by omega⟩ ∩ D₀ ⟨r + 1, hr⟩ ∧
      f r '' (stdSimplexBoundary 2 ×ˢ {0}) = J (p ⟨r, by omega⟩) ∧
      f r '' (stdSimplexBoundary 2 ×ˢ {1}) = J (p ⟨r + 1, hr⟩) ∧
      Disjoint (f r '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) S)
    (hregions : ∀ r (hr : r + 1 < n), ∃ C F : Set M,
      closure (interior C) = C ∧
      frontier C = f r '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∪ F ∧
      S ∩ C = F ∧ (C ⊆ X ∨ C ∩ X ⊆ S) ∧
      ∀ t, J t ⊆ F ↔ min (p ⟨r, by omega⟩) (p ⟨r + 1, hr⟩) ≤ t ∧
        t ≤ max (p ⟨r, by omega⟩) (p ⟨r + 1, hr⟩)) :
    ∃ i j : Fin n, i.val + 1 = j.val ∧
      ((p i).val + 1 = (p j).val ∨ (p j).val + 1 = (p i).val) := by
  apply Fin.exists_common_adjacent_pair_of_same_parity_noninterleaving hn p
  intro i j k l hij hkl hpar
  have hi : i.val + 1 < n := hij ▸ j.isLt
  have hk : k.val + 1 < n := hkl ▸ l.isLt
  obtain ⟨hfi, hfii, himagei, hfzi, hfoni, hemptyi⟩ := hbands i.val hi
  obtain ⟨hfk, hfik, himagek, hfzk, hfonk, hemptyk⟩ := hbands k.val hk
  have hji : (⟨i.val + 1, hi⟩ : Fin n) = j := Fin.ext hij
  have hlk : (⟨k.val + 1, hk⟩ : Fin n) = l := Fin.ext hkl
  obtain ⟨C, F, hC, hfront, hfirst, hside, hint⟩ := hregions i.val hi
  have hB (r : Fin n) (hr : r.val + 1 < n) :
      f r.val '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ B := by
    rw [(hbands r.val hr).2.2.1]
    exact inter_subset_left.trans ((hcap r).2.2.1 ▸ subset_union_right)
  have hsame := hX.current_band_sides_eq_of_parity hY hcap hmono hanti hdis
    (fun r => hJ (p r)) (fun r s hrs => hJdis (p.injective.ne hrs))
    (fun r x hx => hcross x ⟨hJ (p r) hx,
      ((hcap r).2.2.1 ▸ subset_union_left) ((hcap r).2.2.2.superset hx).1⟩)
    hbands hi hk hpar
  simp only [Fin.eta, hji] at hfoni hint
  simp only [hlk] at hfonk
  exact hX.not_interleaved_of_sorted_current_bands hY hcross hJ hJdis
    hfk hfik hfi hfii (hB k hk) (hB i hi) hfzk hfonk hfzi hfoni
    hemptyk hemptyi hC hfront hfirst hside hint hsame

end DifferentialGeometry.Topology.PiecewiseLinear

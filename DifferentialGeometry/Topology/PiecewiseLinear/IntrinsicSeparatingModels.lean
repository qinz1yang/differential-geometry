module

public import DifferentialGeometry.Topology.PiecewiseLinear.CurveCrossingCellInterior
public import DifferentialGeometry.Topology.PiecewiseLinear.PLModelIntersection
public import DifferentialGeometry.Topology.Maps.CompactEmbedding
public import DifferentialGeometry.Topology.PiecewiseLinear.DiskCrosscutPair
public import DifferentialGeometry.Topology.PiecewiseLinear.InnermostBoundaryDisk

@[expose] public section

section ModelCurveCrossingDiskInterior

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
  {P : Set E3} {u : E3 → M}

theorem IsPLHomeomorphInto.closure_image_of_isCompact
    (hu : IsPLHomeomorphInto 3 u P) (hP : IsCompact P) {A : Set E3} (hAP : A ⊆ P) :
    closure (u '' A) = u '' closure A := by
  have hcl : closure A ⊆ P := closure_minimal hAP hP.isClosed
  have hclosed : IsClosed (u '' closure A) :=
    ((hP.of_isClosed_subset isClosed_closure hcl).image_of_continuousOn
      (hu.continuousOn.mono hcl)).isClosed
  exact subset_antisymm (closure_minimal (image_mono subset_closure) hclosed)
    (ContinuousOn.image_closure (hu.continuousOn.mono hcl))

theorem IsPLHomeomorphInto.eventually_mem_image_iff_of_isCompact
    (hu : IsPLHomeomorphInto 3 u P) (hP : IsCompact P)
    {A B : Set E3} (hAP : A ⊆ P) (hBP : B ⊆ P) {x : E3} (hxP : x ∈ P)
    (hlocal : ∀ᶠ y in 𝓝 x, y ∈ A ↔ y ∈ B) :
    ∀ᶠ y in 𝓝 (u x), y ∈ u '' A ↔ y ∈ u '' B :=
  DifferentialGeometry.Topology.eventually_mem_image_iff_of_isCompact
    hP hu.continuousOn hu.injOn hAP hBP hxP hlocal

theorem HasPLCurveCrossingOnAt.mem_closure_inter_model_diskInterior_in_chart
    (hu : IsPLHomeomorphInto 3 u P) (hP : IsCompact P)
    {S A B D : Set E3} (hSP : S ⊆ P) (hAP : A ⊆ P) (hBP : B ⊆ P)
    {x : E3} (hxP : x ∈ P) (c : OpenPartialHomeomorph M E3) (hxc : u x ∈ c.source)
    (hc : HasPLCurveCrossingOnAt (c '' ((u '' S) ∩ c.source))
      (c '' ((u '' A) ∩ c.source)) (c '' ((u '' B) ∩ c.source)) (c (u x)))
    {q : (Fin 3 → ℝ) → E3}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D) (hDS : D ⊆ S)
    (hboundary : ∀ᶠ y in 𝓝 x, y ∈ q '' stdSimplexBoundary 2 ↔ y ∈ B) :
    x ∈ closure (A ∩ (D \ q '' stdSimplexBoundary 2)) := by
  have hDP : D ⊆ P := hDS.trans hSP
  have hDbD : q '' stdSimplexBoundary 2 ⊆ D := by
    rw [← hq.image_eq]
    exact image_mono fun z hz => hz.1
  have hcell : IsPLCellOn 2 (u '' D) (u '' (q '' stdSimplexBoundary 2)) :=
    ⟨D, q, u, hq, hu.mono_of_polyhedron (IsPLBall.isPolyhedron ⟨q, hq⟩) hDP, rfl, rfl⟩
  have hlocal := DifferentialGeometry.Topology.eventually_mem_image_iff_of_isCompact
    hP hu.continuousOn hu.injOn (hDbD.trans hDP) hBP hxP hboundary
  have hacc := HasPLCurveCrossingOnAt.mem_closure_inter_cellInterior_in_chart c hxc hc
    hcell (image_mono hDS) hlocal
  have himage : u '' (A ∩ (D \ q '' stdSimplexBoundary 2)) =
      (u '' A) ∩ ((u '' D) \ u '' (q '' stdSimplexBoundary 2)) := by
    rw [hu.injOn.image_inter hAP (sdiff_subset.trans hDP),
      (hu.injOn.mono hDP).image_sdiff_subset hDbD]
  have hsub : A ∩ (D \ q '' stdSimplexBoundary 2) ⊆ P := inter_subset_left.trans hAP
  rw [← himage, hu.closure_image_of_isCompact hP hsub] at hacc
  obtain ⟨z, hz, hzx⟩ := hacc
  have hzP : z ∈ P := closure_minimal hsub hP.isClosed hz
  exact hu.injOn hzP hxP hzx ▸ hz

end DifferentialGeometry.Topology.PiecewiseLinear

end ModelCurveCrossingDiskInterior

section OutermostCircleCrosscutTopology

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLSphere.eventually_mem_arc_iff {J B : Set E} (hJ : IsPLSphere 1 J)
    {η : ℝ → E} (hη : IsPLHomeomorphOn η (Icc 0 1) B) (hBJ : B ⊆ J)
    {x : E} (hx : x ∈ B \ {η 0, η 1}) :
    ∀ᶠ y in 𝓝 x, y ∈ B ↔ y ∈ J := by
  obtain ⟨R, δ, hδ, -, -, hBR, hmeet⟩ :=
    exists_complementary_arc_of_isPLSphere_one hJ hη hBJ
  have hRball : IsPLBall 1 R :=
    (isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).of_isPLHomeomorphOn hδ
  have hR : IsClosed R := hRball.isPolyhedron.isClosed
  have hxR : x ∉ R := fun h => hx.2 (hmeet.subset ⟨hx.1, h⟩)
  filter_upwards [hR.isOpen_compl.mem_nhds hxR] with y hy
  exact ⟨fun h => hBJ h, fun h => (hBR.symm.subset h).resolve_right hy⟩

theorem exists_boundary_arc_avoiding_disjoint_circles_of_disk_accumulation
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces] (hL : IsCombinatorialManifold 2 L)
    {D J : Set E} {q : (Fin 3 → ℝ) → E} (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hDJ : q '' stdSimplexBoundary 2 = J) (hDL : D ⊆ L.space) (hJ : IsPLSphere 1 J)
    {ι : Type*} {F : ι → Set E} (hF : ∀ i, IsPLSphere 1 (F i)) (hFL : ∀ i, F i ⊆ L.space)
    (hdis : Pairwise fun i j => Disjoint (F i) (F j))
    (hfinite : (J ∩ ⋃ i, F i).Finite) (hno : ∀ i, ¬ F i ⊆ D)
    (hacc : ∀ i, ∀ x ∈ J ∩ F i, ∀ (Q : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q → Q ⊆ L.space →
      (∀ᶠ y in 𝓝 x, y ∈ r '' stdSimplexBoundary 2 ↔ y ∈ J) →
      x ∈ closure (F i ∩ (Q \ r '' stdSimplexBoundary 2)))
    (hmeet : (J ∩ ⋃ i, F i).Nonempty) :
    ∃ (i : ι) (B : Set E) (η : ℝ → E), IsPLHomeomorphOn η (Icc 0 1) B ∧
      B ⊆ J ∧ ({η 0, η 1} : Set E) ⊆ F i ∧ B ∩ (⋃ j, F j) = {η 0, η 1} := by
  obtain ⟨p, hpJ, hpF⟩ := hmeet
  obtain ⟨i₀, hpi₀⟩ := mem_iUnion.mp hpF
  have hcl := hacc i₀ p ⟨hpJ, hpi₀⟩ D q hq hDL
    (Filter.Eventually.of_forall fun _ => by rw [hDJ])
  rw [hDJ] at hcl
  have hnon : (F i₀ ∩ (D \ J)).Nonempty := by
    by_contra hnon
    rw [Set.not_nonempty_iff_eq_empty.mp hnon, closure_empty] at hcl
    exact hcl
  obtain ⟨x, hxF, hxD, hxJ⟩ := hnon
  have hDclosed := (show IsPLBall 2 D from ⟨q, hq⟩).isPolyhedron.isClosed
  have hboundary := (hL.inter_closure_sdiff_disk L hq hDL).trans hDJ
  obtain ⟨A₀, α₀, hα₀, hA₀F, hxA₀, hα₀0, hα₀1⟩ :=
    exists_arc_through_point_with_endpoints_outside (hF i₀) hDclosed (hno i₀) hxF
  have hA₀fin : (A₀ ∩ J).Finite := hfinite.subset fun y hy =>
    ⟨hy.2, mem_iUnion.mpr ⟨i₀, hA₀F hy.1⟩⟩
  obtain ⟨A, α, hα, hAA₀, hα0J, hα1J, hAJ, -, -⟩ :=
    exists_crossing_subarc_of_finite_boundary_intersection hα₀ (hA₀F.trans (hFL i₀))
      hDclosed hboundary hA₀fin (Or.inr hα₀0) (Or.inr hα₀1) ⟨hxA₀, hxD, hxJ⟩
  have hAD : A ⊆ D := fun y hy => (hAA₀ hy).2
  have hAF : A ⊆ F i₀ := fun y hy => hA₀F (hAA₀ hy).1
  obtain ⟨D₀, _, R₀, _, q₀, _, δ₀, _, hq₀, _, hδ₀, _, hδ₀0, hδ₀1, _, _,
      hDunion, _, hq₀A, _, hD₀J, _, hRunion, _⟩ :=
    exists_disk_pair_with_boundary_arcs_of_proper_arc hq hα hAD (by rw [hDJ]; exact hAJ)
  have hD₀D : D₀ ⊆ D := subset_union_left.trans hDunion.subset
  have hR₀J : R₀ ⊆ J := subset_union_left.trans (hRunion.trans hDJ).subset
  have hAR₀ : A ∩ R₀ = {α 0, α 1} := by
    apply Subset.antisymm
    · exact fun y hy => hAJ.subset ⟨hy.1, hR₀J hy.2⟩
    · intro y hy
      have hyR : y ∈ R₀ := by
        rw [← hδ₀0, ← hδ₀1] at hy
        exact (pair_subset (hδ₀.bijOn.mapsTo (by norm_num))
          (hδ₀.bijOn.mapsTo (by norm_num))) hy
      exact ⟨(pair_subset (hα.bijOn.mapsTo (by norm_num))
        (hα.bijOn.mapsTo (by norm_num))) hy, hyR⟩
  obtain ⟨i, A', B, D', q', β, η, hβ, hη, hη0, hη1, hA'F, hBR₀, hA'B,
      hq', hD'D₀, _, hq'B, hclean⟩ :=
    exists_innermost_disk_with_boundary_subarc L hL hq₀ (hD₀D.trans hDL)
      hα hδ₀ hδ₀0 hδ₀1 hAR₀ hq₀A hF hFL hdis
      (hfinite.subset fun y hy => ⟨hR₀J hy.1, hy.2⟩)
      (fun j hj => hno j (hj.trans hD₀D)) i₀ hAF
  have hBJ : B ⊆ J := hBR₀.trans hR₀J
  have hends : ({η 0, η 1} : Set E) ⊆ F i := by
    rw [hη0, hη1]
    exact (pair_subset (hβ.bijOn.mapsTo (by norm_num))
      (hβ.bijOn.mapsTo (by norm_num))).trans hA'F
  refine ⟨i, B, η, hη, hBJ, hends, Subset.antisymm ?_ ?_⟩
  · rintro y ⟨hyB, hyF⟩
    by_contra hyends
    obtain ⟨j, hyj⟩ := mem_iUnion.mp hyF
    have hyA' : y ∉ A' := by
      intro hy
      exact hyends (by simpa only [hη0, hη1] using hA'B.subset ⟨hy, hyB⟩)
    have hlocB := hJ.eventually_mem_arc_iff hη hBJ ⟨hyB, hyends⟩
    have hclosedA' := ((isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).of_isPLHomeomorphOn
      hβ).isPolyhedron.isClosed
    have hlocbd : ∀ᶠ z in 𝓝 y, z ∈ q' '' stdSimplexBoundary 2 ↔ z ∈ J := by
      filter_upwards [hclosedA'.isOpen_compl.mem_nhds hyA', hlocB] with z hz hzB
      rw [hq'B]
      exact (or_iff_right hz).trans hzB
    have hcy := hacc j y ⟨hBJ hyB, hyj⟩ D' q' hq'
      ((hD'D₀.trans hD₀D).trans hDL) hlocbd
    rw [hq'B, (hclean j).symm.inter_eq, closure_empty] at hcy
    exact hcy
  · intro y hy
    exact ⟨(pair_subset (hη.bijOn.mapsTo (by norm_num))
      (hη.bijOn.mapsTo (by norm_num))) hy, mem_iUnion.mpr ⟨i, hends hy⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end OutermostCircleCrosscutTopology


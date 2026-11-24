module

public import Mathlib.Topology.Perfect
public import DifferentialGeometry.Topology.Connected.FiniteComponents
public import DifferentialGeometry.Topology.PiecewiseLinear.BallFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.PLArcTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.BallDensity
public import DifferentialGeometry.Topology.PiecewiseLinear.SphereCellComplement
public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalDiagram
public import DifferentialGeometry.Topology.PiecewiseLinear.CurveHeightLevels
public import DifferentialGeometry.Topology.PiecewiseLinear.PLHeightLevelTopology

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsPolyhedron.exists_finite_connected_partition {U : Set E} (hU : IsPolyhedron U) :
    ∃ C : Set (Set E), C.Finite ∧ C.PairwiseDisjoint id ∧
      (∀ A ∈ C, IsCompact A ∧ IsConnected A) ∧ ⋃₀ C = U := by
  classical
  obtain ⟨ι, hι, P, hP, rfl⟩ := hU
  let _ : Fintype ι := Fintype.ofFinite ι
  let d : Finset ι := Finset.univ.filter fun i => (P i).Nonempty
  obtain ⟨C, hCfin, hCdis, hC, hcover⟩ :=
    Topology.exists_finite_isConnected_partition d P
      (fun i _ => (hP i).isCompact)
      (fun i hi => ⟨(Finset.mem_filter.mp hi).2, (hP i).convex.isPreconnected⟩)
  refine ⟨C, hCfin, hCdis, fun A hA => ⟨(hC A hA).1, (hC A hA).2.1⟩, ?_⟩
  rw [hcover]
  ext x
  constructor
  · intro hx
    obtain ⟨i, _, hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion.mpr ⟨i, hx⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hi⟩⟩, hi⟩

theorem inter_closure_sdiff_of_finite_closed_partition {X : Type*} [TopologicalSpace X]
    {S U : Set X} {C : Set (Set X)} (hCfin : C.Finite)
    (hCdis : C.PairwiseDisjoint id) (hCclosed : ∀ A ∈ C, IsClosed A)
    (hcover : ⋃₀ C = U) {A : Set X} (hA : A ∈ C) :
    A ∩ closure (S \ A) = A ∩ closure (S \ U) := by
  have hAU : A ⊆ U := fun x hx => hcover.subset (mem_sUnion.mpr ⟨A, hA, hx⟩)
  have hclosed : IsClosed (U \ A) := by
    have heq : U \ A = ⋃ B ∈ C \ {A}, B := by
      ext x
      constructor
      · rintro ⟨hx, hxn⟩
        obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp (hcover.symm.subset hx)
        exact mem_iUnion₂.mpr ⟨B, ⟨hB, fun h => hxn (h ▸ hxB)⟩, hxB⟩
      · intro hx
        obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.mp hx
        exact ⟨hcover.subset (mem_sUnion.mpr ⟨B, hB.1, hxB⟩),
          fun hxA => Set.disjoint_left.mp (hCdis hB.1 hA hB.2) hxB hxA⟩
    rw [heq]
    exact (hCfin.subset sdiff_subset).isClosed_biUnion fun B hB => hCclosed B hB.1
  apply Subset.antisymm
  · rintro x ⟨hxA, hx⟩
    have hsub : S \ A ⊆ (S \ U) ∪ (U \ A) := by
      rintro y ⟨hyS, hyA⟩
      by_cases hyU : y ∈ U
      · exact Or.inr ⟨hyU, hyA⟩
      · exact Or.inl ⟨hyS, hyU⟩
    have hy := closure_mono hsub hx
    rw [closure_union, hclosed.closure_eq] at hy
    exact ⟨hxA, hy.resolve_right fun h => h.2 hxA⟩
  · exact inter_subset_inter_right _ (closure_mono (sdiff_subset_sdiff_right hAU))

variable [FiniteDimensional ℝ E]

theorem IsPLSphere.exists_finite_disjoint_arc_partition {S U : Set E}
    (hS : IsPLSphere 1 S) (hU : IsPolyhedron U) (hUS : U ⊂ S) (hacc : Preperfect U) :
    ∃ C : Set (Set E), C.Finite ∧ C.PairwiseDisjoint id ∧ ⋃₀ C = U ∧
      ∀ A ∈ C, ∃ q : (Fin 2 → ℝ) → E,
        IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) A ∧
        q '' stdSimplexBoundary 1 = A ∩ closure (S \ U) := by
  obtain ⟨D, hD, hUD, -⟩ := hS.exists_isPLBall_one_superset_of_ssubset hU.isClosed hUS
  obtain ⟨C, hCfin, hCdis, hC, hcover⟩ := hU.exists_finite_connected_partition
  have hAU : ∀ A ∈ C, A ⊆ U := fun A hA x hx =>
    hcover.subset (mem_sUnion.mpr ⟨A, hA, hx⟩)
  refine ⟨C, hCfin, hCdis, hcover, ?_⟩
  intro A hA
  have hnontrivial : A.Nontrivial := by
    obtain ⟨x, hx⟩ := (hC A hA).2.nonempty
    let R : Set E := ⋃ B ∈ C \ {A}, B
    have hR : IsClosed R :=
      (hCfin.subset sdiff_subset).isClosed_biUnion fun B hB => (hC B hB.1).1.isClosed
    have hxR : x ∉ R := by
      intro hxR
      obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.mp hxR
      exact Set.disjoint_left.mp (hCdis hB.1 hA hB.2) hxB hx
    obtain ⟨y, ⟨hyR, hyU⟩, hyx⟩ := preperfect_iff_nhds.mp hacc x (hAU A hA hx)
      Rᶜ (hR.isOpen_compl.mem_nhds hxR)
    obtain ⟨B, hB, hyB⟩ := mem_sUnion.mp (hcover.symm.subset hyU)
    have hBA : B = A := by
      by_contra h
      exact hyR (mem_iUnion₂.mpr ⟨B, ⟨hB, h⟩, hyB⟩)
    exact ⟨y, hBA ▸ hyB, x, hx, hyx⟩
  obtain ⟨q, hq⟩ := hD.isPLBall_one_of_isCompact_of_isConnected (hC A hA).1
    (hC A hA).2 hnontrivial ((hAU A hA).trans hUD)
  refine ⟨q, hq, ?_⟩
  rw [← hS.inter_closure_sdiff_eq_image_stdSimplexBoundary_one hq
    ((hAU A hA).trans hUS.subset)]
  exact inter_closure_sdiff_of_finite_closed_partition hCfin hCdis
    (fun B hB => (hC B hB).1.isClosed) hcover hA

theorem IsPLSphere.preperfect_one {S : Set E} (hS : IsPLSphere 1 S) : Preperfect S := by
  obtain ⟨A, hA, -, hAS⟩ := hS.exists_isPLBall_one_superset_of_ssubset isClosed_empty
    (empty_ssubset.mpr hS.isConnected.nonempty)
  exact hS.isConnected.isPreconnected.preperfect_of_nontrivial (hA.nontrivial.mono hAS)

theorem IsPLSphere.exists_finite_crosscut_partition_of_relative_boundary {S U W : Set E}
    (hS : IsPLSphere 1 S) (hU : IsPolyhedron U) (hproper : U ⊂ S)
    (hboundary : U ∩ closure (S \ U) = U ∩ W) (hdense : U ⊆ closure (U \ W)) :
    ∃ C : Set (Set E), C.Finite ∧ C.PairwiseDisjoint id ∧ ⋃₀ C = U ∧
      ∀ A ∈ C, ∃ q : (Fin 2 → ℝ) → E,
        IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) A ∧
        q '' stdSimplexBoundary 1 = A ∩ W := by
  let V : Set E := (closure (S \ U))ᶜ
  have hVU : V ∩ S ⊆ U := by
    rintro x ⟨hxV, hxS⟩
    by_contra hxU
    exact hxV (subset_closure ⟨hxS, hxU⟩)
  have hUV : U \ W ⊆ V ∩ S := by
    rintro x ⟨hxU, hxW⟩
    refine ⟨?_, hproper.subset hxU⟩
    intro hx
    exact hxW (hboundary.subset ⟨hxU, hx⟩).2
  have hclosure : closure (V ∩ S) = U :=
    Subset.antisymm (closure_minimal hVU hU.isClosed) (hdense.trans (closure_mono hUV))
  have hacc : Preperfect U := by
    rw [← hclosure]
    exact (hS.preperfect_one.open_inter isClosed_closure.isOpen_compl).perfect_closure.acc
  obtain ⟨C, hCfin, hCdis, hcover, hC⟩ :=
    hS.exists_finite_disjoint_arc_partition hU hproper hacc
  refine ⟨C, hCfin, hCdis, hcover, ?_⟩
  intro A hA
  obtain ⟨q, hq, hqb⟩ := hC A hA
  have hAU : A ⊆ U := fun x hx => hcover.subset (mem_sUnion.mpr ⟨A, hA, hx⟩)
  refine ⟨q, hq, hqb.trans ?_⟩
  ext x
  constructor
  · rintro ⟨hxA, hx⟩
    exact ⟨hxA, (hboundary.subset ⟨hAU hxA, hx⟩).2⟩
  · rintro ⟨hxA, hxW⟩
    exact ⟨hxA, (hboundary.symm.subset ⟨hAU hxA, hxW⟩).2⟩

theorem IsPLSphere.exists_finite_crosscut_partition {S D : Set E}
    (hS : IsPLSphere 1 S) (hD : IsPolyhedron D) (hproper : S ∩ D ⊂ S)
    (hin : S ∩ frontier D ⊆ closure (S ∩ interior D))
    (hout : S ∩ frontier D ⊆ closure (S \ D)) :
    ∃ C : Set (Set E), C.Finite ∧ C.PairwiseDisjoint id ∧ ⋃₀ C = S ∩ D ∧
      ∀ A ∈ C, ∃ q : (Fin 2 → ℝ) → E,
        IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) A ∧
        q '' stdSimplexBoundary 1 = A ∩ frontier D := by
  have hclosure : closure (S ∩ interior D) = S ∩ D := by
    apply Subset.antisymm
    · exact closure_minimal (inter_subset_inter_right _ interior_subset)
        (hS.isPolyhedron.isClosed.inter hD.isClosed)
    · rintro x ⟨hxS, hxD⟩
      by_cases hxint : x ∈ interior D
      · exact subset_closure ⟨hxS, hxint⟩
      · exact hin ⟨hxS, ⟨subset_closure hxD, hxint⟩⟩
  have hacc : Preperfect (S ∩ D) := by
    rw [← hclosure]
    have h : Preperfect (interior D ∩ S) := hS.preperfect_one.open_inter isOpen_interior
    rw [inter_comm] at h
    exact h.perfect_closure.acc
  obtain ⟨C, hCfin, hCdis, hcover, hC⟩ :=
    hS.exists_finite_disjoint_arc_partition (hS.isPolyhedron.inter hD) hproper hacc
  have hboundary : (S ∩ D) ∩ closure (S \ (S ∩ D)) = S ∩ frontier D := by
    have hdiff : S \ (S ∩ D) = S \ D := by ext x; simp
    rw [hdiff]
    apply Subset.antisymm
    · rintro x ⟨⟨hxS, hxD⟩, hxcl⟩
      refine ⟨hxS, subset_closure hxD, ?_⟩
      have hx := closure_mono (show S \ D ⊆ Dᶜ from fun _ h => h.2) hxcl
      rw [closure_compl] at hx
      exact hx
    · rintro x ⟨hxS, hxfront⟩
      exact ⟨⟨hxS, hD.isClosed.closure_eq.subset hxfront.1⟩, hout ⟨hxS, hxfront⟩⟩
  refine ⟨C, hCfin, hCdis, hcover, ?_⟩
  intro A hA
  obtain ⟨q, hq, hqb⟩ := hC A hA
  have hASD : A ⊆ S ∩ D := fun x hx => hcover.subset (mem_sUnion.mpr ⟨A, hA, hx⟩)
  refine ⟨q, hq, hqb.trans ?_⟩
  calc
    A ∩ closure (S \ (S ∩ D)) = A ∩ ((S ∩ D) ∩ closure (S \ (S ∩ D))) := by
      ext x
      exact ⟨fun h => ⟨h.1, hASD h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    _ = A ∩ (S ∩ frontier D) := by rw [hboundary]
    _ = A ∩ frontier D := by
      ext x
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (hASD h.1).1, h.2⟩⟩

theorem IsPLSphere.exists_finite_crosscut_partition_in_region {S K D W : Set E}
    (hS : IsPLSphere 1 S) (hSK : S ⊆ K) (hD : IsPolyhedron D)
    (hboundary : D ∩ closure (K \ D) ⊆ W)
    (hproper : S ∩ D ⊂ S) (hin : S ∩ W ⊆ closure (S ∩ (D \ W)))
    (hout : S ∩ W ⊆ closure (S \ D)) :
    ∃ C : Set (Set E), C.Finite ∧ C.PairwiseDisjoint id ∧ ⋃₀ C = S ∩ D ∧
      ∀ A ∈ C, ∃ q : (Fin 2 → ℝ) → E,
        IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) A ∧
        q '' stdSimplexBoundary 1 = A ∩ W := by
  have hdiff : S \ (S ∩ D) = S \ D := by ext x; simp
  have hrel : (S ∩ D) ∩ closure (S \ (S ∩ D)) = (S ∩ D) ∩ W := by
    rw [hdiff]
    apply Subset.antisymm
    · rintro x ⟨hx, hxcl⟩
      exact ⟨hx, hboundary ⟨hx.2,
        closure_mono (sdiff_subset_sdiff_left hSK) hxcl⟩⟩
    · rintro x ⟨hx, hxW⟩
      exact ⟨hx, hout ⟨hx.1, hxW⟩⟩
  have hdense : S ∩ D ⊆ closure ((S ∩ D) \ W) := by
    rintro x ⟨hxS, hxD⟩
    by_cases hxW : x ∈ W
    · have hx := hin ⟨hxS, hxW⟩
      exact closure_mono (by intro y hy; exact ⟨⟨hy.1, hy.2.1⟩, hy.2.2⟩) hx
    · exact subset_closure ⟨⟨hxS, hxD⟩, hxW⟩
  exact hS.exists_finite_crosscut_partition_of_relative_boundary (hS.isPolyhedron.inter hD)
    hproper hrel hdense

end DifferentialGeometry.Topology.PiecewiseLinear

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem IsCylindricalDiagram.mem_image_strip_iff_height
    {f : E × ℝ → F} {P : Set E} {S : Set F}
    (hf : IsCylindricalDiagram f P S) {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    {x : E × ℝ} (hx : x ∈ P ×ˢ Icc (0 : ℝ) 1) :
    f x ∈ f '' (P ×ˢ Icc a b) ↔ x.2 ∈ Icc a b := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hyfull : y ∈ P ×ˢ Icc (0 : ℝ) 1 :=
      ⟨hy.1, ha.le.trans hy.2.1, hy.2.2.trans hb.le⟩
    rcases hf.eq_or_endpoints y hyfull x hx hyx with h | h | h
    · exact h ▸ hy.2
    · exfalso
      linarith [hy.2.1, h.1]
    · exfalso
      linarith [hy.2.2, h.1]
  · intro ht
    exact ⟨x, ⟨hx.1, ht⟩, rfl⟩

theorem IsCylindricalDiagram.inter_closure_compl_strip_subset_rims
    [FiniteDimensional ℝ E]
    {f : E × ℝ → F} {P : Set E} {S : Set F}
    (hf : IsCylindricalDiagram f P S) (hP : IsCompact P)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    (f '' (P ×ˢ Icc a b)) ∩ closure (S \ f '' (P ×ˢ Icc a b)) ⊆
      f '' (P ×ˢ ({a, b} : Set ℝ)) := by
  let R : Set (E × ℝ) := P ×ˢ (Icc (0 : ℝ) a ∪ Icc b 1)
  have hR : IsCompact R := hP.prod (isCompact_Icc.union isCompact_Icc)
  have hRfull : R ⊆ P ×ˢ Icc (0 : ℝ) 1 := by
    rintro x ⟨hxP, hx | hx⟩
    · exact ⟨hxP, hx.1, hx.2.trans (hab.le.trans hb.le)⟩
    · exact ⟨hxP, (ha.le.trans hab.le).trans hx.1, hx.2⟩
  have hclosed : IsClosed (f '' R) :=
    (hR.image_of_continuousOn (hf.isPiecewiseAffineOn.continuousOn.mono hRfull)).isClosed
  have hcompl : S \ f '' (P ×ˢ Icc a b) ⊆ f '' R := by
    rintro y ⟨hyS, hyn⟩
    obtain ⟨x, hx, rfl⟩ := hf.image_eq.symm.subset hyS
    by_cases hxa : x.2 ≤ a
    · exact ⟨x, ⟨hx.1, Or.inl ⟨hx.2.1, hxa⟩⟩, rfl⟩
    · have hxb : b ≤ x.2 := by
        by_contra h
        exact hyn ⟨x, ⟨hx.1, (lt_of_not_ge hxa).le, (lt_of_not_ge h).le⟩, rfl⟩
      exact ⟨x, ⟨hx.1, Or.inr ⟨hxb, hx.2.2⟩⟩, rfl⟩
  rintro y ⟨⟨x, hx, rfl⟩, hy⟩
  obtain ⟨z, hz, hzx⟩ := closure_minimal hcompl hclosed hy
  have hxfull : x ∈ P ×ˢ Icc (0 : ℝ) 1 :=
    ⟨hx.1, ha.le.trans hx.2.1, hx.2.2.trans hb.le⟩
  have hzx' : z = x := by
    rcases hf.eq_or_endpoints z (hRfull hz) x hxfull hzx with h | h | h
    · exact h
    · exfalso
      linarith [hx.2.2, h.2]
    · exfalso
      linarith [hx.2.1, h.2]
  subst z
  refine ⟨x, ⟨hx.1, ?_⟩, rfl⟩
  rcases hz.2 with hz | hz
  · exact Or.inl (le_antisymm hz.2 hx.2.1)
  · exact Or.inr (le_antisymm hx.2.2 hz.1)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem IsCylindricalDiagram.exists_finite_crosscut_partition_of_regular_strip
    {f : E × ℝ → F} {P : Set E} {S J : Set F}
    (hf : IsCylindricalDiagram f P S) (hP : IsPolyhedron P)
    (hJ : IsPLSphere 1 J) (hJS : J ⊆ S)
    (L : Geometry.SimplicialComplex ℝ (E × ℝ)) [Finite L.faces]
    {c a b d : ℝ} (hc : 0 ≤ c) (hca : c < a) (hab : a < b) (hbd : b < d) (hd : d ≤ 1)
    (hL : L.space = (P ×ˢ Icc c d) ∩ f ⁻¹' J)
    (hcard : ∀ s ∈ L.faces, s.card ≤ 2)
    (ha : a ∉ Prod.snd '' L.vertices) (hb : b ∉ Prod.snd '' L.vertices)
    (hmeet : (J ∩ f '' (P ×ˢ ({a, b} : Set ℝ))).Nonempty) :
    ∃ C : Set (Set F), C.Finite ∧ C.PairwiseDisjoint id ∧
      ⋃₀ C = J ∩ f '' (P ×ˢ Icc a b) ∧
      ∀ A ∈ C, ∃ q : (Fin 2 → ℝ) → F,
        IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) A ∧
        q '' stdSimplexBoundary 1 = A ∩ f '' (P ×ˢ ({a, b} : Set ℝ)) := by
  let D : Set F := f '' (P ×ˢ Icc a b)
  let W : Set F := f '' (P ×ˢ ({a, b} : Set ℝ))
  have ha0 : 0 < a := hc.trans_lt hca
  have hb1 : b < 1 := hbd.trans_le hd
  have hfstrip := hf.isPLHomeomorphOn_strip hP ha0.le hb1.le (Or.inl ha0)
  have hprod : IsPolyhedron (P ×ˢ Icc a b) := hP.prod isHPolytope_Icc.isPolyhedron
  have hD : IsPolyhedron D := hprod.image_of_isPiecewiseAffineOn
    hfstrip.isPiecewiseAffineOn hfstrip.bijOn.injOn
  have hLfull : L.space ⊆ P ×ˢ Icc (0 : ℝ) 1 := by
    rw [hL]
    exact fun _ h => ⟨h.1.1, hc.trans h.1.2.1, h.1.2.2.trans hd⟩
  have hLJ : MapsTo f L.space J := by rw [hL]; exact fun _ h => h.2
  have hinside : MapsTo f (L.space ∩ {x | a < x.2 ∧ x.2 < b}) (J ∩ (D \ W)) := by
    rintro x ⟨hxL, hxa, hxb⟩
    refine ⟨hLJ hxL, ⟨x, ⟨(hLfull hxL).1, hxa.le, hxb.le⟩, rfl⟩, ?_⟩
    rintro ⟨y, hy, hyx⟩
    have hyab : y ∈ P ×ˢ Icc a b := by
      rcases hy.2 with h | h
      · exact ⟨hy.1, by rw [h]; exact ⟨le_rfl, hab.le⟩⟩
      · exact ⟨hy.1, by rw [h]; exact ⟨hab.le, le_rfl⟩⟩
    have hyx' := hfstrip.bijOn.injOn hyab ⟨(hLfull hxL).1, hxa.le, hxb.le⟩ hyx
    have ht : x.2 = a ∨ x.2 = b := hyx' ▸ hy.2
    exact ht.elim hxa.ne' hxb.ne
  have houta : MapsTo f (L.space ∩ {x | x.2 < a}) (J \ D) := by
    rintro x ⟨hxL, hxa⟩
    exact ⟨hLJ hxL, fun h => hxa.not_ge
      ((hf.mem_image_strip_iff_height ha0 hb1 (hLfull hxL)).mp h).1⟩
  have houtb : MapsTo f (L.space ∩ {x | b < x.2}) (J \ D) := by
    rintro x ⟨hxL, hxb⟩
    exact ⟨hLJ hxL, fun h => hxb.not_ge
      ((hf.mem_image_strip_iff_height ha0 hb1 (hLfull hxL)).mp h).2⟩
  have hsides : ∀ y ∈ J ∩ W,
      y ∈ closure (J ∩ (D \ W)) ∧ y ∈ closure (J \ D) := by
    rintro y ⟨hyJ, x, ⟨hxP, hxt⟩, rfl⟩
    have hxL : x ∈ L.space := by
      rw [hL]
      refine ⟨⟨hxP, ?_, ?_⟩, hyJ⟩
      · rcases hxt with h | h <;> rw [h] <;> linarith
      · rcases hxt with h | h <;> rw [h] <;> linarith
    have hcont := hf.isPiecewiseAffineOn.continuousOn (x := x) (hLfull hxL)
    rcases hxt with hxa | hxb
    · obtain ⟨hlow, hhigh⟩ := mem_closure_height_sides_of_notMem_vertex_image L hcard
        (LinearMap.snd ℝ E ℝ) ha ⟨hxL, hxa⟩
      have hopen : IsOpen {z : E × ℝ | z.2 < b} := isOpen_lt continuous_snd continuous_const
      have hin := hopen.closure_inter ⟨hhigh, by change x.2 < b; rw [hxa]; exact hab⟩
      refine ⟨?_, (hcont.mono (inter_subset_left.trans hLfull)).mem_closure hlow houta⟩
      apply (hcont.mono (show L.space ∩ {z | a < z.2 ∧ z.2 < b} ⊆ _ from
        inter_subset_left.trans hLfull)).mem_closure _ hinside
      exact closure_mono (by rintro z ⟨⟨hzL, hza⟩, hzb⟩; exact ⟨hzL, hza, hzb⟩) hin
    · obtain ⟨hlow, hhigh⟩ := mem_closure_height_sides_of_notMem_vertex_image L hcard
        (LinearMap.snd ℝ E ℝ) hb ⟨hxL, hxb⟩
      have hopen : IsOpen {z : E × ℝ | a < z.2} := isOpen_lt continuous_const continuous_snd
      have hin := hopen.closure_inter ⟨hlow, by change a < x.2; rw [hxb]; exact hab⟩
      refine ⟨?_, (hcont.mono (inter_subset_left.trans hLfull)).mem_closure hhigh houtb⟩
      apply (hcont.mono (show L.space ∩ {z | a < z.2 ∧ z.2 < b} ⊆ _ from
        inter_subset_left.trans hLfull)).mem_closure _ hinside
      exact closure_mono (by rintro z ⟨⟨hzL, hzb⟩, hza⟩; exact ⟨hzL, hza, hzb⟩) hin
  have hproper : J ∩ D ⊂ J := by
    refine ⟨inter_subset_left, ?_⟩
    intro hsub
    obtain ⟨y, hy⟩ := hmeet
    have hyout := (hsides y hy).2
    have hempty : J \ D = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      hx.2 (hsub hx.1).2
    rw [hempty, closure_empty] at hyout
    exact hyout
  exact hJ.exists_finite_crosscut_partition_in_region hJS hD
    (hf.inter_closure_compl_strip_subset_rims hP.isCompact ha0 hab hb1) hproper
    (fun y hy => (hsides y hy).1) (fun y hy => (hsides y hy).2)

theorem IsCylindricalDiagram.exists_source_crosscut_partition_of_regular_strip
    {f : E × ℝ → F} {P : Set E} {S J : Set F}
    (hf : IsCylindricalDiagram f P S) (hP : IsPolyhedron P)
    (hJ : IsPLSphere 1 J) (hJS : J ⊆ S)
    (L : Geometry.SimplicialComplex ℝ (E × ℝ)) [Finite L.faces]
    {c a b d : ℝ} (hc : 0 ≤ c) (hca : c < a) (hab : a < b) (hbd : b < d) (hd : d ≤ 1)
    (hL : L.space = (P ×ˢ Icc c d) ∩ f ⁻¹' J)
    (hcard : ∀ s ∈ L.faces, s.card ≤ 2)
    (ha : a ∉ Prod.snd '' L.vertices) (hb : b ∉ Prod.snd '' L.vertices)
    (hmeet : (J ∩ f '' (P ×ˢ ({a, b} : Set ℝ))).Nonempty) :
    ∃ C : Set (Set (E × ℝ)), C.Finite ∧ C.PairwiseDisjoint id ∧
      ⋃₀ C = (P ×ˢ Icc a b) ∩ f ⁻¹' J ∧
      ∀ A ∈ C, ∃ q : (Fin 2 → ℝ) → E × ℝ,
        IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) A ∧
        q '' stdSimplexBoundary 1 = A ∩ (P ×ˢ ({a, b} : Set ℝ)) := by
  obtain ⟨C, hCfin, hCdis, hcover, hC⟩ :=
    hf.exists_finite_crosscut_partition_of_regular_strip hP hJ hJS L hc hca hab hbd hd
      hL hcard ha hb hmeet
  have ha0 : 0 < a := hc.trans_lt hca
  have hb1 : b < 1 := hbd.trans_le hd
  have hstrip := hf.isPLHomeomorphOn_strip hP ha0.le hb1.le (Or.inl ha0)
  let g := Function.invFunOn f (P ×ˢ Icc a b)
  have hg : IsPLHomeomorphOn g (f '' (P ×ˢ Icc a b)) (P ×ˢ Icc a b) := hstrip.symm
  have hAC : ∀ A ∈ C, A ⊆ J ∩ f '' (P ×ˢ Icc a b) :=
    fun A hA x hx => hcover.subset (mem_sUnion.mpr ⟨A, hA, hx⟩)
  have hends : P ×ˢ ({a, b} : Set ℝ) ⊆ P ×ˢ Icc a b := by
    rintro x ⟨hxP, hx | hx⟩
    · exact ⟨hxP, by rw [hx]; exact ⟨le_rfl, hab.le⟩⟩
    · exact ⟨hxP, by rw [hx]; exact ⟨hab.le, le_rfl⟩⟩
  have hgends : g '' (f '' (P ×ˢ ({a, b} : Set ℝ))) = P ×ˢ ({a, b} : Set ℝ) := by
    rw [image_image]
    calc
      (g ∘ f) '' (P ×ˢ ({a, b} : Set ℝ)) = id '' (P ×ˢ ({a, b} : Set ℝ)) :=
        image_congr fun x hx => hstrip.bijOn.invOn_invFunOn.1 (hends hx)
      _ = _ := image_id _
  refine ⟨(fun A : Set F => g '' A) '' C, hCfin.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
    apply disjoint_left.mpr
    rintro x ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩
    have hyz := hg.bijOn.injOn (hAC A hA hy).2 (hAC B hB hz).2 (hyx.trans hzx.symm)
    exact disjoint_left.mp (hCdis hA hB (fun h => hne (congrArg (fun T => g '' T) h)))
      hy (hyz.symm ▸ hz)
  · ext x
    constructor
    · rintro ⟨B, ⟨A, hA, rfl⟩, y, hy, rfl⟩
      have hyD := (hAC A hA hy).2
      refine ⟨hg.bijOn.mapsTo hyD, ?_⟩
      change f (g y) ∈ J
      rw [hstrip.bijOn.invOn_invFunOn.2 hyD]
      exact (hAC A hA hy).1
    · intro hx
      obtain ⟨A, hA, hfxA⟩ := mem_sUnion.mp (hcover.symm.subset
        ⟨hx.2, hstrip.bijOn.mapsTo hx.1⟩)
      exact mem_sUnion.mpr ⟨g '' A, ⟨A, hA, rfl⟩,
        ⟨f x, hfxA, hstrip.bijOn.invOn_invFunOn.1 hx.1⟩⟩
  · rintro _ ⟨A, hA, rfl⟩
    obtain ⟨q, hq, hqb⟩ := hC A hA
    have hAD : A ⊆ f '' (P ×ˢ Icc a b) := (hAC A hA).trans inter_subset_right
    have hAp : IsPolyhedron A := (show IsPLBall 1 A from ⟨q, hq⟩).isPolyhedron
    refine ⟨g ∘ q, hq.trans (hg.restrict hAp hAD), ?_⟩
    rw [image_comp, hqb, hg.bijOn.injOn.image_inter hAD (image_mono hends), hgends]

end DifferentialGeometry.Topology.PiecewiseLinear

end

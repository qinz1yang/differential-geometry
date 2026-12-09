module

public import DifferentialGeometry.Topology.Sets.Disjoint
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereJointShell
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereSlimRegions
public import DifferentialGeometry.Topology.RelativeInterior.RelativeInterior
public import DifferentialGeometry.Topology.RelativeInterior

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.Manifold Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

theorem relInt_eq_diff_region {A X : Set sphereW.Carrier} (hXA : X ⊆ A)
    (hcov : A \ sphereCircleBundle.region ⊆ X)
    (hlim : ∀ p ∈ X ∩ sphereCircleBundle.region, p ∈ closure (A \ X)) :
    Topology.relInterior A X = X \ sphereCircleBundle.region := by
  have h := DifferentialGeometry.Topology.relInt_eq_sdiff_of_isClosed
    (A := A) (X := X) (K := sphereCircleBundle.region)
    isCompact_sphereCircleRegion.isClosed hXA hcov hlim
  simpa only [Topology.relInterior] using h.1

theorem diff_relInt_eq {A X : Set sphereW.Carrier}
    (hcov : A \ sphereCircleBundle.region ⊆ X)
    (hrel : Topology.relInterior A X = X \ sphereCircleBundle.region) :
    A \ Topology.relInterior A X = sphereCircleBundle.region ∩ A := by
  have h := DifferentialGeometry.Topology.sdiff_relInt_eq_of_eq_sdiff
    (A := A) (X := X) (K := sphereCircleBundle.region) hcov (by
      simpa only [Topology.relInterior] using hrel)
  simpa only [Topology.relInterior] using h

theorem band_diff_region_subset_edge {x : sphereW.Carrier}
    (hx : -3 / 5 ≤ sphereHeight x ∧ sphereHeight x ≤ 3 / 5)
    (hxR : x ∉ sphereCircleBundle.region) : x ∈ sphereEdgeBundle.edgePiece := by
  rcases band_subset_edge_union_region hx.1 hx.2 with h | h
  · exact h
  · exact absurd h hxR

theorem sphere_relInt_edge :
    Topology.relInterior (slimExcisedRegion sphereSlimPieces) sphereEdgeBundle.edgePiece =
      sphereEdgeBundle.edgePiece \ sphereCircleBundle.region := by
  rw [sphere_slimExcisedRegion_eq_height_band]
  refine relInt_eq_diff_region (fun x hx => sphereHeight_edgePiece hx)
    (fun x hx => band_diff_region_subset_edge hx.1 hx.2) ?_
  rintro p ⟨hpE, hpR⟩
  have hpV : p ∈ sphereEdgeBundle.vertical := by
    rw [← sphere_edge_region]
    exact ⟨hpE, hpR⟩
  have hpB := sphereHeight_edgePiece hpE
  refine closure_mono ?_ (vertical_mem_closure hpV)
  rintro z ⟨hz, hzE⟩
  refine ⟨⟨?_, ?_⟩, hzE⟩
  · rw [hz]
    exact hpB.1
  · rw [hz]
    exact hpB.2

theorem sphere_region_eq :
    edgeExcisedRegion sphereSlimPieces sphereEdgeBundle = sphereCircleBundle.region := by
  have hcov : slimExcisedRegion sphereSlimPieces \ sphereCircleBundle.region ⊆
      sphereEdgeBundle.edgePiece := by
    rw [sphere_slimExcisedRegion_eq_height_band]
    exact fun x hx => band_diff_region_subset_edge hx.1 hx.2
  rw [edgeExcisedRegion, diff_relInt_eq hcov sphere_relInt_edge, inter_eq_left, sphere_slimExcisedRegion_eq_height_band]
  exact sphereCircleRegion_subset_band

theorem sphere_horizontalDisks_eq :
    sphereEdgeBundle.horizontalDisks =
      sphereEdgeBundle.edgePiece ∩ sphereSlimPieces.residualBoundary := by
  ext x
  simp only [EdgeBundle.horizontalDisks, SlimPieces.residualBoundary, mem_iUnion, mem_inter_iff]
  constructor
  · rintro ⟨e, he⟩
    have h : x ∈ sphereEdgeBundle.edgePiece ∩
        sphereSlimPieces.residualSet (sphereHorizontal e) := by
      rw [sphere_edge_faces]
      exact mem_iUnion₂.2 ⟨e, rfl, he⟩
    exact ⟨h.1, sphereHorizontal e, h.2⟩
  · rintro ⟨hxE, F, hxF⟩
    have h : x ∈ sphereEdgeBundle.edgePiece ∩ sphereSlimPieces.residualSet F := ⟨hxE, hxF⟩
    rw [sphere_edge_faces] at h
    obtain ⟨e, -, he⟩ := mem_iUnion₂.1 h
    exact ⟨e, he⟩

theorem sphere_residualBoundary_height_bounds {x : sphereW.Carrier}
    (hx : x ∈ sphereSlimPieces.residualBoundary) :
    -3 / 5 ≤ sphereHeight x ∧ sphereHeight x ≤ 3 / 5 := by
  rw [sphere_residualBoundary_eq_height_levels] at hx
  rcases hx with h | h
  · change sphereHeight x = -3 / 5 at h
    rw [h]
    norm_num
  · change sphereHeight x = 3 / 5 at h
    rw [h]
    norm_num

theorem sphere_relInt_horizontal :
    Topology.relInterior sphereSlimPieces.residualBoundary sphereEdgeBundle.horizontalDisks =
      sphereEdgeBundle.horizontalDisks \ sphereCircleBundle.region := by
  rw [sphere_horizontalDisks_eq]
  refine relInt_eq_diff_region inter_subset_right ?_ ?_
  · rintro x ⟨hxB, hxR⟩
    exact ⟨band_diff_region_subset_edge (sphere_residualBoundary_height_bounds hxB) hxR, hxB⟩
  · rintro p ⟨⟨hpE, hpBd⟩, hpR⟩
    have hpV : p ∈ sphereEdgeBundle.vertical := by
      rw [← sphere_edge_region]
      exact ⟨hpE, hpR⟩
    refine closure_mono ?_ (vertical_mem_closure hpV)
    rintro z ⟨hz, hzE⟩
    refine ⟨?_, fun h => hzE h.1⟩
    rw [sphere_residualBoundary_eq_height_levels] at hpBd ⊢
    rcases hpBd with h | h
    · left
      change sphereHeight z = -3 / 5
      rw [hz]
      exact h
    · right
      change sphereHeight z = 3 / 5
      rw [hz]
      exact h

theorem sphere_region_boundary :
    sphereCircleBundle.region ∩ sphereSlimPieces.residualBoundary =
      sphereSlimPieces.residualBoundary \
        Topology.relInterior sphereSlimPieces.residualBoundary sphereEdgeBundle.horizontalDisks := by
  have hcov : sphereSlimPieces.residualBoundary \ sphereCircleBundle.region ⊆
      sphereEdgeBundle.horizontalDisks := by
    rw [sphere_horizontalDisks_eq]
    rintro x ⟨hxB, hxR⟩
    exact ⟨band_diff_region_subset_edge (sphere_residualBoundary_height_bounds hxB) hxR, hxB⟩
  rw [diff_relInt_eq hcov sphere_relInt_horizontal]

theorem mem_sphereZminus_iff {x : sphereW.Carrier} :
    x ∈ allPieces sphereSlimPieces sphereEdgeBundle sphereCircleBundle (.inl (.inl (0 : Fin 2))) ↔
      sphereHeight x ≤ -15 / 17 := by
  change x ∈ range (sphereZeroDomains.piece (0 : Fin 2)).map ↔ _
  rw [sphereZeroDomains.range_eq (0 : Fin 2)]
  change sphereHeight x + 15 / 17 ≤ 0 ↔ _
  constructor <;> intro h <;> linarith

theorem mem_sphereZplus_iff {x : sphereW.Carrier} :
    x ∈ allPieces sphereSlimPieces sphereEdgeBundle sphereCircleBundle (.inl (.inl (1 : Fin 2))) ↔
      3 / 5 ≤ sphereHeight x := by
  change x ∈ range (sphereZeroDomains.piece (1 : Fin 2)).map ↔ _
  rw [sphereZeroDomains.range_eq (1 : Fin 2)]
  change 3 / 5 - sphereHeight x ≤ 0 ↔ _
  constructor <;> intro h <;> linarith

theorem mem_sphereSlimRow_iff {x : sphereW.Carrier} :
    x ∈ allPieces sphereSlimPieces sphereEdgeBundle sphereCircleBundle
        (.inl (.inr (.inr (0 : Fin 1)))) ↔
      -15 / 17 ≤ sphereHeight x ∧ sphereHeight x ≤ -3 / 5 := by
  change x ∈ range slimMap ↔ _
  rw [range_slimMap]
  rfl

theorem sphere_cover :
    (⋃ a, allPieces sphereSlimPieces sphereEdgeBundle sphereCircleBundle a) = univ := by
  refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
  by_cases h1 : sphereHeight x ≤ -15 / 17
  · exact ⟨_, mem_sphereZminus_iff.2 h1⟩
  by_cases h2 : sphereHeight x ≤ -3 / 5
  · exact ⟨_, mem_sphereSlimRow_iff.2 ⟨by linarith, h2⟩⟩
  by_cases h3 : 3 / 5 ≤ sphereHeight x
  · exact ⟨_, mem_sphereZplus_iff.2 h3⟩
  rcases band_subset_edge_union_region (x := x) (by linarith) (by linarith) with h | h
  · exact ⟨.inr true, h⟩
  · exact ⟨.inr false, h⟩

theorem disjoint_interior_of_height {A B : Set sphereW.Carrier} {c : ℝ} (hc : |c| < 1)
    (hA : ∀ x ∈ A, sphereHeight x ≤ c) (hB : ∀ x ∈ B, c ≤ sphereHeight x) :
    Disjoint (interior A) (interior B) := by
  rw [Set.disjoint_left]
  intro x hxA hxB
  have hx : sphereHeight x = c :=
    le_antisymm (hA x (interior_subset hxA)) (hB x (interior_subset hxB))
  have hx1 : |sphereHeight x| < 1 := by
    rw [hx]
    exact hc
  refine not_mem_interior_of_mem_closure
    (mem_closure_height_above hx1 (c := 1) (abs_lt.1 hx1).2) ?_ hxA
  rw [Set.disjoint_left]
  rintro z hzA ⟨hz1, -⟩
  have := hA z hzA
  linarith

theorem disjoint_interior_edge_region :
    Disjoint (interior sphereEdgeBundle.edgePiece) (interior sphereCircleBundle.region) := by
  rw [Set.disjoint_left]
  intro x hxE hxR
  have hxV : x ∈ sphereEdgeBundle.vertical := by
    rw [← sphere_edge_region]
    exact ⟨interior_subset hxE, interior_subset hxR⟩
  refine not_mem_interior_of_mem_closure (vertical_mem_closure hxV) ?_ hxE
  rw [Set.disjoint_left]
  rintro z hz ⟨-, hz'⟩
  exact hz' hz

theorem sphere_interiors_disjoint :
    Pairwise fun a a' : sphereSlimPieces.RowIndex ⊕ Bool =>
      Disjoint (interior (allPieces sphereSlimPieces sphereEdgeBundle sphereCircleBundle a))
        (interior (allPieces sphereSlimPieces sphereEdgeBundle sphereCircleBundle a')) := by
  have hZm : ∀ x ∈ allPieces sphereSlimPieces sphereEdgeBundle sphereCircleBundle
      (.inl (.inl (0 : Fin 2))), sphereHeight x ≤ -15 / 17 :=
    fun x hx => mem_sphereZminus_iff.1 hx
  have hZp : ∀ x ∈ allPieces sphereSlimPieces sphereEdgeBundle sphereCircleBundle
      (.inl (.inl (1 : Fin 2))), 3 / 5 ≤ sphereHeight x :=
    fun x hx => mem_sphereZplus_iff.1 hx
  have hS : ∀ x ∈ allPieces sphereSlimPieces sphereEdgeBundle sphereCircleBundle
      (.inl (.inr (.inr (0 : Fin 1)))), -15 / 17 ≤ sphereHeight x ∧ sphereHeight x ≤ -3 / 5 :=
    fun x hx => mem_sphereSlimRow_iff.1 hx
  have hE : ∀ x ∈ allPieces sphereSlimPieces sphereEdgeBundle sphereCircleBundle (.inr true),
      -3 / 5 ≤ sphereHeight x ∧ sphereHeight x ≤ 3 / 5 :=
    fun x hx => sphereHeight_edgePiece hx
  have hR : ∀ x ∈ allPieces sphereSlimPieces sphereEdgeBundle sphereCircleBundle (.inr false),
      -3 / 5 ≤ sphereHeight x ∧ sphereHeight x ≤ 3 / 5 :=
    fun x hx => sphereCircleRegion_subset_band hx
  have c1 : |(-15 / 17 : ℝ)| < 1 := by rw [abs_lt]; constructor <;> norm_num
  have c2 : |(-3 / 5 : ℝ)| < 1 := by rw [abs_lt]; constructor <;> norm_num
  have c3 : |(3 / 5 : ℝ)| < 1 := by rw [abs_lt]; constructor <;> norm_num
  have d01 := disjoint_interior_of_height c1 hZm (fun x hx => by linarith [hZp x hx])
  have d0S := disjoint_interior_of_height c1 hZm (fun x hx => (hS x hx).1)
  have d0E := disjoint_interior_of_height c1 hZm (fun x hx => by linarith [(hE x hx).1])
  have d0R := disjoint_interior_of_height c1 hZm (fun x hx => by linarith [(hR x hx).1])
  have dS1 := disjoint_interior_of_height c3 (fun x hx => by linarith [(hS x hx).2]) hZp
  have dE1 := disjoint_interior_of_height c3 (fun x hx => (hE x hx).2) hZp
  have dR1 := disjoint_interior_of_height c3 (fun x hx => (hR x hx).2) hZp
  have dSE := disjoint_interior_of_height c2 (fun x hx => (hS x hx).2)
    (fun x hx => (hE x hx).1)
  have dSR := disjoint_interior_of_height c2 (fun x hx => (hS x hx).2)
    (fun x hx => (hR x hx).1)
  have dER := disjoint_interior_edge_region
  intro a a' hne
  rcases a with (i | b | j) | e
  · fin_cases i <;> rcases a' with (i' | b' | j') | e'
    all_goals try fin_cases i'
    all_goals try fin_cases j'
    all_goals try exact b'.elim0
    all_goals try cases e'
    all_goals first
      | exact absurd rfl hne
      | exact d01 | exact d01.symm | exact d0S | exact d0E | exact d0R
      | exact dS1.symm | exact dE1.symm | exact dR1.symm
  · exact b.elim0
  · fin_cases j
    rcases a' with (i' | b' | j') | e'
    all_goals try fin_cases i'
    all_goals try fin_cases j'
    all_goals try exact b'.elim0
    all_goals try cases e'
    all_goals first
      | exact absurd rfl hne
      | exact d0S.symm | exact dS1 | exact dSE | exact dSR
  · cases e <;> rcases a' with (i' | b' | j') | e'
    all_goals try fin_cases i'
    all_goals try fin_cases j'
    all_goals try exact b'.elim0
    all_goals try cases e'
    all_goals first
      | exact absurd rfl hne
      | exact d0E.symm | exact d0R.symm | exact dE1 | exact dR1 | exact dSE.symm
      | exact dSR.symm | exact dER | exact dER.symm

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

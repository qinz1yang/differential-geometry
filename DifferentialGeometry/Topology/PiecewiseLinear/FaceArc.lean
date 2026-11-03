/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnInterior
public import DifferentialGeometry.Topology.PiecewiseLinear.Frame

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section FaceArc

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] {M₁ : Type u}
  [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] {U : Set M₁}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : CutLabelOf 𝒦 𝒦' → Set M₁}

theorem section34_faceDisk_inter_interior_cutNeighborhood_eq_empty
    (hcut : CutFrame U 𝒦 𝒦' src srcBd) (s : SimplexIndex 𝒦 3) :
    src (Label.faceDisk s) ∩ interior (section34CutNeighborhood src) = ∅ := by
  have hcell := hcut.2.2.2.1
  have hLF := hcut.2.2.2.2.2.2.2.1
  have hcover := hcut.2.2.2.2.2.2.2.2.1
  have harc := hcut.2.2.2.2.2.2.2.2.2.1
  have hfar := hcut.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsubU : ∀ l, src l ⊆ U := fun l => (subset_iUnion src l).trans hcover.subset
  have hface : (section34Face src (Label.faceDisk s)).Finite :=
    finite_face_of_locallyFinite U src (Label.faceDisk s)
      (fun l => (hcell l).nonempty) (hcell _).isCompact hsubU hLF
  have hAfin : {a : ArcIndex 𝒦 𝒦' | a.1.1 = s}.Finite := by
    refine Set.Finite.of_finite_image (f := fun a : ArcIndex 𝒦 𝒦' =>
      (Label.faceArc a : CutLabelOf 𝒦 𝒦')) (hface.subset ?_)
      (fun a _ b _ hab => Label.faceArc.inj hab)
    rintro _ ⟨a, ha, rfl⟩
    change src (Label.faceArc a) ⊆ src (Label.faceDisk s)
    rw [harc a, ha]
    exact inter_subset_right
  have := hAfin.to_subtype
  have hS : IsPLCellOn 2 (src (Label.faceDisk s))
      (srcBd (Label.faceDisk s)) := hcell (Label.faceDisk s)
  have hC : ∀ a : ↥{a : ArcIndex 𝒦 𝒦' | a.1.1 = s},
      ∃ B : Set M₁, IsPLCellOn 1 (src (Label.faceArc a.1)) B :=
    fun a => ⟨srcBd (Label.faceArc a.1), hcell (Label.faceArc a.1)⟩
  have hCS : ∀ a : ↥{a : ArcIndex 𝒦 𝒦' | a.1.1 = s},
      src (Label.faceArc a.1) ⊆ src (Label.faceDisk s) :=
    fun a => by
      rw [harc a.1, a.2]
      exact inter_subset_right
  have hcov : interior (section34CutNeighborhood src) ∩ src (Label.faceDisk s) ⊆
      ⋃ a : ↥{a : ArcIndex 𝒦 𝒦' | a.1.1 = s},
        src (Label.faceArc a.1) := by
    intro x hx
    have hxN : x ∈ ⋃ w : VertexIndex 𝒦 𝒦', src (Label.vertexBall w) :=
      interior_subset hx.1
    obtain ⟨w, hw⟩ := mem_iUnion.mp hxN
    have hinc : Incident w.1 s.1 := by
      by_contra hcon
      have hx' : x ∈ src (Label.faceDisk s) ∩ src (Label.vertexBall w) :=
        ⟨hx.2, hw⟩
      rw [hfar s w hcon] at hx'
      exact hx'
    have hxarc : x ∈ src (Label.faceArc (⟨(s, w), hinc⟩ :
        ArcIndex 𝒦 𝒦')) := by
      rw [harc ⟨(s, w), hinc⟩]
      exact ⟨hw, hx.2⟩
    exact mem_iUnion.mpr ⟨⟨⟨(s, w), hinc⟩, rfl⟩, hxarc⟩
  exact (inter_comm _ _).trans
    (hS.inter_eq_empty_of_subset_iUnion
      (n := fun _ : ↥{a : ArcIndex 𝒦 𝒦' | a.1.1 = s} => 1)
      (C := fun a => src (Label.faceArc a.1)) hC (fun _ => le_rfl) hCS
      isOpen_interior hcov)

theorem section34_faceDisk_disjoint_graphSkeleton
    (hcut : CutFrame U 𝒦 𝒦' src srcBd)
    (hnbhd : section34CutNeighborhood src ∈ nhdsSet (graphSkeletonSpace 𝒦))
    (s : SimplexIndex 𝒦 3) :
    Disjoint (src (Label.faceDisk s)) (graphSkeletonSpace 𝒦) := by
  have hint : graphSkeletonSpace 𝒦 ⊆ interior (section34CutNeighborhood src) :=
    subset_interior_iff_mem_nhdsSet.mpr hnbhd
  refine Set.disjoint_left.mpr fun x hxd hxΓ => ?_
  have hx : x ∈ src (Label.faceDisk s) ∩ interior (section34CutNeighborhood src) :=
    ⟨hxd, hint hxΓ⟩
  rw [section34_faceDisk_inter_interior_cutNeighborhood_eq_empty hcut s] at hx
  exact hx

theorem section34_faceDisk_disjoint_of_ne
    (hcut : CutFrame U 𝒦 𝒦' src srcBd)
    (hnbhd : section34CutNeighborhood src ∈ nhdsSet (graphSkeletonSpace 𝒦))
    {s s' : SimplexIndex 𝒦 3} (hss : s ≠ s') :
    Disjoint (src (Label.faceDisk s)) (src (Label.faceDisk s')) := by
  classical
  have hbody := hcut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine Set.disjoint_left.mpr fun x hxs hxs' => ?_
  obtain ⟨p, hp, hpx⟩ : ∃ p ∈ convexHull ℝ (s.1 : Set Ea), 𝒦.map p = x := hbody s hxs
  obtain ⟨q, hq, hqx⟩ : ∃ q ∈ convexHull ℝ (s'.1 : Set Ea), 𝒦.map q = x := hbody s' hxs'
  have hpq : p = q :=
    𝒦.bijOn.injOn (Geometry.SimplicialComplex.convexHull_subset_space s.2.1 hp)
      (Geometry.SimplicialComplex.convexHull_subset_space s'.2.1 hq) (by rw [hpx, hqx])
  have hpu : p ∈ convexHull ℝ ((s.1 ∩ s'.1 : Finset Ea) : Set Ea) := by
    rw [Finset.coe_inter]
    exact 𝒦.complex.inter_subset_convexHull s.2.1 s'.2.1 ⟨hp, by rw [hpq]; exact hq⟩
  have hune : (s.1 ∩ s'.1).Nonempty :=
    Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨p, hpu⟩)
  have huface : s.1 ∩ s'.1 ∈ 𝒦.complex.faces :=
    Geometry.SimplicialComplex.down_closed s.2.1 Finset.inter_subset_left hune
  have hproper : s.1 ∩ s'.1 ≠ s.1 := by
    intro hcon
    refine hss (Subtype.ext ?_)
    have h1 : s.1 ⊆ s'.1 := by
      rw [← hcon]
      exact Finset.inter_subset_right
    exact Finset.eq_of_subset_of_card_le h1 (le_of_eq (by rw [s.2.2, s'.2.2]))
  have hcard : (s.1 ∩ s'.1).card ≤ 2 := by
    have hlt : (s.1 ∩ s'.1).card < s.1.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hproper⟩)
    rw [s.2.2] at hlt
    exact Nat.le_of_lt_succ hlt
  have hxbody : x ∈ simplexBody 𝒦 (s.1 ∩ s'.1) := by
    have hmem : 𝒦.map p ∈ 𝒦.map '' convexHull ℝ ((s.1 ∩ s'.1 : Finset Ea) : Set Ea) :=
      mem_image_of_mem _ hpu
    rw [hpx] at hmem
    exact hmem
  have hxΓ : x ∈ graphSkeletonSpace 𝒦 :=
    Set.mem_biUnion (t := fun t => simplexBody 𝒦 t)
      (show s.1 ∩ s'.1 ∈ {t : Finset Ea | t ∈ 𝒦.complex.faces ∧ t.card ≤ 2} from
        ⟨huface, hcard⟩) hxbody
  exact Set.disjoint_left.mp (section34_faceDisk_disjoint_graphSkeleton hcut hnbhd s) hxs hxΓ

theorem section34_faceArc_subset_faceDisk_iff
    (hcut : CutFrame U 𝒦 𝒦' src srcBd)
    (hnbhd : section34CutNeighborhood src ∈ nhdsSet (graphSkeletonSpace 𝒦))
    (a : ArcIndex 𝒦 𝒦') (s : SimplexIndex 𝒦 3) :
    src (Label.faceArc a) ⊆ src (Label.faceDisk s) ↔ a.1.1 = s := by
  have hcell := hcut.2.2.2.1
  have harc := hcut.2.2.2.2.2.2.2.2.2.1
  have hown : src (Label.faceArc a) ⊆ src (Label.faceDisk a.1.1) := by
    rw [harc a]
    exact inter_subset_right
  refine ⟨fun hsub => ?_, fun hEq => ?_⟩
  · by_contra hne
    obtain ⟨x, hx⟩ := (hcell (Label.faceArc a)).nonempty
    exact Set.disjoint_left.mp (section34_faceDisk_disjoint_of_ne hcut hnbhd hne)
      (hown hx) (hsub hx)
  · rw [harc a, hEq]
    exact inter_subset_right

end FaceArc

end DifferentialGeometry.Topology.PiecewiseLinear

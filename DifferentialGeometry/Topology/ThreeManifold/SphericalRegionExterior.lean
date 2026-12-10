module

public import DifferentialGeometry.Topology.Connected.CoverBySides
public import DifferentialGeometry.Topology.Manifold.InteriorImage
public import DifferentialGeometry.Topology.SphereSeparation.HalfSpaceClosure
public import DifferentialGeometry.Topology.SphereSeparation.NormalChartHalves
public import DifferentialGeometry.Topology.SphereSeparation.SideClosureDisjoint
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Analysis.Matrix.Continuity
public import DifferentialGeometry.Topology.ThreeManifold.SphereSeparation
public import DifferentialGeometry.Topology.ThreeManifold.SphericalRegion
public import DifferentialGeometry.Topology.VanKampen.SmoothSphereSeparation

@[expose] public section

noncomputable section

open Set Bundle Manifold
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

structure ExteriorRegions {P : EventData.OrientedThreeStage.{u}} (C : SmoothSphericalRegion P) where
  exterior : C.Boundary → SmoothSphericalRegion P
  cover : C.region ∪ (⋃ b, (exterior b).region) = univ
  intersection : ∀ b, (exterior b).region ∩ C.region =
    (Subtype.val : C.region → P.Carrier) '' Set.range (C.sphere b)
  boundary_eq : ∀ b,
    letI := (exterior b).charts
    letI := (exterior b).smooth
    (Subtype.val : (exterior b).region → P.Carrier) ''
      (𝓡∂ 3).boundary (exterior b).region =
        (Subtype.val : C.region → P.Carrier) '' Set.range (C.sphere b)
  disjoint : Pairwise fun b c => Disjoint (exterior b).region (exterior c).region

theorem nonempty_exteriorRegions_of_region_eq_univ (P : EventData.OrientedThreeStage.{u})
    (C : SmoothSphericalRegion P) [IsEmpty C.Boundary] (hregion : C.region = univ) :
    Nonempty (ExteriorRegions C) := by
  refine ⟨?_⟩
  refine ⟨fun b => isEmptyElim b, ?_, fun b => isEmptyElim b, fun b => isEmptyElim b,
    fun b => isEmptyElim b⟩
  rw [hregion]
  have hemp : (⋃ b : C.Boundary,
      (isEmptyElim b : SmoothSphericalRegion P).region) = (∅ : Set P.Carrier) := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x hx
    obtain ⟨b, -⟩ := Set.mem_iUnion.mp hx
    exact isEmptyElim b
  rw [hemp, Set.union_empty]

theorem rfs_exterior_branches_of_side_data (P : EventData.OrientedThreeStage.{u})
    (C : SmoothSphericalRegion P)
    (side : C.Boundary → SmoothSphericalRegion P)
    (hinter : ∀ b, (side b).region ∩ C.region =
      (Subtype.val : C.region → P.Carrier) '' Set.range (C.sphere b))
    (hbdry : ∀ b,
      letI := (side b).charts
      letI := (side b).smooth
      (Subtype.val : (side b).region → P.Carrier) ''
        (𝓡∂ 3).boundary (side b).region =
          (Subtype.val : C.region → P.Carrier) '' Set.range (C.sphere b))
    (hdisj : Pairwise fun b c => Disjoint (side b).region (side c).region)
    (hcover : C.region ∪ (⋃ b, (side b).region) = univ) :
    Nonempty (ExteriorRegions C) :=
  ⟨⟨side, hcover, hinter, hbdry, hdisj⟩⟩

theorem rfs_exterior_branches_of_boundary_sides (P : EventData.OrientedThreeStage.{u})
    (C : SmoothSphericalRegion P)
    (side : C.Boundary → Set P.Carrier)
    (hopen : ∀ b, IsOpen (side b))
    (hconn : ∀ b, IsConnected (side b))
    (hregion : ∀ b, side b ∩ C.region = ∅)
    (hclosure : ∀ b, closure (side b) = side b ∪
      Set.range (fun y : Sphere 2 => (C.sphere b y).1))
    (hnormal : ∀ b (x : Sphere 2),
      Nonempty (DifferentialGeometry.Topology.SphereSeparation.EmbeddedSphereSideNormalChart
        (fun y : Sphere 2 => (C.sphere b y).1) (side b) x))
    (hcover : C.region ∪ (⋃ b, closure (side b)) = univ) :
    Nonempty (ExteriorRegions C) := by
  classical
  have hsphere_mem : ∀ (b : C.Boundary) (y : Sphere 2),
      (C.sphere b y).1 ∈ closure (side b) := fun b y => by
    rw [hclosure b]
    exact Or.inr (Set.mem_range_self y)
  let exteriorFun : C.Boundary → SmoothSphericalRegion P := fun b =>
    letI : ChartedSpace (EuclideanHalfSpace 3) ↥(closure (side b)) :=
      DifferentialGeometry.Topology.SphereSeparation.sideClosureChartedSpace
        (hopen b) (hclosure b) (hnormal b)
    letI : IsManifold (𝓡∂ 3) ∞ ↥(closure (side b)) :=
      DifferentialGeometry.Topology.SphereSeparation.sideClosureIsManifold
        (hopen b) (hclosure b) (hnormal b)
    let sphereMap : PUnit → C(Sphere 2, ↥(closure (side b))) := fun _ =>
      ⟨fun y => ⟨(C.sphere b y).1, hsphere_mem b y⟩,
        Continuous.subtype_mk (C.sphere_smooth b).contMDiff.continuous _⟩
    { region := closure (side b)
      compact := isClosed_closure.isCompact
      connected := (hconn b).closure
      charts := inferInstance
      smooth := inferInstance
      induced :=
        DifferentialGeometry.Topology.SphereSeparation.sideClosure_inclusion_isSmoothEmbedding
          (hopen b) (hclosure b) (hnormal b)
      interior_connected := by
        rw [DifferentialGeometry.Topology.SphereSeparation.sideClosure_interior_image
          (hopen b) (hclosure b) (hnormal b)]
        exact hconn b
      Boundary := PUnit
      finiteBoundary := inferInstance
      sphere := sphereMap
      sphere_smooth := fun _ => C.sphere_smooth b
      sphere_disjoint := fun b' d h => absurd (Subsingleton.elim b' d) h
      boundary_eq := by
        have himg := DifferentialGeometry.Topology.SphereSeparation.sideClosure_boundary_image
          (e := fun y : Sphere 2 => (C.sphere b y).1) (hopen b) (hclosure b) (hnormal b)
        have hiff : ∀ q : ↥(closure (side b)),
            q ∈ (𝓡∂ 3).boundary ↥(closure (side b)) ↔
              q.1 ∈ Set.range (fun y : Sphere 2 => (C.sphere b y).1) := by
          intro q
          constructor
          · intro hq
            rw [← himg]
            exact ⟨q, hq, rfl⟩
          · rintro ⟨y, hy⟩
            have hmem : (C.sphere b y).1 ∈
                (Subtype.val : ↥(closure (side b)) → P.Carrier) ''
                  (𝓡∂ 3).boundary ↥(closure (side b)) := by
              rw [himg]
              exact ⟨y, rfl⟩
            obtain ⟨q', hq', hq'val⟩ := hmem
            have hq'e : q' = q := Subtype.ext (hq'val.trans hy)
            rwa [hq'e] at hq'
        ext q
        rw [hiff q]
        simp only [Set.mem_iUnion, Set.mem_range]
        constructor
        · rintro ⟨y, hy⟩
          exact ⟨PUnit.unit, y, Subtype.ext hy⟩
        · rintro ⟨b', y, hy⟩
          exact ⟨y, congrArg Subtype.val hy⟩ }
  refine ⟨{ exterior := exteriorFun
            cover := ?_
            intersection := ?_
            boundary_eq := ?_
            disjoint := ?_ }⟩
  · simpa only [exteriorFun] using hcover
  · intro b
    change closure (side b) ∩ C.region =
      (Subtype.val : C.region → P.Carrier) '' Set.range (C.sphere b)
    rw [hclosure b, Set.union_inter_distrib_right, hregion b, Set.empty_union]
    have hsub : Set.range (fun y : Sphere 2 => (C.sphere b y).1) ⊆ C.region := by
      rintro x ⟨y, rfl⟩
      exact (C.sphere b y).2
    rw [Set.inter_eq_left.mpr hsub]
    rw [← Set.range_comp]
    rfl
  · intro b
    dsimp only [exteriorFun]
    rw [DifferentialGeometry.Topology.SphereSeparation.sideClosure_boundary_image
      (e := fun y : Sphere 2 => (C.sphere b y).1) (hopen b) (hclosure b) (hnormal b)]
    rw [← Set.range_comp]
    rfl
  · exact DifferentialGeometry.Topology.SphereSeparation.pairwise_disjoint_closure_of_isOpen_side
      (C := C.region)
      (sphere := fun b => Set.range (fun y : Sphere 2 => (C.sphere b y).1))
      hopen hconn (fun b x hx => by
          obtain ⟨y, rfl⟩ := hx
          exact (C.sphere b y).2)
      (fun b => Set.disjoint_iff_inter_eq_empty.mpr (hregion b)) hclosure
      (fun b d hbd => Set.disjoint_left.mpr fun x hx hx' => by
        obtain ⟨y, hy⟩ := hx
        obtain ⟨z, hz⟩ := hx'
        exact Set.disjoint_left.mp (C.sphere_disjoint hbd) ⟨y, rfl⟩
          ⟨z, Subtype.ext (hz.trans hy.symm)⟩)
      (fun b => ⟨(C.sphere b DifferentialGeometry.Topology.sphereTwoNorth).1,
        DifferentialGeometry.Topology.sphereTwoNorth, rfl⟩)

theorem exterior_branch_eq_of_mem (P : EventData.OrientedThreeStage.{u}) (C : SmoothSphericalRegion P)
    (E : ExteriorRegions C)
    {b d : C.Boundary} {x : P.Carrier} (hb : x ∈ (E.exterior b).region)
    (hd : x ∈ (E.exterior d).region) : b = d := by
  by_contra hne
  exact Set.disjoint_left.mp (E.disjoint hne) hb hd

theorem exists_exterior_of_notMem_region (P : EventData.OrientedThreeStage.{u}) (C : SmoothSphericalRegion P)
    (E : ExteriorRegions C)
    {x : P.Carrier} (hx : x ∉ C.region) : ∃ b, x ∈ (E.exterior b).region := by
  have h : x ∈ C.region ∪ ⋃ b, (E.exterior b).region := by
    rw [E.cover]
    trivial
  rcases h with h' | h'
  · exact absurd h' hx
  · exact Set.mem_iUnion.mp h'

theorem exterior_inter_region_subset_sphere (P : EventData.OrientedThreeStage.{u})
    (C : SmoothSphericalRegion P) (E : ExteriorRegions C) (b : C.Boundary) :
    (E.exterior b).region ∩ C.region ⊆
      (Subtype.val : C.region → P.Carrier) '' Set.range (C.sphere b) := by
  intro x hx
  rwa [E.intersection b] at hx

theorem nonempty_boundary_of_region_ne_univ (P : EventData.OrientedThreeStage.{u})
    (C : SmoothSphericalRegion P) (E : ExteriorRegions C) (h : C.region ≠ univ) :
    Nonempty C.Boundary := by
  by_contra h'
  have : IsEmpty C.Boundary := not_nonempty_iff.mp h'
  exact h (by have hc := E.cover; rw [Set.iUnion_of_empty, Set.union_empty] at hc; exact hc)

theorem exists_exterior_not_subset_region (P : EventData.OrientedThreeStage.{u})
    (C : SmoothSphericalRegion P) (E : ExteriorRegions C) (h : C.region ≠ univ) :
    ∃ b, ¬ (E.exterior b).region ⊆ C.region := by
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem C.region).mp h
  obtain ⟨b, hb⟩ := exists_exterior_of_notMem_region P C E hx
  exact ⟨b, fun hsub => hx (hsub hb)⟩

theorem exists_unique_exterior_of_notMem_region (P : EventData.OrientedThreeStage.{u})
    (C : SmoothSphericalRegion P) (E : ExteriorRegions C) {x : P.Carrier} (hx : x ∉ C.region) :
    ∃! b, x ∈ (E.exterior b).region :=
  ⟨Classical.choose (exists_exterior_of_notMem_region P C E hx),
    Classical.choose_spec (exists_exterior_of_notMem_region P C E hx),
    fun _ hd => exterior_branch_eq_of_mem P C E hd
      (Classical.choose_spec (exists_exterior_of_notMem_region P C E hx))⟩

theorem nonempty_smoothTwoSidedCollar_of_region (P : EventData.OrientedThreeStage.{u})
    (C : SmoothSphericalRegion P) (b : C.Boundary) :
    Nonempty (DifferentialGeometry.Topology.SmoothTwoSidedCollar
      (𝓡 2) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun y : Sphere 2 => (C.sphere b y).1)) :=
  DifferentialGeometry.Topology.exists_smoothTwoSidedCollar_of_smoothSphereEmbedding
    (fun y : Sphere 2 => (C.sphere b y).1) (C.sphere_smooth b)

theorem interiorImage_subset_compl_sphere (P : EventData.OrientedThreeStage.{u})
    (C : SmoothSphericalRegion P) (b : C.Boundary) :
    letI := C.charts
    letI := C.smooth
    (Subtype.val : C.region → P.Carrier) '' (𝓡∂ 3).interior C.region ⊆
      (Set.range (fun y : Sphere 2 => (C.sphere b y).1))ᶜ :=
  letI := C.charts
  letI := C.smooth
  fun _ hx =>
    let ⟨p, hp, hpx⟩ := hx
    hpx ▸ fun hrange =>
      let ⟨y, hy⟩ := hrange
      have hmem : C.sphere b y ∈ (𝓡∂ 3).boundary C.region :=
        C.boundary_eq ▸ Set.mem_iUnion.mpr ⟨b, Set.mem_range_self y⟩
      have hne : p = C.sphere b y := C.induced.isEmbedding.injective hy.symm
      (ModelWithCorners.disjoint_interior_boundary
        (I := (𝓡∂ 3)) (M := C.region)).le_bot ⟨hne ▸ hp, hmem⟩

theorem interiorImage_subset_side_of_union (P : EventData.OrientedThreeStage.{u})
    (C : SmoothSphericalRegion P) (b : C.Boundary) {B D : Set P.Carrier}
    (hBopen : IsOpen B) (hDopen : IsOpen D) (hdisjoint : Disjoint B D)
    (hunion : (Set.range (fun y : Sphere 2 => (C.sphere b y).1))ᶜ = B ∪ D) :
    letI := C.charts
    letI := C.smooth
    ((Subtype.val : C.region → P.Carrier) '' (𝓡∂ 3).interior C.region ⊆ B ∨
      (Subtype.val : C.region → P.Carrier) '' (𝓡∂ 3).interior C.region ⊆ D) :=
  letI := C.charts
  letI := C.smooth
  C.interior_connected.isPreconnected.subset_or_subset hBopen hDopen hdisjoint
    (hunion ▸ interiorImage_subset_compl_sphere P C b)

theorem interiorImage_subset_collar_side (P : EventData.OrientedThreeStage.{u}) (C : SmoothSphericalRegion P)
    [ConnectedSpace P.Carrier] [SimplyConnectedSpace P.Carrier]
    [LocallyPathConnectedSpace P.Carrier]
    (b : C.Boundary)
    (h : DifferentialGeometry.Topology.SmoothTwoSidedCollar (𝓡 2) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (fun y : Sphere 2 => (C.sphere b y).1)) :
    letI := C.charts
    letI := C.smooth
    ((Subtype.val : C.region → P.Carrier) '' (𝓡∂ 3).interior C.region ⊆
        h.toTwoSidedCollar.negativeSide ∨
      (Subtype.val : C.region → P.Carrier) '' (𝓡∂ 3).interior C.region ⊆
        h.toTwoSidedCollar.positiveSide) :=
  letI := C.charts
  letI := C.smooth
  interiorImage_subset_side_of_union P C b
    h.toTwoSidedCollar.isOpen_negativeSide
    h.toTwoSidedCollar.isOpen_positiveSide
    h.toTwoSidedCollar.disjoint_negativeSide_positiveSide
    h.toTwoSidedCollar.complement_eq_negativeSide_union_positiveSide

theorem exists_chartedSpace_closure_component_of_surgery_sphere
    (P : EventData.OrientedThreeStage.{0}) [SimplyConnectedSpace P.Carrier] (C : SmoothSphericalRegion P)
    (b : C.Boundary)
    (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (fun y : Sphere 2 => (C.sphere b y).1))
    (p : ((Set.range fun y : Sphere 2 => (C.sphere b y).1)ᶜ : Set P.Carrier)) :
    ∃ c : ChartedSpace (EuclideanHalfSpace 3)
        (closure (Subtype.val '' connectedComponent p) : Set P.Carrier),
      letI := c
      IsManifold (𝓡∂ 3) ∞ (closure (Subtype.val '' connectedComponent p) : Set P.Carrier) ∧
      ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val :
        (closure (Subtype.val '' connectedComponent p) : Set P.Carrier) → P.Carrier) ∧
      ∀ q : (closure (Subtype.val '' connectedComponent p) : Set P.Carrier),
        (𝓡∂ 3).IsBoundaryPoint q ↔
          (q : P.Carrier) ∈ Set.range (fun y : Sphere 2 => (C.sphere b y).1) :=
  DifferentialGeometry.Topology.VanKampen.exists_chartedSpace_closure_component_of_smoothSphereEmbedding
    (M := P.Carrier) he p

theorem smoothSphericalRegion_of_collar_side (P : EventData.OrientedThreeStage.{u})
    {e : Sphere 2 → P.Carrier}
    (he : IsSmoothEmbedding (𝓡 2) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ e)
    {B : Set P.Carrier} (hBopen : IsOpen B) (hBconn : IsConnected B)
    (hBclosure : closure B = B ∪ Set.range e)
    (normalChart : ∀ x : Sphere 2,
      Nonempty (DifferentialGeometry.Topology.SphereSeparation.EmbeddedSphereSideNormalChart
        e B x)) :
    Nonempty (SmoothSphericalRegion P) := by
  classical
  let chartsInst : ChartedSpace (EuclideanHalfSpace 3) ↥(closure B) :=
    DifferentialGeometry.Topology.SphereSeparation.sideClosureChartedSpace
      hBopen hBclosure normalChart
  let smoothInst : IsManifold (𝓡∂ 3) ∞ ↥(closure B) :=
    DifferentialGeometry.Topology.SphereSeparation.sideClosureIsManifold
      hBopen hBclosure normalChart
  have hcompact : IsCompact (closure B) := isClosed_closure.isCompact
  have hconn : IsConnected (closure B) := hBconn.closure
  have hinduced : IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (Subtype.val : ↥(closure B) → P.Carrier) :=
    DifferentialGeometry.Topology.SphereSeparation.sideClosure_inclusion_isSmoothEmbedding
      hBopen hBclosure normalChart
  have hinterior : IsConnected ((Subtype.val : ↥(closure B) → P.Carrier) ''
      (𝓡∂ 3).interior (closure B)) := by
    rw [DifferentialGeometry.Topology.SphereSeparation.sideClosure_interior_image
      hBopen hBclosure normalChart]
    exact hBconn
  have hsphere (y : Sphere 2) : e y ∈ closure B := hBclosure ▸ Or.inr ⟨y, rfl⟩
  let sphereMap : PUnit → C(Sphere 2, ↥(closure B)) := fun _ =>
    ⟨fun y => ⟨e y, hsphere y⟩, Continuous.subtype_mk he.contMDiff.continuous _⟩
  have hsphereMap_apply (b : PUnit) (y : Sphere 2) : (sphereMap b y).1 = e y := rfl
  have hsphere_smooth : ∀ b, IsSmoothEmbedding (𝓡 2) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (fun y : Sphere 2 => (sphereMap b y).1) := fun b => he
  have hbdy : (𝓡∂ 3).boundary (closure B) = ⋃ b, Set.range (sphereMap b) := by
    have himg := DifferentialGeometry.Topology.SphereSeparation.sideClosure_boundary_image
      hBopen hBclosure normalChart
    have hiff : ∀ q : ↥(closure B), q ∈ (𝓡∂ 3).boundary (closure B) ↔
        q.1 ∈ Set.range e := by
      intro q
      constructor
      · intro hq
        rw [← himg]
        exact ⟨q, hq, rfl⟩
      · rintro ⟨y, hy⟩
        have hmem : e y ∈ (Subtype.val : ↥(closure B) → P.Carrier) ''
            (𝓡∂ 3).boundary (closure B) := by
          rw [himg]
          exact ⟨y, rfl⟩
        obtain ⟨q', hq', hq'val⟩ := hmem
        have hq'e : q' = q := Subtype.ext (hq'val.trans hy)
        rwa [hq'e] at hq'
    ext q
    rw [hiff q]
    simp only [Set.mem_iUnion, Set.mem_range]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨PUnit.unit, y, Subtype.ext hy⟩
    · rintro ⟨b, y, hy⟩
      exact ⟨y, congrArg Subtype.val hy⟩
  exact ⟨{ region := closure B
           compact := hcompact
           connected := hconn
           charts := chartsInst
           smooth := smoothInst
           induced := hinduced
           interior_connected := hinterior
           Boundary := PUnit
           finiteBoundary := inferInstance
           sphere := sphereMap
           sphere_smooth := hsphere_smooth
           sphere_disjoint := fun b d h => absurd (Subsingleton.elim b d) h
           boundary_eq := hbdy }⟩

end DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Topology.ThreeManifold.SmoothSphericalRegion

universe u

noncomputable def interiorImage (P : EventData.OrientedThreeStage.{u})
    (C : SmoothSphericalRegion P) : Set P.Carrier :=
  letI := C.charts
  letI := C.smooth
  (Subtype.val : C.region → P.Carrier) '' (𝓡∂ 3).interior C.region

theorem region_eq_interiorImage_union_spheres {P : EventData.OrientedThreeStage.{u}}
    (C : SmoothSphericalRegion P) :
    C.region = C.interiorImage ∪ (⋃ b, Set.range (fun y : Sphere 2 => (C.sphere b y).1)) :=
  letI := C.charts
  letI := C.smooth
  let h := ModelWithCorners.interior_union_boundary_eq_univ (I := (𝓡∂ 3)) (M := C.region)
  let himg : (Subtype.val : C.region → P.Carrier) '' (𝓡∂ 3).interior C.region ∪
      (⋃ b, (Subtype.val : C.region → P.Carrier) '' Set.range (C.sphere b)) = C.region := by
    simpa only [Set.image_univ, Subtype.range_coe, Set.image_union, C.boundary_eq,
      Set.image_iUnion] using
      congrArg (fun s : Set C.region => (Subtype.val : C.region → P.Carrier) '' s) h
  have hgoal : (Subtype.val : C.region → P.Carrier) '' (𝓡∂ 3).interior C.region ∪
      (⋃ b, (Subtype.val : C.region → P.Carrier) '' Set.range (C.sphere b)) =
      C.interiorImage ∪ (⋃ b, Set.range (fun y : Sphere 2 => (C.sphere b y).1)) := by
    rw [SmoothSphericalRegion.interiorImage]
    congr 1
    exact Set.iUnion_congr fun b =>
      (Set.range_comp (Subtype.val : C.region → P.Carrier) (⇑(C.sphere b))).symm
  himg.symm.trans hgoal

theorem interiorImage_subset_region {P : EventData.OrientedThreeStage.{u}}
    (C : SmoothSphericalRegion P) : C.interiorImage ⊆ C.region :=
  letI := C.charts
  letI := C.smooth
  fun x hx => by
    obtain ⟨p, -, rfl⟩ := hx
    exact p.2

theorem isOpen_interiorImage {P : EventData.OrientedThreeStage.{u}}
    (C : SmoothSphericalRegion P) : IsOpen C.interiorImage :=
  letI := C.charts
  letI := C.smooth
  by
    have h := DifferentialGeometry.Topology.Manifold.isOpen_image_interior_of_isImmersion
      (I := (𝓡∂ 3)) (J := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) C.induced.isImmersion (by rfl)
    simpa only [SmoothSphericalRegion.interiorImage] using h

theorem interiorImage_subset_interior {P : EventData.OrientedThreeStage.{u}}
    (C : SmoothSphericalRegion P) : C.interiorImage ⊆ interior C.region :=
  interior_maximal C.interiorImage_subset_region C.isOpen_interiorImage

theorem closure_interiorImage_eq_region {P : EventData.OrientedThreeStage.{u}}
    (C : SmoothSphericalRegion P) : closure C.interiorImage = C.region :=
  letI := C.charts
  letI := C.smooth
  by
    have h := DifferentialGeometry.Topology.Manifold.closure_image_interior_eq_closure_range
      (I := (𝓡∂ 3)) (M := C.region)
    rw [SmoothSphericalRegion.interiorImage]
    exact h.trans C.compact.isClosed.closure_eq

theorem frontier_subset_spheres {P : EventData.OrientedThreeStage.{u}}
    (C : SmoothSphericalRegion P) :
    frontier C.region ⊆ ⋃ b, Set.range (fun y : Sphere 2 => (C.sphere b y).1) :=
  letI := C.charts
  letI := C.smooth
  fun x hx => by
    have hxR : x ∈ C.region := by
      have h1 : x ∈ closure C.region := hx.1
      rwa [C.compact.isClosed.closure_eq] at h1
    have h2 : x ∈ C.interiorImage ∪
        ⋃ b, Set.range (fun y : Sphere 2 => (C.sphere b y).1) := by
      rw [← C.region_eq_interiorImage_union_spheres]
      exact hxR
    rcases h2 with h | h
    · exact absurd (C.interiorImage_subset_interior h) hx.2
    · exact h

end DifferentialGeometry.Topology.ThreeManifold.SmoothSphericalRegion

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

structure SphericalSide {P : EventData.OrientedThreeStage.{u}} (C : SmoothSphericalRegion P)
    (b : C.Boundary) where
  outer : Set P.Carrier
  inner : Set P.Carrier
  isOpen_outer : IsOpen outer
  isOpen_inner : IsOpen inner
  isConnected_outer : IsConnected outer
  isConnected_inner : IsConnected inner
  disjoint_outer_inner : Disjoint outer inner
  disjoint_outer_region : Disjoint outer C.region
  union_eq_compl : outer ∪ inner = (Set.range (fun y : Sphere 2 => (C.sphere b y).1))ᶜ
  closure_outer : closure outer = outer ∪ Set.range (fun y : Sphere 2 => (C.sphere b y).1)
  closure_inner : closure inner = inner ∪ Set.range (fun y : Sphere 2 => (C.sphere b y).1)
  interiorImage_subset_inner : C.interiorImage ⊆ inner

namespace SphericalSide

variable {P : EventData.OrientedThreeStage.{u}} {C : SmoothSphericalRegion P} {b : C.Boundary}

theorem outer_subset_compl (d : SphericalSide C b) :
    d.outer ⊆ (Set.range (fun y : Sphere 2 => (C.sphere b y).1))ᶜ :=
  fun _ hx => d.union_eq_compl ▸ Set.mem_union_left _ hx

theorem inner_subset_compl (d : SphericalSide C b) :
    d.inner ⊆ (Set.range (fun y : Sphere 2 => (C.sphere b y).1))ᶜ :=
  fun _ hx => d.union_eq_compl ▸ Set.mem_union_right _ hx

theorem disjoint_outer_range (d : SphericalSide C b) :
    Disjoint d.outer (Set.range (fun y : Sphere 2 => (C.sphere b y).1)) :=
  Set.disjoint_left.mpr fun _ hx hy => d.outer_subset_compl hx hy

theorem disjoint_inner_range (d : SphericalSide C b) :
    Disjoint d.inner (Set.range (fun y : Sphere 2 => (C.sphere b y).1)) :=
  Set.disjoint_left.mpr fun _ hx hy => d.inner_subset_compl hx hy

theorem exists_nhds_inter_compl_region_subset (d : SphericalSide C b) (y : Sphere 2) :
    ∃ U ∈ 𝓝 (C.sphere b y).1, U ∩ C.regionᶜ ⊆ d.outer := by
  classical
  let finBdry : Fintype C.Boundary := C.finiteBoundary
  let e : Sphere 2 → P.Carrier := fun y => (C.sphere b y).1
  let other : Set P.Carrier := ⋃ d' : {d' : C.Boundary // d' ≠ b},
    Set.range (fun y : Sphere 2 => (C.sphere d'.1 y).1)
  have hclosed : IsClosed other := by
    refine isClosed_iUnion_of_finite fun d' : {d' : C.Boundary // d' ≠ b} => ?_
    exact DifferentialGeometry.Topology.SphereSeparation.isClosed_range_sphereTwo_of_isSmoothEmbedding
      (C.sphere_smooth d'.1)
  have hyO : e y ∈ otherᶜ := by
    intro hmem
    obtain ⟨d', hd'⟩ := Set.mem_iUnion.mp hmem
    obtain ⟨y', hy'⟩ := hd'
    exact Set.disjoint_left.mp (C.sphere_disjoint d'.2) ⟨y', rfl⟩
      ⟨y, Subtype.ext hy'.symm⟩
  obtain ⟨c, hcpos, hcneg, hcO⟩ :=
    DifferentialGeometry.Topology.SphereSeparation.exists_normalChart_connectedHalves_subset
      (C.sphere_smooth b) y hclosed.isOpen_compl hyO
  have hVfront : c.neighborhood ∩ frontier C.region ⊆
      Set.range (fun y : Sphere 2 => (C.sphere b y).1) := by
    rintro z ⟨hzV, hzfront⟩
    obtain ⟨d', hd'⟩ := Set.mem_iUnion.mp (C.frontier_subset_spheres hzfront)
    by_cases hdb : d' = b
    · subst hdb
      exact hd'
    · exact absurd (Set.mem_iUnion.mpr ⟨⟨d', hdb⟩, hd'⟩) (hcO hzV)
  have hpos : c.positiveHalf ⊆ d.outer ∨ c.positiveHalf ⊆ d.inner :=
    hcpos.isPreconnected.subset_or_subset d.isOpen_outer d.isOpen_inner d.disjoint_outer_inner
      fun z hz => d.union_eq_compl.symm ▸ c.positiveHalf_subset_compl_range hz
  have hneg : c.negativeHalf ⊆ d.outer ∨ c.negativeHalf ⊆ d.inner :=
    hcneg.isPreconnected.subset_or_subset d.isOpen_outer d.isOpen_inner d.disjoint_outer_inner
      fun z hz => d.union_eq_compl.symm ▸ c.negativeHalf_subset_compl_range hz
  have hnotbothOuter : ¬ (c.positiveHalf ⊆ d.outer ∧ c.negativeHalf ⊆ d.outer) :=
    (DifferentialGeometry.Topology.SphereSeparation.not_both_normalHalves_subset_of_twoSidedCover
      d.disjoint_outer_inner d.union_eq_compl d.closure_outer d.closure_inner c).1
  have hnotbothInner : ¬ (c.positiveHalf ⊆ d.inner ∧ c.negativeHalf ⊆ d.inner) :=
    (DifferentialGeometry.Topology.SphereSeparation.not_both_normalHalves_subset_of_twoSidedCover
      d.disjoint_outer_inner d.union_eq_compl d.closure_outer d.closure_inner c).2
  have hycl : e y ∈ closure C.interiorImage := by
    rw [C.closure_interiorImage_eq_region]
    exact (C.sphere b y).2
  obtain ⟨q, hqV, hqW⟩ :=
    mem_closure_iff.mp hycl c.neighborhood c.isOpen_neighborhood c.image_mem_neighborhood
  have hqinner : q ∈ d.inner := d.interiorImage_subset_inner hqW
  have hqnotrange : q ∉ Set.range (fun y : Sphere 2 => (C.sphere b y).1) :=
    d.inner_subset_compl hqinner
  have hqhalves : q ∈ c.positiveHalf ∪ c.negativeHalf := by
    rw [← c.neighborhood_diff_range_eq_halves]
    exact ⟨hqV, hqnotrange⟩
  have contains : ∀ {H : Set P.Carrier}, IsPreconnected H → H ⊆ c.neighborhood →
      H ⊆ (Set.range (fun y : Sphere 2 => (C.sphere b y).1))ᶜ →
      (H ∩ C.interiorImage).Nonempty → H ⊆ C.region := by
    intro H hHpre hHV hHrange hneW
    have hdisj : Disjoint H (frontier C.region) :=
      Set.disjoint_left.mpr fun z hzH hzfront =>
        hHrange hzH (hVfront ⟨hHV hzH, hzfront⟩)
    have hne : (H ∩ C.region).Nonempty :=
      hneW.imp fun z hz => ⟨hz.1, C.interiorImage_subset_region hz.2⟩
    exact (DifferentialGeometry.Topology.isPreconnected_subset_interior_of_meets_of_disjoint_frontier
      hHpre hne hdisj).trans interior_subset
  rcases hqhalves with hqpos | hqneg
  · have hposInner : c.positiveHalf ⊆ d.inner := by
      rcases hpos with h | h
      · exact absurd ⟨h hqpos, hqinner⟩ fun hbad => d.disjoint_outer_inner.le_bot hbad
      · exact h
    have hnegOuter : c.negativeHalf ⊆ d.outer := by
      rcases hneg with h | h
      · exact h
      · exact absurd ⟨hposInner, h⟩ hnotbothInner
    have hposregion : c.positiveHalf ⊆ C.region :=
      contains hcpos.isPreconnected (fun z hz => hz.1)
        c.positiveHalf_subset_compl_range ⟨q, hqpos, hqW⟩
    refine ⟨c.neighborhood, c.isOpen_neighborhood.mem_nhds c.image_mem_neighborhood, ?_⟩
    rintro z ⟨hzV, hzRc⟩
    have hznotrange : z ∉ Set.range (fun y : Sphere 2 => (C.sphere b y).1) := by
      rintro ⟨y', hy'⟩
      exact hzRc (hy' ▸ (C.sphere b y').2)
    have hzhalves : z ∈ c.positiveHalf ∪ c.negativeHalf := by
      rw [← c.neighborhood_diff_range_eq_halves]
      exact ⟨hzV, hznotrange⟩
    rcases hzhalves with hz | hz
    · exact absurd (hposregion hz) hzRc
    · exact hnegOuter hz
  · have hnegInner : c.negativeHalf ⊆ d.inner := by
      rcases hneg with h | h
      · exact absurd ⟨h hqneg, hqinner⟩ fun hbad => d.disjoint_outer_inner.le_bot hbad
      · exact h
    have hposOuter : c.positiveHalf ⊆ d.outer := by
      rcases hpos with h | h
      · exact h
      · exact absurd ⟨h, hnegInner⟩ hnotbothInner
    have hnegregion : c.negativeHalf ⊆ C.region :=
      contains hcneg.isPreconnected (fun z hz => hz.1)
        c.negativeHalf_subset_compl_range ⟨q, hqneg, hqW⟩
    refine ⟨c.neighborhood, c.isOpen_neighborhood.mem_nhds c.image_mem_neighborhood, ?_⟩
    rintro z ⟨hzV, hzRc⟩
    have hznotrange : z ∉ Set.range (fun y : Sphere 2 => (C.sphere b y).1) := by
      rintro ⟨y', hy'⟩
      exact hzRc (hy' ▸ (C.sphere b y').2)
    have hzhalves : z ∈ c.positiveHalf ∪ c.negativeHalf := by
      rw [← c.neighborhood_diff_range_eq_halves]
      exact ⟨hzV, hznotrange⟩
    rcases hzhalves with hz | hz
    · exact hposOuter hz
    · exact absurd (hnegregion hz) hzRc

end SphericalSide

theorem exists_sphericalSide (P : EventData.OrientedThreeStage.{u}) [ConnectedSpace P.Carrier]
    [SimplyConnectedSpace P.Carrier] (C : SmoothSphericalRegion P) (b : C.Boundary) :
    Nonempty (SphericalSide C b) := by
  classical
  obtain ⟨U, V, hUopen, hVopen, hUconn, hVconn, hUVdisj, hUVunion,
    hUclosure, hVclosure⟩ :=
    DifferentialGeometry.Topology.ThreeManifold.exists_twoSidedSeparation_of_smoothSphere
      (fun y : Sphere 2 => (C.sphere b y).1) (C.sphere_smooth b)
  have hWsub : C.interiorImage ⊆
      (Set.range fun y : Sphere 2 => (C.sphere b y).1)ᶜ :=
    DifferentialGeometry.Topology.ThreeManifold.interiorImage_subset_compl_sphere P C b
  have hsplit : C.interiorImage ⊆ U ∨ C.interiorImage ⊆ V :=
    C.interior_connected.isPreconnected.subset_or_subset hUopen hVopen hUVdisj
      (hUVunion ▸ hWsub)
  have hregion (S T : Set P.Carrier) (hST : Disjoint S T)
      (hSsub : S ⊆ (Set.range fun y : Sphere 2 => (C.sphere b y).1)ᶜ)
      (hTcl : closure T = T ∪ Set.range (fun y : Sphere 2 => (C.sphere b y).1))
      (hW : C.interiorImage ⊆ T) : Disjoint S C.region := by
    refine Set.disjoint_left.mpr fun x hxS hxR => ?_
    have hxcl : x ∈ closure T := by
      apply closure_mono hW
      rw [C.closure_interiorImage_eq_region]
      exact hxR
    rw [hTcl] at hxcl
    rcases hxcl with hxT | hxrange
    · exact hST.le_bot ⟨hxS, hxT⟩
    · exact hSsub hxS hxrange
  rcases hsplit with hW | hW
  · refine ⟨SphericalSide.mk V U hVopen hUopen hVconn hUconn hUVdisj.symm
      (hregion V U hUVdisj.symm (hUVunion ▸ Set.subset_union_right) hUclosure hW) ?_
      hVclosure hUclosure hW⟩
    rw [Set.union_comm]
    exact hUVunion
  · refine ⟨SphericalSide.mk U V hUopen hVopen hUconn hVconn hUVdisj
      (hregion U V hUVdisj (hUVunion ▸ Set.subset_union_left) hVclosure hW) hUVunion
      hUclosure hVclosure hW⟩

noncomputable def sphericalSide (P : EventData.OrientedThreeStage.{u}) [ConnectedSpace P.Carrier]
    [SimplyConnectedSpace P.Carrier] (C : SmoothSphericalRegion P) (b : C.Boundary) :
    SphericalSide C b :=
  Classical.choice (exists_sphericalSide P C b)

theorem exists_exteriorRegions (P : EventData.OrientedThreeStage.{u}) [ConnectedSpace P.Carrier]
    [SimplyConnectedSpace P.Carrier] (C : SmoothSphericalRegion P) :
    Nonempty (DifferentialGeometry.Topology.ThreeManifold.ExteriorRegions C) := by
  classical
  let : LocallyConnectedSpace P.Carrier :=
    ChartedSpace.locallyConnectedSpace ThreeSpace P.Carrier
  refine DifferentialGeometry.Topology.ThreeManifold.rfs_exterior_branches_of_boundary_sides P C
    (fun b => (sphericalSide P C b).outer)
    (fun b => (sphericalSide P C b).isOpen_outer)
    (fun b => (sphericalSide P C b).isConnected_outer)
    (fun b => Set.disjoint_iff_inter_eq_empty.mp (sphericalSide P C b).disjoint_outer_region)
    (fun b => (sphericalSide P C b).closure_outer) ?_ ?_
  · intro b x
    exact DifferentialGeometry.Topology.SphereSeparation.exists_embeddedSphereSideNormalChart_of_isOpen_side
      (C.sphere_smooth b) (sphericalSide P C b).isOpen_outer
      (sphericalSide P C b).isOpen_inner (sphericalSide P C b).outer_subset_compl
      (sphericalSide P C b).disjoint_outer_inner (sphericalSide P C b).union_eq_compl
      (sphericalSide P C b).closure_outer (sphericalSide P C b).closure_inner x
  · refine DifferentialGeometry.Topology.union_iUnion_closure_eq_univ_of_local_side
      (fun b => Set.range (fun y : Sphere 2 => (C.sphere b y).1))
      (fun b => (sphericalSide P C b).outer) C.region C.compact.isClosed C.connected.nonempty
      C.frontier_subset_spheres (fun b => (sphericalSide P C b).isOpen_outer) ?_ ?_
    · intro b z hz
      rw [(sphericalSide P C b).closure_outer] at hz
      rcases hz.1 with h | h
      · exact h
      · obtain ⟨y, hy⟩ := h
        exact absurd (hy ▸ (C.sphere b y).2) hz.2
    · intro b p hp
      obtain ⟨y, rfl⟩ := hp
      exact (sphericalSide P C b).exists_nhds_inter_compl_region_subset y

end DifferentialGeometry.Topology.ThreeManifold

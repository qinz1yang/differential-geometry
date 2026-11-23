module

public import DifferentialGeometry.Analysis.Calculus.RealInequalities
public import DifferentialGeometry.Topology.Manifold.ImmersionImageNhds
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Gluing
public import DifferentialGeometry.Topology.FundamentalGroup.Retraction
public import DifferentialGeometry.Topology.Manifold.Components
public import DifferentialGeometry.Topology.Manifold.ClosedBall.BallChart
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.Defs
public import DifferentialGeometry.Topology.ThreeManifold.CutCap
public import DifferentialGeometry.Topology.ThreeManifold.CapAnnulusInterior
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.CutCapCompletion
public import DifferentialGeometry.Topology.VanKampen.EmbeddedCell
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryGeneration
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapComponentLabel
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreSelection
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CuttingSphereTwoSidedCollar
public import DifferentialGeometry.Topology.ClopenSubtypeFrontier
public import DifferentialGeometry.Topology.VanKampen.SigmaBoundaryCollars
public import DifferentialGeometry.Topology.Sphere.SphereSimplyConnected
public import DifferentialGeometry.Topology.VanKampen.BoundaryCollarInjection
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.LocallyConvex
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

section capFundamentalGroup

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCapping

universe u

private theorem bijective_map_val_of_isClopen {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsClopen U) (x : U) :
    Bijective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) x) := by
  classical
  constructor
  · have hr (p : X) : U.piecewise id (fun _ => x.val) p ∈ U := by
      by_cases hp : p ∈ U
      · rw [Set.piecewise_eq_of_mem _ _ _ hp]
        exact hp
      · rw [Set.piecewise_eq_of_notMem _ _ _ hp]
        exact x.2
    let r : C(X, U) :=
      ⟨Set.codRestrict (U.piecewise id (fun _ => x.val)) U hr,
        (Continuous.piecewise (fun p hp => by simp [hU.frontier_eq] at hp) continuous_id
          continuous_const).codRestrict _⟩
    refine injective_fundamentalGroup_map_of_leftInverse _ r ?_ x
    intro u
    apply Subtype.ext
    change U.piecewise id (fun _ => x.val) u.val = u.val
    exact Set.piecewise_eq_of_mem _ _ _ u.2
  · intro p
    induction p using Path.Homotopic.Quotient.ind with
    | mk γ =>
      have hγ (t) : γ t ∈ U :=
        (isConnected_range γ.continuous).isPreconnected.subset_isClopen hU
          ⟨x.val, ⟨0, γ.source⟩, x.2⟩ ⟨t, rfl⟩
      let δ : Path x x :=
        { toFun := fun t => ⟨γ t, hγ t⟩
          continuous_toFun := γ.continuous.subtype_mk hγ
          source' := Subtype.ext γ.source
          target' := Subtype.ext γ.target }
      refine ⟨Path.Homotopic.Quotient.mk δ, ?_⟩
      change Path.Homotopic.Quotient.mk (δ.map continuous_subtype_val) =
        Path.Homotopic.Quotient.mk γ
      congr 1

private theorem bijective_map_inclusion_of_cell {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {Z Z' : Set Y} (hZ : Z ⊆ Z') (c : ClosedCell 3 → Y) (hc : Injective c)
    (hcont : Continuous c) (hrange : range c ⊆ Z')
    (hopen : IsOpen (c '' {z | ‖z.val‖ < 1}))
    (hcompl : ∀ y ∈ Z', y ∈ Z ↔ y ∉ c '' {z | ‖z.val‖ < 1}) (hpc : IsPathConnected Z)
    (x : Z) :
    Bijective
      (FundamentalGroup.map (⟨inclusion hZ, continuous_inclusion hZ⟩ : C(Z, Z')) x) := by
  let c' : ClosedCell 3 → Z' := fun z => ⟨c z, hrange ⟨z, rfl⟩⟩
  have hc' : Injective c' := fun a b h => hc (congrArg Subtype.val h)
  have hcont' : Continuous c' := hcont.subtype_mk _
  have hint : ThreeManifold.embeddedCellInteriorImage c' =
      Subtype.val ⁻¹' (c '' {z | ‖z.val‖ < 1}) := by
    ext y
    constructor
    · rintro ⟨d, ⟨a, rfl⟩, rfl⟩
      exact ⟨cellInteriorInclusion 3 a, a.2, rfl⟩
    · rintro ⟨d, hd, hdy⟩
      exact ⟨d, ⟨⟨d.val, hd⟩, rfl⟩, Subtype.ext hdy⟩
  have hopen' : IsOpen (ThreeManifold.embeddedCellInteriorImage c') := by
    rw [hint]
    exact hopen.preimage continuous_subtype_val
  have hmem (y : Z') : y ∈ ThreeManifold.embeddedCellComplement c' ↔ y.val ∈ Z := by
    rw [hcompl y.val y.2]
    change y ∉ ThreeManifold.embeddedCellInteriorImage c' ↔ _
    rw [hint]
    rfl
  let φ : Z ≃ₜ ThreeManifold.embeddedCellComplement c' :=
    { toFun := fun z => ⟨⟨z.val, hZ z.2⟩, (hmem _).mpr z.2⟩
      invFun := fun y => ⟨y.val.val, (hmem y.val).mp y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have : PathConnectedSpace Z := isPathConnected_iff_pathConnectedSpace.mp hpc
  have : PathConnectedSpace (ThreeManifold.embeddedCellComplement c') :=
    φ.surjective.pathConnectedSpace φ.continuous
  have hfac : (⟨inclusion hZ, continuous_inclusion hZ⟩ : C(Z, Z')) =
      (ThreeManifold.embeddedCellComplementInclusion c').comp (φ : C(Z, _)) := by
    ext z
    rfl
  rw [hfac, fundamentalGroup_map_comp]
  exact (ThreeManifold.fundamentalGroup_embeddedCellComplementInclusion_bijective c' hc' hcont'
    hopen' (φ x)).comp (bijective_fundamentalGroupMap_homeomorph φ x)

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

include C in
private theorem locallyPathConnectedSpace_core : LocallyPathConnectedSpace T.core := by
  let _ := C.coreCharts
  let _ : LocallyPathConnectedSpace (EuclideanHalfSpace 3) :=
    (EuclideanHalfSpace.convex (n := 3)).locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) T.core

private theorem coreBoundarySphere_mem_connectedComponent {x : T.core} {b : T.Boundary}
    (hb : ∃ z, T.coreBoundarySphere b z ∈ connectedComponent x) (z) :
    T.coreBoundarySphere b z ∈ connectedComponent x := by
  obtain ⟨z₀, hz₀⟩ := hb
  have hdim : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank]
    norm_num
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere hdim _ zero_le_one)
  have hsub := (isConnected_range (T.coreBoundarySphere b).continuous).isPreconnected
    |>.subset_connectedComponent ⟨z₀, rfl⟩
  rw [← connectedComponent_eq hz₀] at hsub
  exact hsub ⟨z, rfl⟩

private theorem exists_eq_coreBoundarySphere_of_cap_eq (b : T.Boundary) {z : ClosedCell 3}
    {d : T.core} (h : C.cap b z = C.coreInclusion d) :
    ∃ w, d = T.coreBoundarySphere b w := by
  let _ := C.coreCharts
  let _ := C.coreSmooth
  obtain ⟨w, rfl⟩ := C.eq_sphereToClosedCell_of_cap_mem_coreImage b ⟨d, h.symm⟩
  exact ⟨C.attaching b w, C.core_embedding.isEmbedding.injective
    (h.symm.trans (C.boundary_eq b w))⟩

private theorem isPathConnected_range_cap (b : T.Boundary) :
    IsPathConnected (range (C.cap b)) := by
  have : PathConnectedSpace (ClosedCell 3) := by
    apply isPathConnected_iff_pathConnectedSpace.mp
    have hcell : ({x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ≤ 1} : Set _) =
        Metric.closedBall 0 1 := by
      ext x
      simp
    change IsPathConnected {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ≤ 1}
    rw [hcell]
    exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).isPathConnected ⟨0, by simp⟩
  exact isPathConnected_range (C.cap b).continuous

private def capPiece (x : T.core) (s : Finset T.Boundary) : Set N.Carrier :=
  C.coreInclusion '' connectedComponent x ∪ ⋃ b ∈ s, range (C.cap b)

private theorem capPiece_insert [DecidableEq T.Boundary] (x : T.core) (s : Finset T.Boundary)
    (b : T.Boundary) : C.capPiece x (insert b s) = C.capPiece x s ∪ range (C.cap b) := by
  ext y
  simp only [capPiece, Finset.set_biUnion_insert, mem_union]
  tauto

private def coreToPiece (x : T.core) (s : Finset T.Boundary) :
    C(connectedComponent x, C.capPiece x s) :=
  ⟨fun y => ⟨C.coreInclusion y, Or.inl (mem_image_of_mem _ y.2)⟩,
    (C.coreInclusion.continuous.comp continuous_subtype_val).subtype_mk _⟩

private theorem capPiece_attach (x : T.core) (s : Finset T.Boundary)
    (hs : ∀ b ∈ s, ∃ z, T.coreBoundarySphere b z ∈ connectedComponent x) :
    IsPathConnected (C.capPiece x s) ∧
      Bijective (FundamentalGroup.map (C.coreToPiece x s) ⟨x, mem_connectedComponent⟩) := by
  classical
  let _ := C.locallyPathConnectedSpace_core
  let _ := C.coreCharts
  let _ := C.coreSmooth
  let _ : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) := Handle.closedCellChartedSpaceSucc 2
  let _ : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) := Handle.closedCellIsManifold 2
  induction s using Finset.induction_on with
  | empty =>
    have hset : C.capPiece x ∅ = C.coreInclusion '' connectedComponent x := by
      simp [capPiece]
    have hD : IsPathConnected (connectedComponent x) := by
      rw [← pathComponent_eq_connectedComponent]
      exact isPathConnected_pathComponent
    refine ⟨hset ▸ hD.image C.coreInclusion.continuous, ?_⟩
    have he : Topology.IsEmbedding (C.coreToPiece x ∅) :=
      (C.core_embedding.isEmbedding.comp Topology.IsEmbedding.subtypeVal).codRestrict
        (C.capPiece x ∅) (fun y => Or.inl (mem_image_of_mem _ y.2))
    have hsurj : Surjective (C.coreToPiece x ∅) := by
      rintro ⟨y, hy⟩
      rw [hset] at hy
      obtain ⟨d, hd, rfl⟩ := hy
      exact ⟨⟨d, hd⟩, rfl⟩
    have heq : ((he.toHomeomorphOfSurjective hsurj : _ ≃ₜ _) : C(_, _)) =
        C.coreToPiece x ∅ := by
      ext
      rfl
    rw [← heq]
    exact bijective_fundamentalGroupMap_homeomorph _ _
  | insert b s hb ih =>
    have hs' : ∀ b ∈ s, ∃ z, T.coreBoundarySphere b z ∈ connectedComponent x :=
      fun b' hb' => hs b' (Finset.mem_insert_of_mem hb')
    obtain ⟨hpc, hbij⟩ := ih hs'
    have hbD := hs b (Finset.mem_insert_self b s)
    have hZ : C.capPiece x s ⊆ C.capPiece x (insert b s) := by
      rw [C.capPiece_insert]
      exact subset_union_left
    have hrange : range (C.cap b) ⊆ C.capPiece x (insert b s) := by
      rw [C.capPiece_insert]
      exact subset_union_right
    let w₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    have hmeet : (C.capPiece x s ∩ range (C.cap b)).Nonempty := by
      refine ⟨C.cap b (sphereToClosedCell w₀), ?_, ⟨_, rfl⟩⟩
      rw [C.boundary_eq b w₀]
      exact Or.inl ⟨_, coreBoundarySphere_mem_connectedComponent hbD _, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [C.capPiece_insert]
      exact hpc.union (C.isPathConnected_range_cap b) hmeet
    · have hopen : IsOpen (C.cap b '' {z | ‖z.val‖ < 1}) := by
        rw [← C.capBallChart_target]
        exact (C.capBallChart b).chart.open_target
      have hcompl : ∀ y ∈ C.capPiece x (insert b s),
          y ∈ C.capPiece x s ↔ y ∉ C.cap b '' {z | ‖z.val‖ < 1} := by
        intro y hy
        constructor
        · rintro (⟨d, hd, rfl⟩ | hy') hint
          · have hm : C.coreInclusion d ∈
                (C.cap b) '' {z : ClosedCell 3 | ‖z.1‖ < 1} ∩ range C.coreInclusion :=
              ⟨hint, d, rfl⟩
            rw [C.cap_interiorImage_disjoint_coreImage b] at hm
            exact hm
          · obtain ⟨b', hb', hyb'⟩ := mem_iUnion₂.mp hy'
            have hne : b' ≠ b := fun h => hb (h ▸ hb')
            obtain ⟨z, -, hz⟩ := hint
            exact Set.disjoint_left.mp (C.cap_disjoint hne) hyb' ⟨z, hz⟩
        · intro hnot
          rw [C.capPiece_insert] at hy
          rcases hy with hy | ⟨z, rfl⟩
          · exact hy
          · have hz : ‖z.val‖ = 1 := le_antisymm z.2 (not_lt.mp fun h => hnot ⟨z, h, rfl⟩)
            let w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
              ⟨z.val, by simpa using hz⟩
            have hw : sphereToClosedCell w = z := Subtype.ext rfl
            rw [← hw, C.boundary_eq b w]
            exact Or.inl ⟨_, coreBoundarySphere_mem_connectedComponent hbD _, rfl⟩
      have hfac : C.coreToPiece x (insert b s) =
          (⟨inclusion hZ, continuous_inclusion hZ⟩ : C(_, _)).comp (C.coreToPiece x s) := by
        ext
        rfl
      rw [hfac, fundamentalGroup_map_comp]
      exact (bijective_map_inclusion_of_cell hZ (C.cap b) (C.cap_embedding b).isEmbedding.injective
        (C.cap b).continuous hrange hopen hcompl hpc _).comp hbij

private theorem isClopen_capPiece (x : T.core) (s : Finset T.Boundary)
    (hs : ∀ b, b ∈ s ↔ ∃ z, T.coreBoundarySphere b z ∈ connectedComponent x) :
    IsClopen (C.capPiece x s) := by
  let _ := C.locallyPathConnectedSpace_core
  let _ := C.coreCharts
  let _ := C.coreSmooth
  let _ : CompactSpace T.core := isCompact_iff_compactSpace.mp C.core_compact
  let W : Set N.Carrier :=
    C.coreInclusion '' (connectedComponent x)ᶜ ∪ ⋃ (b) (_ : b ∉ s), range (C.cap b)
  have hinj := C.core_embedding.isEmbedding.injective
  have hcover : ∀ y, y ∈ C.capPiece x s ∨ y ∈ W := by
    intro y
    have hy : y ∈ range C.coreInclusion ∪ ⋃ b, range (C.cap b) := by
      rw [C.exhaustive]
      trivial
    rcases hy with ⟨d, rfl⟩ | hy
    · by_cases hd : d ∈ connectedComponent x
      · exact Or.inl (Or.inl ⟨d, hd, rfl⟩)
      · exact Or.inr (Or.inl ⟨d, hd, rfl⟩)
    · obtain ⟨b, hb⟩ := mem_iUnion.mp hy
      by_cases hbs : b ∈ s
      · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨b, hbs, hb⟩))
      · exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨b, hbs, hb⟩))
  have hdisj : ∀ y, y ∈ C.capPiece x s → y ∉ W := by
    rintro y (⟨d, hd, rfl⟩ | hy) (⟨d', hd', hdd⟩ | hy')
    · exact hd' (by rw [hinj hdd]; exact hd)
    · obtain ⟨b, hbs, z, hz⟩ := mem_iUnion₂.mp hy'
      obtain ⟨w, rfl⟩ := C.exists_eq_coreBoundarySphere_of_cap_eq b hz
      exact hbs ((hs b).mpr ⟨w, hd⟩)
    · obtain ⟨b, hbs, z, hz⟩ := mem_iUnion₂.mp hy
      obtain ⟨w, rfl⟩ := C.exists_eq_coreBoundarySphere_of_cap_eq b (hz.trans hdd.symm)
      exact hd' (coreBoundarySphere_mem_connectedComponent ((hs b).mp hbs) w)
    · obtain ⟨b, hbs, hyb⟩ := mem_iUnion₂.mp hy
      obtain ⟨b', hbs', hyb'⟩ := mem_iUnion₂.mp hy'
      have hne : b ≠ b' := fun h => hbs' (h ▸ hbs)
      exact Set.disjoint_left.mp (C.cap_disjoint hne) hyb hyb'
  have hDopen : IsOpen (connectedComponent x) := isOpen_connectedComponent
  have hcompactZ : IsCompact (C.capPiece x s) :=
    (isClosed_connectedComponent.isCompact.image C.coreInclusion.continuous).union
      (s.isCompact_biUnion fun b _ => isCompact_range (C.cap b).continuous)
  have hcompactW : IsCompact W :=
    (hDopen.isClosed_compl.isCompact.image C.coreInclusion.continuous).union
      (isCompact_iUnion fun b => isCompact_iUnion fun _ => isCompact_range (C.cap b).continuous)
  have hcompl : C.capPiece x s = Wᶜ := by
    ext y
    exact ⟨hdisj y, fun h => (hcover y).resolve_right h⟩
  exact ⟨hcompactZ.isClosed, hcompl ▸ hcompactW.isClosed.isOpen_compl⟩

theorem fundamentalGroup_map_coreInclusion_bijective (x : T.core) :
    Bijective (FundamentalGroup.map C.coreInclusion x) := by
  classical
  let _ := C.locallyPathConnectedSpace_core
  let s := Finset.univ.filter fun b => ∃ z, T.coreBoundarySphere b z ∈ connectedComponent x
  have hs (b : T.Boundary) :
      b ∈ s ↔ ∃ z, T.coreBoundarySphere b z ∈ connectedComponent x := by
    simp [s]
  have hbij := (C.capPiece_attach x s fun b hb => (hs b).mp hb).2
  let ιD : C(connectedComponent x, T.core) := ⟨Subtype.val, continuous_subtype_val⟩
  let ιZ : C(C.capPiece x s, N.Carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  have hsq : C.coreInclusion.comp ιD = ιZ.comp (C.coreToPiece x s) := by
    ext
    rfl
  have hcomp : Bijective
      (FundamentalGroup.map (C.coreInclusion.comp ιD) ⟨x, mem_connectedComponent⟩) := by
    rw [hsq, fundamentalGroup_map_comp]
    exact (bijective_map_val_of_isClopen (C.isClopen_capPiece x s hs) _).comp hbij
  rw [fundamentalGroup_map_comp] at hcomp
  exact (Bijective.of_comp_iff _
    (bijective_map_val_of_isClopen isClopen_connectedComponent _)).mp hcomp

def coreFundamentalGroupEquiv (x : T.core) :
    FundamentalGroup T.core x ≃* FundamentalGroup N.Carrier (C.coreInclusion x) :=
  MulEquiv.ofBijective _ (C.fundamentalGroup_map_coreInclusion_bijective x)

end DifferentialGeometry.Topology.SphericalCapping

namespace DifferentialGeometry.Topology.SphericalCutCapTransition

universe u

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

theorem fundamentalGroup_map_coreInclusion_bijective (x : E.tubes.core) :
    Function.Bijective (FundamentalGroup.map E.capping.coreInclusion x) :=
  E.capping.fundamentalGroup_map_coreInclusion_bijective x

def capFundamentalGroupEquiv (x : E.tubes.core) :
    FundamentalGroup E.tubes.core x ≃*
      FundamentalGroup E.capped.Carrier (E.capping.coreInclusion x) :=
  E.capping.coreFundamentalGroupEquiv x

theorem coreInclusion_mem_componentSet (K : ConnectedComponents E.capped.Carrier)
    (x : E.tubes.core) (hx : ConnectedComponents.mk (E.capping.coreInclusion x) = K)
    (y : connectedComponent x) : E.capping.coreInclusion y ∈ E.capped.componentSet K := by
  rw [ClosedOrientedManifold.mem_componentSet, ← hx]
  exact ConnectedComponents.coe_eq_coe'.mpr
    (E.capping.coreInclusion.continuous.image_connectedComponent_subset x ⟨y, y.2, rfl⟩)

def coreComponentCapMap (K : ConnectedComponents E.capped.Carrier) (x : E.tubes.core)
    (hx : ConnectedComponents.mk (E.capping.coreInclusion x) = K) :
    C(connectedComponent x, (E.capped.component K).Carrier) :=
  ⟨fun y => ⟨E.capping.coreInclusion y, E.coreInclusion_mem_componentSet K x hx y⟩,
    (E.capping.coreInclusion.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem fundamentalGroup_map_coreComponentCapMap_bijective
    (K : ConnectedComponents E.capped.Carrier) (x : E.tubes.core)
    (hx : ConnectedComponents.mk (E.capping.coreInclusion x) = K) (y : connectedComponent x) :
    Function.Bijective (FundamentalGroup.map (E.coreComponentCapMap K x hx) y) := by
  let _ := E.capping.locallyPathConnectedSpace_core
  let ιD : C(connectedComponent x, E.tubes.core) := ⟨Subtype.val, continuous_subtype_val⟩
  let ιK : C((E.capped.component K).Carrier, E.capped.Carrier) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  have hsq : ιK.comp (E.coreComponentCapMap K x hx) = E.capping.coreInclusion.comp ιD := by
    ext
    rfl
  have hK : IsClopen (E.capped.componentSet K) :=
    ⟨E.capped.isClosed_componentSet K, E.capped.isOpen_componentSet K⟩
  have hcomp : Function.Bijective
      (FundamentalGroup.map (ιK.comp (E.coreComponentCapMap K x hx)) y) := by
    rw [hsq, Topology.fundamentalGroup_map_comp]
    exact (E.fundamentalGroup_map_coreInclusion_bijective y.val).comp
      (SphericalCapping.bijective_map_val_of_isClopen isClopen_connectedComponent y)
  rw [Topology.fundamentalGroup_map_comp] at hcomp
  exact (Function.Bijective.of_comp_iff'
    (SphericalCapping.bijective_map_val_of_isClopen (U := E.capped.componentSet K) hK _)
      _).mp hcomp

end DifferentialGeometry.Topology.SphericalCutCapTransition

end

end capFundamentalGroup

section finiteCoreCapComplement

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.Manifold.Attachment
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private theorem radialCapBoundary_covers_sphere {L : ℝ} (hL : 0 < L)
    (x : {x : E3 // ‖x‖ ≤ L}) (hx : ‖x.val‖ = L) :
    x ∈ range (radialCapBoundary hL) := by
  let y : Metric.sphere (0 : E3) 1 := ⟨L⁻¹ • x.val, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hL), hx, inv_mul_cancel₀ hL.ne']⟩
  refine ⟨y, Subtype.ext ?_⟩
  change L • (L⁻¹ • x.val) = x.val
  rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]

variable {ι M : Type*} {precision : ι → ℝ} {L : ℝ}
variable (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, Injective (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))

def finiteCapOpenInteriors : Set (FiniteCapQuotient hL hδ f hf hdisj) :=
  finiteCapInclusion hL hδ f hf hdisj '' {x : IndexedCaps ι L | ‖x.2.val‖ < L}

theorem finiteCoreInclusion_range_eq_compl_openCaps :
    range (finiteCoreInclusion hL hδ f hf hdisj) =
      (finiteCapOpenInteriors hL hδ f hf hdisj)ᶜ := by
  ext q
  constructor
  · intro hq
    rintro ⟨⟨b, x⟩, hx, he⟩
    exact finiteCapInclusion_not_mem_core_of_norm_lt hL hδ f hf hdisj b x hx
      (he.symm ▸ hq)
  · intro hq
    have hcover := eq_univ_iff_forall.mp (finiteCapQuotient_cover hL hδ f hf hdisj) q
    rcases hcover with ⟨⟨b, x⟩, rfl⟩ | hcore
    · have hnot : ¬ ‖x.val‖ < L := fun hx => hq ⟨⟨b, x⟩, hx, rfl⟩
      have hx : ‖x.val‖ = L := le_antisymm x.property (le_of_not_gt hnot)
      obtain ⟨y, rfl⟩ := radialCapBoundary_covers_sphere hL x hx
      exact ⟨cuttingSphereAttachment hδ f hf hdisj ⟨b, y⟩,
        (finiteCapQuotient_coherence hL hδ f hf hdisj ⟨b, y⟩).symm⟩
    · exact hcore

def finiteCoreHomeomorphCapComplement [Finite ι] [TopologicalSpace M] [T2Space M]
    (ho : ∀ i, _root_.Topology.IsOpenEmbedding (f i)) :
    cutCore f ≃ₜ ↥((finiteCapOpenInteriors hL hδ f (fun i => (ho i).injective) hdisj)ᶜ) := by
  let j := finiteCoreInclusion hL hδ f (fun i => (ho i).injective) hdisj
  let U := (finiteCapOpenInteriors hL hδ f (fun i => (ho i).injective) hdisj)ᶜ
  have hr : range j = U := finiteCoreInclusion_range_eq_compl_openCaps hL hδ f
    (fun i => (ho i).injective) hdisj
  have hm (p : cutCore f) : j p ∈ U := hr ▸ mem_range_self p
  let F : cutCore f → U := fun p => ⟨j p, hm p⟩
  have he : _root_.Topology.IsEmbedding F :=
    (isClosedEmbedding_finiteCoreInclusion hL hδ f ho hdisj).isEmbedding.codRestrict U hm
  have hs : Surjective F := by
    intro q
    have hq : q.val ∈ range j := by
      rw [hr]
      exact q.property
    obtain ⟨p, hp⟩ := hq
    exact ⟨p, Subtype.ext hp⟩
  exact (Equiv.ofBijective F ⟨he.injective, hs⟩).toHomeomorphOfIsInducing he.isInducing

theorem finiteCoreHomeomorphCapComplement_apply [Finite ι] [TopologicalSpace M] [T2Space M]
    (ho : ∀ i, _root_.Topology.IsOpenEmbedding (f i)) (p : cutCore f) :
    (finiteCoreHomeomorphCapComplement hL hδ f hdisj ho p).val =
      finiteCoreInclusion hL hδ f (fun i => (ho i).injective) hdisj p := rfl

def finiteCoreComponentHomeomorphCapComplement [Finite ι] [TopologicalSpace M] [T2Space M]
    [LocallyPathConnectedSpace M]
    (ho : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
    (c : ConnectedComponents (cutCore f)) :
    retainedCore f {c} ≃ₜ
      {q : ↥((finiteCapOpenInteriors hL hδ f (fun i => (ho i).injective) hdisj)ᶜ) //
        finiteCapComponentLabel hL hδ f ho hdisj q.val = c} :=
  (finiteCoreHomeomorphCapComplement hL hδ f hdisj ho).subtype (fun _ => Iff.rfl)

theorem finiteCoreComponentHomeomorphCapComplement_apply
    [Finite ι] [TopologicalSpace M] [T2Space M] [LocallyPathConnectedSpace M]
    (ho : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
    (c : ConnectedComponents (cutCore f)) (p : retainedCore f {c}) :
    (finiteCoreComponentHomeomorphCapComplement hL hδ f hdisj ho c p).val.val =
      finiteCoreInclusion hL hδ f (fun i => (ho i).injective) hdisj p.val := rfl

include hδ hdisj in
theorem retainedCore_singleton_pathConnectedSpace
    [Finite ι] [TopologicalSpace M] [T2Space M] [LocallyPathConnectedSpace M]
    (ho : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
    (c : ConnectedComponents (cutCore f)) : PathConnectedSpace (retainedCore f {c}) := by
  let : LocallyPathConnectedSpace (cutCore f) :=
    cutCore_locallyPathConnectedSpace hδ f ho hdisj
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
  apply isPathConnected_iff_pathConnectedSpace.mp
  have he : retainedCore f {ConnectedComponents.mk p} = connectedComponent p := by
    ext x
    exact ConnectedComponents.coe_eq_coe'
  rw [he, ← pathComponent_eq_connectedComponent]
  exact isPathConnected_pathComponent

end DifferentialGeometry.Topology.ThreeManifold.Surgery

end

end finiteCoreCapComplement

section cuttingSphereCollarSelection

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace
open DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery

abbrev CuttingSphereCollarSelection.S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
variable {ι M : Type*} [Finite ι] [TopologicalSpace M] [T2Space M]
  [LocallyPathConnectedSpace M] {precision : ι → ℝ}

theorem cuttingSphereTwoSidedCollar_component_eq (hδ : ∀ i, 0 < precision i)
    (f : ∀ i : ι, bufferedCylinder (precision i) → M)
    (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
    (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
    (b : ι × Bool) (y : CuttingSphereCollarSelection.S2) (t : ℝ) (ht : t ≤ 0) :
    ConnectedComponents.mk (⟨(cuttingSphereTwoSidedCollar hδ f hf b).toFun (y, t),
      (cuttingSphereTwoSidedCollar_mem_cutCore_iff hδ f hf hdisj b y t).mpr ht⟩ : cutCore f) =
      cuttingSphereComponent hδ f hf hdisj b := by
  let : LocallyPathConnectedSpace (cutCore f) :=
    cutCore_locallyPathConnectedSpace hδ f hf hdisj
  let : ConnectedSpace (Iic (0 : ℝ)) := isConnected_iff_connectedSpace.mp isConnected_Iic
  let c := cuttingSphereTwoSidedCollar hδ f hf b
  let g : Iic (0 : ℝ) → cutCore f := fun u =>
    ⟨c.toFun (y, u.val),
      (cuttingSphereTwoSidedCollar_mem_cutCore_iff hδ f hf hdisj b y u.val).mpr u.property⟩
  have hg : Continuous g :=
    (c.isOpenEmbedding_toFun.continuous.comp
      (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
  have he : ConnectedComponents.mk (g ⟨t, ht⟩) =
      ConnectedComponents.mk (g ⟨0, (le_rfl : (0 : ℝ) ≤ 0)⟩) :=
    PreconnectedSpace.constant (inferInstance : PreconnectedSpace (Iic (0 : ℝ)))
      (ConnectedComponents.continuous_coe.comp hg)
  have hz : g ⟨0, (le_rfl : (0 : ℝ) ≤ 0)⟩ =
      cuttingSphereAttachment hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩ :=
    Subtype.ext (c.zero_eq y)
  exact he.trans ((congrArg ConnectedComponents.mk hz).trans
    (cuttingSphere_component_eq hδ f hf hdisj b y))

theorem cuttingSphereTwoSidedCollar_mem_selected_iff (hδ : ∀ i, 0 < precision i)
    (f : ∀ i : ι, bufferedCylinder (precision i) → M)
    (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
    (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
    (R : Set (ConnectedComponents (cutCore f))) (b : ι × Bool) (y : CuttingSphereCollarSelection.S2) (t : ℝ) :
    (cuttingSphereTwoSidedCollar hδ f hf b).toFun (y, t) ∈
      (Subtype.val : cutCore f → M) '' retainedCore f R ↔
        t ≤ 0 ∧ cuttingSphereComponent hδ f hf hdisj b ∈ R := by
  constructor
  · rintro ⟨p, hp, he⟩
    have ht : t ≤ 0 :=
      (cuttingSphereTwoSidedCollar_mem_cutCore_iff hδ f hf hdisj b y t).mp (he ▸ p.property)
    refine ⟨ht, ?_⟩
    have hlabel := cuttingSphereTwoSidedCollar_component_eq hδ f hf hdisj b y t ht
    have hpoint : p = ⟨(cuttingSphereTwoSidedCollar hδ f hf b).toFun (y, t),
        (cuttingSphereTwoSidedCollar_mem_cutCore_iff hδ f hf hdisj b y t).mpr ht⟩ :=
      Subtype.ext he
    change ConnectedComponents.mk p ∈ R at hp
    rwa [hpoint, hlabel] at hp
  · rintro ⟨ht, hb⟩
    refine ⟨⟨_, (cuttingSphereTwoSidedCollar_mem_cutCore_iff hδ f hf hdisj b y t).mpr ht⟩,
      ?_, rfl⟩
    change ConnectedComponents.mk _ ∈ R
    rwa [cuttingSphereTwoSidedCollar_component_eq hδ f hf hdisj b y t ht]

end DifferentialGeometry.Topology.ThreeManifold.Surgery

end

end cuttingSphereCollarSelection

section selectedCoreBoundaryCollar

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace
open DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery

abbrev SelectedCoreBoundaryCollar.S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
variable {ι M : Type*} [Finite ι] [TopologicalSpace M] [T2Space M]
  [LocallyPathConnectedSpace M] {precision : ι → ℝ}
variable (hδ : ∀ i, 0 < precision i) (f : ∀ i : ι, bufferedCylinder (precision i) → M)
  (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
  (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))

abbrev SelectedCuttingSpheres (R : Set (ConnectedComponents (cutCore f))) :=
  Σ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (b, SelectedCoreBoundaryCollar.S2).2

def selectedCuttingSphereMap (R : Set (ConnectedComponents (cutCore f))) :
    SelectedCuttingSpheres hδ f hf hdisj R → M :=
  fun p => cuttingSphereMap hδ f ⟨p.1.val, p.2⟩

include hδ hf hdisj in
theorem isClosed_selectedCore_ambient (R : Set (ConnectedComponents (cutCore f))) :
    IsClosed ((Subtype.val : cutCore f → M) '' retainedCore f R) :=
  (isClosed_cutCore f hf).isClosedMap_subtype_val _
    (isClopen_retained_discardedCore hδ f hf hdisj R).1.isClosed

theorem frontier_selectedCore_subset_sphere_range
    (R : Set (ConnectedComponents (cutCore f))) :
    frontier ((Subtype.val : cutCore f → M) '' retainedCore f R) ⊆
      range (selectedCuttingSphereMap hδ f hf hdisj R) := by
  intro x hx
  have h := DifferentialGeometry.Topology.frontier_subtype_image_subset_of_isClopen
    (isClosed_cutCore f hf) (isClopen_retained_discardedCore hδ f hf hdisj R).1 hx
  have hfront : x ∈ range (cuttingSphereMap hδ f) := by
    rw [range_cuttingSphereMap, ← frontier_cutCore hδ f hf hdisj]
    exact h.1
  obtain ⟨⟨b, y⟩, he⟩ := hfront
  obtain ⟨p, hp, hpv⟩ := h.2
  have hp' : p = cuttingSphereAttachment hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩ :=
    Subtype.ext (hpv.trans he.symm)
  have hb : cuttingSphereComponent hδ f hf hdisj b ∈ R :=
    (cuttingSphere_mem_retainedCore_iff hδ f hf hdisj R b y).mp (hp' ▸ hp)
  exact ⟨⟨⟨b, hb⟩, y⟩, he⟩

def selectedCoreBoundaryCollar (R : Set (ConnectedComponents (cutCore f))) :
    TwoSidedCollar (selectedCuttingSphereMap hδ f hf hdisj R) :=
  TwoSidedCollar.sigma
    (fun b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R} =>
      cuttingSphereTwoSidedCollar hδ f hf b.val)
    (fun b c h => by
      have hbc : b.val ≠ c.val := fun he => h (Subtype.ext he)
      exact pairwise_disjoint_cuttingSphereTwoSidedCollars hδ f hf hdisj hbc)

omit [Finite ι] [T2Space M] [LocallyPathConnectedSpace M] in
theorem selectedCoreBoundaryCollar_apply (R : Set (ConnectedComponents (cutCore f)))
    (b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R})
    (y : SelectedCoreBoundaryCollar.S2) (t : ℝ) :
    (selectedCoreBoundaryCollar hδ f hf hdisj R).toFun (⟨b, y⟩, t) =
      (cuttingSphereTwoSidedCollar hδ f hf b.val).toFun (y, t) := rfl

theorem selectedCoreBoundaryCollar_mem_iff (R : Set (ConnectedComponents (cutCore f)))
    (p : SelectedCuttingSpheres hδ f hf hdisj R × ℝ) :
    (selectedCoreBoundaryCollar hδ f hf hdisj R).toFun p ∈
      (Subtype.val : cutCore f → M) '' retainedCore f R ↔ p.2 ≤ 0 := by
  rcases p with ⟨⟨b, y⟩, t⟩
  rw [selectedCoreBoundaryCollar_apply hδ f hf hdisj R b y t,
    cuttingSphereTwoSidedCollar_mem_selected_iff hδ f hf hdisj R b.val y t]
  exact and_iff_left b.property

end DifferentialGeometry.Topology.ThreeManifold.Surgery

end

end selectedCoreBoundaryCollar

section selectedCoreAmbientFundamentalGroup

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace
open DifferentialGeometry.Geometry.Neck
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery

private abbrev S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
variable {ι M : Type*} [Finite ι] [TopologicalSpace M] [T2Space M]
  [LocallyPathConnectedSpace M] {precision : ι → ℝ}
variable (hδ : ∀ i, 0 < precision i) (f : ∀ i : ι, bufferedCylinder (precision i) → M)
  (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
  (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))

omit [Finite ι] [T2Space M] [LocallyPathConnectedSpace M] in
private theorem selectedSphere_paths_thin (R : Set (ConnectedComponents (cutCore f)))
    (x y : SelectedCuttingSpheres hδ f hf hdisj R) :
    Subsingleton (Path.Homotopic.Quotient x y) := by
  let B := {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
  let : TopologicalSpace B := ⊥
  let : DiscreteTopology B := ⟨rfl⟩
  let : SimplyConnectedSpace S2 :=
    DifferentialGeometry.Topology.simplyConnectedSpace_sphere_of_two_le (by norm_num : 2 ≤ 2)
  let e : SelectedCuttingSpheres hδ f hf hdisj R ≃ₜ B × S2 := {
    toEquiv := Equiv.sigmaEquivProd B S2
    continuous_toFun := continuous_sigma (fun b => continuous_const.prodMk continuous_id)
    continuous_invFun := continuous_prod_of_discrete_left.mpr (fun b =>
      @continuous_sigmaMk B (fun b : B => S2) (fun b => inferInstance) b) }
  apply DifferentialGeometry.Topology.subsingleton_pathHomotopicQuotient_of_homotopyEquiv
    e.toHomotopyEquiv
  exact DifferentialGeometry.Topology.subsingleton_pathHomotopicQuotient_prod
    DifferentialGeometry.Topology.subsingleton_pathHomotopicQuotient_of_totallyDisconnected
    (fun x y => inferInstance)

def retainedCoreAmbientInclusion (R : Set (ConnectedComponents (cutCore f))) :
    C(retainedCore f R, M) :=
  ⟨fun p => p.val.val, continuous_subtype_val.comp continuous_subtype_val⟩

include hδ hf hdisj in
theorem injective_fundamentalGroup_retainedCoreAmbientInclusion
    (c : ConnectedComponents (cutCore f)) (x : retainedCore f {c}) :
    Injective (FundamentalGroup.map (retainedCoreAmbientInclusion f {c}) x) := by
  let K : Set M := (Subtype.val : cutCore f → M) '' retainedCore f {c}
  let e : retainedCore f {c} ≃ₜ K :=
    _root_.Topology.IsEmbedding.subtypeVal.homeomorphImage (retainedCore f {c})
  let : PathConnectedSpace (retainedCore f {c}) :=
    retainedCore_singleton_pathConnectedSpace hδ f hdisj hf c
  let : PathConnectedSpace K := e.pathConnectedSpace
  let d := selectedCoreBoundaryCollar hδ f hf hdisj {c}
  have hi := d.injective_fundamentalGroup_map_domain
    (isClosed_selectedCore_ambient hδ f hf hdisj {c})
    (frontier_selectedCore_subset_sphere_range hδ f hf hdisj {c})
    (selectedCoreBoundaryCollar_mem_iff hδ f hf hdisj {c})
    (selectedSphere_paths_thin hδ f hf hdisj {c}) (e x)
  let emap : C(retainedCore f {c}, K) := e
  let einv : C(K, retainedCore f {c}) := e.symm
  have he := DifferentialGeometry.Topology.injective_fundamentalGroup_map_of_leftInverse
    emap einv e.left_inv x
  intro p q hpq
  apply he
  apply hi
  change (Path.Homotopic.Quotient.map p emap).map (VanKampen.subsetToAmbient K) =
    (Path.Homotopic.Quotient.map q emap).map (VanKampen.subsetToAmbient K)
  rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
  exact hpq

end DifferentialGeometry.Topology.ThreeManifold.Surgery

end

end selectedCoreAmbientFundamentalGroup


noncomputable section
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology ContinuousMap
universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert
open DifferentialGeometry.Topology.ThreeManifold.Surgery

def cutCapTubeCoordinate (z : bufferedCylinder 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (-2 : ℝ) 2 :=
  (z.val.1, ⟨z.val.2, by
    have hz := z.property
    norm_num [bufferedCylinder] at hz
    exact ⟨hz.1.le, hz.2.le⟩⟩)

theorem cutCapTubeCoordinate_continuous : Continuous cutCapTubeCoordinate :=
  (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

theorem cutCapTubeCoordinate_isEmbedding : _root_.Topology.IsEmbedding cutCapTubeCoordinate := by
  let g : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (-2 : ℝ) 2) →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ :=
    fun z => (z.1, z.2.val)
  have hg : Continuous g := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  apply _root_.Topology.IsEmbedding.of_comp cutCapTubeCoordinate_continuous hg
  change _root_.Topology.IsEmbedding (Subtype.val : bufferedCylinder 1 → _)
  exact _root_.Topology.IsEmbedding.subtypeVal

variable {M P : ClosedOrientedManifold.{u} 3}

def cutCapPortBufferedMap (T : SphericalTubeSystem M) (a : T.Index) :
    bufferedCylinder 1 → M.Carrier := T.tube a ∘ cutCapTubeCoordinate

theorem cutCapPortBufferedMap_range (T : SphericalTubeSystem M) (a : T.Index) :
    range (cutCapPortBufferedMap T a) =
      T.tube a '' {z | (-2 : ℝ) < z.2.val ∧ z.2.val < 2} := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨cutCapTubeCoordinate z, ?_, rfl⟩
    have hz := z.property
    norm_num [bufferedCylinder] at hz
    exact hz
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨(z.1, z.2.val), ?_⟩, ?_⟩
    · norm_num [bufferedCylinder]
      exact hz
    · apply congrArg (T.tube a)
      exact Prod.ext rfl (Subtype.ext rfl)

theorem cutCapPortBufferedMap_isOpenEmbedding (T : SphericalTubeSystem M) (a : T.Index) :
    _root_.Topology.IsOpenEmbedding (cutCapPortBufferedMap T a) := by
  refine ⟨(T.smooth a).isEmbedding.comp cutCapTubeCoordinate_isEmbedding, ?_⟩
  rw [cutCapPortBufferedMap_range]
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨z, hz, rfl⟩
  apply immersion_image_mem_nhds ((T.smooth a).isImmersion.isImmersionAt z)
  · simp [EuclideanSpace, Module.finrank_prod]
  · change z ∈ ((𝓡 2).prod (𝓡∂ 1)).interior
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (-2 : ℝ) 2)
    rw [ModelWithCorners.interior_prod]
    exact ⟨BoundarylessManifold.isInteriorPoint, Icc_isInteriorPoint_interior hz⟩
  · exact ((isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)).mem_nhds hz

theorem cutCapPortBufferedMap_disjoint (T : SphericalTubeSystem M) :
    Pairwise (fun a b => Disjoint (range (cutCapPortBufferedMap T a))
      (range (cutCapPortBufferedMap T b))) := by
  intro a b hab
  apply (T.disjoint hab).mono
  · rintro y ⟨z, rfl⟩
    exact ⟨cutCapTubeCoordinate z, rfl⟩
  · rintro y ⟨z, rfl⟩
    exact ⟨cutCapTubeCoordinate z, rfl⟩

theorem cutCapPortBufferedCore_eq (T : SphericalTubeSystem M) :
    cutCore (cutCapPortBufferedMap T) = T.core := by
  apply congrArg compl
  congr 1
  ext a y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨cutCapTubeCoordinate z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨(z.1, z.2.val), ?_⟩, hz, ?_⟩
    · have hz' : -2 < z.2.val ∧ z.2.val < 2 :=
        ⟨by linarith [hz.1], by linarith [hz.2]⟩
      norm_num [bufferedCylinder]
      exact hz'
    · apply congrArg (T.tube a)
      exact Prod.ext rfl (Subtype.ext rfl)

def cutCapCoreHomeomorph (T : SphericalTubeSystem M) :
    T.core ≃ₜ cutCore (cutCapPortBufferedMap T) :=
  Homeomorph.setCongr (cutCapPortBufferedCore_eq T).symm

theorem cutCapCoreHomeomorph_val (T : SphericalTubeSystem M) (x : T.core) :
    (cutCapCoreHomeomorph T x).val = x.val := by
  simp [cutCapCoreHomeomorph, Homeomorph.setCongr]

def cutCapCoreComponentHomeomorph (T : SphericalTubeSystem M) (x : T.core) :
    connectedComponent x ≃ₜ
      retainedCore (cutCapPortBufferedMap T)
        {ConnectedComponents.mk (cutCapCoreHomeomorph T x)} := by
  let e := cutCapCoreHomeomorph T
  have hmem (y : connectedComponent x) :
      e y.val ∈ retainedCore (cutCapPortBufferedMap T) {ConnectedComponents.mk (e x)} := by
    change ConnectedComponents.mk (e y.val) = ConnectedComponents.mk (e x)
    exact ConnectedComponents.coe_eq_coe'.mpr
      (e.continuous.image_connectedComponent_subset x ⟨y.val, y.property, rfl⟩)
  have hinv (z : retainedCore (cutCapPortBufferedMap T) {ConnectedComponents.mk (e x)}) :
      e.symm z.val ∈ connectedComponent x := by
    have hz : z.val ∈ connectedComponent (e x) := ConnectedComponents.coe_eq_coe'.mp z.property
    have h := e.symm.continuous.image_connectedComponent_subset (e x) ⟨z.val, hz, rfl⟩
    rwa [e.symm_apply_apply] at h
  exact {
    toFun := fun y => ⟨e y.val, hmem y⟩
    invFun := fun z => ⟨e.symm z.val, hinv z⟩
    left_inv := fun y => Subtype.ext (e.symm_apply_apply y.val)
    right_inv := fun z => Subtype.ext (e.apply_symm_apply z.val)
    continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk hmem
    continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk hinv }

def cutCapCoreComponentAmbient (T : SphericalTubeSystem M) (x : T.core) :
    C(connectedComponent x, M.Carrier) :=
  ⟨fun y => y.val.val, continuous_subtype_val.comp continuous_subtype_val⟩

theorem cutCapCoreComponentAmbient_injective (T : SphericalTubeSystem M)
    (x : T.core) (y : connectedComponent x) :
    Injective (FundamentalGroup.map (cutCapCoreComponentAmbient T x) y) := by
  let : LocallyPathConnectedSpace M.Carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.Carrier
  let e := cutCapCoreComponentHomeomorph T x
  let f : C(connectedComponent x, retainedCore (cutCapPortBufferedMap T)
      {ConnectedComponents.mk (cutCapCoreHomeomorph T x)}) := e
  let g : C(retainedCore (cutCapPortBufferedMap T)
      {ConnectedComponents.mk (cutCapCoreHomeomorph T x)}, connectedComponent x) := e.symm
  have he := injective_fundamentalGroup_map_of_leftInverse f g e.left_inv y
  have hi := injective_fundamentalGroup_retainedCoreAmbientInclusion
    (fun a : T.Index => (by norm_num : (0 : ℝ) < 1)) (cutCapPortBufferedMap T)
    (cutCapPortBufferedMap_isOpenEmbedding T) (cutCapPortBufferedMap_disjoint T)
    (ConnectedComponents.mk (cutCapCoreHomeomorph T x)) (f y)
  have hcomp : cutCapCoreComponentAmbient T x =
      (retainedCoreAmbientInclusion (cutCapPortBufferedMap T)
        {ConnectedComponents.mk (cutCapCoreHomeomorph T x)}).comp f := by
    ext z
    exact (cutCapCoreHomeomorph_val T z.val).symm
  rw [hcomp, fundamentalGroup_map_comp]
  exact hi.comp he

variable {Q : ConnectedClosedOrientedManifold.{u} 3}

def cutCapPortCoreLift (X : SphericalCutCapTransition Q.toClosedOrientedManifold P)
    (G : TorusPresentation (NoCuts.carrier Q)) (j : Fin G.pairing.count)
    (havoid : Disjoint (range (G.seamTorus j)) X.tubes.surgeryRegion) :
    C(Torus, X.tubes.core) := by
  have hmem (t : Torus) : G.seamTorus j t ∈ X.tubes.core := by
    intro ht
    simp only [mem_iUnion, SphericalTubeSystem.removedBand, mem_image] at ht
    obtain ⟨a, z, hz, he⟩ := ht
    have hreg : G.seamTorus j t ∈ X.tubes.surgeryRegion :=
      mem_iUnion.mpr ⟨a, z, ⟨by linarith [hz.1], by linarith [hz.2]⟩, he⟩
    exact disjoint_left.mp havoid (mem_range_self t) hreg
  exact ⟨fun t => ⟨G.seamTorus j t, hmem t⟩, (G.seamTorus j).continuous.subtype_mk hmem⟩

def cutCapPortComponentLift (X : SphericalCutCapTransition Q.toClosedOrientedManifold P)
    (G : TorusPresentation (NoCuts.carrier Q)) (j : Fin G.pairing.count)
    (havoid : Disjoint (range (G.seamTorus j)) X.tubes.surgeryRegion) (t₀ : Torus) :
    C(Torus, connectedComponent (cutCapPortCoreLift X G j havoid t₀)) :=
  ⟨fun t => ⟨cutCapPortCoreLift X G j havoid t,
      (cutCapPortCoreLift X G j havoid).continuous.image_connectedComponent_subset t₀
        ⟨t, by simp only [PreconnectedSpace.connectedComponent_eq_univ, mem_univ], rfl⟩⟩,
    (cutCapPortCoreLift X G j havoid).continuous.subtype_mk _⟩

def cutCapPortCappedMap (X : SphericalCutCapTransition Q.toClosedOrientedManifold P)
    (G : TorusPresentation (NoCuts.carrier Q)) (j : Fin G.pairing.count)
    (havoid : Disjoint (range (G.seamTorus j)) X.tubes.surgeryRegion) (t₀ : Torus) :
    C(Torus, (X.capped.component (ConnectedComponents.mk
      (X.capping.coreInclusion (cutCapPortCoreLift X G j havoid t₀)))).Carrier) :=
  (X.coreComponentCapMap
    (ConnectedComponents.mk (X.capping.coreInclusion (cutCapPortCoreLift X G j havoid t₀)))
    (cutCapPortCoreLift X G j havoid t₀) rfl).comp
      (cutCapPortComponentLift X G j havoid t₀)

theorem cutCapPortComponentLift_ambient
    (X : SphericalCutCapTransition Q.toClosedOrientedManifold P)
    (G : TorusPresentation (NoCuts.carrier Q)) (j : Fin G.pairing.count)
    (havoid : Disjoint (range (G.seamTorus j)) X.tubes.surgeryRegion) (t₀ : Torus) :
    (cutCapCoreComponentAmbient X.tubes (cutCapPortCoreLift X G j havoid t₀)).comp
      (cutCapPortComponentLift X G j havoid t₀) = G.seamTorus j :=
  ContinuousMap.ext fun t => (rfl : G.seamTorus j t = G.seamTorus j t)

theorem cutCapPortCappedMap_inclusion
    (X : SphericalCutCapTransition Q.toClosedOrientedManifold P)
    (G : TorusPresentation (NoCuts.carrier Q)) (j : Fin G.pairing.count)
    (havoid : Disjoint (range (G.seamTorus j)) X.tubes.surgeryRegion) (t₀ : Torus) :
    (⟨Subtype.val, continuous_subtype_val⟩ :
      C((X.capped.component (ConnectedComponents.mk
        (X.capping.coreInclusion (cutCapPortCoreLift X G j havoid t₀)))).Carrier,
          X.capped.Carrier)).comp (cutCapPortCappedMap X G j havoid t₀) =
            X.capping.coreInclusion.comp (cutCapPortCoreLift X G j havoid) :=
  ContinuousMap.ext fun t =>
    (rfl : X.capping.coreInclusion (cutCapPortCoreLift X G j havoid t) =
      X.capping.coreInclusion (cutCapPortCoreLift X G j havoid t))

theorem cutCapPortInjective_iff
    (X : SphericalCutCapTransition Q.toClosedOrientedManifold P)
    (G : TorusPresentation (NoCuts.carrier Q)) (j : Fin G.pairing.count)
    (havoid : Disjoint (range (G.seamTorus j)) X.tubes.surgeryRegion) (t₀ : Torus) :
    Injective (FundamentalGroup.map (G.seamTorus j) t₀) ↔
      Injective (FundamentalGroup.map (cutCapPortCappedMap X G j havoid t₀) t₀) := by
  let i := cutCapPortComponentLift X G j havoid t₀
  let x := cutCapPortCoreLift X G j havoid t₀
  let κ := X.coreComponentCapMap (ConnectedComponents.mk (X.capping.coreInclusion x)) x rfl
  have ha := cutCapCoreComponentAmbient_injective X.tubes x (i t₀)
  have hc := (X.fundamentalGroup_map_coreComponentCapMap_bijective
    (ConnectedComponents.mk (X.capping.coreInclusion x)) x rfl (i t₀)).injective
  rw [← cutCapPortComponentLift_ambient X G j havoid t₀]
  change Injective (FundamentalGroup.map ((cutCapCoreComponentAmbient X.tubes x).comp i) t₀) ↔
    Injective (FundamentalGroup.map (κ.comp i) t₀)
  rw [fundamentalGroup_map_comp, fundamentalGroup_map_comp]
  constructor
  · intro h
    have hi : Injective (FundamentalGroup.map i t₀) := by
      intro a b hab
      exact h (congrArg (FundamentalGroup.map (cutCapCoreComponentAmbient X.tubes x) (i t₀)) hab)
    exact hc.comp hi
  · intro h
    have hi : Injective (FundamentalGroup.map i t₀) := by
      intro a b hab
      exact h (congrArg (FundamentalGroup.map κ (i t₀)) hab)
    exact ha.comp hi

end DifferentialGeometry.Topology.ThreeManifold.Seifert

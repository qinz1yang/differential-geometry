module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.DiscardedCapMaps
public import DifferentialGeometry.Topology.Attachment.ClosedCoverGluing

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.ThreeManifold.CutCapTopology
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M Q D N Y : Type*} [TopologicalSpace M] [TopologicalSpace Q]
  [TopologicalSpace D] [TopologicalSpace N] [TopologicalSpace Y]
  (E : CutCapTopology M Q D N)

abbrev DiscardedPieces :=
  {x : E.tubes.core // x ∉ E.retainedCore} ⊕
    (Σ _b : {b : E.tubes.Boundary // E.capDiscarded b}, Manifold.ThreeBall)

def discardedPieceMap : C(E.DiscardedPieces, D) :=
  ⟨Sum.elim E.discardedCoreInclusion (fun p => E.discardedCap p.1.1 p.1.2 p.2),
    E.discardedCoreInclusion.continuous.sumElim
      (continuous_sigma fun b => (E.discardedCap b.1 b.2).continuous)⟩

private theorem discardedPieceMap_surjective : Surjective E.discardedPieceMap := by
  intro d
  have hd : d ∈ range E.discardedCoreInclusion ∪
      (⋃ b : {b : E.tubes.Boundary // E.capDiscarded b}, range (E.discardedCap b.1 b.2)) := by
    rw [E.discardedCoreInclusion_union_discardedCaps]
    exact mem_univ d
  rcases hd with ⟨x, rfl⟩ | hd
  · exact ⟨Sum.inl x, rfl⟩
  · obtain ⟨b, x, rfl⟩ := mem_iUnion.mp hd
    exact ⟨Sum.inr ⟨b, x⟩, rfl⟩

theorem discardedPieceMap_isQuotientMap [CompactSpace {x : E.tubes.core // x ∉ E.retainedCore}] [T2Space D] :
    _root_.Topology.IsQuotientMap E.discardedPieceMap := by
  exact E.discardedPieceMap.continuous.isClosedMap.isQuotientMap
    E.discardedPieceMap.continuous E.discardedPieceMap_surjective

theorem discarded_map_ext {Z : Type*} {f g : D → Z}
    (hCore : ∀ x, f (E.discardedCoreInclusion x) = g (E.discardedCoreInclusion x))
    (hCap : ∀ (b : {b : E.tubes.Boundary // E.capDiscarded b}) x,
      f (E.discardedCap b.1 b.2 x) = g (E.discardedCap b.1 b.2 x)) : f = g := by
  funext d
  obtain ⟨x, rfl⟩ := E.discardedPieceMap_surjective d
  rcases x with x | ⟨b, x⟩
  · exact hCore x
  · exact hCap b x

variable (fCore : C({x : E.tubes.core // x ∉ E.retainedCore}, Y))
  (fCap : (b : {b : E.tubes.Boundary // E.capDiscarded b}) → C(Manifold.ThreeBall, Y))
  (hboundary : ∀ (b : {b : E.tubes.Boundary // E.capDiscarded b}) (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2),
    fCap b (Manifold.sphereToThreeBall y) = fCore
      ⟨E.tubes.coreBoundarySphere b.1 (E.capping.attaching b.1 y),
        E.capDiscarded_coreBoundarySphere_not_mem_retainedCore b.1 b.2 _⟩)

def discardedPieceFunction : C(E.DiscardedPieces, Y) :=
  ⟨Sum.elim fCore (fun p => fCap p.1 p.2),
    fCore.continuous.sumElim (continuous_sigma fun b => (fCap b).continuous)⟩

include hboundary

private theorem discardedCore_cap_compatible
    (x : {x : E.tubes.core // x ∉ E.retainedCore})
    (b : {b : E.tubes.Boundary // E.capDiscarded b}) (y : Manifold.ThreeBall)
    (hxy : E.discardedCoreInclusion x = E.discardedCap b.1 b.2 y) :
    fCore x = fCap b y := by
  have hmem : E.discardedCap b.1 b.2 y ∈
      range E.discardedCoreInclusion ∩ range (E.discardedCap b.1 b.2) :=
    ⟨⟨x, hxy⟩, mem_range_self y⟩
  rw [E.discardedCoreInclusion_inter_discardedCap b.1 b.2] at hmem
  obtain ⟨z, hz⟩ := hmem
  have hy : Manifold.sphereToThreeBall z = y := (E.discardedCap_isEmbedding b.1 b.2).injective hz
  subst y
  have hx : x = ⟨E.tubes.coreBoundarySphere b.1 (E.capping.attaching b.1 z),
      E.capDiscarded_coreBoundarySphere_not_mem_retainedCore b.1 b.2 _⟩ :=
    E.discardedCoreInclusion_isEmbedding.injective
      (hxy.trans (E.discardedCap_boundary b.1 b.2 z))
  rw [hx]
  exact (hboundary b z).symm

theorem discardedPieceFunction_factorsThrough :
    FactorsThrough (E.discardedPieceFunction fCore fCap) E.discardedPieceMap := by
  rintro (x | ⟨b, x⟩) (y | ⟨c, y⟩) hxy
  · exact congrArg fCore (E.discardedCoreInclusion_isEmbedding.injective hxy)
  · exact E.discardedCore_cap_compatible fCore fCap hboundary x c y hxy
  · exact (E.discardedCore_cap_compatible fCore fCap hboundary y b x hxy.symm).symm
  · by_cases hbc : b = c
    · subst c
      exact congrArg (fCap b) ((E.discardedCap_isEmbedding b.1 b.2).injective hxy)
    · exact (disjoint_left.mp (E.pairwise_disjoint_discardedCaps hbc)
        (mem_range_self x) ⟨y, hxy.symm⟩).elim

def discardedDesc [CompactSpace {x : E.tubes.core // x ∉ E.retainedCore}] [T2Space D] : C(D, Y) :=
  E.discardedPieceMap_isQuotientMap.lift (E.discardedPieceFunction fCore fCap)
    (E.discardedPieceFunction_factorsThrough fCore fCap hboundary)

@[simp] theorem discardedDesc_core [CompactSpace {x : E.tubes.core // x ∉ E.retainedCore}] [T2Space D]
    (x : {x : E.tubes.core // x ∉ E.retainedCore}) :
    E.discardedDesc fCore fCap hboundary (E.discardedCoreInclusion x) = fCore x :=
  congrArg (fun f : C(E.DiscardedPieces, Y) => f (Sum.inl x))
    (E.discardedPieceMap_isQuotientMap.lift_comp (E.discardedPieceFunction fCore fCap)
      (E.discardedPieceFunction_factorsThrough fCore fCap hboundary))

@[simp] theorem discardedDesc_cap [CompactSpace {x : E.tubes.core // x ∉ E.retainedCore}] [T2Space D]
    (b : {b : E.tubes.Boundary // E.capDiscarded b}) (x : Manifold.ThreeBall) :
    E.discardedDesc fCore fCap hboundary (E.discardedCap b.1 b.2 x) = fCap b x :=
  congrArg (fun f : C(E.DiscardedPieces, Y) => f (Sum.inr ⟨b, x⟩))
    (E.discardedPieceMap_isQuotientMap.lift_comp (E.discardedPieceFunction fCore fCap)
      (E.discardedPieceFunction_factorsThrough fCore fCap hboundary))

theorem discardedDesc_unique [CompactSpace {x : E.tubes.core // x ∉ E.retainedCore}] [T2Space D]
    (f : C(D, Y))
    (hCore : ∀ x, f (E.discardedCoreInclusion x) = fCore x)
    (hCap : ∀ b x, f (E.discardedCap b.1 b.2 x) = fCap b x) :
    f = E.discardedDesc fCore fCap hboundary := by
  apply DFunLike.ext'
  exact E.discarded_map_ext
    (fun x => (hCore x).trans (E.discardedDesc_core fCore fCap hboundary x).symm)
    (fun b x => (hCap b x).trans (E.discardedDesc_cap fCore fCap hboundary b x).symm)

theorem exists_unique_continuousMap_discarded_of_boundary_eq
    [CompactSpace {x : E.tubes.core // x ∉ E.retainedCore}] [T2Space D] :
    ∃! f : C(D, Y),
      (∀ x, f (E.discardedCoreInclusion x) = fCore x) ∧
      ∀ b x, f (E.discardedCap b.1 b.2 x) = fCap b x := by
  let eCore := E.discardedCoreInclusion_isEmbedding.toHomeomorph
  let eCap : (b : {b : E.tubes.Boundary // E.capDiscarded b}) →
      Manifold.ThreeBall ≃ₜ Set.range (E.discardedCap b.1 b.2) :=
    fun b => (E.discardedCap_isEmbedding b.1 b.2).toHomeomorph
  let ι := Unit ⊕ {b : E.tubes.Boundary // E.capDiscarded b}
  let s : ι → Set D := fun i =>
    match i with
    | Sum.inl _ => Set.range E.discardedCoreInclusion
    | Sum.inr b => Set.range (E.discardedCap b.1 b.2)
  let f : ∀ i, C(s i, Y) := by
    intro i
    rcases i with _ | b
    · change C(Set.range E.discardedCoreInclusion, Y)
      exact fCore.comp eCore.symm
    · change C(Set.range (E.discardedCap b.1 b.2), Y)
      exact (fCap b).comp (eCap b).symm
  have hclosed : ∀ i, IsClosed (s i) := by
    intro i
    rcases i with _ | b
    · exact (isCompact_range E.discardedCoreInclusion.continuous).isClosed
    · exact (isCompact_range (E.discardedCap b.1 b.2).continuous).isClosed
  have hcover : ⋃ i, s i = univ := by
    rw [Set.iUnion_sum]
    simp only [s, ι]
    change (⋃ _ : Unit, Set.range E.discardedCoreInclusion) ∪
      (⋃ b : {b : E.tubes.Boundary // E.capDiscarded b},
        Set.range (E.discardedCap b.1 b.2)) = univ
    rw [Set.iUnion_const]
    exact E.discardedCoreInclusion_union_discardedCaps
  have hcompat : ∀ (i j : ι) (x : D) (hi : x ∈ s i) (hj : x ∈ s j),
      f i ⟨x, hi⟩ = f j ⟨x, hj⟩ := by
    intro i j x hi hj
    rcases i with _ | b <;> rcases j with _ | c
    · change x ∈ Set.range E.discardedCoreInclusion at hi
      change x ∈ Set.range E.discardedCoreInclusion at hj
      have hcore : E.discardedCoreInclusion (eCore.symm ⟨x, hi⟩) = x :=
        congrArg Subtype.val (eCore.apply_symm_apply ⟨x, hi⟩)
      have hcore' : E.discardedCoreInclusion (eCore.symm ⟨x, hj⟩) = x :=
        congrArg Subtype.val (eCore.apply_symm_apply ⟨x, hj⟩)
      have hxy : E.discardedCoreInclusion (eCore.symm ⟨x, hi⟩) =
          E.discardedCoreInclusion (eCore.symm ⟨x, hj⟩) := hcore.trans hcore'.symm
      have h := E.discardedPieceFunction_factorsThrough fCore fCap hboundary
        (a := Sum.inl (eCore.symm ⟨x, hi⟩))
        (b := Sum.inl (eCore.symm ⟨x, hj⟩)) hxy
      change fCore (eCore.symm ⟨x, hi⟩) = fCore (eCore.symm ⟨x, hj⟩) at h
      change fCore (eCore.symm ⟨x, hi⟩) = fCore (eCore.symm ⟨x, hj⟩)
      exact h
    · change x ∈ Set.range E.discardedCoreInclusion at hi
      change x ∈ Set.range (E.discardedCap c.1 c.2) at hj
      have hcore : E.discardedCoreInclusion (eCore.symm ⟨x, hi⟩) = x :=
        congrArg Subtype.val (eCore.apply_symm_apply ⟨x, hi⟩)
      have hcap : E.discardedCap c.1 c.2 ((eCap c).symm ⟨x, hj⟩) = x :=
        congrArg Subtype.val ((eCap c).apply_symm_apply ⟨x, hj⟩)
      have hxy : E.discardedCoreInclusion (eCore.symm ⟨x, hi⟩) =
          E.discardedCap c.1 c.2 ((eCap c).symm ⟨x, hj⟩) := hcore.trans hcap.symm
      have h := E.discardedPieceFunction_factorsThrough fCore fCap hboundary
        (a := Sum.inl (eCore.symm ⟨x, hi⟩))
        (b := Sum.inr ⟨c, (eCap c).symm ⟨x, hj⟩⟩) hxy
      change fCore (eCore.symm ⟨x, hi⟩) = fCap c ((eCap c).symm ⟨x, hj⟩) at h
      change fCore (eCore.symm ⟨x, hi⟩) = fCap c ((eCap c).symm ⟨x, hj⟩)
      exact h
    · change x ∈ Set.range (E.discardedCap b.1 b.2) at hi
      change x ∈ Set.range E.discardedCoreInclusion at hj
      have hcore : E.discardedCoreInclusion (eCore.symm ⟨x, hj⟩) = x :=
        congrArg Subtype.val (eCore.apply_symm_apply ⟨x, hj⟩)
      have hcap : E.discardedCap b.1 b.2 ((eCap b).symm ⟨x, hi⟩) = x :=
        congrArg Subtype.val ((eCap b).apply_symm_apply ⟨x, hi⟩)
      have hxy : E.discardedCoreInclusion (eCore.symm ⟨x, hj⟩) =
          E.discardedCap b.1 b.2 ((eCap b).symm ⟨x, hi⟩) := hcore.trans hcap.symm
      have h := E.discardedPieceFunction_factorsThrough fCore fCap hboundary
        (a := Sum.inl (eCore.symm ⟨x, hj⟩))
        (b := Sum.inr ⟨b, (eCap b).symm ⟨x, hi⟩⟩) hxy
      change fCore (eCore.symm ⟨x, hj⟩) = fCap b ((eCap b).symm ⟨x, hi⟩) at h
      change fCap b ((eCap b).symm ⟨x, hi⟩) = fCore (eCore.symm ⟨x, hj⟩)
      exact h.symm
    · change x ∈ Set.range (E.discardedCap b.1 b.2) at hi
      change x ∈ Set.range (E.discardedCap c.1 c.2) at hj
      by_cases hbc : b = c
      · subst c
        have h1 : E.discardedCap b.1 b.2 ((eCap b).symm ⟨x, hi⟩) = x :=
          congrArg Subtype.val ((eCap b).apply_symm_apply ⟨x, hi⟩)
        have h2 : E.discardedCap b.1 b.2 ((eCap b).symm ⟨x, hj⟩) = x :=
          congrArg Subtype.val ((eCap b).apply_symm_apply ⟨x, hj⟩)
        have hxy : E.discardedCap b.1 b.2 ((eCap b).symm ⟨x, hi⟩) =
            E.discardedCap b.1 b.2 ((eCap b).symm ⟨x, hj⟩) := h1.trans h2.symm
        have h := E.discardedPieceFunction_factorsThrough fCore fCap hboundary
          (a := Sum.inr ⟨b, (eCap b).symm ⟨x, hi⟩⟩)
          (b := Sum.inr ⟨b, (eCap b).symm ⟨x, hj⟩⟩) hxy
        change fCap b ((eCap b).symm ⟨x, hi⟩) = fCap b ((eCap b).symm ⟨x, hj⟩) at h
        change fCap b ((eCap b).symm ⟨x, hi⟩) = fCap b ((eCap b).symm ⟨x, hj⟩)
        exact h
      · exfalso
        exact Set.disjoint_left.mp (E.pairwise_disjoint_discardedCaps hbc) hi hj
  obtain ⟨F, hF, huniq⟩ :=
    exists_unique_continuousMap_of_finite_closed_cover hclosed hcover f hcompat
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · intro x
    have h := hF (Sum.inl Unit.unit)
      ⟨E.discardedCoreInclusion x, mem_range_self x⟩
    have hf : f (Sum.inl Unit.unit)
        ⟨E.discardedCoreInclusion x, mem_range_self x⟩ = fCore x := by
      change fCore (eCore.symm ⟨E.discardedCoreInclusion x, mem_range_self x⟩) = fCore x
      rw [show eCore.symm ⟨E.discardedCoreInclusion x, mem_range_self x⟩ = x from by
        simp [eCore]]
    exact h.trans hf
  · intro b x
    have h := hF (Sum.inr b)
      ⟨E.discardedCap b.1 b.2 x, mem_range_self x⟩
    have hf : f (Sum.inr b)
        ⟨E.discardedCap b.1 b.2 x, mem_range_self x⟩ = fCap b x := by
      change fCap b ((eCap b).symm ⟨E.discardedCap b.1 b.2 x, mem_range_self x⟩) = fCap b x
      rw [show (eCap b).symm ⟨E.discardedCap b.1 b.2 x, mem_range_self x⟩ = x from by
        simp [eCap]]
    exact h.trans hf
  · intro g hg
    apply huniq g
    intro i x
    rcases i with _ | b
    · let y : {x : E.tubes.core // x ∉ E.retainedCore} := eCore.symm x
      have hxval : E.discardedCoreInclusion y = (x : D) :=
        congrArg Subtype.val (eCore.apply_symm_apply x)
      have hx : x = ⟨E.discardedCoreInclusion y, by simp [s]⟩ :=
        Subtype.ext hxval.symm
      have hf : f (Sum.inl Unit.unit)
          ⟨E.discardedCoreInclusion y, mem_range_self y⟩ = fCore y := by
        change fCore (eCore.symm ⟨E.discardedCoreInclusion y, mem_range_self y⟩) = fCore y
        rw [show eCore.symm ⟨E.discardedCoreInclusion y, mem_range_self y⟩ = y from by
          simp [eCore]]
      rw [hx, hg.1 y, hf]
    · let y : Manifold.ThreeBall := (eCap b).symm x
      have hxval : E.discardedCap b.1 b.2 y = (x : D) :=
        congrArg Subtype.val ((eCap b).apply_symm_apply x)
      have hx : x = ⟨E.discardedCap b.1 b.2 y, by simp [s]⟩ :=
        Subtype.ext hxval.symm
      have hf : f (Sum.inr b) ⟨E.discardedCap b.1 b.2 y, mem_range_self y⟩ = fCap b y := by
        change fCap b ((eCap b).symm ⟨E.discardedCap b.1 b.2 y, mem_range_self y⟩) = fCap b y
        rw [show (eCap b).symm ⟨E.discardedCap b.1 b.2 y, mem_range_self y⟩ = y from by
          simp [eCap]]
      rw [hx, hg.2 b y, hf]

private theorem discardedDesc_eq_existsUnique
    [CompactSpace {x : E.tubes.core // x ∉ E.retainedCore}] [T2Space D] :
    E.discardedDesc fCore fCap hboundary =
      (E.exists_unique_continuousMap_discarded_of_boundary_eq fCore fCap hboundary).choose := by
  exact ((ExistsUnique.choose_eq_iff
    (E.exists_unique_continuousMap_discarded_of_boundary_eq fCore fCap hboundary)).mpr
    ⟨E.discardedDesc_core fCore fCap hboundary,
      E.discardedDesc_cap fCore fCap hboundary⟩).symm

theorem exists_unique_continuousMap_discarded_of_compact_core
    [CompactSpace E.tubes.core] [T2Space D] :
    ∃! f : C(D, Y),
      (∀ x, f (E.discardedCoreInclusion x) = fCore x) ∧
      ∀ b x, f (E.discardedCap b.1 b.2 x) = fCap b x := by
  let : CompactSpace {x : E.tubes.core // x ∉ E.retainedCore} :=
    isCompact_iff_compactSpace.mp E.isClopen_retainedCore.isOpen.isClosed_compl.isCompact
  exact E.exists_unique_continuousMap_discarded_of_boundary_eq fCore fCap hboundary

end DifferentialGeometry.Topology.ThreeManifold.CutCapTopology

namespace DifferentialGeometry.Topology.ThreeManifold.CutCapTopology
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M Q D N Y : Type*} [TopologicalSpace M] [TopologicalSpace Q]
  [TopologicalSpace D] [TopologicalSpace N] [TopologicalSpace Y]
  (E : CutCapTopology M Q D N)
  [CompactSpace {x : E.tubes.core // x ∉ E.retainedCore}] [T2Space D]
  (fCore : C({x : E.tubes.core // x ∉ E.retainedCore}, Y))
  (fCap : (b : {b : E.tubes.Boundary // E.capDiscarded b}) → C(Manifold.ThreeBall, Y))
  (hboundary : ∀ (b : {b : E.tubes.Boundary // E.capDiscarded b}) (s : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2),
    fCap b (Manifold.sphereToThreeBall s) = fCore
      ⟨E.tubes.coreBoundarySphere b.1 (E.capping.attaching b.1 s),
        E.capDiscarded_coreBoundarySphere_not_mem_retainedCore b.1 b.2 _⟩)

theorem discardedDesc_injective_of_cap_intersections
    (hcore : Injective fCore) (hcap : ∀ b, Injective (fCap b))
    (hinter : ∀ b, range fCore ∩ range (fCap b) = range (fCap b ∘ Manifold.sphereToThreeBall))
    (hdisj : Pairwise fun b c => Disjoint (range (fCap b)) (range (fCap c))) :
    Injective (E.discardedDesc fCore fCap hboundary) := by
  have hcover (x : D) : x ∈ range E.discardedCoreInclusion ∪
      ⋃ b : {b : E.tubes.Boundary // E.capDiscarded b}, range (E.discardedCap b.1 b.2) := by
    rw [E.discardedCoreInclusion_union_discardedCaps]
    exact mem_univ _
  have hcross (x : {x : E.tubes.core // x ∉ E.retainedCore})
      (b : {b : E.tubes.Boundary // E.capDiscarded b}) (y : Manifold.ThreeBall)
      (hxy : fCore x = fCap b y) : E.discardedCoreInclusion x = E.discardedCap b.1 b.2 y := by
    have hy : fCap b y ∈ range fCore ∩ range (fCap b) := ⟨⟨x, hxy⟩, mem_range_self _⟩
    rw [hinter b] at hy
    obtain ⟨s, hs⟩ := hy
    have hys : Manifold.sphereToThreeBall s = y := hcap b hs
    have hxs : x = ⟨E.tubes.coreBoundarySphere b.1 (E.capping.attaching b.1 s),
        E.capDiscarded_coreBoundarySphere_not_mem_retainedCore b.1 b.2 _⟩ := by
      apply hcore
      exact hxy.trans (hs.symm.trans (hboundary b s))
    rw [← hys, hxs, E.discardedCap_boundary]
  intro x y hxy
  rcases hcover x with ⟨a, rfl⟩ | hx
  · rcases hcover y with ⟨a', rfl⟩ | hy
    · rw [E.discardedDesc_core, E.discardedDesc_core] at hxy
      exact congrArg E.discardedCoreInclusion (hcore hxy)
    · obtain ⟨b, z, rfl⟩ := mem_iUnion.mp hy
      rw [E.discardedDesc_core, E.discardedDesc_cap] at hxy
      exact hcross a b z hxy
  · obtain ⟨b, z, rfl⟩ := mem_iUnion.mp hx
    rcases hcover y with ⟨a, rfl⟩ | hy
    · rw [E.discardedDesc_cap, E.discardedDesc_core] at hxy
      exact (hcross a b z hxy.symm).symm
    · obtain ⟨c, z', rfl⟩ := mem_iUnion.mp hy
      rw [E.discardedDesc_cap, E.discardedDesc_cap] at hxy
      by_cases hbc : b = c
      · subst c
        exact congrArg (E.discardedCap b.1 b.2) (hcap b hxy)
      · exact (disjoint_left.mp (hdisj hbc) (mem_range_self z) ⟨z', hxy.symm⟩).elim

theorem discardedDesc_surjective_of_cover
    (hcover : range fCore ∪ (⋃ b, range (fCap b)) = univ) :
    Surjective (E.discardedDesc fCore fCap hboundary) := by
  intro y
  have hy : y ∈ range fCore ∪ (⋃ b, range (fCap b)) := by rw [hcover]; trivial
  rcases hy with ⟨x, rfl⟩ | hy
  · exact ⟨E.discardedCoreInclusion x, E.discardedDesc_core fCore fCap hboundary x⟩
  · obtain ⟨b, x, rfl⟩ := mem_iUnion.mp hy
    exact ⟨E.discardedCap b.1 b.2 x, E.discardedDesc_cap fCore fCap hboundary b x⟩

end DifferentialGeometry.Topology.ThreeManifold.CutCapTopology

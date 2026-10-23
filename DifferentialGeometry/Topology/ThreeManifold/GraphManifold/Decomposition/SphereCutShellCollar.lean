import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutCapped
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PlanarModels
import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.CollarOverlapVertical
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RoundedRegionPortShrink

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

section ShellCollar

variable {C Q : CompactCarrier.{u}} {B : MixedBoundaryCertificate C}
  (K : RelativeSphereCapping C Q B) (i : Fin B.sphereCount)




theorem shellLift_mem_source (z : ClosureSphere.{u}) {s : ℝ} (hs : s < 1) :
    (z, halfSpaceOneLift s) ∈ sphereHalfCollarSource := by
  change (halfSpaceOneLift s).val 0 < 1
  rw [DifferentialGeometry.Topology.ThreeManifold.GraphManifold.halfSpaceOneLift_coord_eq_max]
  exact max_lt hs one_pos

def capCollar (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) : Q.Carrier :=
  K.core (B.sphere i (ULift.up p.1, halfSpaceOneLift p.2))

theorem capCollar_zero (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    capCollar K i (z, 0) = K.core (B.sphere i (ULift.up z, halfZero)) := by
  rw [capCollar, DifferentialGeometry.Geometry.Collapse.halfSpaceOneLift_zero_eq_halfZero]

theorem core_injective : Injective K.core := K.core_embedding.isEmbedding.injective

theorem sphere_zero_mem_target (j : Fin B.sphereCount) (z : ClosureSphere.{u}) :
    B.sphere j (z, halfZero) ∈ (B.sphere j).target := by
  apply (B.sphere j).map_source
  rw [B.sphere_source]
  change (0 : ℝ) < 1
  norm_num

theorem exists_sphere_of_core_eq_cap {j : Fin B.sphereCount} {c : C.Carrier}
    {y : ClosedCell 3} (h : K.core c = K.cap j y) : ∃ z, c = B.sphere j (z, halfZero) := by
  have hm : K.core c ∈ range K.core ∩ range (K.cap j) := ⟨⟨c, rfl⟩, ⟨y, h.symm⟩⟩
  rw [K.core_cap_intersection] at hm
  obtain ⟨z, hz⟩ := hm
  exact ⟨z, core_injective K hz.symm⟩

theorem cap_isInteriorPoint (x : ClosedCell 3) : Q.model.IsInteriorPoint (K.cap i x) := by
  rw [Q.model.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  have hm : K.cap i x ∈ Q.model.boundary Q.Carrier := hb
  rw [K.boundary_exhausted] at hm
  obtain ⟨j, t, ht⟩ := mem_iUnion.mp hm
  rw [K.retained_zero] at ht
  obtain ⟨z, hz⟩ := exists_sphere_of_core_eq_cap K ht
  have h1 : B.tori.collar j (t, halfZero) ∈ (B.tori.collar j).target := by
    apply (B.tori.collar j).map_source
    rw [B.tori.source_eq]
    exact zero_mem_halfCollarSource t
  have h2 := sphere_zero_mem_target i z
  change B.tori.collar j (t, halfZero) = _ at hz
  rw [hz] at h1
  exact Set.disjoint_left.mp (B.cross_disjoint j i) h1 h2

theorem capCollar_notMem_range_cap (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : capCollar K i (z, s) ∉ range (K.cap i) := by
  rintro ⟨y, hy⟩
  obtain ⟨w, hw⟩ := exists_sphere_of_core_eq_cap K hy.symm
  have hs : (ULift.up z, halfSpaceOneLift s) ∈ (B.sphere i).source := by
    rw [B.sphere_source]
    exact shellLift_mem_source _ hs1
  have hw' : (w, halfZero) ∈ (B.sphere i).source := by
    rw [B.sphere_source]
    change (0 : ℝ) < 1
    norm_num
  have he := (B.sphere i).toPartialEquiv.injOn hs hw' hw
  have hc := congrArg (fun q : ClosureSphere.{u} × EuclideanHalfSpace 1 => q.2.val 0) he
  change (halfSpaceOneLift s).val 0 = (halfZero : EuclideanHalfSpace 1).val 0 at hc
  rw [DifferentialGeometry.Topology.ThreeManifold.GraphManifold.halfSpaceOneLift_coord_eq_max, max_eq_left hs0.le] at hc
  change s = (0 : ℝ) at hc
  linarith

theorem capCollar_injOn : InjOn (capCollar K i) {p | 0 ≤ p.2 ∧ p.2 < 1} := by
  intro p hp q hq h
  have hps : (ULift.up p.1, halfSpaceOneLift p.2) ∈ (B.sphere i).source := by
    rw [B.sphere_source]
    exact shellLift_mem_source _ hp.2
  have hqs : (ULift.up q.1, halfSpaceOneLift q.2) ∈ (B.sphere i).source := by
    rw [B.sphere_source]
    exact shellLift_mem_source _ hq.2
  have he := (B.sphere i).toPartialEquiv.injOn hps hqs (core_injective K h)
  have h1 : p.1 = q.1 := ULift.up_injective (congrArg Prod.fst he)
  have h2 := congrArg (fun r : ClosureSphere.{u} × EuclideanHalfSpace 1 => r.2.val 0) he
  change (halfSpaceOneLift p.2).val 0 = (halfSpaceOneLift q.2).val 0 at h2
  rw [DifferentialGeometry.Topology.ThreeManifold.GraphManifold.halfSpaceOneLift_coord_eq_max, DifferentialGeometry.Topology.ThreeManifold.GraphManifold.halfSpaceOneLift_coord_eq_max, max_eq_left hp.1, max_eq_left hq.1] at h2
  exact Prod.ext h1 h2

def capRegion (s₁ : ℝ) : Set Q.Carrier :=
  range (K.cap i) ∪ capCollar K i '' {p | 0 ≤ p.2 ∧ p.2 < s₁}

private def lowCut (s₁ : ℝ) : Set C.Carrier :=
  B.sphere i '' {q | q.2.val 0 < s₁}

private theorem isOpen_lowCut {s₁ : ℝ} (h1 : s₁ ≤ 1) : IsOpen (lowCut (B := B) i s₁) := by
  apply (B.sphere i).toOpenPartialHomeomorph.isOpen_image_of_subset_source
  · exact isOpen_lt (((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val).comp
      continuous_snd) continuous_const
  · intro q hq
    change q ∈ (B.sphere i).source
    rw [B.sphere_source]
    exact lt_of_lt_of_le hq h1

variable {i} in
private theorem mem_lowCut_iff_capCollar {s₁ : ℝ} {c : C.Carrier} :
    c ∈ lowCut (B := B) i s₁ ↔ ∃ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ,
      (0 ≤ p.2 ∧ p.2 < s₁) ∧ B.sphere i (ULift.up p.1, halfSpaceOneLift p.2) = c := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(q.1.down, q.2.val 0), ⟨q.2.property, hq⟩, ?_⟩
    change B.sphere i (ULift.up q.1.down, halfSpaceOneLift (q.2.val 0)) = B.sphere i q
    rw [DifferentialGeometry.Topology.ThreeManifold.Seifert.halfSpaceOneLift_coord]
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(ULift.up p.1, halfSpaceOneLift p.2), ?_, rfl⟩
    change (halfSpaceOneLift p.2).val 0 < s₁
    rw [DifferentialGeometry.Topology.ThreeManifold.GraphManifold.halfSpaceOneLift_coord_eq_max, max_eq_left hp.1]
    exact hp.2

theorem isOpen_capRegion {s₁ : ℝ} (h0 : 0 < s₁) (h1 : s₁ ≤ 1) :
    IsOpen (capRegion K i s₁) := by
  let Z : Set Q.Carrier :=
    K.core '' (lowCut (B := B) i s₁)ᶜ ∪ ⋃ j ∈ ({i}ᶜ : Set (Fin B.sphereCount)), range (K.cap j)
  have hZ : IsCompact Z := by
    refine IsCompact.union ?_ ?_
    · exact ((isOpen_lowCut i h1).isClosed_compl.isCompact).image K.core.continuous
    · exact (Set.toFinite _).isCompact_biUnion fun j _ => isCompact_range (K.cap j).continuous
  have heq : capRegion K i s₁ = Zᶜ := by
    ext x
    constructor
    · intro hx hZx
      rcases hx with ⟨y, rfl⟩ | ⟨p, hp, rfl⟩
      · rcases hZx with ⟨c, hc, hce⟩ | hZx
        · obtain ⟨z, rfl⟩ := exists_sphere_of_core_eq_cap K hce
          apply hc
          refine ⟨(z, halfZero), ?_, rfl⟩
          change (0 : ℝ) < s₁
          exact h0
        · obtain ⟨j, hj, y', hy'⟩ := mem_iUnion₂.mp hZx
          exact Set.disjoint_left.mp (K.cap_disjoint hj) ⟨y', hy'⟩ ⟨y, rfl⟩
      · rcases hZx with ⟨c, hc, hce⟩ | hZx
        · apply hc
          rw [core_injective K hce]
          exact mem_lowCut_iff_capCollar.mpr ⟨p, hp, rfl⟩
        · obtain ⟨j, hj, y', hy'⟩ := mem_iUnion₂.mp hZx
          obtain ⟨w, hw⟩ := exists_sphere_of_core_eq_cap K hy'.symm
          have ht1 : B.sphere i (ULift.up p.1, halfSpaceOneLift p.2) ∈ (B.sphere i).target := by
            apply (B.sphere i).map_source
            rw [B.sphere_source]
            exact shellLift_mem_source _ (lt_of_lt_of_le hp.2 h1)
          rw [hw] at ht1
          exact Set.disjoint_left.mp (B.sphere_disjoint hj) (sphere_zero_mem_target j w) ht1
    · intro hx
      rcases K.every_point x with ⟨c, rfl⟩ | ⟨j, y, rfl⟩
      · by_cases hc : c ∈ lowCut (B := B) i s₁
        · obtain ⟨p, hp, rfl⟩ := mem_lowCut_iff_capCollar.mp hc
          exact Or.inr ⟨p, hp, rfl⟩
        · exact absurd (show K.core c ∈ Z from Or.inl ⟨c, hc, rfl⟩) hx
      · by_cases hj : j = i
        · subst hj
          exact Or.inl ⟨y, rfl⟩
        · exact absurd (show K.cap j y ∈ Z from Or.inr (mem_iUnion₂.mpr ⟨j, hj, y, rfl⟩)) hx
  rw [heq]
  exact hZ.isClosed.isOpen_compl

theorem continuous_shellLift : Continuous halfSpaceOneLift := by
  have he : halfSpaceOneLift = fun t : ℝ =>
      halfSpaceOneHomeomorph.symm ⟨max 0 t, le_max_left 0 t⟩ :=
    funext halfSpaceOneLift_eq
  rw [he]
  exact halfSpaceOneHomeomorph.symm.continuous.comp
    ((continuous_const.max continuous_id).subtype_mk (fun t => le_max_left 0 t))

theorem continuousOn_capCollar : ContinuousOn (capCollar K i) {p | p.2 < 1} := by
  have hf : Continuous fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ =>
      ((ULift.up p.1 : ClosureSphere.{u}), halfSpaceOneLift p.2) :=
    (continuous_uliftUp.comp continuous_fst).prodMk (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.continuous_shellLift.comp continuous_snd)
  refine K.core.continuous.comp_continuousOn
    ((B.sphere i).contMDiffOn.continuousOn.comp hf.continuousOn ?_)
  intro p hp
  rw [B.sphere_source]
  exact shellLift_mem_source _ hp

theorem capCollar_zero_mem_range_cap (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    capCollar K i (z, 0) ∈ range (K.cap i) := by
  refine ⟨closureSphereToBall ((K.attaching i).symm (ULift.up z)), ?_⟩
  rw [K.boundary_eq, Diffeomorph.apply_symm_apply, capCollar_zero]

def capRegionClosed (s₁ : ℝ) : Set Q.Carrier :=
  range (K.cap i) ∪ capCollar K i '' {p | 0 ≤ p.2 ∧ p.2 ≤ s₁}

theorem isCompact_capRegionClosed {s₁ : ℝ} (h1 : s₁ < 1) :
    IsCompact (capRegionClosed K i s₁) := by
  refine (isCompact_range (K.cap i).continuous).union ?_
  have hc : IsCompact (univ ×ˢ Icc (0 : ℝ) s₁ :
      Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ)) :=
    isCompact_univ.prod isCompact_Icc
  have he : {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ | 0 ≤ p.2 ∧ p.2 ≤ s₁} =
      univ ×ˢ Icc (0 : ℝ) s₁ := by
    ext p
    simp [Set.mem_prod]
  rw [he]
  exact hc.image_of_continuousOn ((continuousOn_capCollar K i).mono fun p hp =>
    lt_of_le_of_lt hp.2.2 h1)

theorem capRegion_subset_closed (s₁ : ℝ) : capRegion K i s₁ ⊆ capRegionClosed K i s₁ := by
  rintro x (hx | ⟨p, hp, rfl⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨p, ⟨hp.1, hp.2.le⟩, rfl⟩

theorem closure_capRegion {s₁ : ℝ} (h0 : 0 < s₁) (h1 : s₁ < 1) :
    closure (capRegion K i s₁) = capRegionClosed K i s₁ := by
  apply le_antisymm
  · exact closure_minimal (capRegion_subset_closed K i s₁)
      (isCompact_capRegionClosed K i h1).isClosed
  · rintro x (hx | ⟨p, hp, rfl⟩)
    · exact subset_closure (Or.inl hx)
    · let s : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :=
        univ ×ˢ Ico (0 : ℝ) s₁
      have hcl : closure s = univ ×ˢ Icc (0 : ℝ) s₁ := by
        rw [closure_prod_eq, closure_univ, closure_Ico h0.ne]
      have hps : p ∈ closure s := by
        rw [hcl]
        exact ⟨mem_univ _, hp⟩
      have hcont : ContinuousOn (capCollar K i) (closure s) := by
        rw [hcl]
        exact (continuousOn_capCollar K i).mono fun q hq => lt_of_le_of_lt hq.2.2 h1
      have himg := hcont.image_closure (mem_image_of_mem _ hps)
      refine closure_mono ?_ himg
      rintro y ⟨q, hq, rfl⟩
      exact Or.inr ⟨q, hq.2, rfl⟩

theorem frontier_capRegion {s₁ : ℝ} (h0 : 0 < s₁) (h1 : s₁ < 1) :
    frontier (capRegion K i s₁) = capCollar K i '' {p | p.2 = s₁} := by
  rw [frontier, closure_capRegion K i h0 h1, (isOpen_capRegion K i h0 h1.le).interior_eq]
  ext x
  constructor
  · rintro ⟨hx | ⟨p, hp, rfl⟩, hn⟩
    · exact absurd (Or.inl hx) hn
    · rcases hp.2.lt_or_eq with hlt | heq
      · exact absurd (Or.inr ⟨p, ⟨hp.1, hlt⟩, rfl⟩) hn
      · exact ⟨p, heq, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨Or.inr ⟨p, ⟨hp ▸ h0.le, hp.le⟩, rfl⟩, ?_⟩
    rintro (⟨y, hy⟩ | ⟨q, hq, he⟩)
    · exact capCollar_notMem_range_cap K i p.1 (hp ▸ h0) (hp ▸ h1)
        ⟨y, by rw [hy]⟩
    · have hpq := capCollar_injOn K i ⟨hq.1, lt_trans hq.2 h1⟩ ⟨hp ▸ h0.le, hp ▸ h1⟩ he
      rw [hpq] at hq
      have h2 := hq.2
      rw [hp] at h2
      exact lt_irrefl s₁ h2

theorem isPreconnected_capRegion {s₁ : ℝ} (h0 : 0 < s₁) (h1 : s₁ < 1) :
    IsPreconnected (capRegion K i s₁) := by
  have hcap : IsPreconnected (range (K.cap i)) := by
    have := closedCell_three_connectedSpace
    exact isPreconnected_range (K.cap i).continuous
  have hcol : IsPreconnected (capCollar K i '' {p | 0 ≤ p.2 ∧ p.2 < s₁}) := by
    have he : {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ | 0 ≤ p.2 ∧ p.2 < s₁} =
        univ ×ˢ Ico (0 : ℝ) s₁ := by
      ext p
      simp [Set.mem_prod]
    rw [he]
    have hS : PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
      have hc : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
        isConnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 zero_le_one
      exact isPreconnected_iff_preconnectedSpace.mp hc.isPreconnected
    exact (isPreconnected_univ.prod isPreconnected_Ico).image _
      ((continuousOn_capCollar K i).mono fun q hq => lt_trans hq.2.2 h1)
  refine hcap.union' ?_ hcol
  obtain ⟨z⟩ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  exact ⟨capCollar K i (z, 0), capCollar_zero_mem_range_cap K i z,
    ⟨(z, 0), ⟨le_rfl, h0⟩, rfl⟩⟩

end ShellCollar

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

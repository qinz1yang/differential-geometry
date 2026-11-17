module

public import DifferentialGeometry.Topology.Manifold.Corner
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.TraceTop

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

namespace Rows

variable (Rw : Rows W E)

theorem residualSet_subset : ∀ F : Rw.slim.ResidualFace,
    Rw.slim.residualSet F ⊆
      {x | x ∈ Rw.slim.residualNear F ∧ Rw.slim.residualFn F x = 0}
  | .inl ⟨.inl ⟨i, A⟩, _⟩ => by
    intro x hx
    have hb : x ∈ pieceBoundary (Rw.zero.piece i) := image_mono A.subset hx
    rw [Rw.zero.boundary_eq i] at hb
    exact ⟨Rw.zero.zero_subset_near i hb, hb⟩
  | .inl ⟨.inr ⟨b, A, hA⟩, _⟩ => by
    intro x hx
    subst hA
    have h : x ∈ range fun t => (Rw.cusp.piece b).map (Rw.cusp.product b (t, iccEnd true)) := by
      obtain ⟨q, hq, rfl⟩ := hx
      rw [Rw.cusp.internalModelFace_eq b] at hq
      obtain ⟨t, rfl⟩ := hq
      exact ⟨t, rfl⟩
    rw [Rw.cusp.internal_eq b] at h
    exact h
  | .inr e => by
    intro x hx
    have h : x ∈ (Rw.slim.piece e.1.1.1).map '' slimModelEnd (Rw.slim.model e.1.1.1) e.1.1.2 := hx
    rw [Rw.slim.endFn_level e] at h
    exact h

theorem residualFn_smoothOn : ∀ F : Rw.slim.ResidualFace,
    ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ (Rw.slim.residualFn F) (Rw.slim.residualNear F)
  | .inl ⟨.inl F, _⟩ => (Rw.zero.ratio_smooth F.1).contMDiffOn
  | .inl ⟨.inr F, _⟩ => Rw.cusp.fn_smooth F.1
  | .inr e => Rw.slim.endFn_smooth e

theorem residualFn_regular : ∀ F : Rw.slim.ResidualFace, ∀ x ∈ Rw.slim.residualNear F,
    Rw.slim.residualFn F x = 0 → mfderiv W.model 𝓘(ℝ, ℝ) (Rw.slim.residualFn F) x ≠ 0
  | .inl ⟨.inl F, _⟩ => fun x _ h => Rw.zero.ratio_regular F.1 x h
  | .inl ⟨.inr F, _⟩ => Rw.cusp.fn_regular F.1
  | .inr e => Rw.slim.endFn_regular e

theorem residualFn_nonpos_subset : ∀ F : Rw.slim.ResidualFace,
    {x | x ∈ Rw.slim.residualNear F ∧ Rw.slim.residualFn F x ≤ 0} ⊆
      Rw.slim.rowSet (Rw.slim.residualOwner F)
  | .inl ⟨.inl F, _⟩ => fun x hx => by
    change x ∈ range (Rw.zero.piece F.1).map
    rw [Rw.zero.range_eq]
    exact hx.2
  | .inl ⟨.inr F, _⟩ => fun x hx => by
    change x ∈ range (Rw.cusp.piece F.1).map
    have h : x ∈ {x | x ∈ Rw.cusp.near F.1 ∧ Rw.cusp.cuspFn F.1 x ≤ 0} := hx
    rw [← Rw.cusp.near_eq] at h
    exact h.1
  | .inr e => fun x hx => by
    change x ∈ range (Rw.slim.piece e.1.1.1).map
    have h : x ∈ {x | x ∈ Rw.slim.endNear e ∧ Rw.slim.endFn e x ≤ 0} := hx
    rw [← Rw.slim.endFn_eq] at h
    exact h.1

theorem residualNear_subset_interior : ∀ F : Rw.slim.ResidualFace,
    (Rw.slim.residualNear F : Set W.Carrier) ⊆ W.interior
  | .inl ⟨.inl F, _⟩ => Rw.zero.near_interior F.1
  | .inl ⟨.inr F, _⟩ => Rw.cusp.near_interior F.1
  | .inr e => Rw.slim.endNear_interior e

theorem residualSet_subset_slimBoundary (F : Rw.slim.ResidualFace) :
    Rw.slim.residualSet F ⊆ Rw.slim.residualBoundary :=
  subset_iUnion (Rw.slim.residualSet) F

theorem residualSet_inl_disjoint
    {F F' : {F : NeighbourFace Rw.zero Rw.cusp // ∀ e, Rw.slim.endKind e ≠ some F}}
    (h : F ≠ F') :
    Disjoint (Rw.slim.residualSet (.inl F)) (Rw.slim.residualSet (.inl F')) :=
  Rw.neighbourSet_disjoint fun h' => h (Subtype.ext h')

theorem residualSet_inr_disjoint {e e' : Rw.slim.NewEnd} (h : e ≠ e') :
    Disjoint (Rw.slim.residualSet (.inr e)) (Rw.slim.residualSet (.inr e')) :=
  Rw.slim.endSet_disjoint fun h' => h (Subtype.ext h')

theorem residualOwner_inl_ne_inr
    (F : {F : NeighbourFace Rw.zero Rw.cusp // ∀ e, Rw.slim.endKind e ≠ some F})
    (e : Rw.slim.NewEnd) :
    Rw.slim.residualOwner (.inl F) ≠ Rw.slim.residualOwner (.inr e) := by
  obtain ⟨F | F, hF⟩ := F <;> simp [SlimPieces.residualOwner]

theorem mem_interior_cbase_of_neg {U : Set Rw.circle.Base} (hU : IsOpen U)
    {L : Finset Rw.CircleFace} {φ : Rw.CircleFace → Rw.circle.Base → ℝ}
    (hφc : ∀ f ∈ L, ContinuousOn (φ f) U)
    (hcb : Rw.circle.cbase ∩ U = {c' | c' ∈ U ∧ ∀ f ∈ L, φ f c' ≤ 0})
    {c : Rw.circle.Base} (hcU : c ∈ U) (hneg : ∀ f ∈ L, φ f c < 0) :
    c ∈ interior Rw.circle.cbase := by
  have hopen : IsOpen (U ∩ ⋂ f ∈ L, (U ∩ φ f ⁻¹' Iio 0)) :=
    hU.inter (isOpen_biInter_finset fun f hf => (hφc f hf).isOpen_inter_preimage hU isOpen_Iio)
  refine interior_maximal ?_ hopen ⟨hcU, mem_iInter₂.2 fun f hf => ⟨hcU, hneg f hf⟩⟩
  rintro c' ⟨hc'U, hc'⟩
  have h : c' ∈ {c' | c' ∈ U ∧ ∀ f ∈ L, φ f c' ≤ 0} :=
    ⟨hc'U, fun f hf => le_of_lt (mem_iInter₂.1 hc' f hf).2⟩
  rw [← hcb] at h
  exact h.1

theorem tube_interior_subset_interior_region :
    Rw.circle.tube (interior Rw.circle.cbase) ⊆ interior Rw.circle.region :=
  interior_maximal (Rw.circle.tube_mono_GSAFE interior_subset)
    (Rw.circle.isOpen_tube isOpen_interior)

theorem residualFn_neg_subset_interior (F : Rw.slim.ResidualFace) {x : W.Carrier}
    (hx : x ∈ Rw.slim.residualNear F) (hneg : Rw.slim.residualFn F x < 0) :
    x ∈ interior (Rw.slim.rowSet (Rw.slim.residualOwner F)) := by
  have hopen : IsOpen ((Rw.slim.residualNear F : Set W.Carrier) ∩
      Rw.slim.residualFn F ⁻¹' Iio 0) :=
    (Rw.residualFn_smoothOn F).continuousOn.isOpen_inter_preimage
      (Rw.slim.residualNear F).isOpen isOpen_Iio
  refine interior_maximal ?_ hopen ⟨hx, hneg⟩
  rintro y ⟨hy, hy'⟩
  exact Rw.residualFn_nonpos_subset F ⟨hy, le_of_lt hy'⟩

theorem false_of_two_owners {x : Rw.circle.domain}
    (hc : Rw.circle.proj x ∈ frontier Rw.circle.cbase) {F F' : Rw.slim.ResidualFace}
    (hown : Rw.slim.residualOwner F ≠ Rw.slim.residualOwner F')
    (hF : (x : W.Carrier) ∈ Rw.slim.residualSet F)
    (hF' : (x : W.Carrier) ∈ Rw.slim.residualSet F') : False := by
  obtain ⟨U, hcU, L, φ, -, -, hφ, hsurj, hcb⟩ := Rw.junctions.local_faces _ hc
  have hxint : W.model.IsInteriorPoint x :=
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 (Rw.circle.domain_interior x.2)
  have hφat : ∀ f ∈ L, MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (φ f) (Rw.circle.proj x) := fun f hf =>
    ((hφ f hf).1.contMDiffAt (U.isOpen.mem_nhds hcU)).mdifferentiableAt (by decide)
  have hproj : MDifferentiableAt W.model (𝓡 2) Rw.circle.proj x :=
    (Rw.circle.proj_smooth x).mdifferentiableAt (by decide)
  obtain ⟨w, hw⟩ := hsurj (fun _ => -1)
  obtain ⟨v, hv⟩ := Rw.circle.proj_submersion x w
  have hψd : ∀ f ∈ L, MDifferentiableAt W.model 𝓘(ℝ, ℝ) (fun y => φ f (Rw.circle.proj y)) x :=
    fun f hf => (hφat f hf).comp x hproj
  have hv₀ : ∀ f ∈ L, DifferentialGeometry.Topology.Manifold.dirDeriv W.model (fun y => φ f (Rw.circle.proj y)) x v < 0 := by
    intro f hf
    have hval : DifferentialGeometry.Topology.Manifold.dirDeriv W.model (fun y => φ f (Rw.circle.proj y)) x v = -1 := by
      have hcomp := mfderiv_comp x (hφat f hf) hproj
      have h1 := congrFun hw ⟨f, hf⟩
      simp only at h1
      unfold DifferentialGeometry.Topology.Manifold.dirDeriv DifferentialGeometry.Topology.Manifold.mderivR
      change ((mfderiv W.model 𝓘(ℝ, ℝ) (φ f ∘ Rw.circle.proj) x) v : ℝ) = -1
      rw [hcomp, ContinuousLinearMap.comp_apply, hv]
      exact h1
    rw [hval]
    norm_num
  have hxN := (Rw.residualSet_subset F hF).1
  have hxN' := (Rw.residualSet_subset F' hF').1
  have had : MDifferentiableAt W.model 𝓘(ℝ, ℝ)
      (fun y : Rw.circle.domain => Rw.slim.residualFn F y) x :=
    mdifferentiableAt_subtype_iff.2
      (((Rw.residualFn_smoothOn F).contMDiffAt
        ((Rw.slim.residualNear F).isOpen.mem_nhds hxN)).mdifferentiableAt (by decide))
  have had' : MDifferentiableAt W.model 𝓘(ℝ, ℝ)
      (fun y : Rw.circle.domain => Rw.slim.residualFn F' y) x :=
    mdifferentiableAt_subtype_iff.2
      (((Rw.residualFn_smoothOn F').contMDiffAt
        ((Rw.slim.residualNear F').isOpen.mem_nhds hxN')).mdifferentiableAt (by decide))
  have hda : mfderiv W.model 𝓘(ℝ, ℝ) (fun y : Rw.circle.domain => Rw.slim.residualFn F y) x ≠ 0 := by
    rw [DifferentialGeometry.mfderiv_restrict_open]
    exact Rw.residualFn_regular F _ hxN (Rw.residualSet_subset F hF).2
  have hda' : mfderiv W.model 𝓘(ℝ, ℝ) (fun y : Rw.circle.domain => Rw.slim.residualFn F' y) x ≠
      0 := by
    rw [DifferentialGeometry.mfderiv_restrict_open]
    exact Rw.residualFn_regular F' _ hxN' (Rw.residualSet_subset F' hF').2
  have hR : ∀ᶠ y in 𝓝 x, (∀ f ∈ L, φ f (Rw.circle.proj y) < 0) →
      y ∈ {y : Rw.circle.domain | (y : W.Carrier) ∈ interior Rw.circle.region} := by
    filter_upwards [(U.isOpen.preimage Rw.circle.proj.continuous).mem_nhds hcU] with y hyU hneg
    have hyint := Rw.mem_interior_cbase_of_neg U.isOpen (fun f hf => (hφ f hf).1.continuousOn)
      hcb hyU hneg
    exact Rw.tube_interior_subset_interior_region ⟨y, hyint, rfl⟩
  have hA : ∀ᶠ y : Rw.circle.domain in 𝓝 x, Rw.slim.residualFn F (y : W.Carrier) < 0 →
      y ∈ {y : Rw.circle.domain |
        (y : W.Carrier) ∈ interior (Rw.slim.rowSet (Rw.slim.residualOwner F))} := by
    filter_upwards [((Rw.slim.residualNear F).isOpen.preimage continuous_subtype_val).mem_nhds hxN]
      with y hy hneg
    exact Rw.residualFn_neg_subset_interior F hy hneg
  have hA' : ∀ᶠ y : Rw.circle.domain in 𝓝 x, Rw.slim.residualFn F' (y : W.Carrier) < 0 →
      y ∈ {y : Rw.circle.domain |
        (y : W.Carrier) ∈ interior (Rw.slim.rowSet (Rw.slim.residualOwner F'))} := by
    filter_upwards [((Rw.slim.residualNear F').isOpen.preimage continuous_subtype_val).mem_nhds
      hxN'] with y hy hneg
    exact Rw.residualFn_neg_subset_interior F' hy hneg
  have hdisj : ∀ a a' : Rw.slim.RowIndex ⊕ Bool, a ≠ a' →
      Disjoint {y : Rw.circle.domain | (y : W.Carrier) ∈ interior (allPieces Rw.slim Rw.edge
          Rw.circle a)}
        {y : Rw.circle.domain | (y : W.Carrier) ∈ interior (allPieces Rw.slim Rw.edge
          Rw.circle a')} := fun a a' h =>
    Set.disjoint_left.2 fun y hy hy' =>
      Set.disjoint_left.1 (Rw.junctions.interiors_disjoint h) hy hy'
  exact DifferentialGeometry.Topology.Manifold.false_of_three_sides hxint L (fun f y => φ f (Rw.circle.proj y)) hψd
    (fun f hf => (hφ f hf).2.1) hv₀ had (Rw.residualSet_subset F hF).2 hda had'
    (Rw.residualSet_subset F' hF').2 hda' hR hA hA'
    (hdisj (.inr false) (.inl _) (by simp)) (hdisj (.inr false) (.inl _) (by simp))
    (hdisj (.inl _) (.inl _) fun h => hown (Sum.inl_injective h))

theorem residualFace_eq_of_mem_region {x : W.Carrier} (hx : x ∈ Rw.circle.region)
    {F F' : Rw.slim.ResidualFace} (hF : x ∈ Rw.slim.residualSet F)
    (hF' : x ∈ Rw.slim.residualSet F') : F = F' := by
  obtain ⟨y, hyc, rfl⟩ := hx
  have hfr : Rw.circle.proj y ∈ frontier Rw.circle.cbase :=
    Rw.mem_frontier_cbase_of_fibre hyc ⟨y, rfl, rfl⟩ (Rw.residualSet_subset_slimBoundary F hF)
  by_contra hne
  rcases F with F | e <;> rcases F' with F' | e'
  · exact Set.disjoint_left.1 (Rw.residualSet_inl_disjoint fun h => hne (congrArg _ h)) hF hF'
  · exact Rw.false_of_two_owners hfr (Rw.residualOwner_inl_ne_inr F e') hF hF'
  · exact Rw.false_of_two_owners hfr (Rw.residualOwner_inl_ne_inr F' e).symm hF hF'
  · exact Set.disjoint_left.1 (Rw.residualSet_inr_disjoint fun h => hne (congrArg _ h)) hF hF'

theorem baseTrace_horizontal_disjoint {F F' : Rw.slim.ResidualFace} (h : F ≠ F') :
    Disjoint (Rw.baseTrace (.horizontal F)) (Rw.baseTrace (.horizontal F')) := by
  refine Set.disjoint_left.2 fun c hc hc' => h ?_
  obtain ⟨x, hx⟩ := Rw.circle.fibre_nonempty c
  exact Rw.residualFace_eq_of_mem_region (Rw.circle.fibre_subset_region hc.1 hx)
    (hc.2 hx) (hc'.2 hx)

theorem mem_baseTrace_of_mem_residualSet {x : Rw.circle.domain}
    (hxc : Rw.circle.proj x ∈ Rw.circle.cbase) {G : Rw.slim.ResidualFace}
    (hxG : (x : W.Carrier) ∈ Rw.slim.residualSet G) :
    Rw.circle.proj x ∈ Rw.baseTrace (.horizontal G) := by
  have hxf : (x : W.Carrier) ∈ Rw.circle.fibre (Rw.circle.proj x) := ⟨x, rfl, rfl⟩
  have hfr := Rw.mem_frontier_cbase_of_fibre hxc hxf (Rw.residualSet_subset_slimBoundary G hxG)
  obtain ⟨f, hf⟩ := Rw.exists_mem_baseTrace hfr
  rcases f with G' | C
  · have hGG : G' = G := Rw.residualFace_eq_of_mem_region
      (Rw.circle.fibre_subset_region hxc hxf) (hf.2 hxf) hxG
    rw [← hGG]
    exact hf
  · have hv := hf
    rw [Rw.baseTrace_vertical_eq] at hv
    obtain ⟨c₂, hc₂, hc₂eq⟩ := hv
    have hc₂' : c₂ ∈ Rw.edge.cbase := C.subset hc₂
    have hxr : (x : W.Carrier) ∈ Rw.edge.rim c₂ := by
      rw [Rw.junctions.rim_fibre _ hc₂', hc₂eq]
      exact hxf
    have hxP : (x : W.Carrier) ∈ Rw.edge.edgePiece ∩ Rw.slim.residualSet G :=
      ⟨Rw.edge.disk_subset_edgePiece hc₂' (Rw.edge.rim_subset_disk _ hxr), hxG⟩
    rw [Rw.junctions.edge_faces G] at hxP
    obtain ⟨e, hxE⟩ := mem_iUnion.1 hxP
    obtain ⟨heG, hxe⟩ := mem_iUnion.1 hxE
    have hce : c₂ = e.1 := by
      by_contra hne
      exact Set.disjoint_left.1 (Rw.edge.disk_disjoint hne) (Rw.edge.rim_subset_disk _ hxr) hxe
    rw [← hc₂eq, hce, ← heG]
    exact Rw.rimBase_mem_baseTrace_horizontal e

theorem residualSet_inter_region_eq_tube (G : Rw.slim.ResidualFace) :
    Rw.slim.residualSet G ∩ Rw.circle.region = Rw.circle.tube (Rw.baseTrace (.horizontal G)) := by
  apply Subset.antisymm
  · rintro _ ⟨hxG, y, hyc, rfl⟩
    exact ⟨y, Rw.mem_baseTrace_of_mem_residualSet hyc hxG, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hyf : (y : W.Carrier) ∈ Rw.circle.fibre (Rw.circle.proj y) := ⟨y, rfl, rfl⟩
    exact ⟨hy.2 hyf, y, hy.1, rfl⟩

theorem label_classification {c : Rw.circle.Base} {f f' : Rw.CircleFace}
    (hf : c ∈ Rw.baseTrace f) (hf' : c ∈ Rw.baseTrace f') (hne : f ≠ f') :
    ∃ e : Rw.edge.EdgeEnd, c = Rw.junctions.rimBase e.1 ∧
      ((f = .vertical e.component ∧ f' = .horizontal (Rw.junctions.horizontal e)) ∨
        (f = .horizontal (Rw.junctions.horizontal e) ∧ f' = .vertical e.component)) := by
  rcases f with F | C <;> rcases f' with F' | C'
  · exact absurd (Set.disjoint_left.1 (Rw.baseTrace_horizontal_disjoint
      fun h => hne (congrArg _ h)) hf hf') id
  · have h : c ∈ Rw.baseTrace (.vertical C') ∩ Rw.baseTrace (.horizontal F) := ⟨hf', hf⟩
    rw [Rw.baseTrace_vertical_inter_horizontal] at h
    obtain ⟨e, ⟨heC, heF⟩, rfl⟩ := h
    exact ⟨e, rfl, Or.inr ⟨heF ▸ rfl, heC ▸ rfl⟩⟩
  · have h : c ∈ Rw.baseTrace (.vertical C) ∩ Rw.baseTrace (.horizontal F') := ⟨hf, hf'⟩
    rw [Rw.baseTrace_vertical_inter_horizontal] at h
    obtain ⟨e, ⟨heC, heF⟩, rfl⟩ := h
    exact ⟨e, rfl, Or.inl ⟨heC ▸ rfl, heF ▸ rfl⟩⟩
  · exact absurd (Set.disjoint_left.1 (Rw.baseTrace_vertical_disjoint
      fun h => hne (congrArg _ h)) hf hf') id

theorem labels_rimBase_eq (e : Rw.edge.EdgeEnd) :
    {f : Rw.CircleFace | Rw.junctions.rimBase e.1 ∈ Rw.baseTrace f} =
      {.vertical e.component, .horizontal (Rw.junctions.horizontal e)} := by
  ext f
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hf
    by_cases hv : f = .vertical e.component
    · exact Or.inl hv
    · obtain ⟨e', he', hcases⟩ := Rw.label_classification hf
        (Rw.rimBase_mem_baseTrace_vertical e) hv
      have hee : e = e' := Rw.rimBase_injective he'
      subst hee
      rcases hcases with ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd h (by simp)
      · exact Or.inr h
  · rintro (rfl | rfl)
    · exact Rw.rimBase_mem_baseTrace_vertical e
    · exact Rw.rimBase_mem_baseTrace_horizontal e

theorem labels_subsingleton {c : Rw.circle.Base}
    (hc : ∀ e : Rw.edge.EdgeEnd, c ≠ Rw.junctions.rimBase e.1) :
    {f : Rw.CircleFace | c ∈ Rw.baseTrace f}.Subsingleton := by
  intro f hf f' hf'
  by_contra hne
  obtain ⟨e, he, -⟩ := Rw.label_classification hf hf' hne
  exact hc e he

theorem ncard_labels_le_two (c : Rw.circle.Base) :
    {f : Rw.CircleFace | c ∈ Rw.baseTrace f}.ncard ≤ 2 := by
  by_cases hc : ∃ e : Rw.edge.EdgeEnd, c = Rw.junctions.rimBase e.1
  · obtain ⟨e, rfl⟩ := hc
    rw [Rw.labels_rimBase_eq e]
    exact (ncard_insert_le _ _).trans (by rw [ncard_singleton])
  · push Not at hc
    have := Rw.finite_circleFace
    exact (Set.ncard_le_one_iff_subsingleton.2 (Rw.labels_subsingleton hc)).trans
      (by norm_num)

end Rows

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

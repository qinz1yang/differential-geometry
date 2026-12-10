module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutPresentationMain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceTorusFamilyComponent
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluingCollar
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section
section BlockCoreAbstractSource

set_option autoImplicit false
noncomputable section
open Set Function Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

section Sets

variable {M : ConnectedClosedOrientedManifold.{u} 3} (F : CollaredTorusFamily M.Carrier)
  (W : CompactCarrier.{u}) (φ : W.Carrier → M.Carrier)

def coreImage : Set M.Carrier := φ '' (W.interior : Set W.Carrier)

theorem coreImage_subset_interiorImage
    (hc : ∀ x ∈ (W.interior : Set W.Carrier), φ x ∉ zeroSet F) :
    coreImage W φ ⊆ (interiorImage F : Set M.Carrier) := by
  rintro _ ⟨x, hx, rfl⟩
  exact hc x hx

theorem rmapK_mem_coreImage_iff
    (hd : ∀ x ∈ W.model.boundary W.Carrier, φ x ∈ zeroSet F)
    {x : (cutCarrier F).Carrier} (hx : x ∈ (cutCarrier F).interior) :
    rmapK F x ∈ coreImage W φ ↔ rmapK F x ∈ range φ := by
  constructor
  · rintro ⟨y, -, hy⟩
    exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_, hy⟩
    rcases W.model.isInteriorPoint_or_isBoundaryPoint y with h | h
    · exact h
    · exfalso
      exact rmapK_interior_mem F hx (hy ▸ hd y h)

theorem blockCore_sets [ConnectedSpace W.Carrier] (hφ : Continuous φ)
    (hopen : IsOpen (coreImage W φ))
    (hc : ∀ x ∈ (W.interior : Set W.Carrier), φ x ∉ zeroSet F)
    (hd : ∀ x ∈ W.model.boundary W.Carrier, φ x ∈ zeroSet F)
    (Dc : (cutCarrier F).Components) :
    ∃ j : Fin Dc.count,
      (∀ x : (cutCarrier F).Carrier,
        x ∈ (cutCarrier F).pieceInterior (Dc.piece j) ↔
          x ∈ (cutCarrier F).interior ∧ rmapK F x ∈ coreImage W φ) ∧
      (∀ e ∈ coreImage W φ, ∃ x ∈ (cutCarrier F).pieceInterior (Dc.piece j),
        rmapK F x = e) ∧
      (∀ j' : Fin Dc.count, j' ≠ j → ∀ x ∈ (cutCarrier F).pieceInterior (Dc.piece j'),
        rmapK F x ∉ coreImage W φ) := by
  classical
  have hc' : ∀ x : W.interior, φ x.1 ∈ interiorImage F := fun x => hc x.1 x.2
  let g : W.interior → (cutCarrier F).Carrier :=
    fun x => ((interiorEquiv F).symm ⟨φ x.1, hc' x⟩).1
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun x : W.interior => (⟨φ x.1, hc' x⟩ : interiorImage F)) :=
      (hφ.comp continuous_subtype_val).subtype_mk _
    have h2 := (contMDiff_interiorSymm F).continuous
    exact continuous_subtype_val.comp (h2.comp h1)
  have hmem : ∀ x : (cutCarrier F).Carrier, x ∈ range g ↔
      x ∈ (cutCarrier F).interior ∧ rmapK F x ∈ coreImage W φ := by
    intro x
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨((interiorEquiv F).symm ⟨φ y.1, hc' y⟩).2, y.1, y.2, ?_⟩
      have := congrArg Subtype.val ((interiorEquiv F).apply_symm_apply ⟨φ y.1, hc' y⟩)
      exact this.symm
    · rintro ⟨hx, y, hy, hyx⟩
      refine ⟨⟨y, hy⟩, ?_⟩
      exact interiorEquiv_symm_val F ⟨φ y, hc' ⟨y, hy⟩⟩ x hx hyx.symm
  have : Nonempty W.Carrier := inferInstance
  have hne : (W.interior : Set W.Carrier).Nonempty :=
    (dense_manifold_interior (I := W.model) (M := W.Carrier)).nonempty
  have : Nonempty W.interior := hne.to_subtype
  have : PreconnectedSpace W.interior :=
    isPreconnected_iff_preconnectedSpace.mp
      (isPreconnected_manifold_interior (I := W.model) (M := W.Carrier))
  have hpre : IsPreconnected (range g) := isPreconnected_range hg_cont
  obtain ⟨j, hj⟩ := exists_owner F Dc hpre (range_nonempty g)
  have hrange : IsClosed (range φ) := (isCompact_range hφ).isClosed
  have hP : IsPreconnected ((cutCarrier F).pieceInterior (Dc.piece j) :
      Set (cutCarrier F).Carrier) :=
    isPreconnected_iff_preconnectedSpace.mpr (Dc.interior_connected j).toPreconnectedSpace
  have hrg : ∀ x ∈ range g, x ∈ (cutCarrier F).pieceInterior (Dc.piece j) :=
    fun x hx => ⟨hj hx, ((hmem x).mp hx).1⟩
  have key : ∀ x : (cutCarrier F).Carrier,
      x ∈ (cutCarrier F).pieceInterior (Dc.piece j) ↔
        x ∈ (cutCarrier F).interior ∧ rmapK F x ∈ coreImage W φ := by
    intro x
    constructor
    · intro hx
      refine ⟨hx.2, ?_⟩
      obtain ⟨x0, hx0⟩ := range_nonempty g
      have hcont := contMDiff_rmapK F |>.continuous
      have h := (isPreconnected_iff_subset_of_disjoint.mp hP)
        {x | rmapK F x ∈ coreImage W φ} {x | rmapK F x ∉ range φ}
        (hopen.preimage hcont) (hrange.isOpen_compl.preimage hcont)
        (fun y hy => by
          by_cases h : rmapK F y ∈ range φ
          · exact Or.inl ((rmapK_mem_coreImage_iff F W φ hd hy.2).mpr h)
          · exact Or.inr h)
        (by
          ext y
          simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          intro _ h1 h2
          exact h2 (by obtain ⟨z, -, hz⟩ := h1; exact ⟨z, hz⟩))
      rcases h with h | h
      · exact h hx
      · exfalso
        have := h (hrg x0 hx0)
        obtain ⟨z, -, hz⟩ := ((hmem x0).mp hx0).2
        exact this ⟨z, hz⟩
    · intro hx
      exact hrg x ((hmem x).mpr hx)
  refine ⟨j, key, ?_, ?_⟩
  · intro e he
    have he' : e ∈ (interiorImage F : Set M.Carrier) :=
      coreImage_subset_interiorImage F W φ hc he
    have hrx : rmapK F ((interiorEquiv F).symm ⟨e, he'⟩).1 = e :=
      congrArg Subtype.val ((interiorEquiv F).apply_symm_apply ⟨e, he'⟩)
    exact ⟨_, (key _).mpr ⟨((interiorEquiv F).symm ⟨e, he'⟩).2, by rw [hrx]; exact he⟩, hrx⟩
  · intro j' hj' x hx hxE
    have h1 : x ∈ (cutCarrier F).pieceInterior (Dc.piece j) := (key x).mpr ⟨hx.2, hxE⟩
    exact Set.disjoint_left.mp (Dc.disjoint hj') hx.1 h1.1

end Sets

section Diffeo

variable {M : ConnectedClosedOrientedManifold.{u} 3} (F : CollaredTorusFamily M.Carrier)
  (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier] (φ : W.Carrier → M.Carrier)

theorem blockCore_diffeo (hφ : Continuous φ)
    (ha : IsLocalDiffeomorph W.model (𝓡 3) ∞ (fun x : W.interior => φ x.1))
    (hb : Injective (fun x : W.interior => φ x.1))
    (hc : ∀ x ∈ (W.interior : Set W.Carrier), φ x ∉ zeroSet F)
    (hd : ∀ x ∈ W.model.boundary W.Carrier, φ x ∈ zeroSet F)
    (Dc : (cutCarrier F).Components) :
    ∃ j : Fin Dc.count,
      Nonempty (Diffeomorph (cutCarrier F).model W.model
        ((cutCarrier F).pieceInterior (Dc.piece j)) W.interior ∞) ∧
      rmapK F '' ((cutCarrier F).pieceInterior (Dc.piece j) : Set _) =
        coreImage W φ ∧
      (∀ j' : Fin Dc.count, j' ≠ j →
        Disjoint (rmapK F '' ((cutCarrier F).pieceInterior (Dc.piece j') : Set _))
          (coreImage W φ)) := by
  have hopen : IsOpen (coreImage W φ) := by
    have h := ha.isLocalHomeomorph.isOpenMap.isOpen_range
    have : range (fun x : W.interior => φ x.1) = coreImage W φ := by
      ext y; simp [coreImage]
    rwa [this] at h
  obtain ⟨j, hkey, hsurj, hdisj⟩ := blockCore_sets F W φ hφ hopen hc hd Dc
  have hc' : ∀ x : W.interior, φ x.1 ∈ interiorImage F := fun x => hc x.1 x.2
  let a : W.interior → interiorImage F := fun x => ⟨φ x.1, hc' x⟩
  have ha' : IsLocalDiffeomorph W.model (𝓡 3) ∞ a := fun x =>
    isLocalDiffeomorphAt_subtypeCodRestrict hc' (ha x)
  let b := (interiorDiffeomorph F).symm
  have hb' : IsLocalDiffeomorph (𝓡 3) (cutCarrier F).model ∞
      (fun z : interiorImage F => ((b z) : (cutCarrier F).interior).1) := fun z =>
    IsLocalDiffeomorphAt.comp (hf := b.isLocalDiffeomorph z)
      (hg := isLocalDiffeomorph_subtype_val (I := (cutCarrier F).model)
        (cutCarrier F).interior (b z))
  have hcomp : IsLocalDiffeomorph W.model (cutCarrier F).model ∞
      (fun x : W.interior => ((b (a x)) : (cutCarrier F).interior).1) := fun x =>
    IsLocalDiffeomorphAt.comp (hf := ha' x) (hg := hb' (a x))
  have hmemP : ∀ x : W.interior, ((b (a x)) : (cutCarrier F).interior).1 ∈
      (cutCarrier F).pieceInterior (Dc.piece j) := by
    intro x
    refine (hkey _).mpr ⟨(b (a x)).2, ⟨x.1, x.2, ?_⟩⟩
    exact (congrArg Subtype.val ((interiorEquiv F).apply_symm_apply (a x))).symm
  let f : W.interior → (cutCarrier F).pieceInterior (Dc.piece j) :=
    fun x => ⟨((b (a x)) : (cutCarrier F).interior).1, hmemP x⟩
  have hf : IsLocalDiffeomorph W.model (cutCarrier F).model ∞ f := fun x =>
    isLocalDiffeomorphAt_subtypeCodRestrict hmemP (hcomp x)
  have hinj : Injective f := by
    intro x y hxy
    have h0 : ((b (a x)) : (cutCarrier F).interior).1 = ((b (a y)) : (cutCarrier F).interior).1 :=
      congrArg (fun z : (cutCarrier F).pieceInterior (Dc.piece j) => z.1) hxy
    have h1 : b (a x) = b (a y) := Subtype.ext h0
    have h2 : a x = a y := b.injective h1
    exact hb (congrArg Subtype.val h2)
  have hsurj' : Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, hxy⟩ := (hkey y).mp hy |>.2
    refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
    exact interiorEquiv_symm_val F ⟨φ x, hc' ⟨x, hx⟩⟩ y hy.2 hxy.symm
  refine ⟨j, ⟨(hf.diffeomorphOfBijective ⟨hinj, hsurj'⟩).symm⟩, ?_, ?_⟩
  · ext e
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ((hkey x).mp hx).2
    · intro he
      obtain ⟨x, hx, hxe⟩ := hsurj e he
      exact ⟨x, hx, hxe⟩
  · intro j' hj'
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩
    exact hdisj j' hj' x hx
end Diffeo

end DifferentialGeometry.RicciFlow.LongTime
end
end BlockCoreAbstractSource

set_option autoImplicit false
noncomputable section
open Set Function Manifold TopologicalSpace DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

section Core

variable {P : EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K} {t : ℝ}
  (D : TruncatedCutData cores t) (ht : cores.start ≤ t)

def corePhi (c : Fin cores.count) :
    (D.truncation c).core.Carrier → (postStage F.observation t).Carrier :=
  fun x => cores.map c t ht ((D.truncation c).inclusion x)

def coreComp (c : Fin cores.count) :
    ConnectedComponents (postStage F.observation t).toClosedOrientedManifold.Carrier :=
  ConnectedComponents.mk (corePhi D ht c
    (Classical.choice (D.truncation c).connected.toNonempty))

variable (hdom : ∀ i, range (D.truncation i).inclusion ⊆
  (cores.domain i t : Set (cores.model i).Carrier))
include hdom

theorem corePhi_continuous (c : Fin cores.count) : Continuous (corePhi D ht c) :=
  (cores.smooth c t ht).continuousOn.comp_continuous (D.truncation c).inclusion.continuous
    (fun x => hdom c ⟨x, rfl⟩)

omit hdom in
theorem isLocalDiffeomorphAt_map (c : Fin cores.count) {y : (cores.model c).Carrier}
    (hy : y ∈ (cores.domain c t : Set _)) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (cores.map c t ht) y := by
  obtain ⟨φ, hs, hap, -⟩ := exists_openEmbChart (cores.domain c t) ⟨⟨y, hy⟩⟩
    (cores.map c t ht) (cores.embedding c t ht)
  exact ⟨φ, by rw [hs]; exact hy, fun z hz => (hap z (by rw [hs] at hz; exact hz)).symm⟩

theorem corePhi_localDiffeo (c : Fin cores.count) :
    IsLocalDiffeomorph (D.truncation c).core.model (𝓡 3) ∞
      (fun x : (D.truncation c).core.interior => corePhi D ht c x.1) := by
  intro x
  have hi := isLocalDiffeomorphAt_of_isInteriorPoint_of_isImmersion
    (D.truncation c).embedding.isImmersion x.property (by rfl)
  have h1 : IsLocalDiffeomorphAt (D.truncation c).core.model (𝓡 3) ∞
      (fun x : (D.truncation c).core.interior => (D.truncation c).inclusion x.1) x :=
    (isLocalDiffeomorph_subtype_val (D.truncation c).core.interior x).comp (𝓡 3) _ hi
  exact IsLocalDiffeomorphAt.comp (hf := h1)
    (hg := isLocalDiffeomorphAt_map ht c (hdom c ⟨x.1, rfl⟩))

theorem corePhi_injective (c : Fin cores.count) : Injective (corePhi D ht c) := by
  intro x y hxy
  have h := (cores.embedding c t ht).isEmbedding.injective
    (a₁ := ⟨_, hdom c ⟨x, rfl⟩⟩) (a₂ := ⟨_, hdom c ⟨y, rfl⟩⟩) hxy
  have h2 := Subtype.ext_iff.mp h
  exact (D.truncation c).embedding.isEmbedding.injective h2

theorem corePhi_ne {c c' : Fin cores.count} (h : c ≠ c')
    (x : (D.truncation c).core.Carrier) (y : (D.truncation c').core.Carrier) :
    corePhi D ht c x ≠ corePhi D ht c' y := fun hxy =>
  Set.disjoint_left.mp (cores.disjoint t ht h)
    ⟨_, hdom c ⟨x, rfl⟩, rfl⟩ ⟨_, hdom c' ⟨y, rfl⟩, hxy.symm⟩

theorem corePhi_comp (c : Fin cores.count) (x : (D.truncation c).core.Carrier) :
    ConnectedComponents.mk (corePhi D ht c x) = coreComp D ht c := by
  have := (D.truncation c).connected
  have hpre := isPreconnected_range (corePhi_continuous D ht hdom c)
  exact ConnectedComponents.coe_eq_coe'.mpr
    (hpre.subset_connectedComponent ⟨_, rfl⟩ ⟨x, rfl⟩)

end Core

section Block

variable {P : EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K} {t : ℝ}
  (D : TruncatedCutData cores t) (ht : cores.start ≤ t)

abbrev sliceM
    (C : ConnectedComponents (postStage F.observation t).toClosedOrientedManifold.Carrier) :=
  (postStage F.observation t).toClosedOrientedManifold.component C

def sliceDec
    (C : ConnectedComponents (postStage F.observation t).toClosedOrientedManifold.Carrier) :
    DifferentialGeometry.Topology.TorusDecomposition (sliceM C) :=
  (cutPresentation (sliceM C) (componentFamily D ht C)).toTorusDecomposition

theorem sliceDec_carrier
    (C : ConnectedComponents (postStage F.observation t).toClosedOrientedManifold.Carrier) :
    (sliceDec D ht C).carrier = cutCarrier (componentFamily D ht C) := rfl

theorem mem_zeroSet
    (C : ConnectedComponents (postStage F.observation t).toClosedOrientedManifold.Carrier)
    (z : (sliceM C).Carrier) :
    z ∈ zeroSet (componentFamily D ht C) ↔
      ∃ (x : SliceIdx D) (p : Torus), comp D ht x = C ∧
        (z.1 : (postStage F.observation t).Carrier) =
          cores.map x.1 t ht ((D.truncation x.1).cuspMap x.2 (p, halfZero)) := by
  have key : ∀ (k : Fin (componentFamily D ht C).count) (p : Torus),
      ((((componentFamily D ht C).collar k) (p, 0)).val : (postStage F.observation t).Carrier) =
        stageCollar D ht ((cidxEquiv D ht C).symm k).1 (p, 0) := fun k p =>
    restrictCollar_apply _ _ _ (cidx_target_subset D ht _) (p, 0)
      (by rw [stageCollar_source]; exact DifferentialGeometry.Topology.ThreeManifold.zero_mem_signedCollarSource p)
  constructor
  · intro hz
    obtain ⟨k, ⟨⟨p, s⟩, ⟨-, hs⟩, hq⟩⟩ := mem_iUnion.mp hz
    have hs0 : s = 0 := hs
    subst hs0
    refine ⟨((cidxEquiv D ht C).symm k).1, p, ((cidxEquiv D ht C).symm k).2, ?_⟩
    rw [← stageCollar_zero D ht, ← key k p]
    exact (congrArg Subtype.val hq).symm
  · rintro ⟨x, p, hx, hz⟩
    refine mem_iUnion.mpr ⟨cidxEquiv D ht C ⟨x, hx⟩, ⟨(p, 0), ⟨trivial, rfl⟩, ?_⟩⟩
    apply Subtype.ext
    have h := key (cidxEquiv D ht C ⟨x, hx⟩) p
    rw [Equiv.symm_apply_apply] at h
    exact h.trans ((stageCollar_zero D ht x p).trans hz.symm)

def blockImage
    (C : ConnectedComponents (postStage F.observation t).toClosedOrientedManifold.Carrier)
    (j : Fin (sliceDec D ht C).components.count) : Set (postStage F.observation t).Carrier :=
  (fun x => (rmapK (componentFamily D ht C) x).1) ''
    ((cutCarrier (componentFamily D ht C)).pieceInterior
      ((sliceDec D ht C).components.piece j) : Set _)

variable (hdom : ∀ i, range (D.truncation i).inclusion ⊆
  (cores.domain i t : Set (cores.model i).Carrier))

def corePhiComp (c : Fin cores.count) (x : (D.truncation c).core.Carrier) :
    (sliceM (coreComp D ht c)).Carrier :=
  ⟨corePhi D ht c x, corePhi_comp D ht hdom c x⟩

theorem corePhi_not_zeroSet (c : Fin cores.count) {x : (D.truncation c).core.Carrier}
    (hx : x ∈ ((D.truncation c).core.interior : Set _)) :
    corePhiComp D ht hdom c x ∉
      zeroSet (componentFamily D ht (coreComp D ht c)) := by
  rw [mem_zeroSet]
  rintro ⟨⟨c', q⟩, p, -, hz⟩
  have hz' : corePhi D ht c x = corePhi D ht c' ((D.truncation c').boundary.torusMap q p) := by
    have := (D.truncation c').cusp_zero q p
    change cores.map c t ht _ = cores.map c' t ht ((D.truncation c').cuspMap q (p, halfZero)) at hz
    rw [this] at hz
    exact hz
  by_cases h : c = c'
  · subst h
    have := corePhi_injective D ht hdom c hz'
    have hb : x ∈ (D.truncation c).core.model.boundary (D.truncation c).core.Carrier := by
      rw [(D.truncation c).boundary_exhausted, this]
      exact mem_iUnion.mpr ⟨q, p, rfl⟩
    exact (D.truncation c).core.model.disjoint_interior_boundary.le_bot ⟨hx, hb⟩
  · exact corePhi_ne D ht hdom h _ _ hz'

theorem corePhi_boundary_zeroSet (c : Fin cores.count) {y : (D.truncation c).core.Carrier}
    (hy : y ∈ (D.truncation c).core.model.boundary (D.truncation c).core.Carrier) :
    corePhiComp D ht hdom c y ∈
      zeroSet (componentFamily D ht (coreComp D ht c)) := by
  rw [(D.truncation c).boundary_exhausted] at hy
  obtain ⟨q, p, rfl⟩ := mem_iUnion.mp hy
  rw [mem_zeroSet]
  refine ⟨⟨c, q⟩, p, ?_, ?_⟩
  · have hsrc : ((p : Torus), (0 : ℝ)) ∈ (stageCollar D ht ⟨c, q⟩).source := by
      rw [stageCollar_source]; exact DifferentialGeometry.Topology.ThreeManifold.zero_mem_signedCollarSource p
    have hmem := stageCollar_target_subset_comp D ht ⟨c, q⟩
      ((stageCollar D ht ⟨c, q⟩).map_source hsrc)
    have h2 : stageCollar D ht ⟨c, q⟩ (p, 0) =
        corePhi D ht c ((D.truncation c).boundary.torusMap q p) := by
      rw [stageCollar_zero D ht ⟨c, q⟩ p]
      exact congrArg _ ((D.truncation c).cusp_zero q p)
    rw [h2] at hmem
    exact hmem.symm.trans (corePhi_comp D ht hdom c _)
  · exact congrArg _ ((D.truncation c).cusp_zero q p).symm

include hdom in
theorem blockCoreIdentification (c : Fin cores.count) :
    ∃ j : Fin (sliceDec D ht (coreComp D ht c)).components.count,
      Nonempty (Diffeomorph (sliceDec D ht (coreComp D ht c)).carrier.model
        (D.truncation c).core.model
        ((sliceDec D ht (coreComp D ht c)).carrier.pieceInterior
          ((sliceDec D ht (coreComp D ht c)).components.piece j))
        (D.truncation c).core.interior ∞) ∧
      blockImage D ht (coreComp D ht c) j =
        corePhi D ht c '' ((D.truncation c).core.interior : Set _) ∧
      ∀ j' : Fin (sliceDec D ht (coreComp D ht c)).components.count, j' ≠ j →
        Disjoint (blockImage D ht (coreComp D ht c) j')
          (corePhi D ht c '' ((D.truncation c).core.interior : Set _)) := by
  have := (D.truncation c).connected
  have hloc : IsLocalDiffeomorph (D.truncation c).core.model (𝓡 3) ∞
      (fun x : (D.truncation c).core.interior => corePhiComp D ht hdom c x.1) := fun x =>
    isLocalDiffeomorphAt_subtypeCodRestrict
      (V := (postStage F.observation t).toClosedOrientedManifold.componentOpen
        (coreComp D ht c))
      (f := fun x : (D.truncation c).core.interior => corePhi D ht c x.1)
      (fun x => corePhi_comp D ht hdom c x.1) (corePhi_localDiffeo D ht hdom c x)
  obtain ⟨j, hdiff, himg, hdisj⟩ := blockCore_diffeo
    (componentFamily D ht (coreComp D ht c)) (D.truncation c).core
    (corePhiComp D ht hdom c)
    (Continuous.subtype_mk (corePhi_continuous D ht hdom c) _) hloc
    (fun x y hxy => Subtype.ext (corePhi_injective D ht hdom c (congrArg Subtype.val hxy)))
    (fun x hx => corePhi_not_zeroSet D ht hdom c hx)
    (fun y hy => corePhi_boundary_zeroSet D ht hdom c hy)
    (sliceDec D ht (coreComp D ht c)).components
  refine ⟨j, hdiff, ?_, fun j' hj' => ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, hz, hzx⟩ := himg.subset (mem_image_of_mem _ hx)
      exact ⟨z, hz, congrArg Subtype.val hzx⟩
    · rintro ⟨z, hz, rfl⟩
      have hmem : corePhiComp D ht hdom c z ∈
          coreImage (D.truncation c).core (corePhiComp D ht hdom c) := ⟨z, hz, rfl⟩
      obtain ⟨x, hx, hxz⟩ := himg.superset hmem
      exact ⟨x, hx, congrArg Subtype.val hxz⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨w, hw, hwe⟩
    exact Set.disjoint_left.mp (hdisj j' hj') ⟨x, hx, rfl⟩ ⟨w, hw, Subtype.ext hwe⟩

end Block

end DifferentialGeometry.RicciFlow.LongTime

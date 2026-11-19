module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BlockCoreAbstract
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceTorusFamilyComponent
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluingCollar
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold TopologicalSpace DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

section Core

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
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

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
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

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutPresentationMain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BufferedCores
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutAlongTori
public import DifferentialGeometry.Topology.Manifold.SliceTorusFamilyEmbed
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.LensSeam
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder
public import Mathlib.Data.Int.Basic
public import DifferentialGeometry.Topology.ThreeManifold.CircleFactorTopology
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluingCollar

@[expose] public section
section SliceTorusFamilyStageSource

set_option autoImplicit false
noncomputable section
open Set Function Manifold TopologicalSpace DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

variable {P : EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K} {t : ℝ}

abbrev SliceIdx (D : TruncatedCutData cores t) : Type :=
  Σ i : Fin cores.count, Fin (D.base i).count

variable (D : TruncatedCutData cores t) (ht : cores.start ≤ t)

theorem collar_source (i : Fin cores.count) (q : Fin (D.base i).count) :
    (D.collar i q).source = signedCollarSource :=
  levelSignedCollar_source (D.base i) D.two_le q

theorem collar_target_nonempty (i : Fin cores.count) (q : Fin (D.base i).count) :
    ((D.collar i q).target).Nonempty := by
  have hs : (@Classical.choice Torus nonempty_torus, (0 : ℝ)) ∈ (D.collar i q).source := by
    rw [collar_source]; simp [signedCollarSource]
  exact ⟨_, (D.collar i q).map_source hs⟩

theorem domain_nonempty (i : Fin cores.count) (q : Fin (D.base i).count) :
    Nonempty (cores.domain i t) :=
  let ⟨y, hy⟩ := collar_target_nonempty D i q
  ⟨⟨y, D.collar_target_subset_domain i q hy⟩⟩

def mapChart (i : Fin cores.count) (q : Fin (D.base i).count) :
    PartialDiffeomorph (𝓡 3) (𝓡 3) (cores.model i).Carrier (postStage F.observation t).Carrier ∞ :=
  haveI := domain_nonempty (t := t) D i q
  Classical.choose (exists_openEmbChart (cores.domain i t) this (cores.map i t ht)
    (cores.embedding i t ht))

theorem mapChart_spec (i : Fin cores.count) (q : Fin (D.base i).count) :
    (mapChart D ht i q).source = (cores.domain i t : Set _) ∧
      (∀ x ∈ cores.domain i t, mapChart D ht i q x = cores.map i t ht x) ∧
      (mapChart D ht i q).target = cores.map i t ht '' (cores.domain i t : Set _) :=
  Classical.choose_spec (exists_openEmbChart (cores.domain i t) (domain_nonempty D i q)
    (cores.map i t ht) (cores.embedding i t ht))

def stageCollar (x : SliceIdx D) :
    PartialDiffeomorph signedCollarModel (𝓡 3) (Torus × ℝ) (postStage F.observation t).Carrier ∞ :=
  (D.collar x.1 x.2).trans (mapChart D ht x.1 x.2)

theorem stageCollar_source (x : SliceIdx D) :
    (stageCollar D ht x).source = signedCollarSource := by
  have h1 := (mapChart_spec D ht x.1 x.2).1
  change (D.collar x.1 x.2).source ∩ (D.collar x.1 x.2) ⁻¹' (mapChart D ht x.1 x.2).source = _
  rw [h1, collar_source]
  refine inter_eq_left.mpr fun p hp => ?_
  apply D.collar_target_subset_domain x.1 x.2
  rw [← collar_source D x.1 x.2] at hp
  exact (D.collar x.1 x.2).map_source hp

theorem stageCollar_apply (x : SliceIdx D) (p : Torus × ℝ) (hp : p ∈ signedCollarSource) :
    stageCollar D ht x p = cores.map x.1 t ht (D.collar x.1 x.2 p) := by
  change mapChart D ht x.1 x.2 (D.collar x.1 x.2 p) = _
  apply (mapChart_spec D ht x.1 x.2).2.1
  apply D.collar_target_subset_domain x.1 x.2
  rw [← collar_source D x.1 x.2] at hp
  exact (D.collar x.1 x.2).map_source hp

theorem stageCollar_target_subset (x : SliceIdx D) :
    (stageCollar D ht x).target ⊆ cores.map x.1 t ht '' (D.collar x.1 x.2).target := by
  intro y hy
  have hy' : y ∈ (mapChart D ht x.1 x.2).target ∧
      (mapChart D ht x.1 x.2).symm y ∈ (D.collar x.1 x.2).target := hy
  obtain ⟨h1, h2⟩ := hy'
  refine ⟨_, h2, ?_⟩
  exact ((mapChart_spec D ht x.1 x.2).2.1 _
    (D.collar_target_subset_domain _ _ h2)).symm.trans ((mapChart D ht x.1 x.2).right_inv h1)

theorem stageCollar_disjoint {x y : SliceIdx D} (hxy : x ≠ y) :
    Disjoint (stageCollar D ht x).target (stageCollar D ht y).target := by
  obtain ⟨i, q⟩ := x
  obtain ⟨j, r⟩ := y
  by_cases hij : i = j
  · subst hij
    have hqr : q ≠ r := fun h => hxy (by rw [h])
    refine Set.disjoint_left.mpr fun z hz1 hz2 => ?_
    obtain ⟨a, ha, rfl⟩ := stageCollar_target_subset D ht ⟨i, q⟩ hz1
    obtain ⟨b, hb, hab⟩ := stageCollar_target_subset D ht ⟨i, r⟩ hz2
    have ha' := D.collar_target_subset_domain i q ha
    have hb' := D.collar_target_subset_domain i r hb
    have : (⟨b, hb'⟩ : cores.domain i t) = ⟨a, ha'⟩ :=
      (cores.embedding i t ht).isEmbedding.injective hab
    have hba : b = a := congrArg Subtype.val this
    subst hba
    exact Set.disjoint_left.mp (levelSignedCollar_disjoint (D.base i) (S := D.level) hqr) ha hb
  · refine Set.disjoint_left.mpr fun z hz1 hz2 => ?_
    obtain ⟨a, ha, rfl⟩ := stageCollar_target_subset D ht ⟨i, q⟩ hz1
    obtain ⟨b, hb, hab⟩ := stageCollar_target_subset D ht ⟨j, r⟩ hz2
    exact Set.disjoint_left.mp (cores.disjoint t ht hij)
      ⟨a, D.collar_target_subset_domain i q ha, rfl⟩
      ⟨b, D.collar_target_subset_domain j r hb, hab⟩

def stageFamily : CollaredTorusFamily (postStage F.observation t).Carrier where
  count := Fintype.card (SliceIdx D)
  collar := fun k => stageCollar D ht ((Fintype.equivFin (SliceIdx D)).symm k)
  source_eq := fun _ => stageCollar_source D ht _
  disjoint := fun _ _ hkl => stageCollar_disjoint D ht
    (fun h => hkl ((Equiv.injective _) h))

theorem stageCollar_zero (x : SliceIdx D) (p : Torus) :
    stageCollar D ht x (p, 0) =
      cores.map x.1 t ht ((D.truncation x.1).cuspMap x.2 (p, halfZero)) := by
  rw [stageCollar_apply D ht x _ (DifferentialGeometry.Topology.ThreeManifold.zero_mem_signedCollarSource p)]
  exact congrArg _ (levelSignedCollar_zero (D.base x.1) D.two_le x.2 p)

theorem stageCollar_pos (x : SliceIdx D) (p : Torus) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    stageCollar D ht x (p, s) =
      cores.map x.1 t ht ((D.truncation x.1).cuspMap x.2 (p, halfSpacePoint s hs0)) := by
  have hsrc : (p, s) ∈ signedCollarSource := by
    simp only [signedCollarSource, mem_ofPred_eq]; exact ⟨by linarith, hs1⟩
  rw [stageCollar_apply D ht x _ hsrc]
  exact congrArg _ (levelSignedCollar_pos (D.base x.1) D.two_le x.2 p s hs0)

theorem stageCollar_neg_mem_core (x : SliceIdx D) (p : Torus) (s : ℝ) (hs0 : s ≤ 0)
    (hs1 : -1 < s) :
    stageCollar D ht x (p, s) ∈
      cores.map x.1 t ht '' range (D.truncation x.1).inclusion := by
  have hsrc : (p, s) ∈ signedCollarSource := by
    simp only [signedCollarSource, mem_ofPred_eq]; exact ⟨hs1, by linarith⟩
  rw [stageCollar_apply D ht x _ hsrc]
  refine ⟨_, ?_, rfl⟩
  rw [TruncatedCutData.truncation, truncationAtLevel_core_image]
  refine Or.inr (mem_iUnion.mpr ⟨x.2, ⟨(p, halfSpaceOneLift (s + D.level)), ⟨trivial, ?_⟩, ?_⟩⟩)
  · change (halfSpaceOneLift (s + D.level)).val 0 ≤ D.level
    rw [DifferentialGeometry.Topology.Manifold.lift_val_of_nonneg (by linarith [D.two_le])]; linarith
  · exact (levelSignedCollar_apply (D.base x.1) D.level x.2 (p, s)).symm

def TruncatedCutData.ofBuffered (B : BufferedPersistentCores F K) {t : ℝ}
    (ht : B.start ≤ t) (base : ∀ i : Fin B.count, HyperbolicTruncation (B.model i)) (level : ℝ)
    (two_le : 2 ≤ level)
    (hball : ∀ i (q : Fin (base i).count) (p : CuspHalfSpace), p.2.val 0 ≤ level + 200 →
      (base i).cuspMap q p ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint
        (2 * (B.accuracy t)⁻¹)) :
    TruncatedCutData B.toCores t where
  base := base
  level := level
  two_le := two_le
  deep_domain := fun i q p hp => B.buffer_domain i t ht (hball i q p hp)

end DifferentialGeometry.RicciFlow.LongTime
end
end SliceTorusFamilyStageSource

set_option autoImplicit false
noncomputable section
open Set Function Manifold TopologicalSpace DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic
  DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

section Restrict

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

def restrictCollar (U : Opens N) (hU : Nonempty U)
    (σ : PartialDiffeomorph signedCollarModel (𝓡 3) (Torus × ℝ) N ∞) :
    PartialDiffeomorph signedCollarModel (𝓡 3) (Torus × ℝ) U ∞ :=
  σ.trans (PartialDiffeomorph.subtypeVal (I := 𝓡 3) U hU).symm

omit [IsManifold (𝓡 3) ∞ N] in
theorem restrictCollar_source (U : Opens N) (hU : Nonempty U)
    (σ : PartialDiffeomorph signedCollarModel (𝓡 3) (Torus × ℝ) N ∞)
    (h : σ.target ⊆ (U : Set N)) : (restrictCollar U hU σ).source = σ.source := by
  change σ.source ∩ σ ⁻¹' ((PartialDiffeomorph.subtypeVal (I := 𝓡 3) U hU).symm).source = _
  refine inter_eq_left.mpr fun p hp => ?_
  have : σ p ∈ U := h (σ.map_source hp)
  simpa [PartialDiffeomorph.subtypeVal] using this

omit [IsManifold (𝓡 3) ∞ N] in
theorem restrictCollar_apply (U : Opens N) (hU : Nonempty U)
    (σ : PartialDiffeomorph signedCollarModel (𝓡 3) (Torus × ℝ) N ∞)
    (h : σ.target ⊆ (U : Set N)) (p : Torus × ℝ) (hp : p ∈ σ.source) :
    ((restrictCollar U hU σ p : U) : N) = σ p := by
  have hy : σ p ∈ U := h (σ.map_source hp)
  have e : ((PartialDiffeomorph.subtypeVal (I := 𝓡 3) U hU).symm (σ p) : U) = ⟨σ p, hy⟩ := by
    apply Subtype.ext
    have := (U.openPartialHomeomorphSubtypeCoe hU).right_inv
      (show σ p ∈ (U.openPartialHomeomorphSubtypeCoe hU).target by simpa using hy)
    simpa [PartialDiffeomorph.subtypeVal] using this
  change (((PartialDiffeomorph.subtypeVal (I := 𝓡 3) U hU).symm (σ p) : U) : N) = _
  rw [e]

omit [IsManifold (𝓡 3) ∞ N] in
theorem restrictCollar_target (U : Opens N) (hU : Nonempty U)
    (σ : PartialDiffeomorph signedCollarModel (𝓡 3) (Torus × ℝ) N ∞) :
    ∀ z ∈ (restrictCollar U hU σ).target, (z : N) ∈ σ.target := by
  intro z hz
  have : z ∈ ((PartialDiffeomorph.subtypeVal (I := 𝓡 3) U hU).symm).target ∧
      ((PartialDiffeomorph.subtypeVal (I := 𝓡 3) U hU).symm).symm z ∈ σ.target := hz
  simpa [PartialDiffeomorph.subtypeVal] using this.2

end Restrict

section Component

variable {P : EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K} {t : ℝ}
  (D : TruncatedCutData cores t) (ht : cores.start ≤ t)

theorem stageCollar_target_nonempty (x : SliceIdx D) :
    (stageCollar D ht x).target.Nonempty := by
  have hs : (@Classical.choice Torus nonempty_torus, (0 : ℝ)) ∈
      (stageCollar D ht x).source := by
    rw [stageCollar_source]; exact DifferentialGeometry.Topology.ThreeManifold.zero_mem_signedCollarSource _
  exact ⟨_, (stageCollar D ht x).map_source hs⟩

theorem isPreconnected_stageCollar_target (x : SliceIdx D) :
    IsPreconnected (stageCollar D ht x).target := by
  rw [← (stageCollar D ht x).image_source_eq_target, stageCollar_source]
  have h1 : IsPreconnected (signedCollarSource : Set (Torus × ℝ)) := by
    have : signedCollarSource = (univ : Set Torus) ×ˢ Ioo (-1 : ℝ) 1 := by
      ext p; simp [signedCollarSource]
    rw [this]
    exact isPreconnected_univ.prod isPreconnected_Ioo
  refine h1.image _ ?_
  have := (stageCollar D ht x).contMDiffOn_toFun.continuousOn
  rwa [stageCollar_source] at this

def comp (x : SliceIdx D) : ConnectedComponents (postStage F.observation t).toClosedOrientedManifold.Carrier :=
  ConnectedComponents.mk (stageCollar_target_nonempty D ht x).some

theorem stageCollar_target_subset_comp (x : SliceIdx D) :
    (stageCollar D ht x).target ⊆
      ClosedOrientedManifold.componentSet (postStage F.observation t).toClosedOrientedManifold
        (comp D ht x) := by
  intro y hy
  change ConnectedComponents.mk y = ConnectedComponents.mk _
  exact ConnectedComponents.coe_eq_coe'.mpr
    ((isPreconnected_stageCollar_target D ht x).subset_connectedComponent
      (stageCollar_target_nonempty D ht x).some_mem hy)

abbrev CIdx (C : ConnectedComponents (postStage F.observation t).toClosedOrientedManifold.Carrier) : Type :=
  {x : SliceIdx D // comp D ht x = C}

theorem cidx_target_subset {C : ConnectedComponents (postStage F.observation t).toClosedOrientedManifold.Carrier}
    (x : CIdx D ht C) :
    (stageCollar D ht x.1).target ⊆
      ClosedOrientedManifold.componentSet (postStage F.observation t).toClosedOrientedManifold C := by
  intro y hy
  have := stageCollar_target_subset_comp D ht x.1 hy
  rw [x.2] at this
  exact this

theorem cidx_nonempty {C : ConnectedComponents (postStage F.observation t).toClosedOrientedManifold.Carrier}
    (x : CIdx D ht C) :
    Nonempty (ClosedOrientedManifold.componentOpen
      (postStage F.observation t).toClosedOrientedManifold C) :=
  ⟨⟨(stageCollar_target_nonempty D ht x.1).some,
    cidx_target_subset D ht x (stageCollar_target_nonempty D ht x.1).some_mem⟩⟩

def cidxEquiv (C : ConnectedComponents (postStage F.observation t).toClosedOrientedManifold.Carrier) :
    CIdx D ht C ≃ Fin (Nat.card (CIdx D ht C)) :=
  haveI : Finite (CIdx D ht C) := inferInstance
  Finite.equivFin _

def componentFamily (C : ConnectedComponents (postStage F.observation t).toClosedOrientedManifold.Carrier) :
    CollaredTorusFamily
      ((postStage F.observation t).toClosedOrientedManifold.component C).Carrier where
  count := Nat.card (CIdx D ht C)
  collar := fun k =>
    restrictCollar _ (cidx_nonempty D ht ((cidxEquiv D ht C).symm k))
      (stageCollar D ht ((cidxEquiv D ht C).symm k).1)
  source_eq := fun k => by
    exact (restrictCollar_source _ _ _ (cidx_target_subset D ht _)).trans
      (stageCollar_source D ht _)
  disjoint := fun k l hkl => by
    refine Set.disjoint_left.mpr fun z hz1 hz2 => ?_
    have h1 := restrictCollar_target _ _ _ z hz1
    have h2 := restrictCollar_target _ _ _ z hz2
    refine Set.disjoint_left.mp (stageCollar_disjoint D ht (x := _) (y := _) ?_) h1 h2
    intro h
    exact hkl ((cidxEquiv D ht C).symm.injective (Subtype.ext h))

theorem componentTorusDecomposition
    (C : ConnectedComponents (postStage F.observation t).toClosedOrientedManifold.Carrier) :
    ∃ (G : DifferentialGeometry.Topology.TorusDecomposition
        ((postStage F.observation t).toClosedOrientedManifold.component C))
      (e : CIdx D ht C ≃ Fin G.boundary.count),
      ∀ (x : CIdx D ht C) (p : Torus),
        ((G.reconstructionAtlas.torusInPrime G.reconstruction (e x) p).val :
          (postStage F.observation t).Carrier) = stageCollar D ht x.1 (p, 0) := by
  obtain ⟨G, e0, -, h0, -⟩ := cutAlongTori
    ((postStage F.observation t).toClosedOrientedManifold.component C)
    (componentFamily D ht C)
  refine ⟨G, (cidxEquiv D ht C).trans e0, fun x p => ?_⟩
  have h := h0 (cidxEquiv D ht C x) p
  have key : ∀ k : Fin (componentFamily D ht C).count,
      ((((componentFamily D ht C).collar k) (p, 0)).val : (postStage F.observation t).Carrier) =
        stageCollar D ht ((cidxEquiv D ht C).symm k).1 (p, 0) := fun k =>
    restrictCollar_apply _ _ _ (cidx_target_subset D ht _) (p, 0)
      (by rw [stageCollar_source]; exact DifferentialGeometry.Topology.ThreeManifold.zero_mem_signedCollarSource p)
  have key' := key (cidxEquiv D ht C x)
  rw [Equiv.symm_apply_apply] at key'
  exact (congrArg Subtype.val h).trans key'

theorem sliceTorusDecomposition :
    ∃ (G : ∀ C : ConnectedComponents (postStage F.observation t).toClosedOrientedManifold.Carrier,
        DifferentialGeometry.Topology.TorusDecomposition
          ((postStage F.observation t).toClosedOrientedManifold.component C))
      (port : (Σ C, Fin (G C).boundary.count) ≃ Σ i : Fin cores.count, Fin (D.truncation i).count),
      ∀ C (s : Fin (G C).boundary.count) (p : Torus),
        ((G C).reconstructionAtlas.torusInPrime (G C).reconstruction s p).val =
          cores.map (port ⟨C, s⟩).1 t ht
            ((D.truncation (port ⟨C, s⟩).1).cuspMap (port ⟨C, s⟩).2 (p, halfZero)) := by
  choose G e hG using fun C => componentTorusDecomposition D ht C
  refine ⟨G, (Equiv.sigmaCongrRight fun C => (e C).symm).trans
    (Equiv.sigmaFiberEquiv (comp D ht)), fun C s p => ?_⟩
  have h := hG C ((e C).symm s) p
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  exact stageCollar_zero D ht _ p

end Component

end DifferentialGeometry.RicciFlow.LongTime

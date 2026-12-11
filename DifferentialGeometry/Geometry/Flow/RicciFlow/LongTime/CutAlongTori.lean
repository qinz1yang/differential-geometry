module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TruncationLevel
public import DifferentialGeometry.Topology.Manifold.HalfLine
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.NoCuts
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.Decomposition
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusDecomposition
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry.Geometry.Hyperbolic
open Set Function Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.RicciFlow.LongTime
  DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

section LevelSignedCollar
variable {H : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation H)

def heightTranslate (S : ℝ) : Diffeomorph (torusModel.prod 𝓘(ℝ, ℝ)) (torusModel.prod 𝓘(ℝ, ℝ))
    (Torus × ℝ) (Torus × ℝ) ∞ :=
  (Diffeomorph.refl torusModel Torus ∞).prodCongr (translationDiffeomorph S)

def levelSignedCollar (S : ℝ) (i : Fin T.count) :
    PartialDiffeomorph signedCollarModel (𝓡 3) (Torus × ℝ) H.Carrier ∞ :=
  (((heightTranslate S).toPartialDiffeomorph.trans interiorLift).trans
    (cuspChartOfTruncation T i)).restrict signedCollarSource ThreeManifold.isOpen_signedCollarSource

theorem levelSignedCollar_apply (S : ℝ) (i : Fin T.count) (p : Torus × ℝ) :
    levelSignedCollar T S i p = T.cuspMap i (p.1, halfSpaceOneLift (p.2 + S)) := by
  change cuspChartOfTruncation T i (interiorLift (p.1, p.2 + S)) = _
  rw [interiorLift_apply, cuspChart_apply]

theorem levelSignedCollar_source {S : ℝ} (hS : 2 ≤ S) (i : Fin T.count) :
    (levelSignedCollar T S i).source = signedCollarSource := by
  change _ ∩ signedCollarSource = signedCollarSource
  refine inter_eq_right.mpr ?_
  intro p hp
  have h1 : -1 < p.2 := hp.1
  have h2 : p ∈ ((heightTranslate S).toPartialDiffeomorph.trans interiorLift).source := by
    refine ⟨trivial, ?_⟩
    change (heightTranslate S p) ∈ interiorLift.source
    rw [interiorLift_source]
    exact ⟨trivial, show (0 : ℝ) < p.2 + S by linarith⟩
  refine ⟨h2, ?_⟩
  change interiorLift (heightTranslate S p) ∈ (cuspChartOfTruncation T i).source
  rw [cuspChart_source]
  change 0 < (halfSpaceOneLift (p.2 + S)).val 0
  exact halfSpaceOneLift_coord_pos (by linarith)

theorem levelSignedCollar_zero {S : ℝ} (hS : 2 ≤ S) (i : Fin T.count) (x : Torus) :
    levelSignedCollar T S i (x, 0) = (truncationAtLevel T hS).cuspMap i (x, halfZero) := by
  rw [levelSignedCollar_apply, truncationAtLevel_cusp_zero T hS, zero_add]

theorem levelSignedCollar_pos {S : ℝ} (hS : 2 ≤ S) (i : Fin T.count) (x : Torus) (s : ℝ)
    (hs : 0 ≤ s) :
    levelSignedCollar T S i (x, s) =
      (truncationAtLevel T hS).cuspMap i (x, halfSpacePoint s hs) := by
  rw [levelSignedCollar_apply, truncationAtLevel_cuspMap T hS]
  rfl

theorem levelSignedCollar_target_subset {S : ℝ} (i : Fin T.count) :
    (levelSignedCollar T S i).target ⊆ range (T.cuspMap i) := by
  intro y hy
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (levelSignedCollar T S i).source, levelSignedCollar T S i p = y :=
    ⟨(levelSignedCollar T S i).symm y, (levelSignedCollar T S i).map_target hy,
      (levelSignedCollar T S i).right_inv hy⟩
  rw [levelSignedCollar_apply]
  exact mem_range_self _

theorem levelSignedCollar_disjoint {S : ℝ} {i j : Fin T.count} (hij : i ≠ j) :
    Disjoint (levelSignedCollar T S i).target (levelSignedCollar T S j).target :=
  (T.cusp_disjoint hij).mono (levelSignedCollar_target_subset T i)
    (levelSignedCollar_target_subset T j)

theorem levelSignedCollar_height {S : ℝ} (hS : 2 ≤ S) (i : Fin T.count) {y : H.Carrier}
    (hy : y ∈ (levelSignedCollar T S i).target) :
    ∃ p : CuspHalfSpace, p.2.val 0 ≤ S + 1 ∧ T.cuspMap i p = y := by
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (levelSignedCollar T S i).source, levelSignedCollar T S i p = y :=
    ⟨(levelSignedCollar T S i).symm y, (levelSignedCollar T S i).map_target hy,
      (levelSignedCollar T S i).right_inv hy⟩
  have hp' : p ∈ signedCollarSource := by
    rwa [levelSignedCollar_source T hS] at hp
  have h1 : -1 < p.2 := hp'.1
  have h2 : p.2 < 1 := hp'.2
  refine ⟨(p.1, halfSpaceOneLift (p.2 + S)), ?_, (levelSignedCollar_apply T S i p).symm⟩
  change (halfSpaceOneLift (p.2 + S)).val 0 ≤ S + 1
  rw [DifferentialGeometry.Topology.Manifold.lift_val_of_nonneg (by linarith)]
  linarith

end LevelSignedCollar

section CutAlongTori
structure CollaredTorusFamily (N : Type*) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] where
  count : ℕ
  collar : Fin count → PartialDiffeomorph signedCollarModel (𝓡 3) (Torus × ℝ) N ∞
  source_eq : ∀ i, (collar i).source = signedCollarSource
  disjoint : Pairwise fun i j => Disjoint (collar i).target (collar j).target

namespace CollaredTorusFamily

def empty (N : Type*) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] :
    CollaredTorusFamily N where
  count := 0
  collar := fun i => i.elim0
  source_eq := fun i => i.elim0
  disjoint := fun i => i.elim0

def ofLevel {H : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation H) {S : ℝ}
    (hS : 2 ≤ S) : CollaredTorusFamily H.Carrier where
  count := T.count
  collar := levelSignedCollar T S
  source_eq := levelSignedCollar_source T hS
  disjoint := fun _ _ hij => levelSignedCollar_disjoint T hij

end CollaredTorusFamily

theorem cutAlongTori_empty (M : ConnectedClosedOrientedManifold.{u} 3)
    (F : CollaredTorusFamily M.Carrier) (h0 : F.count = 0) :
    ∃ (D : DifferentialGeometry.Topology.TorusDecomposition M) (e : Fin F.count ≃ Fin D.boundary.count),
      (∀ i (t : Torus), D.reconstructionAtlas.torusInPrime D.reconstruction (e i) t =
        F.collar i (t, 0)) ∧
      D.components.count = 1 :=
  ⟨TorusCut.torusDecomposition M,
    ⟨fun i => absurd i.2 (by omega), fun i => i.elim0, fun i => absurd i.2 (by omega),
      fun i => i.elim0⟩,
    fun i => absurd i.2 (by omega), rfl⟩

structure TruncatedCutData {P : EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} (cores : DifferentialGeometry.RicciFlow.LongTime.PersistentHyperbolicCores F K)
    (t : ℝ) where
  base : ∀ i : Fin cores.count, HyperbolicTruncation (cores.model i)
  level : ℝ
  two_le : 2 ≤ level
  deep_domain : ∀ i (q : Fin (base i).count) (p : CuspHalfSpace), p.2.val 0 ≤ level + 200 →
    (base i).cuspMap q p ∈ (cores.domain i t : Set (cores.model i).Carrier)

namespace TruncatedCutData
variable {P : EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : DifferentialGeometry.RicciFlow.LongTime.PersistentHyperbolicCores F K} {t : ℝ}

def truncation (D : TruncatedCutData cores t) (i : Fin cores.count) :
    HyperbolicTruncation (cores.model i) :=
  truncationAtLevel (D.base i) D.two_le

def ofNoCusps (base : ∀ i : Fin cores.count, HyperbolicTruncation (cores.model i))
    (h0 : ∀ i, (base i).count = 0) : TruncatedCutData cores t where
  base := base
  level := 2
  two_le := le_rfl
  deep_domain := fun i q => absurd q.2 (by have := h0 i; omega)

def ofEmpty (h : cores.count = 0) : TruncatedCutData cores t :=
  ofNoCusps (fun i => absurd i.2 (by omega)) (fun i => absurd i.2 (by omega))

theorem truncation_count (D : TruncatedCutData cores t) (i : Fin cores.count) :
    (D.truncation i).count = (D.base i).count := rfl

def collar (D : TruncatedCutData cores t) (i : Fin cores.count) (q : Fin (D.base i).count) :=
  levelSignedCollar (D.base i) D.level q

theorem collar_target_subset_domain (D : TruncatedCutData cores t) (i : Fin cores.count)
    (q : Fin (D.base i).count) :
    (D.collar i q).target ⊆ (cores.domain i t : Set (cores.model i).Carrier) := by
  intro y hy
  obtain ⟨p, hp, rfl⟩ := levelSignedCollar_height (D.base i) D.two_le q hy
  exact D.deep_domain i q p (by linarith)

def modelFamily (D : TruncatedCutData cores t) (i : Fin cores.count) :
    CollaredTorusFamily (cores.model i).Carrier :=
  CollaredTorusFamily.ofLevel (D.base i) D.two_le

end TruncatedCutData

end CutAlongTori

end DifferentialGeometry.RicciFlow.LongTime

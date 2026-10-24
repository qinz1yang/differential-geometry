import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutAlongToriCollar
import DifferentialGeometry.Topology.ThreeManifold.TorusCut.NoCuts
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false
noncomputable section
open Set Function Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.RicciFlow.LongTime
  DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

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
  ⟨NoCuts.torusDecomposition M,
    ⟨fun i => absurd i.2 (by omega), fun i => i.elim0, fun i => absurd i.2 (by omega),
      fun i => i.elim0⟩,
    fun i => absurd i.2 (by omega), rfl⟩

structure TruncatedCutData {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} (cores : DifferentialGeometry.RicciFlow.LongTime.PersistentHyperbolicCores F K)
    (t : ℝ) where
  base : ∀ i : Fin cores.count, HyperbolicTruncation (cores.model i)
  level : ℝ
  two_le : 2 ≤ level
  deep_domain : ∀ i (q : Fin (base i).count) (p : CuspHalfSpace), p.2.val 0 ≤ level + 200 →
    (base i).cuspMap q p ∈ (cores.domain i t : Set (cores.model i).Carrier)

namespace TruncatedCutData
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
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

end DifferentialGeometry.RicciFlow.LongTime

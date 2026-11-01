import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TruncationLevel
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.CliffordCoordinates
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MergedSolidTorus

set_option autoImplicit false
noncomputable section
open Set Function Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

variable {H : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation H)

def heightTranslate (S : ℝ) : Diffeomorph (torusModel.prod 𝓘(ℝ, ℝ)) (torusModel.prod 𝓘(ℝ, ℝ))
    (Torus × ℝ) (Torus × ℝ) ∞ :=
  (Diffeomorph.refl torusModel Torus ∞).prodCongr (translationDiffeomorph S)

def levelSignedCollar (S : ℝ) (i : Fin T.count) :
    PartialDiffeomorph signedCollarModel (𝓡 3) (Torus × ℝ) H.Carrier ∞ :=
  (((heightTranslate S).toPartialDiffeomorph.trans interiorLift).trans
    (cuspChartOfTruncation T i)).restrict signedCollarSource DifferentialGeometry.Topology.ThreeManifold.GraphManifold.isOpen_signedCollarSource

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
  exact lift_height_pos (by linarith)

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

end DifferentialGeometry.RicciFlow.LongTime

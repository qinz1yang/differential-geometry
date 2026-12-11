module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.NormBadModels
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimEdgeCircle
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CutSystem
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutOrientCharts
public import DifferentialGeometry.Topology.Manifold.BallChartOrientation
public import DifferentialGeometry.Topology.ThreeManifold.ClosedOrientedStage

@[expose] public section

section NormBadModelsApplications

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DecompositionCertificate

variable {W : CompactCarrier.{u}} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} (D : DecompositionCertificate W E)

theorem exists_bad_model_of_badVertexCount_pos (h : 0 < D.badVertexCount) :
    ∃ k ∈ D.badVertexSet,
      (∃ (P : PieceEmbedding W)
        (c : OrientedBallChart projectiveThreeSpaceLift.{u}.toClosedOrientedManifold)
        (f : P.Piece → projectiveThreeSpaceLift.{u}.Carrier)
        (hf : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ f)
        (hr : range f = {x | x ∉ c.chart '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1}),
        D.vertex k = .zero P (.puncturedRP3 c f hf hr)) ∨
      ∃ (P : PieceEmbedding W)
        (e : (ClosureSphere.{u} × Icc (0 : ℝ) 1) ≃ₘ⟮(𝓡 2).prod (𝓡∂ 1), 𝓡∂ 3⟯ P.Piece),
        D.vertex k = .slim P (.sphereInterval e) := by
  obtain ⟨k, hk⟩ := D.exists_mem_badVertexSet h
  exact ⟨k, hk, D.vertex_cases_of_mem_badVertexSet hk⟩

theorem exists_bad_model_of_sphereMeasure_pos (hσ : D.sphereSeamCount = 0)
    (hμ : 0 < D.sphereMeasure) :
    ∃ k ∈ D.badVertexSet,
      (∃ (P : PieceEmbedding W)
        (c : OrientedBallChart projectiveThreeSpaceLift.{u}.toClosedOrientedManifold)
        (f : P.Piece → projectiveThreeSpaceLift.{u}.Carrier)
        (hf : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ f)
        (hr : range f = {x | x ∉ c.chart '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1}),
        D.vertex k = .zero P (.puncturedRP3 c f hf hr)) ∨
      ∃ (P : PieceEmbedding W)
        (e : (ClosureSphere.{u} × Icc (0 : ℝ) 1) ≃ₘ⟮(𝓡 2).prod (𝓡∂ 1), 𝓡∂ 3⟯ P.Piece),
        D.vertex k = .slim P (.sphereInterval e) := by
  apply D.exists_bad_model_of_badVertexCount_pos
  unfold sphereMeasure at hμ
  omega

theorem sphereSide_cases (c : Fin D.sphereSeamCount) (b : Bool) :
    (D.vertex (D.sphereSide c b)).IsBall ∨
    (∃ (P : PieceEmbedding W)
      (c' : OrientedBallChart projectiveThreeSpaceLift.{u}.toClosedOrientedManifold)
      (f : P.Piece → projectiveThreeSpaceLift.{u}.Carrier)
      (hf : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ f)
      (hrange : range f = {x | x ∉ c'.chart '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1}),
      D.vertex (D.sphereSide c b) = .zero P (.puncturedRP3 c' f hf hrange)) ∨
    (∃ (P : PieceEmbedding W)
      (e : (ClosureSphere.{u} × Icc (0 : ℝ) 1) ≃ₘ⟮(𝓡 2).prod (𝓡∂ 1), 𝓡∂ 3⟯ P.Piece),
      D.vertex (D.sphereSide c b) = .slim P (.sphereInterval e)) := by
  obtain ⟨f, hfo, hfk⟩ := D.sphereSeam_face c b
  have hface := (D.face_sphereSeam f c b hfk).1
  let g : ClosureSphere.{u} → W.Carrier := fun z => (D.sphereSeam c).collar (z, 0)
  have hsrc : ∀ z : ClosureSphere.{u}, (z, (0 : ℝ)) ∈ (D.sphereSeam c).collar.source := fun z => by
    rw [(D.sphereSeam c).source_eq]
    simp [sphereSignedCollarSource]
  have hg : Continuous g :=
    (D.sphereSeam c).collar.contMDiffOn.continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const) hsrc
  have hginj : Injective g := fun z z' h =>
    congrArg Prod.fst ((D.sphereSeam c).collar.toOpenPartialHomeomorph.injOn (hsrc z) (hsrc z') h)
  have hS : Nonempty (D.face f ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    have : ClosureSphere.{u} ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := Homeomorph.ulift
    exact ⟨(Homeomorph.setCongr hface).trans
      (((hg.isClosedEmbedding hginj).isEmbedding.toHomeomorph).symm.trans this)⟩
  obtain ⟨φ⟩ := hS
  have h := D.vertex_cases_of_face_homeomorph_sphere f φ
  rwa [hfo] at h

end DecompositionCertificate

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

end

end NormBadModelsApplications

section RimEdgeCircleApplications

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}}

def EdgeComponentModels.edgeLayer {P : EdgeBundle W} (M : EdgeComponentModels P)
    (Hd : Fin M.intervalCount → EdgeHandle W) : EdgeLayer W :=
  ⟨M.intervalCount, Hd, M.circleCount, M.edgeCirclePieceOfCircleTriv⟩

def EdgeComponentModels.edgeComponentsLink {P : EdgeBundle W} (M : EdgeComponentModels P)
    (Hd : Fin M.intervalCount → EdgeHandle W)
    (hwhole : ∀ i, range (Hd i).map = P.wholeComponent (M.componentEquiv (.inl i)))
    (hproj : ∀ i w t, ∃ hx : (Hd i).map (w, t) ∈ P.source,
      P.proj ⟨(Hd i).map (w, t), hx⟩ = M.intervalBase i t)
    (hdisk : ∀ i t, range (fun w => (Hd i).map (w, t)) = P.disk (M.intervalBase i t))
    (hrim : ∀ i t, (fun w => (Hd i).map (w, t)) '' diskRim = P.rim (M.intervalBase i t)) :
    EdgeComponentsLink P M (M.edgeLayer Hd) where
  handleEquiv := Equiv.refl _
  circleEquiv := Equiv.refl _
  handle_whole := hwhole
  circle_whole := M.edgeCirclePiece_whole
  handle_proj := hproj
  handle_disk := hdisk
  handle_rim := hrim
  circle_proj := M.edgeCirclePiece_proj
  circle_disk := M.edgeCirclePiece_disk
  circle_rim := M.edgeCirclePiece_rim

theorem EdgeComponentModels.exists_edgeComponentsLink {P : EdgeBundle W}
    (M : EdgeComponentModels P) (Hd : Fin M.intervalCount → EdgeHandle W)
    (hwhole : ∀ i, range (Hd i).map = P.wholeComponent (M.componentEquiv (.inl i)))
    (hproj : ∀ i w t, ∃ hx : (Hd i).map (w, t) ∈ P.source,
      P.proj ⟨(Hd i).map (w, t), hx⟩ = M.intervalBase i t)
    (hdisk : ∀ i t, range (fun w => (Hd i).map (w, t)) = P.disk (M.intervalBase i t))
    (hrim : ∀ i t, (fun w => (Hd i).map (w, t)) '' diskRim = P.rim (M.intervalBase i t)) :
    ∃ L : EdgeComponentsLink P M
        ⟨M.intervalCount, Hd, M.circleCount, M.edgeCirclePieceOfCircleTriv⟩,
      (∀ h, L.handleEquiv h = h) ∧ ∀ j, L.circleEquiv j = j :=
  ⟨M.edgeComponentsLink Hd hwhole hproj hdisk hrim, fun _ => rfl, fun _ => rfl⟩

theorem EdgeComponentModels.nonempty_edgeComponentsLink_intervalTriv {P : EdgeBundle W}
    (M : EdgeComponentModels P) :
    Nonempty (EdgeComponentsLink P M (M.edgeLayer M.intervalTriv)) :=
  ⟨M.edgeComponentsLink M.intervalTriv M.intervalTriv_range M.intervalTriv_proj
    M.intervalTriv_disk M.intervalTriv_rim⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

end

end RimEdgeCircleApplications

section SelfSeamCutDataApplications

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem exists_torusPresentation_of_selfSeam_cutData {W : CompactCarrier.{u}}
    (D : RegularCutData W (Geometrization.GraphPresentation.BoundaryTori.empty W)) (h1 : D.count = 1) (hs : D.seamCount = 1)
    (hself : ∀ c, D.side c true = D.side c false) :
    ∃ T : TorusPresentation W, T.components.count = 1 ∧ T.pairing.count = 1 ∧
      T.externalCount = 0 ∧ (∀ c, T.leftPiece c = T.rightPiece c) ∧
      ∀ c, ∃ c', T.seam c' = (D.seam c).collar :=
  ⟨D.toTorusPresentation, h1, hs, rfl, hself, fun c => ⟨c, rfl⟩⟩

namespace RegularCutData

variable {W : CompactCarrier.{u}} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} (D : RegularCutData W E)

theorem toTorusPresentation_torusMap (i : Fin n) (t : Torus) :
    D.toTorusPresentation.external.torusMap i t = E.torusMap i t :=
  D.toTorusPresentation_external_collar i (zero_mem_halfCollarSource t)

theorem cutMap_selfSeam (c : Fin D.seamCount) (t : Torus) :
    D.portPoint (.inl (c, true)) (t, halfZero) ≠ D.portPoint (.inl (c, false)) (t, halfZero) ∧
      D.cutMap (D.portPoint (.inl (c, true)) (t, halfZero)) =
        D.cutMap (D.portPoint (.inl (c, false)) (t, halfZero)) := by
  refine ⟨fun h => ?_, (cutMap_eq_cutMap_iff (D := D)).mpr (Or.inr ⟨c, t, Or.inl ⟨rfl, rfl⟩⟩)⟩
  have hd := D.portTarget_disjoint (x := .inl (c, true)) (x' := .inl (c, false))
    (fun h' => Bool.noConfusion (congrArg (fun x : D.Port => Sum.elim (fun p => p.2) (fun _ => true) x) h'))
  exact hd.le_bot ⟨⟨_, zero_mem_halfCollarSource t, rfl⟩, ⟨_, zero_mem_halfCollarSource t, h.symm⟩⟩

end RegularCutData

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

end

end SelfSeamCutDataApplications

section SphereCutOrientApplications

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem SphereCutCapped.exists_orientedComponentBallChart {W : CompactCarrier.{u}}
    {S : SphereSeam W} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} (X : SphereCutCapped W S E)
    (DQ : X.Q.Components)
    (hQ : ∀ i, (DifferentialGeometry.Topology.componentCarrier X.Q DQ i).model.boundary
      (DifferentialGeometry.Topology.componentCarrier X.Q DQ i).Carrier = ∅) (j : Fin 2)
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hA : A = LinearIsometryEquiv.refl ℝ _ ∨ A = LinearIsometryEquiv.neg ℝ) :
    (∃ c : OrientedBallChart
        (componentModel X.Q DQ hQ (X.spherePiece DQ (Fin.cast X.h2.symm j))).toClosedOrientedManifold,
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2,
        (Subtype.val (c.chart x) : X.Q.Carrier) = X.shellChart j (A x)) ∨
    (∃ c : OrientedBallChart
        (componentModel X.Q DQ hQ
          (X.spherePiece DQ (Fin.cast X.h2.symm j))).opposite.toClosedOrientedManifold,
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2,
        (Subtype.val (c.chart x) : X.Q.Carrier) = X.shellChart j (A x)) := by
  let b := X.componentBallChart DQ hQ j
  obtain ⟨β, hβ⟩ : ∃ β : BallChart 3 (𝓡 3)
      (componentModel X.Q DQ hQ (X.spherePiece DQ (Fin.cast X.h2.symm j))).Carrier,
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2,
        (Subtype.val (β.chart x) : X.Q.Carrier) = X.shellChart j (A x) := by
    rcases hA with rfl | rfl
    · exact ⟨b, fun x hx => X.componentBallChart_val DQ hQ j hx⟩
    · refine ⟨b.reflect, fun x hx => ?_⟩
      rw [BallChart.reflect_apply]
      exact X.componentBallChart_val DQ hQ j (by simpa using hx)
  rcases BallChart.exists_oriented β with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact Or.inl ⟨c, fun x hx => (congrArg Subtype.val (hc x)).trans (hβ x hx)⟩
  · exact Or.inr ⟨c, fun x hx => (congrArg Subtype.val (hc x)).trans (hβ x hx)⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

end

end SphereCutOrientApplications

module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.HalfSpaceLiftPoint
public import DifferentialGeometry.Analysis.FiniteDimensional.Endomorphism
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CertificateSides
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CyclePartitionBallFace
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ClosedPieces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutBallRelocationApplications
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutShellChart
public import DifferentialGeometry.Topology.Manifold.OpenTarget
public import DifferentialGeometry.Topology.ThreeManifold.TwoBallCover
public import DifferentialGeometry.Topology.Manifold.ClosedBall.InteriorChart
public import DifferentialGeometry.Topology.ThreeManifold.StandardSphere.ClosedCellBall
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereRecSides
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Topology.Manifold.SmoothEmbedding
public import DifferentialGeometry.Topology.Attachment.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold Metric
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local instance ballChartsCapBall : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2

local instance ballSmoothCapBall : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 2

theorem range_subset_interior_of_boundary_eq_zeroSphere {W : CompactCarrier.{u}}
    {S : SphereSeam W} (P : PieceEmbedding W)
    (hbd : P.map '' (𝓡∂ 3).boundary P.Piece = S.zeroSphere) : range P.map ⊆ W.interior := by
  have h : P.map '' (𝓡∂ 3).boundary P.Piece ⊆ W.interior := by
    rw [hbd]
    intro x hx
    exact S.target_interior (S.zeroSphere_subset_target hx)
  exact DifferentialGeometry.Topology.Manifold.range_subset_interior_of_boundary_subset_interior
    (n := 3) (I := 𝓡∂ 3) (J := W.model) (M := P.Piece) (N := W.Carrier)
    P.smooth P.mfderiv_bijective h

namespace SphereCutCapped

variable {W : CompactCarrier.{u}} {S : SphereSeam W} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n}
  (X : SphereCutCapped W S E)

theorem core_cutSphere_mem_range_cap (j : Fin 2) (z : ClosureSphere.{u}) :
    X.capping.core (X.cutSphere j z) ∈ range (X.capping.cap (Fin.cast X.h2.symm j)) := by
  refine ⟨closureSphereToBall ((X.capping.attaching (Fin.cast X.h2.symm j)).symm z), ?_⟩
  rw [X.capping.boundary_eq, Diffeomorph.apply_symm_apply]
  rfl

theorem range_core_inter_cap (j : Fin 2) :
    range X.capping.core ∩ range (X.capping.cap (Fin.cast X.h2.symm j)) =
      range fun z => X.capping.core (X.cutSphere j z) :=
  X.capping.core_cap_intersection _

theorem mfderiv_cap_bijective (j : Fin X.B.sphereCount) (x : ClosedCell 3) :
    Bijective (mfderiv (𝓡∂ 3) X.Q.model (X.capping.cap j) x) := by
  have hinj : Injective (mfderiv (𝓡∂ 3) X.Q.model (X.capping.cap j) x) :=
    (X.capping.cap_embedding j).isImmersion.mfderiv_injective (by simp) x
  exact DifferentialGeometry.Analysis.FiniteDimensional.bijective_of_injective (V := EuclideanSpace ℝ (Fin 3)) hinj

section Side

variable (P : PieceEmbedding W) (j : Fin 2)
  (hside : ∀ q p, p ∈ S.collar.source → P.map q = S.collar p → 0 ≤ GraphManifold.sideSign j * p.2)

theorem range_liftPiece_inter_cap (hzero : S.zeroSphere ⊆ range P.map) :
    range (X.liftPiece P j hside).map ∩ range (X.capping.cap (Fin.cast X.h2.symm j)) =
      range fun z => X.capping.core (X.cutSphere j z) := by
  apply Subset.antisymm
  · rintro y ⟨⟨q, rfl⟩, hcap⟩
    rw [← X.range_core_inter_cap j]
    exact ⟨⟨_, rfl⟩, hcap⟩
  · rintro _ ⟨z, rfl⟩
    refine ⟨?_, X.core_cutSphere_mem_range_cap j z⟩
    obtain ⟨q, hq⟩ := hzero ⟨z, rfl⟩
    exact ⟨q, X.liftPiece_map_of_mem P j hside hq⟩

theorem liftPiece_mem_interior (hint : range P.map ⊆ W.interior) (q : P.Piece) :
    (X.liftPiece P j hside).map q ∈ X.Q.interior := by
  by_cases hq : P.map q ∈ S.zeroSphere
  · obtain ⟨z, hz⟩ := hq
    rw [X.liftPiece_map_of_mem P j hside hz.symm]
    exact range_relativeSphereCap_subset_interior X.capping _ (X.core_cutSphere_mem_range_cap j z)
  · rw [X.liftPiece_map_of_notMem P j hside hq]
    exact X.transport_mem_interior (hint ⟨q, rfl⟩)

theorem isOpen_capUnion (hbd : P.map '' (𝓡∂ 3).boundary P.Piece = S.zeroSphere)
    (hhalf : ∀ z s, 0 ≤ s → s < 1 → S.collar (z, GraphManifold.sideSign j * s) ∈ range P.map) :
    IsOpen (range (X.liftPiece P j hside).map ∪ range (X.capping.cap (Fin.cast X.h2.symm j))) := by
  set U := range (X.liftPiece P j hside).map ∪ range (X.capping.cap (Fin.cast X.h2.symm j))
  obtain ⟨c, s₀, μ, hs₀, hμ, hsum, hsrc, -, -, hball⟩ :=
    RelativeSphereCapping.exists_shellBallChart X.capping (Fin.cast X.h2.symm j)
  have hcopen : IsOpen (c '' Metric.ball 0 1) :=
    c.toOpenPartialHomeomorph.isOpen_image_of_subset_source Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans
        ((_root_.Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2)).trans hsrc))
  have hcU : c '' Metric.ball 0 1 ⊆ U := by
    rw [hball]
    rintro y (hy | ⟨_, ⟨⟨z, h⟩, hp, rfl⟩, rfl⟩)
    · exact Or.inr hy
    · left
      have hh0 : 0 ≤ h.val 0 := h.2
      have hh1 : h.val 0 < 1 := by
        have : h.val 0 < s₀ := hp
        linarith
      have hh : h = halfSpacePoint (h.val 0) hh0 := ((DifferentialGeometry.Topology.Manifold.halfSpaceOneLift_of_eq h rfl).symm.trans (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.halfSpaceOneLift_eq_halfSpacePoint_of_nonneg (h.val 0) hh0))
      obtain ⟨q, hq⟩ := hhalf z (h.val 0) hh0 hh1
      refine ⟨q, ?_⟩
      rw [liftPiece_map, hq, X.sideLift_collar j z hh0 hh1, ← hh]
  have hsub : U ⊆ interior (range (X.liftPiece P j hside).map) ∪ c '' Metric.ball 0 1 := by
    rintro y (⟨q, rfl⟩ | hy)
    · rcases (𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint q with hq | hq
      · exact Or.inl ((X.liftPiece P j hside).toPieceFold.map_mem_interior_range hq)
      · right
        have hx : P.map q ∈ S.zeroSphere := hbd ▸ ⟨q, hq, rfl⟩
        obtain ⟨z, hz⟩ := hx
        rw [X.liftPiece_map_of_mem P j hside hz.symm, hball]
        exact Or.inl (X.core_cutSphere_mem_range_cap j z)
    · right
      rw [hball]
      exact Or.inl hy
  have heq : U = interior (range (X.liftPiece P j hside).map) ∪ c '' Metric.ball 0 1 :=
    Subset.antisymm hsub (union_subset (interior_subset.trans subset_union_left) hcU)
  rw [heq]
  exact isOpen_interior.union hcopen

theorem isCompact_capUnion :
    IsCompact (range (X.liftPiece P j hside).map ∪ range (X.capping.cap (Fin.cast X.h2.symm j))) :=
  (X.liftPiece P j hside).isCompact_range.union
    (isCompact_range (X.capping.cap (Fin.cast X.h2.symm j)).continuous)

theorem nonempty_capUnion_sphereDiffeomorph
    (e : P.Piece ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3)
    (hbd : P.map '' (𝓡∂ 3).boundary P.Piece = S.zeroSphere)
    (hhalf : ∀ z s, 0 ≤ s → s < 1 → S.collar (z, GraphManifold.sideSign j * s) ∈ range P.map) :
    Nonempty ((⟨_, X.isOpen_capUnion P j hside hbd hhalf⟩ : TopologicalSpace.Opens X.Q.Carrier)
      ≃ₘ⟮X.Q.model, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  set L := X.liftPiece P j hside
  have hint := X.liftPiece_mem_interior P j hside (range_subset_interior_of_boundary_eq_zeroSphere P hbd)
  let f : ClosedCell 3 → X.Q.Carrier := fun x => L.map (e.symm x)
  have hf : ContMDiff (𝓡∂ 3) X.Q.model ∞ f := L.smooth.comp e.symm.contMDiff
  have hfi : Injective f := L.injective.comp e.symm.injective
  have hfb : ∀ x, Bijective (mfderiv (𝓡∂ 3) X.Q.model f x) := by
    intro x
    change Bijective (mfderiv (𝓡∂ 3) X.Q.model (L.map ∘ e.symm) x)
    rw [mfderiv_comp x (L.smooth.mdifferentiableAt (by simp))
      (e.symm.contMDiff.mdifferentiableAt (by simp))]
    exact (L.mfderiv_bijective _).comp
      (e.symm.mfderivToContinuousLinearEquiv (by simp) x).bijective
  refine nonempty_sphereDiffeomorph_of_closedCell_cover _ ?_ f
    (X.capping.cap (Fin.cast X.h2.symm j)) hf (X.capping.cap_embedding _).contMDiff hfi
    (X.capping.cap_embedding _).isEmbedding.injective hfb (X.mfderiv_cap_bijective _) ?_
  · rintro y (⟨q, rfl⟩ | hy)
    · exact hint q
    · exact range_relativeSphereCap_subset_interior X.capping _ hy
  · ext y
    constructor
    · rintro (⟨x, rfl⟩ | hy)
      · exact Or.inl ⟨e.symm x, rfl⟩
      · exact Or.inr hy
    · rintro (⟨q, rfl⟩ | hy)
      · have hq : ∀ q' : P.Piece, f (e q') = X.capping.core (X.sideLift j (P.map q')) :=
          fun q' => congrArg (fun r => X.capping.core (X.sideLift j (P.map r)))
            (e.symm_apply_apply q')
        exact Or.inl ⟨e q, hq q⟩
      · exact Or.inr hy

end Side

end SphereCutCapped

namespace DecompositionCertificate

variable {W : CompactCarrier.{u}} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} (D : DecompositionCertificate W E)
  (c : Fin D.sphereSeamCount) (X : SphereCutCapped W (D.sphereSeam c) E)

theorem halfCollar_mem_image (b : Bool) (z : ClosureSphere.{u}) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s < 1) :
    (D.sphereSeam c).collar (z, GraphManifold.sideSign (sideCopy b) * s) ∈
      range (D.vertex (D.sphereSide c b)).piece.map := by
  have hcut : GraphManifold.sideSign (sideCopy b) = if b then -1 else 1 := by
    rw [sideCopy, apply_ite GraphManifold.sideSign]
    rfl
  rw [← Vertex.image_eq_range_piece, hcut]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    exact D.sphereSide_pos c z s hs0 hs1
  · simp only [↓reduceIte, neg_mul, one_mul]
    exact D.sphereSide_neg c z (-s) (by linarith) (by linarith)

theorem boundaryImage_eq_zeroSphere_of_isBall (b : Bool)
    (hk : (D.vertex (D.sphereSide c b)).IsBall) :
    (D.vertex (D.sphereSide c b)).boundaryImage = (D.sphereSeam c).zeroSphere := by
  obtain ⟨f, hfo, hfk⟩ := D.sphereSeam_face c b
  rw [← D.face_eq_boundaryImage_of_isBall hk hfo, (D.face_sphereSeam f c b hfk).1]
  rfl

theorem sideCopy_vertexSide (b : Bool) :
    sideCopy (D.vertexSide c (D.sphereSide c b)) = sideCopy b := by
  rw [D.vertexSide_sphereSide]

theorem capUnion_ball_sphere (b : Bool) (hk : (D.vertex (D.sphereSide c b)).IsBall) :
    ∃ hU : IsOpen (range (D.liftVertex c X (D.sphereSide c b)).map ∪
        range (X.capping.cap (Fin.cast X.h2.symm (sideCopy b)))),
      IsCompact (range (D.liftVertex c X (D.sphereSide c b)).map ∪
        range (X.capping.cap (Fin.cast X.h2.symm (sideCopy b)))) ∧
      Nonempty ((⟨_, hU⟩ : TopologicalSpace.Opens X.Q.Carrier) ≃ₘ⟮X.Q.model, 𝓡 3⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  set v := D.sphereSide c b
  have hcap : X.capping.cap (Fin.cast X.h2.symm (sideCopy (D.vertexSide c v))) =
      X.capping.cap (Fin.cast X.h2.symm (sideCopy b)) := by
    rw [D.sideCopy_vertexSide c b]
  have hbd : (D.vertex v).piece.map '' (𝓡∂ 3).boundary (D.vertex v).piece.Piece =
      (D.sphereSeam c).zeroSphere := D.boundaryImage_eq_zeroSphere_of_isBall c b hk
  have hhalf : ∀ z s, 0 ≤ s → s < 1 → (D.sphereSeam c).collar
      (z, GraphManifold.sideSign (sideCopy (D.vertexSide c v)) * s) ∈ range (D.vertex v).piece.map := by
    intro z s hs0 hs1
    rw [D.sideCopy_vertexSide c b]
    exact D.halfCollar_mem_image c b z hs0 hs1
  have e : (D.vertex v).piece.Piece ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3 := hk.piece_eq ▸ hk.model
  have hopen := X.isOpen_capUnion (D.vertex v).piece (sideCopy (D.vertexSide c v))
    (fun _ _ hp h => D.vertex_side_condition c v hp h) hbd hhalf
  have hsph := X.nonempty_capUnion_sphereDiffeomorph (D.vertex v).piece
    (sideCopy (D.vertexSide c v)) (fun _ _ hp h => D.vertex_side_condition c v hp h) e hbd hhalf
  have hset : range (D.liftVertex c X v).map ∪
      range (X.capping.cap (Fin.cast X.h2.symm (sideCopy (D.vertexSide c v)))) =
      range (D.liftVertex c X v).map ∪ range (X.capping.cap (Fin.cast X.h2.symm (sideCopy b))) := by
    rw [hcap]
  refine ⟨hset ▸ hopen, hset ▸ X.isCompact_capUnion _ _ _, ?_⟩
  have hopens : (⟨_, hopen⟩ : TopologicalSpace.Opens X.Q.Carrier) = ⟨_, hset ▸ hopen⟩ :=
    TopologicalSpace.Opens.ext hset
  rw [← hopens]
  exact hsph

theorem capUnion_eq_componentPiece (b : Bool) (hk : (D.vertex (D.sphereSide c b)).IsBall)
    (DQ : X.Q.Components) :
    range (D.liftVertex c X (D.sphereSide c b)).map ∪
        range (X.capping.cap (Fin.cast X.h2.symm (sideCopy b))) =
      (DQ.piece (X.spherePiece DQ (Fin.cast X.h2.symm (sideCopy b))) : Set X.Q.Carrier) := by
  obtain ⟨hU, hUc, -⟩ := D.capUnion_ball_sphere c X b hk
  set U := range (D.liftVertex c X (D.sphereSide c b)).map ∪
    range (X.capping.cap (Fin.cast X.h2.symm (sideCopy b)))
  set i := X.spherePiece DQ (Fin.cast X.h2.symm (sideCopy b))
  have hclopen : IsClopen U := ⟨hUc.isClosed, hU⟩
  have hpi : IsClopen (DQ.piece i : Set X.Q.Carrier) := isClopen_componentsPiece DQ i
  let z₀ : ClosureSphere.{u} :=
    @Nonempty.some _ (@ConnectedSpace.toNonempty _ _ (PathConnectedSpace.connectedSpace : ConnectedSpace ClosureSphere.{u}))
  have hx₀i : X.capping.core (X.cutSphere (sideCopy b) z₀) ∈ (DQ.piece i : Set X.Q.Carrier) :=
    X.sphere_mem_spherePiece DQ _ z₀
  have hx₀U : X.capping.core (X.cutSphere (sideCopy b) z₀) ∈ U :=
    Or.inr (X.core_cutSphere_mem_range_cap _ z₀)
  have hcapconn : IsConnected (range (X.capping.cap (Fin.cast X.h2.symm (sideCopy b)))) := by
    have := closedCellConnectedSpace 3
    exact isConnected_range (X.capping.cap _).continuous
  have hLconn : IsConnected (range (D.liftVertex c X (D.sphereSide c b)).map) :=
    (D.liftVertex c X (D.sphereSide c b)).isConnected_range
  have hUconn : IsPreconnected U := by
    refine hLconn.isPreconnected.union (X.capping.core (X.cutSphere (sideCopy b) z₀)) ?_
      (X.core_cutSphere_mem_range_cap _ z₀) hcapconn.isPreconnected
    obtain ⟨q, hq⟩ : (D.sphereSeam c).collar (z₀, 0) ∈ range (D.vertex (D.sphereSide c b)).piece.map :=
      by
        rw [← Vertex.image_eq_range_piece]
        exact D.sphereSeam_zero_mem c b z₀
    exact ⟨q, D.liftVertex_map_of_mem c X b hq⟩
  have hpconn : IsPreconnected (DQ.piece i : Set X.Q.Carrier) := by
    have := DQ.connected i
    exact isPreconnected_iff_preconnectedSpace.mpr inferInstance
  exact Subset.antisymm (hUconn.subset_isClopen hpi ⟨_, hx₀U, hx₀i⟩)
    (hpconn.subset_isClopen hclopen ⟨_, hx₀i, hx₀U⟩)

theorem componentCarrier_sphere_of_ball (b : Bool) (hk : (D.vertex (D.sphereSide c b)).IsBall)
    (DQ : X.Q.Components) :
    Nonempty ((DifferentialGeometry.Topology.componentCarrier X.Q DQ
        (X.spherePiece DQ (Fin.cast X.h2.symm (sideCopy b)))).Carrier ≃ₘ⟮
      (DifferentialGeometry.Topology.componentCarrier X.Q DQ
        (X.spherePiece DQ (Fin.cast X.h2.symm (sideCopy b)))).model, 𝓡 3⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨hU, -, ⟨φ⟩⟩ := D.capUnion_ball_sphere c X b hk
  have hset := D.capUnion_eq_componentPiece c X b hk DQ
  have hopens : (⟨_, hU⟩ : TopologicalSpace.Opens X.Q.Carrier) =
      DQ.piece (X.spherePiece DQ (Fin.cast X.h2.symm (sideCopy b))) :=
    TopologicalSpace.Opens.ext hset
  rw [hopens] at φ
  exact ⟨φ⟩

end DecompositionCertificate

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

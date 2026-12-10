module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ClosedPieces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SublevelPieces

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

def wholeFunction (Q : ConnectedClosedOrientedManifold.{0} 3) : Q.Carrier → ℝ :=
  Function.const Q.Carrier (-1)

abbrev WholeCarrier (Q : ConnectedClosedOrientedManifold.{0} 3) :=
  {x : Q.Carrier // wholeFunction Q x ≤ 0}

theorem wholeFunction_regular (Q : ConnectedClosedOrientedManifold.{0} 3) :
    ∀ x, wholeFunction Q x = 0 →
      mfderiv (Geometrization.carrier Q).model 𝓘(ℝ, ℝ) (wholeFunction Q) x ≠ 0 := by
  intro x hx
  norm_num [wholeFunction, Function.const] at hx

theorem wholeFunction_interior (Q : ConnectedClosedOrientedManifold.{0} 3) :
    ∀ x, wholeFunction Q x = 0 → x ∈ (Geometrization.carrier Q).interior := by
  intro x hx
  norm_num [wholeFunction, Function.const] at hx

instance wholeChartedSpace (Q : ConnectedClosedOrientedManifold.{0} 3) :
    ChartedSpace (EuclideanHalfSpace 3) (WholeCarrier Q) :=
  carrierSublevelChartedSpace (Geometrization.carrier Q) (wholeFunction Q) 0
    (contMDiff_const : ContMDiff (Geometrization.carrier Q).model 𝓘(ℝ, ℝ) ∞ (wholeFunction Q)) (wholeFunction_regular Q) (wholeFunction_interior Q)

instance wholeIsManifold (Q : ConnectedClosedOrientedManifold.{0} 3) :
    IsManifold (𝓡∂ 3) ∞ (WholeCarrier Q) :=
  carrierSublevel_isManifold (Geometrization.carrier Q) (wholeFunction Q) 0
    (contMDiff_const : ContMDiff (Geometrization.carrier Q).model 𝓘(ℝ, ℝ) ∞ (wholeFunction Q)) (wholeFunction_regular Q) (wholeFunction_interior Q)

def wholeHomeomorph (Q : ConnectedClosedOrientedManifold.{0} 3) :
    WholeCarrier Q ≃ₜ Q.Carrier where
  toFun := Subtype.val
  invFun x := ⟨x, by norm_num [wholeFunction, Function.const]⟩
  left_inv x := Subtype.ext rfl
  right_inv x := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk (by simp [wholeFunction, Function.const])

instance wholeCompactSpace (Q : ConnectedClosedOrientedManifold.{0} 3) :
    CompactSpace (WholeCarrier Q) :=
  DifferentialGeometry.Topology.Manifold.compactSpace_regularSublevel (Geometrization.carrier Q) (wholeFunction Q) 0 continuous_const

instance wholeConnectedSpace (Q : ConnectedClosedOrientedManifold.{0} 3) :
    ConnectedSpace (WholeCarrier Q) :=
  (wholeHomeomorph Q).connectedSpace_iff.mpr inferInstance

instance wholeSecondCountable (Q : ConnectedClosedOrientedManifold.{0} 3) :
    SecondCountableTopology (WholeCarrier Q) := by
  let : SecondCountableTopology Q.Carrier := (Geometrization.carrier Q).secondCountable
  exact TopologicalSpace.Subtype.secondCountableTopology {x : Q.Carrier | wholeFunction Q x ≤ 0}

def wholePiece (Q : ConnectedClosedOrientedManifold.{0} 3) :
    PieceEmbedding (Geometrization.carrier Q) where
  Piece := WholeCarrier Q
  map := Subtype.val
  smooth := carrierSublevel_contMDiff_val (Geometrization.carrier Q) (wholeFunction Q) 0
    (contMDiff_const : ContMDiff (Geometrization.carrier Q).model 𝓘(ℝ, ℝ) ∞ (wholeFunction Q)) (wholeFunction_regular Q) (wholeFunction_interior Q)
  mfderiv_bijective := Manifold.regularSublevel_mfderiv_val_bijective (Geometrization.carrier Q)
    (wholeFunction Q) 0 (contMDiff_const : ContMDiff (Geometrization.carrier Q).model 𝓘(ℝ, ℝ) ∞ (wholeFunction Q)) (wholeFunction_regular Q)
    (wholeFunction_interior Q)
  injective := Subtype.val_injective

theorem wholePiece_range (Q : ConnectedClosedOrientedManifold.{0} 3) :
    range (wholePiece Q).map = univ := by
  apply range_eq_univ.mpr
  intro x
  exact ⟨⟨x, by norm_num [wholeFunction, Function.const]⟩, rfl⟩

theorem wholePiece_boundary (Q : ConnectedClosedOrientedManifold.{0} 3) :
    (𝓡∂ 3).boundary (wholePiece Q).Piece = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  have hb := (Manifold.regularSublevel_isBoundaryPoint_iff (contMDiff_const : ContMDiff (Geometrization.carrier Q).model 𝓘(ℝ, ℝ) ∞ (wholeFunction Q))
    (wholeFunction_regular Q) (wholeFunction_interior Q)).mp hx
  rcases hb with hb | hz
  · have hclosed := closedCarrier_boundary_eq_empty Q
    have hb' : x.val ∈ (Geometrization.carrier Q).model.boundary Q.Carrier := hb
    rw [hclosed] at hb'
    exact hb'.elim
  · change (-1 : ℝ) = 0 at hz
    norm_num at hz

def wholeDiffeomorph (Q : ConnectedClosedOrientedManifold.{0} 3) :
    (wholePiece Q).Piece ≃ₘ⟮𝓡∂ 3, 𝓡 3⟯ Q.Carrier :=
  (wholePiece Q).diffeomorphOfRangeEqUniv (wholePiece_range Q)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

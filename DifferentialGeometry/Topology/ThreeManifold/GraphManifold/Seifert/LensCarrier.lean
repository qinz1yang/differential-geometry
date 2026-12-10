module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.LensSpacePresentation
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FillingEquivalenceGluing
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.LensCarrierCut
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.LensCarrierIncidence
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.LensCarrierModels
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.LensCarrierArithmetic
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.LensCarrierComparison
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.LensCarrierProductComparison
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusMappingClassProof
public import DifferentialGeometry.Topology.ThreeManifold.LensSpace
import all DifferentialGeometry.Topology.ThreeManifold.StandardFactors

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

section Lens

variable (p : ℕ) [NeZero p] (q : ℤ) (hpq : IsCoprime (p : ℤ) q)

private abbrev lensCarrierTorusPresentation := (lensSpaceRawGraphPresentation p q hpq).toTorusPresentation

private def lensCarrierLeftIndex : Fin (lensCarrierTorusPresentation p q hpq).components.count :=
  ⟨0, by change 0 < 2; decide⟩

private def lensCarrierRightIndex : Fin (lensCarrierTorusPresentation p q hpq).components.count :=
  ⟨1, by change 1 < 2; decide⟩

private def lensCarrierPieceTrivialization
    (i : Fin (lensCarrierTorusPresentation p q hpq).components.count) :
    (lensCarrierTorusPresentation p q hpq).components.piece i ≃ₘ⟮
      (lensCarrierTorusPresentation p q hpq).cutCarrier.model, (𝓡∂ 2).prod (𝓡 1)⟯
      UnitDisc.{0} × Circle := lensPieceTrivialization p q hpq i

private def lensCarrierLeftPort : Fin 1 ≃
    (lensCarrierTorusPresentation p q hpq).OwnedSide (lensCarrierLeftIndex p q hpq) where
  toFun c := ⟨.inl ⟨c.val, c.isLt⟩, rfl⟩
  invFun := Function.const _ 0
  left_inv c := Subsingleton.elim 0 c
  right_inv s := by
    obtain ⟨k | k | k, hs⟩ := s
    · exact Subtype.ext (congrArg Sum.inl
        (Fin.ext (Nat.lt_one_iff.mp (k.isLt : k.val < 1)).symm))
    · exact absurd (congrArg Fin.val hs : (1 : ℕ) = 0) one_ne_zero
    · exact k.elim0

private def lensCarrierRightPort : Fin 1 ≃
    (lensCarrierTorusPresentation p q hpq).OwnedSide (lensCarrierRightIndex p q hpq) where
  toFun c := ⟨.inr (.inl ⟨c.val, c.isLt⟩), rfl⟩
  invFun := Function.const _ 0
  left_inv c := Subsingleton.elim 0 c
  right_inv s := by
    obtain ⟨k | k | k, hs⟩ := s
    · exact absurd (congrArg Fin.val hs : (0 : ℕ) = 1) zero_ne_one
    · exact Subtype.ext (congrArg (Sum.inr ∘ Sum.inl)
        (Fin.ext (Nat.lt_one_iff.mp (k.isLt : k.val < 1)).symm))
    · exact k.elim0

private theorem lensCarrierPieceTrivialization_symm_left_val (x : UnitDisc.{0} × Circle) :
    ((lensCarrierPieceTrivialization p q hpq (lensCarrierLeftIndex p q hpq)).symm x).val =
      Sum.inl ((lensLeftCover p q hpq).pieceDiffeo.symm x) := rfl

private theorem lensCarrierPieceTrivialization_symm_right_val (x : UnitDisc.{0} × Circle) :
    ((lensCarrierPieceTrivialization p q hpq (lensCarrierRightIndex p q hpq)).symm x).val =
      Sum.inr ((lensRightCover p q hpq).pieceDiffeo.symm x) := rfl

private theorem lensCarrierLeft_boundary (t : Torus) :
    (lensCarrierTorusPresentation p q hpq).pieceCollar (lensCarrierLeftIndex p q hpq)
      (lensCarrierLeftPort p q hpq 0) (t, halfZero) =
      (lensCarrierPieceTrivialization p q hpq (lensCarrierLeftIndex p q hpq)).symm
        (cliffordDiscCollarMap (t.1, halfZero), t.2) := by
  apply Subtype.ext
  rw [TorusPresentation.pieceCollar_apply _ _ _ (zero_mem_halfCollarSource t),
    lensCarrierPieceTrivialization_symm_left_val]
  change Sum.inl ((lensLeftCover p q hpq).torusPoint t) =
    Sum.inl ((lensLeftCover p q hpq).pieceDiffeo.symm _)
  apply congrArg Sum.inl
  apply (lensLeftCover p q hpq).pieceDiffeo.injective
  refine Eq.trans ?_ ((lensLeftCover p q hpq).pieceDiffeo.apply_symm_apply
    (cliffordDiscCollarMap (t.1, halfZero), t.2)).symm
  obtain ⟨h1, h2⟩ := (lensLeftCover p q hpq).pieceDiffeo_torusPoint t
  apply Prod.ext
  · apply ULift.ext
    apply Subtype.ext
    exact h1.trans (cliffordDiscCollarMap_zero_val t.1).symm
  · exact h2

private theorem lensCarrierRight_boundary (t : Torus) :
    (lensCarrierTorusPresentation p q hpq).pieceCollar (lensCarrierRightIndex p q hpq)
      (lensCarrierRightPort p q hpq 0) (t, halfZero) =
      (lensCarrierPieceTrivialization p q hpq (lensCarrierRightIndex p q hpq)).symm
        (cliffordDiscCollarMap (t.1, halfZero), t.2) := by
  apply Subtype.ext
  rw [TorusPresentation.pieceCollar_apply _ _ _ (zero_mem_halfCollarSource t),
    lensCarrierPieceTrivialization_symm_right_val]
  change Sum.inr ((lensRightCover p q hpq).torusPoint t) =
    Sum.inr ((lensRightCover p q hpq).pieceDiffeo.symm _)
  apply congrArg Sum.inr
  apply (lensRightCover p q hpq).pieceDiffeo.injective
  refine Eq.trans ?_ ((lensRightCover p q hpq).pieceDiffeo.apply_symm_apply
    (cliffordDiscCollarMap (t.1, halfZero), t.2)).symm
  obtain ⟨h1, h2⟩ := (lensRightCover p q hpq).pieceDiffeo_torusPoint t
  apply Prod.ext
  · apply ULift.ext
    apply Subtype.ext
    exact h1.trans (cliffordDiscCollarMap_zero_val t.1).symm
  · exact h2

private theorem exists_lensCarrierLeft_germ :
    ∃ δ > (0 : ℝ), ∃ Θ : (UnitDisc.{0} × Circle) ≃ₘ⟮(𝓡∂ 2).prod (𝓡 1),
      (lensCarrierTorusPresentation p q hpq).cutCarrier.model⟯
        (lensCarrierTorusPresentation p q hpq).components.piece (lensCarrierLeftIndex p q hpq),
      ∀ r, r ∈ halfCollarSource → r.2.val 0 < δ →
        (lensCarrierTorusPresentation p q hpq).pieceCollar (lensCarrierLeftIndex p q hpq)
          (lensCarrierLeftPort p q hpq 0) r = Θ (cliffordDiscCollarMap (r.1.1, r.2), r.1.2) := by
  let T := lensCarrierTorusPresentation p q hpq
  have h0 : ∀ c (t : Torus),
      T.pieceCollar (lensCarrierLeftIndex p q hpq) (lensCarrierLeftPort p q hpq c) (t, halfZero) =
      (lensCarrierPieceTrivialization p q hpq (lensCarrierLeftIndex p q hpq)).symm
        (unitDiscPlanarBase.collar c (t.1, halfZero), t.2) := by
    intro c t
    obtain rfl : c = 0 := Subsingleton.elim _ _
    exact lensCarrierLeft_boundary p q hpq t
  obtain ⟨δ, hδ, Θ, hΘ⟩ := T.exists_germ_trivialization (lensCarrierLeftIndex p q hpq)
    unitDiscPlanarBase (lensCarrierLeftPort p q hpq)
    (Function.const (Fin 1) (Diffeomorph.refl torusModel Torus ∞))
    (lensCarrierPieceTrivialization p q hpq (lensCarrierLeftIndex p q hpq)).symm h0
  exact ⟨δ, hδ, Θ, fun r hr hlt => hΘ 0 r hr hlt⟩

private theorem exists_lensCarrierRight_germ :
    ∃ δ > (0 : ℝ), ∃ Θ : (UnitDisc.{0} × Circle) ≃ₘ⟮(𝓡∂ 2).prod (𝓡 1),
      (lensCarrierTorusPresentation p q hpq).cutCarrier.model⟯
        (lensCarrierTorusPresentation p q hpq).components.piece (lensCarrierRightIndex p q hpq),
      ∀ r, r ∈ halfCollarSource → r.2.val 0 < δ →
        (lensCarrierTorusPresentation p q hpq).pieceCollar (lensCarrierRightIndex p q hpq)
          (lensCarrierRightPort p q hpq 0) r = Θ (cliffordDiscCollarMap (r.1.1, r.2), r.1.2) := by
  let T := lensCarrierTorusPresentation p q hpq
  have h0 : ∀ c (t : Torus),
      T.pieceCollar (lensCarrierRightIndex p q hpq) (lensCarrierRightPort p q hpq c) (t, halfZero) =
      (lensCarrierPieceTrivialization p q hpq (lensCarrierRightIndex p q hpq)).symm
        (unitDiscPlanarBase.collar c (t.1, halfZero), t.2) := by
    intro c t
    obtain rfl : c = 0 := Subsingleton.elim _ _
    exact lensCarrierRight_boundary p q hpq t
  obtain ⟨δ, hδ, Θ, hΘ⟩ := T.exists_germ_trivialization (lensCarrierRightIndex p q hpq)
    unitDiscPlanarBase (lensCarrierRightPort p q hpq)
    (Function.const (Fin 1) (Diffeomorph.refl torusModel Torus ∞))
    (lensCarrierPieceTrivialization p q hpq (lensCarrierRightIndex p q hpq)).symm h0
  exact ⟨δ, hδ, Θ, fun r hr hlt => hΘ 0 r hr hlt⟩

private def lensCarrierSeamIndex : Fin (lensCarrierTorusPresentation p q hpq).pairing.count :=
  ⟨0, by change 0 < 1; decide⟩

private theorem exists_diffeomorph_lens_of_normalized_linearTwoSolidTori
    {Q : ConnectedClosedOrientedManifold.{u} 3}
    (T : TorusPresentation (Geometrization.carrier Q)) (hc : T.components.count = 2)
    (P : ∀ i, SolidTorusPiece T i) (j : Fin T.pairing.count)
    (M U : GL (Fin 2) ℤ) (hm : T.pairing.matching j = linearTorusDiffeomorph M)
    (hU : U • meridianSlope = meridianSlope) (hMU : M * U = lensMatrixUnit p q hpq) :
    Nonempty (Q.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (lensSpaceFormGroup p q hpq).manifold.Carrier) := by
  let D := lensCarrierTorusPresentation p q hpq
  let k := lensCarrierSeamIndex p q hpq
  refine exists_twoSolidComparison_of_linearCorrection T D hc rfl rfl P j k ?_ ?_ ?_
    M U hm hU ?_
  · intro h
    exact zero_ne_one (congrArg Fin.val h)
  · exact exists_lensCarrierLeft_germ p q hpq
  · exact exists_lensCarrierRight_germ p q hpq
  · rw [hMU]
    rfl

end Lens

private theorem exists_orientedDiffeomorph_lens_of_nonzero_linearTwoSolidTori
    {Q : ConnectedClosedOrientedManifold.{u} 3}
    (T : TorusPresentation (Geometrization.carrier Q)) (hc : T.components.count = 2)
    (P : ∀ i, SolidTorusPiece T i) (j : Fin T.pairing.count)
    (M : GL (Fin 2) ℤ) (hm : T.pairing.matching j = linearTorusDiffeomorph M)
    (h10 : M.val 1 0 ≠ 0) :
    ∃ (p : ℕ) (hp : NeZero p) (q : ℤ) (hpq : IsCoprime (p : ℤ) q),
      p = (M.val 1 0).natAbs ∧
      (Nonempty (ClosedOrientedManifold.OrientedDiffeomorph Q.toClosedOrientedManifold
        (@lensSpaceFormGroup p hp q hpq).manifold.toClosedOrientedManifold) ∨
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph Q.toClosedOrientedManifold
        (@lensSpaceFormGroup p hp q hpq).manifold.opposite.toClosedOrientedManifold)) := by
  obtain ⟨p, hp, q, hpq, U, hU, hMU, hpM, _h10, _h00, _h11⟩ :=
    exists_meridianPreserving_lens_normalForm M h10
  let hpN : NeZero p := ⟨Nat.ne_of_gt hp⟩
  let : NeZero p := hpN
  obtain ⟨f⟩ := exists_diffeomorph_lens_of_normalized_linearTwoSolidTori
    p q hpq T hc P j M U hm hU hMU
  refine ⟨p, hpN, q, hpq, hpM, ?_⟩
  rcases f.preservesOrientation_or_preservesOrientation_opposite Q.orientation
    (lensSpaceFormGroup p q hpq).manifold.orientation with h | h
  · exact Or.inl ⟨⟨f, h⟩⟩
  · exact Or.inr ⟨⟨f, h⟩⟩

theorem exists_orientedDiffeomorph_sphere_of_linearTwoSolidTori
    {Q : ConnectedClosedOrientedManifold.{u} 3}
    (T : TorusPresentation (Geometrization.carrier Q)) (hc : T.components.count = 2)
    (P : ∀ i, SolidTorusPiece T i) (j : Fin T.pairing.count)
    (M : GL (Fin 2) ℤ) (hm : T.pairing.matching j = linearTorusDiffeomorph M)
    (hp : DehnFilling.PrimitiveSlope.delta (torusUnit (T.pairing.matching j) • meridianSlope)
      meridianSlope = 1) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph Q.toClosedOrientedManifold
      standardThreeSphereLift.{u}.toClosedOrientedManifold) := by
  have hcM : (M.val 1 0).natAbs = 1 := by
    rw [hm, torusUnit_linearTorusDiffeomorph, delta_smul_meridian_meridian] at hp
    exact hp
  have h10 : M.val 1 0 ≠ 0 := by
    intro h
    rw [h, Int.natAbs_zero] at hcM
    exact Nat.zero_ne_one hcM
  obtain ⟨p, hp0, q, hpq, U, hU, hMU, hpM, _h10, _h00, _h11⟩ :=
    exists_meridianPreserving_lens_normalForm M h10
  obtain rfl : p = 1 := hpM.trans hcM
  obtain ⟨f⟩ := exists_diffeomorph_lens_of_normalized_linearTwoSolidTori
    1 q hpq T hc P j M U hm hU hMU
  obtain ⟨g⟩ := DifferentialGeometry.Topology.ThreeManifold.exists_orientedDiffeomorph_lensSpace_one_sphere.{u} q hpq
  rcases (f.trans g.1).preservesOrientation_or_preservesOrientation_opposite Q.orientation
    standardThreeSphereLift.{u}.orientation with h | h
  · exact ⟨⟨f.trans g.1, h⟩⟩
  · obtain ⟨r⟩ := standardThreeSphereLift_orientationReversing_diffeomorph.{u}
    let e : ClosedOrientedManifold.OrientedDiffeomorph Q.toClosedOrientedManifold
        standardThreeSphereLift.{u}.opposite.toClosedOrientedManifold := ⟨f.trans g.1, h⟩
    exact ⟨e.trans r⟩
private theorem exists_orientedDiffeomorph_lens_of_nonzero_twoSolidTori
    {Q : ConnectedClosedOrientedManifold.{u} 3}
    (T : TorusPresentation (Geometrization.carrier Q)) (hc : T.components.count = 2)
    (P : ∀ i, SolidTorusPiece T i) (j : Fin T.pairing.count)
    (h10 : (torusUnit (T.pairing.matching j)).val 1 0 ≠ 0) :
    ∃ (p : ℕ) (hp : NeZero p) (q : ℤ) (hpq : IsCoprime (p : ℤ) q),
      p = ((torusUnit (T.pairing.matching j)).val 1 0).natAbs ∧
      (Nonempty (ClosedOrientedManifold.OrientedDiffeomorph Q.toClosedOrientedManifold
        (@lensSpaceFormGroup p hp q hpq).manifold.toClosedOrientedManifold) ∨
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph Q.toClosedOrientedManifold
        (@lensSpaceFormGroup p hp q hpq).manifold.opposite.toClosedOrientedManifold)) := by
  let hT := torusMappingClassLinear_holds
  let D := linearPresentation hT T
  let P' : ∀ i, SolidTorusPiece D i := fun i => linearPiece hT (P i)
  have hD : D.pairing.matching j =
      linearTorusDiffeomorph (torusUnit (T.pairing.matching j)) := rfl
  exact exists_orientedDiffeomorph_lens_of_nonzero_linearTwoSolidTori D hc P' j
    (torusUnit (T.pairing.matching j)) hD h10

private theorem isStandardFactor_of_nonzero_twoSolidTori
    {Q : ConnectedClosedOrientedManifold.{u} 3}
    (T : TorusPresentation (Geometrization.carrier Q)) (hc : T.components.count = 2)
    (P : ∀ i, SolidTorusPiece T i) (j : Fin T.pairing.count)
    (h10 : (torusUnit (T.pairing.matching j)).val 1 0 ≠ 0) : isStandardFactor Q := by
  obtain ⟨p, hp, q, hpq, _hpM, h⟩ :=
    exists_orientedDiffeomorph_lens_of_nonzero_twoSolidTori T hc P j h10
  let : NeZero p := hp
  rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact Or.inl ⟨lensSpaceFormGroup p q hpq, ⟨e⟩⟩
  · obtain ⟨G, ⟨g⟩⟩ := (lensSpaceFormGroup p q hpq).exists_orientedDiffeomorph_opposite
    exact Or.inl ⟨G, ⟨e.trans g⟩⟩
private theorem TorusPresentation.exists_seam_of_allSolidTori
    {Q : ConnectedClosedOrientedManifold.{u} 3}
    (T : TorusPresentation (Geometrization.carrier Q)) (P : ∀ i, SolidTorusPiece T i) :
    Nonempty (Fin T.pairing.count) := by
  let i : Fin T.components.count := ⟨0, T.components.count_pos⟩
  obtain ⟨s, _hs⟩ := (P i).port 0
  rcases s with j | j | j
  · exact ⟨j⟩
  · exact ⟨j⟩
  · have hz : j.val < 0 := by simpa only [T.externalCount_eq_zero] using j.isLt
    exact (Nat.not_lt_zero _ hz).elim

theorem isStandardFactor_of_twoSolidTori
    {Q : ConnectedClosedOrientedManifold.{u} 3}
    (T : TorusPresentation (Geometrization.carrier Q)) (hc : T.components.count = 2)
    (P : ∀ i, SolidTorusPiece T i) : isStandardFactor Q := by
  obtain ⟨j⟩ := T.exists_seam_of_allSolidTori P
  by_cases hp : DehnFilling.PrimitiveSlope.delta (torusUnit (T.pairing.matching j) • meridianSlope)
      meridianSlope = 0
  · obtain ⟨e⟩ := exists_orientedDiffeomorph_product_of_twoSolidTori T hc P j hp
    exact Or.inr ⟨e.1.trans sphereTwoTimesCircleModelCopy.equiv.symm,
      Diffeomorph.preservesOrientation_trans e.2
        sphereTwoTimesCircleLift_preservesOrientation⟩
  · have h10 : (torusUnit (T.pairing.matching j)).val 1 0 ≠ 0 := by
      intro hz
      apply hp
      rw [delta_smul_meridian_meridian, hz, Int.natAbs_zero]
    exact isStandardFactor_of_nonzero_twoSolidTori T hc P j h10

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

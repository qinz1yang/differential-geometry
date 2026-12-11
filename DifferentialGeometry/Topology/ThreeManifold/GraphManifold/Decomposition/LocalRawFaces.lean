module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.LocalRawRefinement
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.BoundaryTori
public import DifferentialGeometry.Topology.Connected.ClosedCover
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementarizeWiringComponent
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeSeifertNormalizationPorts
public import DifferentialGeometry.Analysis.Real.FiniteMin

import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

private def rawFacesReindex {C : CompactCarrier.{u}} {n m : ℕ}
    (B : Geometrization.GraphPresentation.BoundaryTori C m) (e : Fin n ≃ Fin m) : Geometrization.GraphPresentation.BoundaryTori C n where
  collar j := B.collar (e j)
  source_eq j := B.source_eq (e j)
  boundary_zero j := B.boundary_zero (e j)
  disjoint := by
    intro j k hjk
    exact B.disjoint (e.injective.ne hjk)

def rawFacesExternalReparam {C : CompactCarrier.{u}} (R : Geometrization.GraphPresentation.RawGraphPresentation C)
    (ψ : Fin R.externalCount → (Torus ≃ₘ⟮torusModel, torusModel⟯ Torus)) :
    Geometrization.GraphPresentation.RawGraphPresentation C :=
  (R.toTorusPresentation.reparam (fun s => match s with
    | .inl _j => Diffeomorph.refl _ _ _
    | .inr (.inl _j) => Diffeomorph.refl _ _ _
    | .inr (.inr j) => (ψ j).symm)).withFibration R.fibration

def rawFacesShrink {C : CompactCarrier.{u}} (R : Geometrization.GraphPresentation.RawGraphPresentation C)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : Geometrization.GraphPresentation.RawGraphPresentation C :=
  (R.toTorusPresentation.shrink hδ hδ1).withFibration R.fibration

def rawFacesLocal {C : CompactCarrier.{u}} (R : Geometrization.GraphPresentation.RawGraphPresentation C)
    (ψ : Fin R.externalCount → (Torus ≃ₘ⟮torusModel, torusModel⟯ Torus))
    (Φ : C.Carrier ≃ₘ⟮C.model, C.model⟯ C.Carrier)
    (hΦ : Φ.preservesOrientation C.orientation C.orientation)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : Geometrization.GraphPresentation.RawGraphPresentation C :=
  rawFacesShrink ((rawFacesExternalReparam R ψ).transport Φ hΦ) hδ hδ1

def rawFacesShrinkOwnedSide {W : CompactCarrier.{u}} (T : TorusPresentation W)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (i : Fin T.components.count) :
    T.OwnedSide i ≃ (T.shrink hδ hδ1).OwnedSide i :=
  Equiv.subtypeEquivRight fun s => by
    rw [T.shrink_sidePiece hδ hδ1]

private theorem rawFacesLocal_collar {C : CompactCarrier.{u}} (R : Geometrization.GraphPresentation.RawGraphPresentation C)
    (ψ : Fin R.externalCount → (Torus ≃ₘ⟮torusModel, torusModel⟯ Torus))
    (Φ : C.Carrier ≃ₘ⟮C.model, C.model⟯ C.Carrier)
    (hΦ : Φ.preservesOrientation C.orientation C.orientation)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (j : Fin R.externalCount) (p : Torus × EuclideanHalfSpace 1) :
    (rawFacesLocal R ψ Φ hΦ hδ hδ1).external.collar j p =
      Φ (R.external.collar j ((ψ j).symm p.1, halfSpaceScale hδ p.2)) := rfl

private theorem rawFacesLocal_seam {C : CompactCarrier.{u}} (R : Geometrization.GraphPresentation.RawGraphPresentation C)
    (ψ : Fin R.externalCount → (Torus ≃ₘ⟮torusModel, torusModel⟯ Torus))
    (Φ : C.Carrier ≃ₘ⟮C.model, C.model⟯ C.Carrier)
    (hΦ : Φ.preservesOrientation C.orientation C.orientation)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (j : Fin R.pairing.count) (p : Torus × ℝ) :
    (rawFacesLocal R ψ Φ hΦ hδ hδ1).seam j p = Φ (R.seam j (p.1, δ * p.2)) := rfl

private theorem rawFacesLocal_matching {C : CompactCarrier.{u}} (R : Geometrization.GraphPresentation.RawGraphPresentation C)
    (ψ : Fin R.externalCount → (Torus ≃ₘ⟮torusModel, torusModel⟯ Torus))
    (Φ : C.Carrier ≃ₘ⟮C.model, C.model⟯ C.Carrier)
    (hΦ : Φ.preservesOrientation C.orientation C.orientation)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (j : Fin R.pairing.count) :
    (rawFacesLocal R ψ Φ hΦ hδ hδ1).pairing.matching j = R.pairing.matching j := by
  apply Diffeomorph.ext
  intro t
  rfl

private theorem exists_rawFacesLocalData {W : CompactCarrier.{u}}
    (T : TorusPresentation W) (i : Fin T.components.count)
    (R : Geometrization.GraphPresentation.RawGraphPresentation (T.Component i)) :
    ∃ port : Fin R.externalCount ≃ T.OwnedSide i,
      ∃ ψ : Fin R.externalCount → (Torus ≃ₘ⟮torusModel, torusModel⟯ Torus),
        ∃ ε > (0 : ℝ), ∃ Φ : (T.Component i).Carrier
            ≃ₘ⟮(T.Component i).model, (T.Component i).model⟯ (T.Component i).Carrier,
          Φ.preservesOrientation (T.Component i).orientation (T.Component i).orientation ∧
          (∀ j t, T.pieceCollar i (port j) (ψ j t, halfZero) =
            R.external.collar j (t, halfZero)) ∧
          (∀ j p, p ∈ halfCollarSource → p.2.val 0 < ε →
            Φ (R.external.collar j p) = T.pieceCollar i (port j) (ψ j p.1, p.2)) := by
  let B := T.pieceBoundaryTori i
  have hB : (T.Component i).model.boundary (T.Component i).Carrier = B.image :=
    T.pieceBoundaryTori_image i
  obtain ⟨e, ψ, hmatch⟩ := Geometrization.GraphPresentation.BoundaryTori.exists_equiv_torusMap_eq_comp_of_boundary_eq_image
    R.external B R.external_exhausted hB
  let port := e.trans (Fintype.equivFin (T.OwnedSide i)).symm
  have hcollar (j : Fin R.externalCount) (p : Torus × EuclideanHalfSpace 1) :
      B.collar (e j) p = T.pieceCollar i (port j) p := by
    rfl
  obtain ⟨ε, hε, Φ, hΦ, hagree, hfix⟩ := Geometrization.GraphPresentation.BoundaryTori.exists_diffeomorph_straightening_collars
    R.external (rawFacesReindex B e) ψ hmatch
  refine ⟨port, ψ, ε, hε, Φ, hΦ, ?_, ?_⟩
  · intro j t
    exact (hcollar j _).symm.trans (hmatch j t).symm
  · intro j p hp hlt
    exact (hagree j p hp hlt).trans (hcollar j _)

private theorem rawFacesShrink_pieceCollar {W : CompactCarrier.{u}} (T : TorusPresentation W)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (i : Fin T.components.count) (s : T.OwnedSide i)
    (p : Torus × EuclideanHalfSpace 1) (hp : p ∈ halfCollarSource) :
    (T.shrink hδ hδ1).pieceCollar i (rawFacesShrinkOwnedSide T hδ hδ1 i s) p =
      T.pieceCollar i s (p.1, halfSpaceScale hδ p.2) := by
  apply Subtype.ext
  have h1 := (T.shrink hδ hδ1).pieceCollar_apply i
    (rawFacesShrinkOwnedSide T hδ hδ1 i s) hp
  have h2 := T.pieceCollar_apply i s (p := (p.1, halfSpaceScale hδ p.2))
    (halfSpaceScale_mem hδ hδ1 hp)
  have h3 : (T.shrink hδ hδ1).sideCollar s.val p =
      T.sideCollar s.val (p.1, halfSpaceScale hδ p.2) := by
    rw [T.shrink_sideCollar hδ hδ1]
    rfl
  exact h1.trans (h3.trans h2.symm)

private theorem rawFaces_ledger {W : CompactCarrier.{u}} (T : TorusPresentation W)
    (R : ∀ i, Geometrization.GraphPresentation.RawGraphPresentation (T.Component i))
    (port : ∀ i, Fin (R i).externalCount ≃ T.OwnedSide i)
    (ψ : ∀ i, Fin (R i).externalCount → (Torus ≃ₘ⟮torusModel, torusModel⟯ Torus))
    (Φ : ∀ i, (T.Component i).Carrier
      ≃ₘ⟮(T.Component i).model, (T.Component i).model⟯ (T.Component i).Carrier)
    (hΦ : ∀ i, (Φ i).preservesOrientation (T.Component i).orientation (T.Component i).orientation)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hfull : ∀ i j p, p ∈ halfCollarSource →
      (rawFacesLocal (R i) (ψ i) (Φ i) (hΦ i) hδ hδ1).external.collar j p =
        (T.shrink hδ hδ1).pieceCollar i
          (rawFacesShrinkOwnedSide T hδ hδ1 i (port i j)) p) :
    ∃ G : Geometrization.GraphPresentation.RawGraphPresentation W, ∃ hc : G.externalCount = T.externalCount,
      ∃ e : (Fin T.pairing.count ⊕ Σ i, Fin (R i).pairing.count) ≃ Fin G.pairing.count,
        (∀ j p, p ∈ halfCollarSource →
          G.external.collar (Fin.cast hc.symm j) p =
            T.external.collar j (p.1, halfSpaceScale hδ p.2)) ∧
        (∀ j p, p ∈ signedCollarSource →
          G.seam (e (.inl j)) p = T.seam j (p.1, δ * p.2)) ∧
        (∀ i j p, p ∈ signedCollarSource → G.seam (e (.inr ⟨i, j⟩)) p =
          T.pieceToCarrier i (Φ i ((R i).seam j (p.1, δ * p.2)))) ∧
        (∀ j, G.pairing.matching (e (.inl j)) = T.pairing.matching j) ∧
        (∀ i j, G.pairing.matching (e (.inr ⟨i, j⟩)) = (R i).pairing.matching j) := by
  let T₁ := T.shrink hδ hδ1
  let R₁ : ∀ i, Geometrization.GraphPresentation.RawGraphPresentation (T₁.Component i) :=
    fun i => rawFacesLocal (R i) (ψ i) (Φ i) (hΦ i) hδ hδ1
  let port₁ : ∀ i, Fin (R₁ i).externalCount ≃ T₁.OwnedSide i :=
    fun i => (port i).trans (rawFacesShrinkOwnedSide T hδ hδ1 i)
  have hcompat : ∀ i j p, p ∈ halfCollarSource →
      ((R₁ i).external.collar j p).val = T₁.pieceCollar i (port₁ i j) p := by
    intro i j p hp
    exact congrArg Subtype.val (hfull i j p hp)
  obtain ⟨G, hc, e, hexternal, hold, hnew, hmatch, hmatchnew⟩ :=
    exists_rawPiecewisePresentation T₁ R₁ port₁ hcompat
  refine ⟨G, hc, e, hexternal, hold, ?_, hmatch, ?_⟩
  · intro i j p hp
    exact (hnew i j p hp).trans (congrArg (T.pieceToCarrier i)
      (rawFacesLocal_seam (R i) (ψ i) (Φ i) (hΦ i) hδ hδ1 j p))
  · intro i j
    exact (hmatchnew i j).trans (rawFacesLocal_matching (R i) (ψ i) (Φ i) (hΦ i) hδ hδ1 j)

theorem exists_rawFaces {W : CompactCarrier.{u}} (T : TorusPresentation W)
    (R : ∀ i, Geometrization.GraphPresentation.RawGraphPresentation (T.Component i)) :
    ∃ port : ∀ i, Fin (R i).externalCount ≃ T.OwnedSide i,
      ∃ ψ : ∀ i, Fin (R i).externalCount → (Torus ≃ₘ⟮torusModel, torusModel⟯ Torus),
        ∃ Φ : ∀ i, (T.Component i).Carrier
            ≃ₘ⟮(T.Component i).model, (T.Component i).model⟯ (T.Component i).Carrier,
          ∃ hΦ : ∀ i, (Φ i).preservesOrientation
              (T.Component i).orientation (T.Component i).orientation,
            ∃ δ : ℝ, ∃ hδ : 0 < δ, ∃ hδ1 : δ ≤ 1,
              (∀ i j t, T.pieceCollar i (port i j) (ψ i j t, halfZero) =
                (R i).external.collar j (t, halfZero)) ∧
              (∀ i j p, p ∈ halfCollarSource → p.2.val 0 < δ →
                Φ i ((R i).external.collar j p) =
                  T.pieceCollar i (port i j) (ψ i j p.1, p.2)) ∧
              (∀ i j p, p ∈ halfCollarSource →
                (rawFacesLocal (R i) (ψ i) (Φ i) (hΦ i) hδ hδ1).external.collar j p =
                  (T.shrink hδ hδ1).pieceCollar i
                    (rawFacesShrinkOwnedSide T hδ hδ1 i (port i j)) p) ∧
              ∃ G : Geometrization.GraphPresentation.RawGraphPresentation W, ∃ hc : G.externalCount = T.externalCount,
                ∃ e : (Fin T.pairing.count ⊕ Σ i, Fin (R i).pairing.count) ≃ Fin G.pairing.count,
                  (∀ j p, p ∈ halfCollarSource →
                    G.external.collar (Fin.cast hc.symm j) p =
                      T.external.collar j (p.1, halfSpaceScale hδ p.2)) ∧
                  (∀ j p, p ∈ signedCollarSource →
                    G.seam (e (.inl j)) p = T.seam j (p.1, δ * p.2)) ∧
                  (∀ i j p, p ∈ signedCollarSource →
                    G.seam (e (.inr ⟨i, j⟩)) p =
                      T.pieceToCarrier i (Φ i ((R i).seam j (p.1, δ * p.2)))) ∧
                  (∀ j, G.pairing.matching (e (.inl j)) = T.pairing.matching j) ∧
                  (∀ i j, G.pairing.matching (e (.inr ⟨i, j⟩)) = (R i).pairing.matching j) := by
  choose port ψ ε hε Φ hΦ hzero hagree using fun i => exists_rawFacesLocalData T i (R i)
  obtain ⟨m, hm, hmle⟩ := DifferentialGeometry.Analysis.Real.exists_pos_le_of_finite ε hε
  let δ := min m 1
  have hδ : 0 < δ := lt_min hm one_pos
  have hδ1 : δ ≤ 1 := min_le_right m 1
  have hδle : ∀ i, δ ≤ ε i := fun i => (min_le_left m 1).trans (hmle i)
  have hfull : ∀ i j p, p ∈ halfCollarSource →
      (rawFacesLocal (R i) (ψ i) (Φ i) (hΦ i) hδ hδ1).external.collar j p =
        (T.shrink hδ hδ1).pieceCollar i
          (rawFacesShrinkOwnedSide T hδ hδ1 i (port i j)) p := by
    intro i j p hp
    have hq : ((ψ i j).symm p.1, halfSpaceScale hδ p.2) ∈ halfCollarSource :=
      halfSpaceScale_mem hδ hδ1 hp
    have h := hagree i j ((ψ i j).symm p.1, halfSpaceScale hδ p.2) hq
      ((halfSpaceScale_lt hδ hp).trans_le (hδle i))
    have he : (ψ i j ((ψ i j).symm p.1), halfSpaceScale hδ p.2) =
        (p.1, halfSpaceScale hδ p.2) :=
      Prod.ext ((ψ i j).apply_symm_apply p.1) rfl
    have h := h.trans (congrArg (T.pieceCollar i (port i j)) he)
    exact (rawFacesLocal_collar (R i) (ψ i) (Φ i) (hΦ i) hδ hδ1 j p).trans
      (h.trans (rawFacesShrink_pieceCollar T hδ hδ1 i (port i j) p hp).symm)
  refine ⟨port, ψ, Φ, hΦ, δ, hδ, hδ1, hzero, ?_, hfull,
    rawFaces_ledger T R port ψ Φ hΦ hδ hδ1 hfull⟩
  intro i j p hp hlt
  exact hagree i j p hp (hlt.trans_le (hδle i))

theorem exists_rawGraphPresentation_of_rawPieces {W : CompactCarrier.{u}}
    (T : TorusPresentation W) (R : ∀ i, Geometrization.GraphPresentation.RawGraphPresentation (T.Component i)) :
    Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) := by
  rcases exists_rawFaces T R with ⟨_, _, _, _, _, _, _, _, _, _, G, _⟩
  exact ⟨G⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

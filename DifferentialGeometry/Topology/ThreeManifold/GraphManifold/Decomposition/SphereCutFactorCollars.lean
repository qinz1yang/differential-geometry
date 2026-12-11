module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCapCapping
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCapComponents
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCappingCore
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutComponents
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.MixedBoundaryCertificate

variable {C : CompactCarrier.{u}} (B : MixedBoundaryCertificate C) (D : C.Components)

def sphereCapPuncturedFactor (j : Fin D.count) : Set B.sphereCapCarrier.Carrier :=
  (B.sphereCapComponents D).piece j ∩ B.sphereCapRelativeCapping.capInteriorImageᶜ

def puncturedFactorForward (j : Fin D.count) (x : D.piece j) :
    B.sphereCapPuncturedFactor D j :=
  ⟨B.sphereCapCore x.val,
    (B.sphereCapComponents_core_mem D j x.val).mpr x.property,
    B.sphereCapRelativeCapping.core_range_eq_capInteriorImage_compl.subset ⟨x.val, rfl⟩⟩

def puncturedFactorInverse (j : Fin D.count)
    (x : B.sphereCapPuncturedFactor D j) : D.piece j := by
  let e := B.sphereCapRelativeCapping.corePunctureHomeomorph
  let y := e.symm ⟨x.val, x.property.2⟩
  have hy : B.sphereCapCore y = x.val := congrArg Subtype.val (e.apply_symm_apply _)
  exact ⟨y, (B.sphereCapComponents_core_mem D j y).mp (hy.symm ▸ x.property.1)⟩

private theorem puncturedFactorInverse_square (j : Fin D.count)
    (x : B.sphereCapPuncturedFactor D j) :
    B.sphereCapCore (B.puncturedFactorInverse D j x).val = x.val := by
  exact congrArg Subtype.val
    (B.sphereCapRelativeCapping.corePunctureHomeomorph.apply_symm_apply
      ⟨x.val, x.property.2⟩)

def sphereCapPuncturedFactorHomeomorph (j : Fin D.count) :
    D.piece j ≃ₜ B.sphereCapPuncturedFactor D j where
  toFun := B.puncturedFactorForward D j
  invFun := B.puncturedFactorInverse D j
  left_inv x := by
    apply Subtype.ext
    apply B.sphereCapCore_injective
    exact B.puncturedFactorInverse_square D j (B.puncturedFactorForward D j x)
  right_inv x := by
    apply Subtype.ext
    exact B.puncturedFactorInverse_square D j x
  continuous_toFun :=
    (B.sphereCapCore.continuous.comp continuous_subtype_val).subtype_mk
      (fun x => (B.puncturedFactorForward D j x).property)
  continuous_invFun := by
    let e := B.sphereCapRelativeCapping.corePunctureHomeomorph
    have hc : Continuous (fun x : B.sphereCapPuncturedFactor D j =>
        (⟨x.val, x.property.2⟩ : ↥(B.sphereCapRelativeCapping.capInteriorImageᶜ))) :=
      continuous_subtype_val.subtype_mk (fun x => x.property.2)
    exact (e.symm.continuous.comp hc).subtype_mk
      (fun x => (B.puncturedFactorInverse D j x).property)

theorem sphereCapPuncturedFactorHomeomorph_apply (j : Fin D.count) (x : D.piece j) :
    (B.sphereCapPuncturedFactorHomeomorph D j x).val = B.sphereCapCore x.val := rfl

theorem sphereCapPuncturedFactorHomeomorph_symm_apply (j : Fin D.count)
    (x : B.sphereCapPuncturedFactor D j) :
    B.sphereCapCore ((B.sphereCapPuncturedFactorHomeomorph D j).symm x).val = x.val :=
  B.puncturedFactorInverse_square D j x

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.MixedBoundaryCertificate

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

section

variable {W : CompactCarrier.{u}} (c : SphereCutSignedCollars W)
  (hs : ∀ j, (c j).source = sphereSignedCollarSource)
  (hd : Pairwise fun i j => Disjoint (c i).target (c j).target)
  (A : Bool → Set W.Carrier)
  (hconnected : ∀ b, IsConnected (A b)) (hopen : ∀ b, IsOpen (A b))
  (hdisjoint : Disjoint (A false) (A true))
  (hcover : (sphereCutAmbientZero c)ᶜ = A false ∪ A true)
  (hgerm : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ ∀ b z s, 0 < s → s < η →
    c 0 (z, sphereCutSign b s) ∈ A b)

local notation "D" => sphereCutComponents c hs hd A hconnected hopen hdisjoint hcover hgerm

def sphereCutPieceFactorMap (i : Fin 2) (x : (D).piece i) : W.Carrier :=
  sphereCutFold c x.val

def sphereCutPieceFactorZero (i : Fin 2) (z : ClosureSphere.{u}) : (D).piece i :=
  ⟨sphereCutZero c 0 (sphereCutBoundarySide i) z,
    (sphereCutComponents_zero_mem c hs hd A hconnected hopen hdisjoint hcover hgerm
      i (sphereCutBoundarySide i) z).mpr rfl⟩

theorem sphereCutPieceFactorMap_continuous (i : Fin 2) :
    Continuous (sphereCutPieceFactorMap c hs hd A hconnected hopen hdisjoint hcover hgerm i) :=
  (sphereCutFold_continuous c).comp continuous_subtype_val

private theorem factor_zero_not_mem (i : Fin 2) (z : ClosureSphere.{u}) :
    sphereCutZero c 0 (!(sphereCutBoundarySide i)) z ∉ (D).piece i := by
  rw [sphereCutComponents_zero_mem]
  simp only [Bool.not_eq_self, not_false_eq_true]

theorem sphereCutPieceFactorMap_injective (i : Fin 2) :
    Injective (sphereCutPieceFactorMap c hs hd A hconnected hopen hdisjoint hcover hgerm i) := by
  intro x y he
  have hx := x.property
  have hy := y.property
  rcases (sphereCutFold_fibre_relation c hs hd x.val y.val).mp he with hxy | ⟨z, h | h⟩
  · exact Subtype.ext hxy
  · rw [h.1] at hx
    rw [h.2] at hy
    fin_cases i
    · exact (factor_zero_not_mem c hs hd A hconnected hopen hdisjoint hcover hgerm 0 z hy).elim
    · exact (factor_zero_not_mem c hs hd A hconnected hopen hdisjoint hcover hgerm 1 z hx).elim
  · rw [h.1] at hx
    rw [h.2] at hy
    fin_cases i
    · exact (factor_zero_not_mem c hs hd A hconnected hopen hdisjoint hcover hgerm 0 z hx).elim
    · exact (factor_zero_not_mem c hs hd A hconnected hopen hdisjoint hcover hgerm 1 z hy).elim

section PieceCross

variable {c hs hd A hconnected hopen hdisjoint hcover hgerm}

theorem sphereCutPieceFactorMap_cross {x : (D).piece (0 : Fin 2)} {y : (D).piece (1 : Fin 2)} :
    sphereCutPieceFactorMap c hs hd A hconnected hopen hdisjoint hcover hgerm 0 x =
      sphereCutPieceFactorMap c hs hd A hconnected hopen hdisjoint hcover hgerm 1 y ↔
    ∃ z, x = sphereCutPieceFactorZero c hs hd A hconnected hopen hdisjoint hcover hgerm 0 z ∧
      y = sphereCutPieceFactorZero c hs hd A hconnected hopen hdisjoint hcover hgerm 1 z := by
  constructor
  · intro he
    have hx := x.property
    have hy := y.property
    rcases (sphereCutFold_fibre_relation c hs hd x.val y.val).mp he with hxy | ⟨z, h | h⟩
    · exact (disjoint_left.mp ((D).disjoint (by decide : (0 : Fin 2) ≠ 1))
        hx (hxy.symm ▸ hy)).elim
    · exact ⟨z, Subtype.ext h.1, Subtype.ext h.2⟩
    · rw [h.1] at hx
      exact (factor_zero_not_mem c hs hd A hconnected hopen hdisjoint hcover hgerm 0 z hx).elim
  · rintro ⟨z, rfl, rfl⟩
    change sphereCutFold c (sphereCutZero c 0 false z) =
      sphereCutFold c (sphereCutZero c 0 true z)
    rw [sphereCutZero_fold, sphereCutZero_fold]

end PieceCross

theorem sphereCutPieceFactorMap_covers (y : W.Carrier) :
    (∃ x : (D).piece (0 : Fin 2),
      sphereCutPieceFactorMap c hs hd A hconnected hopen hdisjoint hcover hgerm 0 x = y) ∨
    ∃ x : (D).piece (1 : Fin 2),
      sphereCutPieceFactorMap c hs hd A hconnected hopen hdisjoint hcover hgerm 1 x = y := by
  obtain ⟨x, hx⟩ := sphereCut_projection_surjective c y
  have hm : x ∈ ⋃ i, ((D).piece i : Set (sphereCutCarrier c hs hd).Carrier) :=
    (D).covers.symm ▸ mem_univ x
  obtain ⟨i, hi⟩ := mem_iUnion.mp hm
  fin_cases i
  · exact Or.inl ⟨⟨x, hi⟩, hx⟩
  · exact Or.inr ⟨⟨x, hi⟩, hx⟩

variable (B : MixedBoundaryCertificate (sphereCutCarrier c hs hd))

def sphereCutPuncturedFactorMap (i : Fin 2)
    (x : B.sphereCapPuncturedFactor (D) i) : W.Carrier :=
  sphereCutPieceFactorMap c hs hd A hconnected hopen hdisjoint hcover hgerm i
    ((B.sphereCapPuncturedFactorHomeomorph (D) i).symm x)

def sphereCutPuncturedFactorHalf (i : Fin 2) (p : sphereHalfCollarSource) :
    B.sphereCapPuncturedFactor (D) i :=
  B.sphereCapPuncturedFactorHomeomorph (D) i
    ⟨sphereCutFullCollar c hs hd 0 (sphereCutBoundarySide i) p.val,
      sphereCutComponents_fullCollar_owned c hs hd A hconnected hopen hdisjoint hcover hgerm i
        ((sphereCutFullCollar c hs hd 0 (sphereCutBoundarySide i)).map_source
          ((sphereCutFullCollar_source c hs hd 0 (sphereCutBoundarySide i)).symm ▸ p.property))⟩

theorem sphereCutPuncturedFactorHalf_map (i : Fin 2) (p : sphereHalfCollarSource) :
    sphereCutPuncturedFactorMap c hs hd A hconnected hopen hdisjoint hcover hgerm B i
      (sphereCutPuncturedFactorHalf c hs hd A hconnected hopen hdisjoint hcover hgerm B i p) =
      c 0 (sphereCutHalfSigned (sphereCutBoundarySide i) p.val) := by
  unfold sphereCutPuncturedFactorMap sphereCutPuncturedFactorHalf sphereCutPieceFactorMap
  rw [Homeomorph.symm_apply_apply]
  exact sphereCutFullCollar_fold c hs hd 0 (sphereCutBoundarySide i) p.val p.property

theorem factor_positive_half_mem (p : ClosureSphere.{u} × ℝ)
    (hp : p ∈ sphereSignedCollarSource) (h : 0 ≤ p.2) :
    (p.1, halfSpaceOneLift p.2) ∈ sphereHalfCollarSource := by
  change max p.2 0 < 1
  exact max_lt hp.2.2 (lt_of_le_of_lt h hp.2.2)

theorem factor_negative_half_mem (p : ClosureSphere.{u} × ℝ)
    (hp : p ∈ sphereSignedCollarSource) (h : p.2 < 0) :
    (p.1, halfSpaceOneLift (-p.2)) ∈ sphereHalfCollarSource := by
  change max (-p.2) 0 < 1
  rw [max_eq_left (neg_nonneg.mpr (le_of_lt h))]
  linarith only [hp.2.1]

def sphereCutPuncturedFactorCollar (p : ClosureSphere.{u} × ℝ) : W.Carrier := by
  classical
  exact if hp : p ∈ sphereSignedCollarSource then
    if h : p.2 < 0 then
      sphereCutPuncturedFactorMap c hs hd A hconnected hopen hdisjoint hcover hgerm B 1
        (sphereCutPuncturedFactorHalf c hs hd A hconnected hopen hdisjoint hcover hgerm B 1
          ⟨(p.1, halfSpaceOneLift (-p.2)), factor_negative_half_mem p hp h⟩)
    else
      sphereCutPuncturedFactorMap c hs hd A hconnected hopen hdisjoint hcover hgerm B 0
        (sphereCutPuncturedFactorHalf c hs hd A hconnected hopen hdisjoint hcover hgerm B 0
          ⟨(p.1, halfSpaceOneLift p.2), factor_positive_half_mem p hp (le_of_not_gt h)⟩)
  else c 0 p

theorem sphereCutPuncturedFactorCollar_eq (p : ClosureSphere.{u} × ℝ) :
    sphereCutPuncturedFactorCollar c hs hd A hconnected hopen hdisjoint hcover hgerm B p =
      c 0 p := by
  unfold sphereCutPuncturedFactorCollar
  split_ifs with hp h
  · rw [sphereCutPuncturedFactorHalf_map]
    congr 1
    apply Prod.ext
    · rfl
    · change -max (-p.2) 0 = p.2
      rw [max_eq_left (neg_nonneg.mpr (le_of_lt h)), neg_neg]
  · rw [sphereCutPuncturedFactorHalf_map]
    congr 1
    apply Prod.ext
    · rfl
    · exact max_eq_left (le_of_not_gt h)
  · rfl

theorem sphereCutPuncturedFactorCollar_local (p : ClosureSphere.{u} × ℝ)
    (hp : p ∈ sphereSignedCollarSource) :
    IsLocalDiffeomorphAt sphereSignedCollarModel W.model ∞
      (sphereCutPuncturedFactorCollar c hs hd A hconnected hopen hdisjoint hcover hgerm B) p := by
  have he : sphereCutPuncturedFactorCollar c hs hd A hconnected hopen hdisjoint hcover hgerm B =
      c 0 := funext (sphereCutPuncturedFactorCollar_eq c hs hd A hconnected hopen hdisjoint
        hcover hgerm B)
  rw [he]
  exact (c 0).isLocalDiffeomorphAt _ _ _ ((hs 0).symm ▸ hp)

end
end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

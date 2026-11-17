module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import DifferentialGeometry.Topology.FundamentalGroup.MarkedFundamentalGroup
public import DifferentialGeometry.Topology.FundamentalGroup.TorusHomeomorphMatrix
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder
public import DifferentialGeometry.Geometry.Torus.DehnFilling
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

theorem torusMapMatrix_mulVec (f : C(Torus, Torus)) (g : FundamentalGroup Torus torusBase) :
    (torusMapMatrix f).mulVec (Multiplicative.toAdd (torusCoordinates g)) =
      Multiplicative.toAdd (torusCoordinates (torusAut f g)) := by
  rw [torusMapMatrix, LinearMap.toMatrix'_mulVec]
  simp [coordinateLinear]

theorem torusMatrix_well_defined (φ : Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus)
    (γ : Path torusBase (φ torusBase)) :
    torusMatrix φ = LinearMap.toMatrix'
      (coordinateLinear (DifferentialGeometry.Topology.markedMap ⟨φ, φ.continuous⟩ torusBase γ)) := by
  rw [torusMatrix, torusMapMatrix, torusAut_eq _ γ]

theorem torusMatrix_det (φ : Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus) :
    (torusMatrix φ).det = 1 ∨ (torusMatrix φ).det = -1 :=
  Int.isUnit_iff.mp (Matrix.isUnits_det_units (torusUnit φ))

def slopeDet (v w : ℤ × ℤ) : ℤ := v.1 * w.2 - v.2 * w.1

theorem smulVec_eq_mulVec (A : Matrix (Fin 2) (Fin 2) ℤ) (v : ℤ × ℤ) :
    smulVec A v = LinearEquiv.finTwoArrow ℤ ℤ (A.mulVec ![v.1, v.2]) := by
  simp [smulVec]

theorem slopeDet_smulVec (A : Matrix (Fin 2) (Fin 2) ℤ) (v w : ℤ × ℤ) :
    slopeDet (smulVec A v) (smulVec A w) = A.det * slopeDet v w := by
  rw [Matrix.det_fin_two]
  simp only [slopeDet, smulVec]
  ring

theorem eq_or_eq_neg_of_slopeDet_eq_zero {v w : ℤ × ℤ} (hv : IsPrimitive v) (hw : IsPrimitive w)
    (h : slopeDet v w = 0) : w = v ∨ w = -v := by
  rw [IsPrimitive, ← Int.isCoprime_iff_gcd_eq_one] at hv hw
  obtain ⟨u, u', hu⟩ := hv
  obtain ⟨x, x', hx⟩ := hw
  simp only [slopeDet] at h
  have h1 : w.1 = (u * w.1 + u' * w.2) * v.1 := by linear_combination (-u') * h + (-w.1) * hu
  have h2 : w.2 = (u * w.1 + u' * w.2) * v.2 := by linear_combination u * h + (-w.2) * hu
  have h3 : (u * w.1 + u' * w.2) * (x * v.1 + x' * v.2) = 1 := by
    linear_combination (-x) * h1 - x' * h2 + hx
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h3 with hk | hk
  · exact Or.inl (Prod.ext (by linear_combination h1 + v.1 * hk)
      (by linear_combination h2 + v.2 * hk))
  · exact Or.inr (Prod.ext (by simp only [Prod.fst_neg]; linear_combination h1 + v.1 * hk)
      (by simp only [Prod.snd_neg]; linear_combination h2 + v.2 * hk))

namespace PrimitiveSlope

private theorem slopeDet_neg_left (v w : ℤ × ℤ) : slopeDet (-v) w = -slopeDet v w := by
  simp only [slopeDet, Prod.fst_neg, Prod.snd_neg]; ring

private theorem slopeDet_neg_right (v w : ℤ × ℤ) : slopeDet v (-w) = -slopeDet v w := by
  simp only [slopeDet, Prod.fst_neg, Prod.snd_neg]; ring

def delta (a b : PrimitiveSlope) : ℕ :=
  Quotient.lift₂ (s₁ := slopeSetoid) (s₂ := slopeSetoid)
    (fun v w => (slopeDet v.1 w.1).natAbs) (by
      rintro v w v' w' (h | h) (h' | h') <;>
        simp only [h, h', slopeDet_neg_left, slopeDet_neg_right, Int.natAbs_neg]) a b

theorem delta_mk {v w : ℤ × ℤ} (hv : IsPrimitive v) (hw : IsPrimitive w) :
    delta (mk v hv) (mk w hw) = (slopeDet v w).natAbs :=
  rfl

theorem delta_comm (a b : PrimitiveSlope) : delta a b = delta b a := by
  induction a using ind with | h v hv => ?_
  induction b using ind with | h w hw => ?_
  rw [delta_mk, delta_mk, ← Int.natAbs_neg]
  exact congrArg _ (by simp only [slopeDet]; ring)

theorem delta_eq_zero_iff (a b : PrimitiveSlope) : delta a b = 0 ↔ a = b := by
  induction a using ind with | h v hv => ?_
  induction b using ind with | h w hw => ?_
  rw [delta_mk, Int.natAbs_eq_zero, mk_eq_mk_iff]
  refine ⟨eq_or_eq_neg_of_slopeDet_eq_zero hv hw, ?_⟩
  rintro (rfl | rfl) <;> simp only [slopeDet, Prod.fst_neg, Prod.snd_neg] <;> ring

theorem delta_self (a : PrimitiveSlope) : delta a a = 0 :=
  (delta_eq_zero_iff a a).2 rfl

theorem smul_mk (A : GL (Fin 2) ℤ) {v : ℤ × ℤ} (hv : IsPrimitive v) :
    A • mk v hv = mk (smulVec A v) (isPrimitive_smulVec (Matrix.isUnits_det_units A) hv) :=
  rfl

theorem delta_smul (A : GL (Fin 2) ℤ) (a b : PrimitiveSlope) :
    delta (A • a) (A • b) = delta a b := by
  induction a using ind with | h v hv => ?_
  induction b using ind with | h w hw => ?_
  rw [smul_mk, smul_mk, delta_mk, delta_mk, slopeDet_smulVec, Int.natAbs_mul,
    Int.isUnit_iff_natAbs_eq.mp (Matrix.isUnits_det_units A), one_mul]

def unitOfDet (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = 1 ∨ A.det = -1) : GL (Fin 2) ℤ :=
  Matrix.nonsingInvUnit A (Int.isUnit_iff.mpr hA)

theorem val_unitOfDet (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = 1 ∨ A.det = -1) :
    (unitOfDet A hA : Matrix (Fin 2) (Fin 2) ℤ) = A :=
  rfl

end PrimitiveSlope

theorem primitiveFillingCorrection_square
    (φ φ' ψ : Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus) (t : Torus) :
    φ' (primitiveFillingCorrection φ φ' ψ t) = ψ (φ t) :=
  φ'.apply_symm_apply (ψ (φ t))

end DifferentialGeometry.Topology.ThreeManifold.Seifert


namespace DifferentialGeometry.Topology

open CategoryTheory
open DifferentialGeometry.Topology.ThreeManifold.Seifert

private theorem fundamentalGroup_map_mulEquivOfPath {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) {x y : X} (γ : Path x y)
    (g : FundamentalGroup X x) :
    FundamentalGroup.map f y (FundamentalGroup.fundamentalGroupMulEquivOfPath γ g) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (γ.map f.continuous)
        (FundamentalGroup.map f x g) := by
  have h : (FundamentalGroupoid.map f).mapIso ((Groupoid.isoEquivHom _ _).symm ⟦γ⟧) =
      (Groupoid.isoEquivHom _ _).symm ⟦γ.map f.continuous⟧ := Iso.ext rfl
  change (FundamentalGroupoid.map f).map (Iso.conj _ g) =
    Iso.conj _ ((FundamentalGroupoid.map f).map g)
  rw [Functor.map_conj, h]
  rfl

private theorem injective_fundamentalGroup_map_iff_of_path {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) {x y : X} (γ : Path x y) :
    Function.Injective (FundamentalGroup.map f x) ↔
      Function.Injective (FundamentalGroup.map f y) := by
  have hc : ⇑(FundamentalGroup.map f y) ∘
      ⇑(FundamentalGroup.fundamentalGroupMulEquivOfPath γ) =
      ⇑(FundamentalGroup.fundamentalGroupMulEquivOfPath (γ.map f.continuous)) ∘
        ⇑(FundamentalGroup.map f x) :=
    funext (fundamentalGroup_map_mulEquivOfPath f γ)
  constructor
  · intro hx
    have h : Function.Injective (⇑(FundamentalGroup.map f y) ∘
        ⇑(FundamentalGroup.fundamentalGroupMulEquivOfPath γ)) := by
      rw [hc]
      exact (MulEquiv.injective _).comp hx
    exact h.of_comp_right (MulEquiv.surjective _)
  · intro hy
    have h : Function.Injective (⇑(FundamentalGroup.fundamentalGroupMulEquivOfPath
        (γ.map f.continuous)) ∘ ⇑(FundamentalGroup.map f x)) := by
      rw [← hc]
      exact hy.comp (MulEquiv.injective _)
    exact h.of_comp

private theorem injective_fundamentalGroup_map_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [PathConnectedSpace X] (f : C(X, Y)) (x y : X) :
    Function.Injective (FundamentalGroup.map f x) ↔
      Function.Injective (FundamentalGroup.map f y) :=
  injective_fundamentalGroup_map_iff_of_path f (PathConnectedSpace.somePath x y)

theorem torusAut_eq_of_torusMapMatrix_eq {f g : C(Torus, Torus)}
    (h : torusMapMatrix f = torusMapMatrix g) : torusAut f = torusAut g := by
  refine MonoidHom.ext fun a => torusCoordinates.injective (Multiplicative.toAdd.injective ?_)
  rw [← torusMapMatrix_mulVec, ← torusMapMatrix_mulVec, h]

theorem injective_torusAut_of_det_ne_zero {f : C(Torus, Torus)}
    (h : (torusMapMatrix f).det ≠ 0) : Function.Injective (torusAut f) := by
  have hmul (g : FundamentalGroup Torus torusBase) :
      (torusMapMatrix f).mulVec (Multiplicative.toAdd (torusCoordinates g)) =
        Multiplicative.toAdd (torusCoordinates (torusAut f g)) := by
    rw [torusMapMatrix, LinearMap.toMatrix'_mulVec]
    simp [coordinateLinear]
  intro a b hab
  refine torusCoordinates.injective (Multiplicative.toAdd.injective
    (Matrix.mulVec_injective_of_det_ne_zero h ?_))
  rw [hmul, hmul, hab]

theorem injective_map_of_det_ne_zero {f : C(Torus, Torus)}
    (h : (torusMapMatrix f).det ≠ 0) (x : Torus) :
    Function.Injective (FundamentalGroup.map f x) := by
  rw [← injective_fundamentalGroup_map_iff f torusBase x,
    ← DifferentialGeometry.Topology.markedMap_injective_iff f torusBase
      (PathConnectedSpace.somePath _ _)]
  exact injective_torusAut_of_det_ne_zero h

end DifferentialGeometry.Topology

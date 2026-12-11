module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import DifferentialGeometry.Topology.FundamentalGroup.MarkedFundamentalGroup
public import DifferentialGeometry.Topology.FundamentalGroup.Basic
public import DifferentialGeometry.Topology.FundamentalGroup.TorusHomeomorphMatrix
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.DehnFilling
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

public section

set_option autoImplicit false

noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.FundamentalGroup

theorem torusMapMatrix_mulVec (f : C(Torus, Torus)) (g : FundamentalGroup Torus ThreeManifold.GraphManifold.Seifert.DehnFilling.torusBase) :
    (ThreeManifold.GraphManifold.Seifert.DehnFilling.torusMapMatrix f).mulVec (Multiplicative.toAdd (ThreeManifold.GraphManifold.Seifert.DehnFilling.torusCoordinates g)) =
      Multiplicative.toAdd (ThreeManifold.GraphManifold.Seifert.DehnFilling.torusCoordinates (ThreeManifold.GraphManifold.Seifert.DehnFilling.torusAut f g)) := by
  rw [ThreeManifold.GraphManifold.Seifert.DehnFilling.torusMapMatrix, LinearMap.toMatrix'_mulVec]
  simp [ThreeManifold.GraphManifold.Seifert.DehnFilling.coordinateLinear]

theorem torusMatrix_well_defined (φ : Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus)
    (γ : Path ThreeManifold.GraphManifold.Seifert.DehnFilling.torusBase (φ ThreeManifold.GraphManifold.Seifert.DehnFilling.torusBase)) :
    ThreeManifold.GraphManifold.Seifert.DehnFilling.torusMatrix φ = LinearMap.toMatrix'
      (ThreeManifold.GraphManifold.Seifert.DehnFilling.coordinateLinear (DifferentialGeometry.Topology.markedMap ⟨φ, φ.continuous⟩ ThreeManifold.GraphManifold.Seifert.DehnFilling.torusBase γ)) := by
  rw [ThreeManifold.GraphManifold.Seifert.DehnFilling.torusMatrix, ThreeManifold.GraphManifold.Seifert.DehnFilling.torusMapMatrix, ThreeManifold.GraphManifold.Seifert.DehnFilling.torusAut_eq _ γ]

theorem torusMatrix_det (φ : Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus) :
    (ThreeManifold.GraphManifold.Seifert.DehnFilling.torusMatrix φ).det = 1 ∨ (ThreeManifold.GraphManifold.Seifert.DehnFilling.torusMatrix φ).det = -1 :=
  Int.isUnit_iff.mp (Matrix.isUnits_det_units (ThreeManifold.GraphManifold.Seifert.torusUnit φ))

@[expose] def slopeDet (v w : ℤ × ℤ) : ℤ := v.1 * w.2 - v.2 * w.1

theorem smulVec_eq_mulVec (A : Matrix (Fin 2) (Fin 2) ℤ) (v : ℤ × ℤ) :
    ThreeManifold.GraphManifold.Seifert.DehnFilling.smulVec A v = LinearEquiv.finTwoArrow ℤ ℤ (A.mulVec ![v.1, v.2]) := by
  simp [ThreeManifold.GraphManifold.Seifert.DehnFilling.smulVec]

private theorem slopeDet_smulVec (A : Matrix (Fin 2) (Fin 2) ℤ) (v w : ℤ × ℤ) :
    slopeDet (ThreeManifold.GraphManifold.Seifert.DehnFilling.smulVec A v) (ThreeManifold.GraphManifold.Seifert.DehnFilling.smulVec A w) = A.det * slopeDet v w := by
  rw [Matrix.det_fin_two]
  simp only [slopeDet, ThreeManifold.GraphManifold.Seifert.DehnFilling.smulVec]
  ring

private theorem eq_or_eq_neg_of_slopeDet_eq_zero {v w : ℤ × ℤ} (hv : ThreeManifold.GraphManifold.Seifert.DehnFilling.IsPrimitive v) (hw : ThreeManifold.GraphManifold.Seifert.DehnFilling.IsPrimitive w)
    (h : slopeDet v w = 0) : w = v ∨ w = -v := by
  rw [ThreeManifold.GraphManifold.Seifert.DehnFilling.IsPrimitive, ← Int.isCoprime_iff_gcd_eq_one] at hv hw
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

private theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.slopeDet_neg_left (v w : ℤ × ℤ) : slopeDet (-v) w = -slopeDet v w := by
  simp only [slopeDet, Prod.fst_neg, Prod.snd_neg]; ring

private theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.slopeDet_neg_right (v w : ℤ × ℤ) : slopeDet v (-w) = -slopeDet v w := by
  simp only [slopeDet, Prod.fst_neg, Prod.snd_neg]; ring

@[expose] def _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.delta (a b : ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope) : ℕ :=
  Quotient.lift₂ (s₁ := ThreeManifold.GraphManifold.Seifert.DehnFilling.slopeSetoid) (s₂ := ThreeManifold.GraphManifold.Seifert.DehnFilling.slopeSetoid)
    (fun v w => (slopeDet v.1 w.1).natAbs) (by
      rintro v w v' w' (h | h) (h' | h') <;>
        simp only [h, h', ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.slopeDet_neg_left, ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.slopeDet_neg_right, Int.natAbs_neg]) a b

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.delta_mk {v w : ℤ × ℤ} (hv : ThreeManifold.GraphManifold.Seifert.DehnFilling.IsPrimitive v) (hw : ThreeManifold.GraphManifold.Seifert.DehnFilling.IsPrimitive w) :
    ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.delta (ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.mk v hv) (ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.mk w hw) = (slopeDet v w).natAbs :=
  rfl

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.delta_comm (a b : ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope) : ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.delta a b = ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.delta b a := by
  induction a using ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.ind with | h v hv => ?_
  induction b using ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.ind with | h w hw => ?_
  rw [ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.delta_mk, ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.delta_mk, ← Int.natAbs_neg]
  exact congrArg _ (by simp only [slopeDet]; ring)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.delta_eq_zero_iff (a b : ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope) : ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.delta a b = 0 ↔ a = b := by
  induction a using ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.ind with | h v hv => ?_
  induction b using ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.ind with | h w hw => ?_
  rw [ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.delta_mk, Int.natAbs_eq_zero, ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.mk_eq_mk_iff]
  refine ⟨eq_or_eq_neg_of_slopeDet_eq_zero hv hw, ?_⟩
  rintro (rfl | rfl) <;> simp only [slopeDet, Prod.fst_neg, Prod.snd_neg] <;> ring

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.delta_self (a : ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope) : ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.delta a a = 0 :=
  (ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.delta_eq_zero_iff a a).2 rfl

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.smul_mk (A : GL (Fin 2) ℤ) {v : ℤ × ℤ} (hv : ThreeManifold.GraphManifold.Seifert.DehnFilling.IsPrimitive v) :
    A • ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.mk v hv = ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.mk (ThreeManifold.GraphManifold.Seifert.DehnFilling.smulVec A v) (ThreeManifold.GraphManifold.Seifert.isPrimitive_smulVec (Matrix.isUnits_det_units A) hv) :=
  rfl

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.delta_smul (A : GL (Fin 2) ℤ) (a b : ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope) :
    ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.delta (A • a) (A • b) = ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.delta a b := by
  induction a using ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.ind with | h v hv => ?_
  induction b using ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.ind with | h w hw => ?_
  rw [ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.smul_mk, ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.smul_mk, ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.delta_mk, ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.delta_mk, slopeDet_smulVec, Int.natAbs_mul,
    Int.isUnit_iff_natAbs_eq.mp (Matrix.isUnits_det_units A), one_mul]

@[expose] def _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.unitOfDet (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = 1 ∨ A.det = -1) : GL (Fin 2) ℤ :=
  Matrix.nonsingInvUnit A (Int.isUnit_iff.mpr hA)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.val_unitOfDet (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = 1 ∨ A.det = -1) :
    (ThreeManifold.GraphManifold.Seifert.DehnFilling.PrimitiveSlope.unitOfDet A hA : Matrix (Fin 2) (Fin 2) ℤ) = A :=
  rfl

end PrimitiveSlope

theorem primitiveFillingCorrection_square
    (φ φ' ψ : Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus) (t : Torus) :
    φ' (ThreeManifold.GraphManifold.Seifert.DehnFilling.primitiveFillingCorrection φ φ' ψ t) = ψ (φ t) :=
  φ'.apply_symm_apply (ψ (φ t))

end DifferentialGeometry.Topology.FundamentalGroup


namespace DifferentialGeometry.Topology

open CategoryTheory
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.DehnFilling

private theorem fundamentalGroup_map_mulEquivOfPath {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) {x y : X} (γ : Path x y)
    (g : FundamentalGroup X x) :
    FundamentalGroup.map f y (FundamentalGroup.fundamentalGroupMulEquivOfPath γ g) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (γ.map f.continuous)
        (FundamentalGroup.map f x g) := by
  have h : (FundamentalGroupoid.map f).mapIso ((Groupoid.isoEquivHom _ _).symm ⟦γ⟧) =
      (Groupoid.isoEquivHom _ _).symm ⟦γ.map f.continuous⟧ := Iso.ext rfl
  apply CategoryTheory.End.ext
  change (FundamentalGroupoid.map f).map (Iso.conj _ g).asHom =
    (Iso.conj _ ((FundamentalGroupoid.map f).mapEnd _ g)).asHom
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
  rw [← DifferentialGeometry.Topology.FundamentalGroup.torusMapMatrix_mulVec, ← DifferentialGeometry.Topology.FundamentalGroup.torusMapMatrix_mulVec, h]

private theorem injective_torusAut_of_det_ne_zero {f : C(Torus, Torus)}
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


namespace DifferentialGeometry.Topology.FundamentalGroup

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.DehnFilling
open Multiplicative

theorem toAdd_torusCoordinates (g : FundamentalGroup Torus torusBase) :
    toAdd (torusCoordinates g) =
      ![toAdd (fundamentalGroupCircleEquivInt (FundamentalGroup.map ContinuousMap.fst torusBase g)),
        toAdd (fundamentalGroupCircleEquivInt
          (FundamentalGroup.map ContinuousMap.snd torusBase g))] := by
  ext i
  fin_cases i <;> rfl

private theorem torusAut_eq_of_homotopy_aux {f g : C(Torus, Torus)} (F : f.Homotopy g) :
    torusAut f = torusAut g := by
  refine MonoidHom.ext fun p => ?_
  rw [torusAut_eq g ((PathConnectedSpace.somePath torusBase (f torusBase)).trans
    (F.evalAt torusBase))]
  change fundamentalGroupChangeBasepoint (PathConnectedSpace.somePath torusBase (f torusBase))
      (FundamentalGroup.map f torusBase p) =
    fundamentalGroupChangeBasepoint
      ((PathConnectedSpace.somePath torusBase (f torusBase)).trans (F.evalAt torusBase))
      (FundamentalGroup.map g torusBase p)
  have htrans : ∀ {X : Type} [TopologicalSpace X] {x y z : X}
      (γ : Path x y) (δ : Path y z) (g : FundamentalGroup X z),
      fundamentalGroupChangeBasepoint (γ.trans δ) g =
        fundamentalGroupChangeBasepoint γ (fundamentalGroupChangeBasepoint δ g) := by
    intro X _ x y z γ δ g
    have hq : ∀ {a b : X} (q : Path a b),
        (⟦q⟧ : Path.Homotopic.Quotient a b) = Path.Homotopic.Quotient.mk q := fun _ => rfl
    simp only [fundamentalGroupChangeBasepoint_apply, hq, ← Path.Homotopic.Quotient.mk_symm,
      Path.trans_symm]
    apply CategoryTheory.End.ext
    dsimp only [FundamentalGroup.fromPath, FundamentalGroup.fromArrow, FundamentalGroup.toPath,
      FundamentalGroup.toArrow]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  rw [htrans (X := Torus) (x := torusBase) (y := f torusBase) (z := g torusBase)
      (γ := PathConnectedSpace.somePath torusBase (f torusBase))
      (δ := F.evalAt torusBase) (g := FundamentalGroup.map g torusBase p)]
  rw [← DifferentialGeometry.Topology.homotopy_track f g F torusBase]
  rfl

theorem exists_toAdd_torusCoordinates (v : Fin 2 → ℤ) :
    ∃ g, toAdd (torusCoordinates g) = v :=
  ⟨torusCoordinates.symm (ofAdd v), by simp⟩

theorem torusMapMatrix_eq_of_homotopy {f g : C(Torus, Torus)} (H : f.Homotopy g) :
    torusMapMatrix f = torusMapMatrix g := by
  rw [torusMapMatrix, torusMapMatrix, torusAut_eq_of_homotopy_aux H]

private def mulRightMapAux (b : Torus) : C(Torus, Torus) := ⟨fun x => x * b, by fun_prop⟩

private def mulLeftMapAux (a : Torus) : C(Torus, Torus) := ⟨fun x => a * x, by fun_prop⟩

private def mulRightHomotopyAux (b : Torus) :
    (mulRightMapAux b).Homotopy (ContinuousMap.id Torus) where
  toFun p := p.2 * (PathConnectedSpace.somePath b 1) p.1
  continuous_toFun := by fun_prop
  map_zero_left x := by simp [mulRightMapAux]
  map_one_left x := by simp

private def mulLeftHomotopyAux (a : Torus) :
    (mulLeftMapAux a).Homotopy (ContinuousMap.id Torus) where
  toFun p := (PathConnectedSpace.somePath a 1) p.1 * p.2
  continuous_toFun := by fun_prop
  map_zero_left x := by simp [mulLeftMapAux]
  map_one_left x := by simp

private theorem fundamentalGroup_map_mul_aux (F G : C(Torus, Torus)) (y : Torus)
    (g : FundamentalGroup Torus y) :
    FundamentalGroup.map (F * G) y g =
      @id (FundamentalGroup Torus (F y * G y))
          (FundamentalGroup.map (mulRightMapAux (G y)) (F y) (FundamentalGroup.map F y g)) *
        @id (FundamentalGroup Torus (F y * G y))
          (FundamentalGroup.map (mulLeftMapAux (F y)) (G y) (FundamentalGroup.map G y g)) := by
  obtain ⟨g⟩ := g
  change Path.Homotopic.Quotient y y at g
  induction g using Path.Homotopic.Quotient.ind with
  | mk γ =>
    let γF := γ.map F.continuous
    let γG := γ.map G.continuous
    have h1 : (γF.prod γG).Homotopic (((Path.refl (F y)).trans γF).prod
        (γG.trans (Path.refl (G y)))) :=
      ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.reflTrans γF).symm
        (Path.Homotopy.transRefl γG).symm⟩
    have h2 := h1.map ⟨fun p : Torus × Torus => p.1 * p.2, continuous_mul⟩
    rw [← Path.trans_prod_eq_prod_trans, Path.map_trans] at h2
    apply CategoryTheory.End.ext
    change Path.Homotopic.Quotient.mk (γ.map (F * G).continuous) =
      Path.Homotopic.Quotient.mk ((γG.map (mulLeftMapAux (F y)).continuous).trans
        (γF.map (mulRightMapAux (G y)).continuous))
    exact Path.Homotopic.Quotient.eq.2 h2

private theorem torusAut_mul_apply (F G : C(Torus, Torus))
    (a : FundamentalGroup Torus torusBase) :
    torusAut (F * G) a = torusAut F a * torusAut G a := by
  let β := PathConnectedSpace.somePath torusBase ((F * G) torusBase)
  have hF : torusAut F = torusAut ((mulRightMapAux (G torusBase)).comp F) := by
    rw [ThreeManifold.GraphManifold.Seifert.torusAut_comp, torusAut_eq_of_homotopy_aux (mulRightHomotopyAux _), ThreeManifold.GraphManifold.Seifert.torusAut_id,
      MonoidHom.id_comp]
  have hG : torusAut G = torusAut ((mulLeftMapAux (F torusBase)).comp G) := by
    rw [ThreeManifold.GraphManifold.Seifert.torusAut_comp, torusAut_eq_of_homotopy_aux (mulLeftHomotopyAux _), ThreeManifold.GraphManifold.Seifert.torusAut_id,
      MonoidHom.id_comp]
  rw [hF, hG, torusAut_eq (F * G) β, torusAut_eq ((mulRightMapAux _).comp F) β,
    torusAut_eq ((mulLeftMapAux _).comp G) β]
  simp only [DifferentialGeometry.Topology.markedMap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    DifferentialGeometry.Topology.fundamentalGroup_map_comp]
  rw [fundamentalGroup_map_mul_aux, map_mul]
  rfl

theorem torusMapMatrix_mul (F G : C(Torus, Torus)) :
    torusMapMatrix (F * G) = torusMapMatrix F + torusMapMatrix G := by
  refine Matrix.ext_iff_mulVec.2 fun v => ?_
  obtain ⟨g, rfl⟩ := exists_toAdd_torusCoordinates v
  rw [Matrix.add_mulVec, torusMapMatrix_mulVec, torusMapMatrix_mulVec, torusMapMatrix_mulVec,
    torusAut_mul_apply, map_mul, toAdd_mul]

theorem torusMapMatrix_const (c : Torus) : torusMapMatrix (ContinuousMap.const Torus c) = 0 := by
  refine Matrix.ext_iff_mulVec.2 fun v => ?_
  obtain ⟨g, rfl⟩ := exists_toAdd_torusCoordinates v
  rw [torusMapMatrix_mulVec, Matrix.zero_mulVec,
    torusAut_eq _ (PathConnectedSpace.somePath torusBase c)]
  simp only [DifferentialGeometry.Topology.markedMap, MonoidHom.comp_apply, DifferentialGeometry.Topology.fundamentalGroup_map_const, map_one,
    toAdd_one]

theorem torusMapMatrix_one : torusMapMatrix (1 : C(Torus, Torus)) = 0 :=
  torusMapMatrix_const 1

theorem torusMapMatrix_inv (F : C(Torus, Torus)) :
    torusMapMatrix F⁻¹ = -torusMapMatrix F := by
  have h := torusMapMatrix_mul F F⁻¹
  rw [mul_inv_cancel, torusMapMatrix_one] at h
  rw [eq_neg_iff_add_eq_zero, add_comm, ← h]

theorem torusMapMatrix_zpow (F : C(Torus, Torus)) (n : ℤ) :
    torusMapMatrix (F ^ n) = n • torusMapMatrix F := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, torusMapMatrix_one, zero_smul]
  | succ n ih => rw [zpow_add_one, torusMapMatrix_mul, ih, add_smul, one_smul]
  | pred n ih => rw [zpow_sub_one, torusMapMatrix_mul, ih, torusMapMatrix_inv, sub_smul, one_smul,
      sub_eq_add_neg]

end DifferentialGeometry.Topology.FundamentalGroup

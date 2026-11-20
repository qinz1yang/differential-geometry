module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import DifferentialGeometry.Topology.FundamentalGroup.MarkedFundamentalGroup
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder
public import DifferentialGeometry.Topology.FundamentalGroup.CirclePowerDegree
public import DifferentialGeometry.Topology.FundamentalGroup.TorusHomeomorphMatrixCoherence
public import DifferentialGeometry.Topology.FundamentalGroup.TorusSlope
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.ContinuousMap.Algebra

@[expose] public section

noncomputable section
open Multiplicative
open DifferentialGeometry.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

abbrev torusBase : Torus := (1, 1)

def torusCoordinates : FundamentalGroup Torus torusBase ≃* Multiplicative (Fin 2 → ℤ) :=
  DifferentialGeometry.Topology.torusFundamentalGroup.trans ((MulEquiv.prodMultiplicative ℤ ℤ).symm.trans
    (AddEquiv.toMultiplicative (LinearEquiv.finTwoArrow ℤ ℤ).toAddEquiv.symm))

theorem torus_mul_comm (a b : FundamentalGroup Torus torusBase) : a * b = b * a :=
  torusCoordinates.injective (by rw [map_mul, map_mul, mul_comm])

theorem markedMap_torus_eq (f : C(Torus, Torus)) (γ γ' : Path torusBase (f torusBase)) :
    DifferentialGeometry.Topology.markedMap f torusBase γ = DifferentialGeometry.Topology.markedMap f torusBase γ' := by
  ext g
  simp only [DifferentialGeometry.Topology.markedMap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [fundamentalGroupChangeBasepoint_connector γ γ', MulAut.conj_apply, torus_mul_comm _ _,
    inv_mul_cancel_left]

private theorem markedMap_comp {X : Type*} [TopologicalSpace X] (f g : C(X, X)) (b : X)
    (γ : Path b (f b)) (δ : Path b (g b)) :
    DifferentialGeometry.Topology.markedMap (g.comp f) b (δ.trans (γ.map g.continuous)) =
      (DifferentialGeometry.Topology.markedMap g b δ).comp (DifferentialGeometry.Topology.markedMap f b γ) := by
  ext x
  simp only [DifferentialGeometry.Topology.markedMap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    fundamentalGroupChangeBasepoint_apply, FundamentalGroup.map_apply]
  induction x using Path.Homotopic.Quotient.ind with | _ p => ?_
  have hq : ∀ {x y : X} (q : Path x y),
      (⟦q⟧ : Path.Homotopic.Quotient x y) = Path.Homotopic.Quotient.mk q := fun _ => rfl
  simp only [hq, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_symm]
  simp only [Path.map_trans, Path.map_symm, Path.map_map, Path.trans_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]

private theorem markedMap_refl {X : Type*} [TopologicalSpace X] (b : X) :
    DifferentialGeometry.Topology.markedMap (ContinuousMap.id X) b (Path.refl b) = MonoidHom.id _ := by
  ext x
  induction x using Path.Homotopic.Quotient.ind with | _ p => ?_
  change Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.trans
      (Path.Homotopic.Quotient.mk (Path.refl b)) (Path.Homotopic.Quotient.mk (p.map continuous_id)))
      (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk (Path.refl b))) =
    Path.Homotopic.Quotient.mk p
  rw [← Path.Homotopic.Quotient.mk_symm, Path.refl_symm]
  simp only [Path.map_id, Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]
  exact Path.Homotopic.Quotient.trans_refl _

def torusAut (f : C(Torus, Torus)) :
    FundamentalGroup Torus torusBase →* FundamentalGroup Torus torusBase :=
  DifferentialGeometry.Topology.markedMap f torusBase (PathConnectedSpace.somePath _ _)

theorem torusAut_eq (f : C(Torus, Torus)) (γ : Path torusBase (f torusBase)) :
    torusAut f = DifferentialGeometry.Topology.markedMap f torusBase γ :=
  markedMap_torus_eq f _ γ

theorem torusAut_comp (f g : C(Torus, Torus)) :
    torusAut (g.comp f) = (torusAut g).comp (torusAut f) := by
  rw [torusAut_eq (g.comp f) ((PathConnectedSpace.somePath torusBase (g torusBase)).trans
    ((PathConnectedSpace.somePath torusBase (f torusBase)).map g.continuous))]
  exact markedMap_comp f g torusBase _ _

theorem torusAut_id : torusAut (ContinuousMap.id Torus) = MonoidHom.id _ := by
  rw [torusAut_eq _ (Path.refl torusBase)]
  exact markedMap_refl torusBase

def coordinateLinear (h : FundamentalGroup Torus torusBase →* FundamentalGroup Torus torusBase) :
    (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) :=
  (AddMonoidHom.toMultiplicative.symm
    ((torusCoordinates.toMonoidHom.comp h).comp torusCoordinates.symm.toMonoidHom)).toIntLinearMap

def torusMapMatrix (f : C(Torus, Torus)) : Matrix (Fin 2) (Fin 2) ℤ :=
  LinearMap.toMatrix' (coordinateLinear (torusAut f))

theorem torusMapMatrix_comp (f g : C(Torus, Torus)) :
    torusMapMatrix (g.comp f) = torusMapMatrix g * torusMapMatrix f := by
  rw [torusMapMatrix, torusMapMatrix, torusMapMatrix, ← LinearMap.toMatrix'_comp, torusAut_comp]
  exact congrArg _ (LinearMap.ext fun v => by simp [coordinateLinear])

theorem torusMapMatrix_id : torusMapMatrix (ContinuousMap.id Torus) = 1 := by
  rw [torusMapMatrix, torusAut_id, ← LinearMap.toMatrix'_id]
  exact congrArg _ (LinearMap.ext fun v => by simp [coordinateLinear])


end DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace DifferentialGeometry.Geometry.Torus

open Multiplicative
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.Seifert
open scoped Manifold ContDiff

theorem toAdd_torusCoordinates_eq (g : FundamentalGroup Torus torusBase) :
    toAdd (torusCoordinates g) =
      ![toAdd (DifferentialGeometry.Topology.torusFundamentalGroup g).1,
        toAdd (DifferentialGeometry.Topology.torusFundamentalGroup g).2] :=
  rfl

theorem torusAut_eq_mapOfEq (f : C(Torus, Torus)) (h : f torusBase = torusBase) :
    torusAut f = FundamentalGroup.mapOfEq f h := by
  rw [torusAut_eq f ((Path.refl torusBase).cast rfl h), markedMap_refl_cast_eq_mapOfEq]

theorem toAdd_torusCoordinates_slope (v : Fin 2 → ℤ) (a : FundamentalGroup Circle 1) :
    toAdd (torusCoordinates (FundamentalGroup.mapOfEq (Circle.slopeContinuousMap v)
      (Circle.slopeContinuousMap_one v) a)) = toAdd (fundamentalGroupCircleEquivInt a) • v := by
  rw [toAdd_torusCoordinates_eq, DifferentialGeometry.Topology.torusFundamentalGroup_map_slope]
  ext i
  fin_cases i <;> simp [mul_comm]

theorem torusMapMatrix_eq_torusHomeomorphMatrix (e : Torus ≃ₜ Torus) :
    torusMapMatrix (e : C(Torus, Torus)) = (DifferentialGeometry.Topology.torusHomeomorphMatrix e).val := by
  refine Matrix.ext_iff_mulVec.2 fun v => ?_
  obtain ⟨g, rfl⟩ : ∃ g, toAdd (torusCoordinates g) = v := ⟨torusCoordinates.symm (ofAdd v), by simp⟩
  rw [show (torusMapMatrix (e : C(Torus, Torus))).mulVec (toAdd (torusCoordinates g)) =
      toAdd (torusCoordinates (torusAut (e : C(Torus, Torus)) g)) by
    rw [torusMapMatrix, LinearMap.toMatrix'_mulVec]
    simp [coordinateLinear],
    torusAut_eq _ (PathConnectedSpace.somePath torusBase (e torusBase)),
    toAdd_torusCoordinates_eq, toAdd_torusCoordinates_eq,
    DifferentialGeometry.Topology.torusHomeomorphMatrix_mulVec]

end DifferentialGeometry.Geometry.Torus

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

def torusMatrix (φ : Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus) :
    Matrix (Fin 2) (Fin 2) ℤ :=
  torusMapMatrix ⟨φ, φ.continuous⟩

end DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace DifferentialGeometry.Geometry.Torus

open Multiplicative
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.Seifert
open scoped Manifold ContDiff

theorem torusMatrix_eq_torusHomeomorphMatrix (φ : Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus) :
    torusMatrix φ = (DifferentialGeometry.Topology.torusHomeomorphMatrix φ.toHomeomorph).val :=
  DifferentialGeometry.Geometry.Torus.torusMapMatrix_eq_torusHomeomorphMatrix φ.toHomeomorph

end DifferentialGeometry.Geometry.Torus

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

theorem torusMatrix_trans (φ ψ : Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus) :
    torusMatrix (φ.trans ψ) = torusMatrix ψ * torusMatrix φ :=
  torusMapMatrix_comp ⟨φ, φ.continuous⟩ ⟨ψ, ψ.continuous⟩

theorem torusMatrix_refl : torusMatrix (Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) Torus ∞) = 1 :=
  torusMapMatrix_id

def torusUnit (φ : Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus) : GL (Fin 2) ℤ :=
  ⟨torusMatrix φ, torusMatrix φ.symm,
    by rw [← torusMatrix_trans, Diffeomorph.symm_trans_self, torusMatrix_refl],
    by rw [← torusMatrix_trans, Diffeomorph.self_trans_symm, torusMatrix_refl]⟩

end DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace DifferentialGeometry.Geometry.Torus

open Multiplicative
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.Seifert
open scoped Manifold ContDiff

theorem torusUnit_eq_torusHomeomorphMatrix (φ : Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus) :
    torusUnit φ = DifferentialGeometry.Topology.torusHomeomorphMatrix φ.toHomeomorph :=
  Units.ext (torusMatrix_eq_torusHomeomorphMatrix φ)

end DifferentialGeometry.Geometry.Torus

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace ElementaryPresentation

theorem torusUnit_symm (φ : Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus) :
    torusUnit φ.symm = (torusUnit φ)⁻¹ :=
  Units.ext rfl

end ElementaryPresentation

def IsPrimitive (v : ℤ × ℤ) : Prop := Int.gcd v.1 v.2 = 1

theorem isPrimitive_one_left (q : ℤ) : IsPrimitive (1, q) := Int.gcd_one_left q

instance : DecidablePred IsPrimitive := fun v => inferInstanceAs (Decidable (Int.gcd v.1 v.2 = 1))

def slopeSetoid : Setoid {v : ℤ × ℤ // IsPrimitive v} where
  r v w := w.1 = v.1 ∨ w.1 = -v.1
  iseqv := ⟨fun _ => Or.inl rfl, by rintro v w (h | h) <;> simp [h], by
    rintro u v w (h | h) (h' | h') <;> simp [h, h']⟩

def PrimitiveSlope : Type := Quotient slopeSetoid

def smulVec (A : Matrix (Fin 2) (Fin 2) ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (A 0 0 * v.1 + A 0 1 * v.2, A 1 0 * v.1 + A 1 1 * v.2)

theorem isPrimitive_smulVec {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : IsUnit A.det) {v : ℤ × ℤ}
    (hv : IsPrimitive v) : IsPrimitive (smulVec A v) := by
  rw [IsPrimitive, ← Int.isCoprime_iff_gcd_eq_one] at hv ⊢
  obtain ⟨u, w, huw⟩ := hv
  have hd := Int.isUnit_mul_self hA
  refine ⟨A.det * (u * A 1 1 - w * A 1 0), A.det * (w * A 0 0 - u * A 0 1), ?_⟩
  rw [Matrix.det_fin_two] at hd ⊢
  simp only [smulVec]
  linear_combination (A 0 0 * A 1 1 - A 0 1 * A 1 0) ^ 2 * huw + hd

namespace PrimitiveSlope

def mk (v : ℤ × ℤ) (hv : IsPrimitive v) : PrimitiveSlope := Quotient.mk slopeSetoid ⟨v, hv⟩

theorem mk_eq_mk_iff {v w : ℤ × ℤ} (hv : IsPrimitive v) (hw : IsPrimitive w) :
    mk v hv = mk w hw ↔ w = v ∨ w = -v :=
  Quotient.eq (r := slopeSetoid)

@[elab_as_elim]
theorem ind {motive : PrimitiveSlope → Prop} (h : ∀ v hv, motive (mk v hv))
    (s : PrimitiveSlope) : motive s :=
  Quotient.ind (fun v => h v.1 v.2) s

def act (A : GL (Fin 2) ℤ) : PrimitiveSlope → PrimitiveSlope :=
  Quotient.map (sa := slopeSetoid) (sb := slopeSetoid)
    (fun v => ⟨smulVec A v.1, isPrimitive_smulVec (Matrix.isUnits_det_units A) v.2⟩) (by
      rintro v w (h | h)
      · exact Or.inl (by simp only [h])
      · refine Or.inr ?_
        simp only [h, smulVec, Prod.fst_neg, Prod.snd_neg, Prod.neg_mk]
        congr 1 <;> ring)

instance : MulAction (GL (Fin 2) ℤ) PrimitiveSlope where
  smul := act
  one_smul s := by
    induction s using ind with | h v hv => ?_
    exact (mk_eq_mk_iff _ hv).2 (Or.inl (by simp [smulVec]))
  mul_smul A B s := by
    induction s using ind with | h v hv => ?_
    refine (mk_eq_mk_iff _ _).2 (Or.inl ?_)
    simp only [smulVec, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    congr 1 <;> ring

end PrimitiveSlope

def meridianSlope : PrimitiveSlope := PrimitiveSlope.mk (1, 0) (by decide)

def primitiveFillingCorrection
    (φ φ' ψ : Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus) :
    Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus :=
  (φ.trans ψ).trans φ'.symm

private theorem primitiveFillingUnit_trans
    (φ ψ : Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus) :
    torusUnit (φ.trans ψ) = torusUnit ψ * torusUnit φ := by
  apply Units.ext
  exact torusMatrix_trans φ ψ

end DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace DifferentialGeometry.Geometry

open Multiplicative
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.Seifert
open scoped Manifold ContDiff

theorem primitiveFillingCorrection_preserves_meridian
    (φ φ' ψ : Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus)
    (α α' : PrimitiveSlope) (hφ : torusUnit φ • meridianSlope = α)
    (hφ' : torusUnit φ' • meridianSlope = α') (hψ : torusUnit ψ • α = α') :
    torusUnit (primitiveFillingCorrection φ φ' ψ) • meridianSlope = meridianSlope := by
  rw [primitiveFillingCorrection, primitiveFillingUnit_trans, primitiveFillingUnit_trans,
    ElementaryPresentation.torusUnit_symm, mul_smul, mul_smul, hφ, hψ, ← hφ']
  exact inv_smul_smul (torusUnit φ') meridianSlope

end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Topology

theorem circlePowerMap_eq_zpow (k : ℤ) : circlePowerMap k = ContinuousMap.id Circle ^ k := by
  ext z
  simp [circlePowerMap]

end DifferentialGeometry.Topology

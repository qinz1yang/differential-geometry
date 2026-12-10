module

public import DifferentialGeometry.Topology.FundamentalGroup.DehnFilling
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import DifferentialGeometry.Topology.FundamentalGroup.MarkedFundamentalGroup
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder
public import DifferentialGeometry.Topology.FundamentalGroup.CirclePowerDegree
public import DifferentialGeometry.Topology.FundamentalGroup.TorusHomeomorphMatrixCoherence
public import DifferentialGeometry.Topology.FundamentalGroup.TorusSlope
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.DehnFilling.Defs

@[expose] public section

noncomputable section
open Multiplicative
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

private theorem markedMap_comp {X : Type*} [TopologicalSpace X] (f g : C(X, X)) (b : X)
    (γ : Path b (f b)) (δ : Path b (g b)) :
    DifferentialGeometry.Topology.markedMap (g.comp f) b (δ.trans (γ.map g.continuous)) =
      (DifferentialGeometry.Topology.markedMap g b δ).comp (DifferentialGeometry.Topology.markedMap f b γ) := by
  ext x
  obtain ⟨x⟩ := x
  change Path.Homotopic.Quotient b b at x
  simp only [DifferentialGeometry.Topology.markedMap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    fundamentalGroupChangeBasepoint_apply, FundamentalGroup.map_apply_asHom]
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
  obtain ⟨x⟩ := x
  change Path.Homotopic.Quotient b b at x
  induction x using Path.Homotopic.Quotient.ind with | _ p => ?_
  change Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.trans
      (Path.Homotopic.Quotient.mk (Path.refl b)) (Path.Homotopic.Quotient.mk (p.map continuous_id)))
      (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk (Path.refl b))) =
    Path.Homotopic.Quotient.mk p
  rw [← Path.Homotopic.Quotient.mk_symm, Path.refl_symm]
  simp only [Path.map_id, Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]
  exact Path.Homotopic.Quotient.trans_refl _

theorem torusAut_comp (f g : C(Torus, Torus)) :
    DehnFilling.torusAut (g.comp f) = (DehnFilling.torusAut g).comp (DehnFilling.torusAut f) := by
  rw [DehnFilling.torusAut_eq (g.comp f) ((PathConnectedSpace.somePath DehnFilling.torusBase (g DehnFilling.torusBase)).trans
    ((PathConnectedSpace.somePath DehnFilling.torusBase (f DehnFilling.torusBase)).map g.continuous))]
  exact markedMap_comp f g DehnFilling.torusBase _ _

theorem torusAut_id : DehnFilling.torusAut (ContinuousMap.id Torus) = MonoidHom.id _ := by
  rw [DehnFilling.torusAut_eq _ (Path.refl DehnFilling.torusBase)]
  exact markedMap_refl DehnFilling.torusBase

theorem torusMapMatrix_comp (f g : C(Torus, Torus)) :
    DehnFilling.torusMapMatrix (g.comp f) = DehnFilling.torusMapMatrix g * DehnFilling.torusMapMatrix f := by
  rw [DehnFilling.torusMapMatrix, DehnFilling.torusMapMatrix, DehnFilling.torusMapMatrix, ← LinearMap.toMatrix'_comp, torusAut_comp]
  exact congrArg _ (LinearMap.ext fun v => by simp [DehnFilling.coordinateLinear])

theorem torusMapMatrix_id : DehnFilling.torusMapMatrix (ContinuousMap.id Torus) = 1 := by
  rw [DehnFilling.torusMapMatrix, torusAut_id, ← LinearMap.toMatrix'_id]
  exact congrArg _ (LinearMap.ext fun v => by simp [DehnFilling.coordinateLinear])


end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

open Multiplicative
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.DehnFilling
open scoped _root_.Manifold ContDiff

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

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

open Multiplicative
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.DehnFilling
open scoped _root_.Manifold ContDiff

theorem torusMatrix_eq_torusHomeomorphMatrix (φ : Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus) :
    torusMatrix φ = (DifferentialGeometry.Topology.torusHomeomorphMatrix φ.toHomeomorph).val :=
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.torusMapMatrix_eq_torusHomeomorphMatrix φ.toHomeomorph

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

theorem torusMatrix_trans (φ ψ : Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus) :
    DehnFilling.torusMatrix (φ.trans ψ) = DehnFilling.torusMatrix ψ * DehnFilling.torusMatrix φ :=
  torusMapMatrix_comp ⟨φ, φ.continuous⟩ ⟨ψ, ψ.continuous⟩

theorem torusMatrix_refl : DehnFilling.torusMatrix (Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) Torus ∞) = 1 :=
  torusMapMatrix_id

def torusUnit (φ : Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus) : GL (Fin 2) ℤ :=
  ⟨DehnFilling.torusMatrix φ, DehnFilling.torusMatrix φ.symm,
    by rw [← torusMatrix_trans, Diffeomorph.symm_trans_self, torusMatrix_refl],
    by rw [← torusMatrix_trans, Diffeomorph.self_trans_symm, torusMatrix_refl]⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

open Multiplicative
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.DehnFilling
open scoped _root_.Manifold ContDiff

theorem torusUnit_eq_torusHomeomorphMatrix (φ : Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus) :
    torusUnit φ = DifferentialGeometry.Topology.torusHomeomorphMatrix φ.toHomeomorph :=
  Units.ext (torusMatrix_eq_torusHomeomorphMatrix φ)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

namespace ElementaryPresentation

theorem torusUnit_symm (φ : Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus) :
    torusUnit φ.symm = (torusUnit φ)⁻¹ :=
  Units.ext rfl

end ElementaryPresentation

theorem isPrimitive_one_left (q : ℤ) : DehnFilling.IsPrimitive (1, q) := Int.gcd_one_left q

instance : DecidablePred DehnFilling.IsPrimitive := fun v => inferInstanceAs (Decidable (Int.gcd v.1 v.2 = 1))

theorem isPrimitive_smulVec {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : IsUnit A.det) {v : ℤ × ℤ}
    (hv : DehnFilling.IsPrimitive v) : DehnFilling.IsPrimitive (DehnFilling.smulVec A v) := by
  rw [DehnFilling.IsPrimitive, ← Int.isCoprime_iff_gcd_eq_one] at hv ⊢
  obtain ⟨u, w, huw⟩ := hv
  have hd := Int.isUnit_mul_self hA
  refine ⟨A.det * (u * A 1 1 - w * A 1 0), A.det * (w * A 0 0 - u * A 0 1), ?_⟩
  rw [Matrix.det_fin_two] at hd ⊢
  simp only [DehnFilling.smulVec]
  linear_combination (A 0 0 * A 1 1 - A 0 1 * A 1 0) ^ 2 * huw + hd

namespace DehnFilling.PrimitiveSlope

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

end DehnFilling.PrimitiveSlope

def meridianSlope : DehnFilling.PrimitiveSlope := DehnFilling.PrimitiveSlope.mk (1, 0) (by decide)

private theorem primitiveFillingUnit_trans
    (φ ψ : Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus) :
    torusUnit (φ.trans ψ) = torusUnit ψ * torusUnit φ := by
  apply Units.ext
  exact torusMatrix_trans φ ψ

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

open Multiplicative
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.DehnFilling
open scoped _root_.Manifold ContDiff

theorem primitiveFillingCorrection_preserves_meridian
    (φ φ' ψ : Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus)
    (α α' : PrimitiveSlope) (hφ : torusUnit φ • meridianSlope = α)
    (hφ' : torusUnit φ' • meridianSlope = α') (hψ : torusUnit ψ • α = α') :
    torusUnit (primitiveFillingCorrection φ φ' ψ) • meridianSlope = meridianSlope := by
  rw [primitiveFillingCorrection, primitiveFillingUnit_trans, primitiveFillingUnit_trans,
    ElementaryPresentation.torusUnit_symm, mul_smul, mul_smul, hφ, hψ, ← hφ']
  exact inv_smul_smul (torusUnit φ') meridianSlope

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

module

public import DifferentialGeometry.Topology.Ehresmann.CircleFibreTransport
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluing
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluingCollar
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Foundations
public import DifferentialGeometry.Topology.Manifold.Boundary.Interior
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.ClosedModel
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CutSystem
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierDiffeomorphTransport
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.TorusMonodromy
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.CStarAlgebra.Classes
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem polar_outerCollar {p : Torus × EuclideanHalfSpace 1} (hp : p ∈ halfCollarSource) :
    (torusMonodromyPolarDiffeomorph.{u} (torusMonodromyOuterCollar p)).1 = p.1 ∧
      ((torusMonodromyPolarDiffeomorph.{u} (torusMonodromyOuterCollar p)).2 : ℝ) =
        p.2.val 0 / 10 := by
  have hs : 0 ≤ p.2.val 0 := p.2.property
  have hp1 : p.2.val 0 < 1 := hp
  have hr : 0 < (3 : ℝ) - p.2.val 0 / 4 := by linarith
  have hdown := torusMonodromyOuterCollar_down.{u} hp
  have hnorm : ‖(torusMonodromyOuterCollar.{u} p).val.1.down‖ = 3 - p.2.val 0 / 4 := by
    rw [hdown, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le]
  have hunit : unitOf (torusMonodromyOuterCollar.{u} p).val.1.down = p.1.1 := by
    rw [hdown]
    exact unitOf_smul hr p.1.1
  refine ⟨Prod.ext ?_ ?_, ?_⟩
  · exact hunit
  · rfl
  · change (3 - ‖(torusMonodromyOuterCollar.{u} p).val.1.down‖) / (5 / 2) = p.2.val 0 / 10
    rw [hnorm]
    ring

theorem polar_innerCollar {p : Torus × EuclideanHalfSpace 1} (hp : p ∈ halfCollarSource) :
    (torusMonodromyPolarDiffeomorph.{u} (torusMonodromyInnerCollar p)).1 = p.1 ∧
      ((torusMonodromyPolarDiffeomorph.{u} (torusMonodromyInnerCollar p)).2 : ℝ) =
        1 - p.2.val 0 / 10 := by
  have hs : 0 ≤ p.2.val 0 := p.2.property
  have hr : 0 < (1 / 2 : ℝ) + p.2.val 0 / 4 := by linarith
  have hdown := torusMonodromyInnerCollar_down.{u} hp
  have hnorm : ‖(torusMonodromyInnerCollar.{u} p).val.1.down‖ = 1 / 2 + p.2.val 0 / 4 := by
    rw [hdown, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le]
  have hunit : unitOf (torusMonodromyInnerCollar.{u} p).val.1.down = p.1.1 := by
    rw [hdown]
    exact unitOf_smul hr p.1.1
  refine ⟨Prod.ext ?_ ?_, ?_⟩
  · exact hunit
  · rfl
  · change (3 - ‖(torusMonodromyInnerCollar.{u} p).val.1.down‖) / (5 / 2) = 1 - p.2.val 0 / 10
    rw [hnorm]
    ring

theorem productSet_two_isBoundaryPoint_iff {x : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.productSet.{u} 2} :
    (𝓡∂ 3).IsBoundaryPoint x ↔
      ((torusMonodromyPolarDiffeomorph.{u} x).2 : ℝ) = 0 ∨
        ((torusMonodromyPolarDiffeomorph.{u} x).2 : ℝ) = 1 := by
  rw [productSet_isBoundaryPoint_iff, planarFunction_eq_zero_iff (Or.inl rfl),
    Fin.exists_fin_two]
  simp only [planarCenter, planarRadius, Fin.val_zero, Fin.val_one, ↓reduceIte,
    one_ne_zero, Complex.ofReal_zero, sub_zero]
  change _ ↔ (3 - ‖x.val.1.down‖) / (5 / 2) = 0 ∨ (3 - ‖x.val.1.down‖) / (5 / 2) = 1
  constructor
  · rintro (h | h)
    · left
      rw [h]
      ring
    · right
      rw [h]
      ring
  · rintro (h | h)
    · left
      linarith
    · right
      linarith

def torusCutPiece (W : CompactCarrier.{u}) (Ψ : Torus × ℝ → W.Carrier)
    (hΨ : ContMDiff signedCollarModel W.model ∞ Ψ)
    (hbij : ∀ q, Bijective (mfderiv signedCollarModel W.model Ψ q)) : PieceFold W where
  Piece := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.productSet.{u} 2
  charts := (inferInstance : ChartedSpace (EuclideanHalfSpace 3) (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.productSet.{u} 2))
  manifold := (inferInstance : IsManifold (𝓡∂ 3) ∞ (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.productSet.{u} 2))
  compact := annulusCircleCarrier.{u}.compact
  connected := annulusCircleCarrierConnected
  map q := Ψ ((torusMonodromyPolarDiffeomorph.{u} q).1,
    ((torusMonodromyPolarDiffeomorph.{u} q).2 : ℝ))
  smooth := hΨ.comp ((contMDiff_fst.prodMk (contMDiff_subtypeVal_Icc.comp contMDiff_snd)).comp
    torusMonodromyPolarDiffeomorph.contMDiff)
  mfderiv_bijective q := by
    let pol := torusMonodromyPolarDiffeomorph.{u}
    let ι : Torus × unitInterval → Torus × ℝ := Prod.map id Subtype.val
    have hι : ContMDiff (torusModel.prod (𝓡∂ 1)) signedCollarModel ∞ ι :=
      contMDiff_id.prodMap contMDiff_subtypeVal_Icc
    change Bijective (mfderiv (𝓡∂ 3) W.model (Ψ ∘ (ι ∘ pol)) q)
    rw [mfderiv_comp q (hΨ.mdifferentiableAt (by simp))
      ((hι.comp pol.contMDiff).mdifferentiableAt (by simp)), ContinuousLinearMap.coe_comp,
      mfderiv_comp q (hι.mdifferentiableAt (by simp)) (pol.contMDiff.mdifferentiableAt (by simp)),
      ContinuousLinearMap.coe_comp]
    have hιb : Bijective (mfderiv (torusModel.prod (𝓡∂ 1)) signedCollarModel ι (pol q)) := by
      rw [mfderiv_prodMap mdifferentiableAt_id
        ((contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiableAt (by simp)), mfderiv_id]
      exact Function.bijective_id.prodMap
        (DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc (pol q).2).bijective
    obtain ⟨L, hL⟩ := pol.isInvertible_mfderiv (x := q) (by simp)
    rw [← hL]
    exact (hbij _).comp (hιb.comp L.bijective)

theorem torusCutPiece_map (W : CompactCarrier.{u}) (Ψ : Torus × ℝ → W.Carrier)
    (hΨ : ContMDiff signedCollarModel W.model ∞ Ψ)
    (hbij : ∀ q, Bijective (mfderiv signedCollarModel W.model Ψ q))
    (q : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.productSet.{u} 2) :
    (torusCutPiece W Ψ hΨ hbij).map q = Ψ ((torusMonodromyPolarDiffeomorph.{u} q).1,
      ((torusMonodromyPolarDiffeomorph.{u} q).2 : ℝ)) := rfl

def twistedInnerCollar (φ : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus) :
    PartialDiffeomorph halfCollarModel (𝓡∂ 3) (Torus × EuclideanHalfSpace 1)
      (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.productSet.{u} 2) ∞ :=
  (φ.symm.prodCongr (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞)).toPartialDiffeomorph.trans
    torusMonodromyInnerCollar.{u}

theorem twistedInnerCollar_apply (φ : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus)
    (p : Torus × EuclideanHalfSpace 1) :
    twistedInnerCollar.{u} φ p = torusMonodromyInnerCollar.{u} (φ.symm p.1, p.2) := by
  simp [twistedInnerCollar, Diffeomorph.toPartialDiffeomorph, Diffeomorph.coe_prodCongr]
  rfl

theorem twistedInnerCollar_source (φ : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus) :
    (twistedInnerCollar.{u} φ).source = halfCollarSource := by
  ext p
  change (p ∈ univ ∧ (φ.symm p.1, p.2) ∈ (torusMonodromyInnerCollar.{u}).source) ↔ _
  rw [torusMonodromyInnerCollar_source]
  simp only [mem_univ, true_and]
  rfl

theorem exists_selfSeam_cutData_of_torusBundle (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
    (hW : W.model.boundary W.Carrier = ∅) (p : W.Carrier → Circle)
    (hp : ContMDiff W.model (𝓡 1) ∞ p) (hsub : ∀ x, Surjective (mfderiv W.model (𝓡 1) p x))
    (f : Torus → W.Carrier) (hf : IsSmoothEmbedding torusModel W.model ∞ f)
    (hr : range f = p ⁻¹' {1}) :
    ∃ D : RegularCutData W (Geometrization.GraphPresentation.BoundaryTori.empty W),
      D.count = 1 ∧ D.seamCount = 1 ∧ (∀ c, D.side c true = D.side c false) ∧
      ∀ j, Nonempty (annulusCircleCarrier.{u}.Carrier ≃ₘ⟮annulusCircleCarrier.{u}.model, 𝓡∂ 3⟯
        (D.piece j).Piece) := by
  obtain ⟨Ψ, φ, hΨ, -, hper, hinj, hsurj, hchart⟩ :=
    exists_circleCut_of_boundary_eq_empty W hW p hp hsub f hf hr
  have hbij := bijective_mfderiv_of_stripCharts hchart
  obtain ⟨d, hds, hdf⟩ := hchart 0 (1 / 10) (-1) 1 (by norm_num) (by norm_num)
  have hd (q : Torus × ℝ) : d q = Ψ (q.1, 0 + 1 / 10 * q.2) := congrFun hdf q
  let S : TorusSeam W :=
    { collar := d
      source_eq := by
        rw [hds]
        ext q
        simp [signedCollarSource]
      target_interior := fun x _ => mem_interior_of_boundary_eq_empty W.model hW x }
  let P := torusCutPiece W Ψ hΨ hbij
  let pol := torusMonodromyPolarDiffeomorph.{u}
  have hmap (q : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.productSet.{u} 2) : P.map q = Ψ ((pol q).1, ((pol q).2 : ℝ)) := rfl
  let L : Bool → PartialDiffeomorph halfCollarModel (𝓡∂ 3) (Torus × EuclideanHalfSpace 1)
      (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.productSet.{u} 2) ∞ :=
    fun b => if b then twistedInnerCollar.{u} φ else torusMonodromyOuterCollar.{u}
  have hmem (t : Torus) {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) :
      (t, halfSpacePoint s hs) ∈ halfCollarSource := hs1
  have hzero (t : Torus) : (t, halfZero) ∈ halfCollarSource := hmem t le_rfl one_pos
  have hfold_false (t : Torus) {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) :
      P.map (torusMonodromyOuterCollar.{u} (t, halfSpacePoint s hs)) = S.collar (t, s) := by
    obtain ⟨h1, h2⟩ := polar_outerCollar.{u} (hmem t hs hs1)
    rw [hmap]
    change Ψ ((pol _).1, ((pol _).2 : ℝ)) = d (t, s)
    rw [h1, h2, hd, DifferentialGeometry.Topology.ThreeManifold.halfSpacePoint_val_zero]
    congr 2
    ring
  have hfold_true (t : Torus) {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) :
      P.map (twistedInnerCollar.{u} φ (t, halfSpacePoint s hs)) = S.collar (t, -s) := by
    obtain ⟨h1, h2⟩ := polar_innerCollar.{u} (p := (φ.symm t, halfSpacePoint s hs)) (hmem _ hs hs1)
    rw [hmap, twistedInnerCollar_apply]
    change Ψ ((pol _).1, ((pol _).2 : ℝ)) = d (t, -s)
    rw [h1, h2, hd, DifferentialGeometry.Topology.ThreeManifold.halfSpacePoint_val_zero, show (1 : ℝ) - s / 10 = -(s / 10) + 1 by ring, hper,
      φ.apply_symm_apply]
    congr 2
    ring
  let D : RegularCutData W (Geometrization.GraphPresentation.BoundaryTori.empty W) :=
    { count := 1
      count_pos := Nat.one_pos
      piece := fun _ => P
      covers := by
        refine eq_univ_of_forall fun x => mem_iUnion.mpr ⟨0, ?_⟩
        obtain ⟨z, t, ht, hzt⟩ := hsurj 0 x
        refine ⟨pol.symm (z, ⟨t, ht.1, by linarith [ht.2]⟩), ?_⟩
        rw [hmap, pol.apply_symm_apply]
        exact hzt
      seamCount := 1
      seam := fun _ => S
      seam_disjoint := fun c c' h => (h (Subsingleton.elim c c')).elim
      side := fun _ _ => 0
      lift := fun _ b => L b
      lift_source := by
        intro c b
        cases b
        · exact torusMonodromyOuterCollar_source.{u}
        · exact twistedInnerCollar_source.{u} φ
      lift_eq := by
        intro c b t s hs hs1
        cases b
        · exact hfold_false t hs hs1
        · exact hfold_true t hs hs1
      externalOwner := fun i => i.elim0
      externalLift := fun i => i.elim0
      externalLift_source := fun i => i.elim0
      externalLift_eq := fun i => i.elim0
      boundary_exhausted := by
        intro j
        ext q
        constructor
        · intro hq
          obtain rfl : (0 : Fin 1) = j := Subsingleton.elim _ _
          rcases productSet_two_isBoundaryPoint_iff.mp hq with h | h
          · refine Or.inl ⟨0, false, (pol q).1, rfl, pol.injective ?_⟩
            obtain ⟨h1, h2⟩ := polar_outerCollar.{u} (hzero (pol q).1)
            change pol q = pol (torusMonodromyOuterCollar.{u} ((pol q).1, halfZero))
            refine Prod.ext h1.symm (Subtype.ext ?_)
            rw [h2, h]
            change (0 : ℝ) = 0 / 10
            norm_num
          · refine Or.inl ⟨0, true, φ (pol q).1, rfl, pol.injective ?_⟩
            change pol q = pol (twistedInnerCollar.{u} φ (φ (pol q).1, halfZero))
            rw [twistedInnerCollar_apply, φ.symm_apply_apply]
            obtain ⟨h1, h2⟩ := polar_innerCollar.{u} (hzero (pol q).1)
            refine Prod.ext h1.symm (Subtype.ext ?_)
            rw [h2, h]
            change (1 : ℝ) = 1 - 0 / 10
            norm_num
        · rintro (⟨c, b, t, h, rfl⟩ | ⟨i, -⟩)
          · subst h
            apply productSet_two_isBoundaryPoint_iff.mpr
            cases b
            · left
              obtain ⟨-, h2⟩ := polar_outerCollar.{u} (hzero t)
              change ((pol (torusMonodromyOuterCollar.{u} (t, halfZero))).2 : ℝ) = 0
              rw [h2]
              change (0 : ℝ) / 10 = 0
              norm_num
            · right
              obtain ⟨-, h2⟩ := polar_innerCollar.{u} (hzero (φ.symm t))
              change ((pol (twistedInnerCollar.{u} φ (t, halfZero))).2 : ℝ) = 1
              rw [twistedInnerCollar_apply, h2]
              change (1 : ℝ) - 0 / 10 = 1
              norm_num
          · exact i.elim0
      overlap := by
        intro j j' q q' hqq
        obtain rfl : j = j' := Subsingleton.elim _ _
        have hseam (r : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.productSet.{u} 2) (hr1 : ((pol r).2 : ℝ) = 1) :
            P.map r = S.collar (φ (pol r).1, 0) := by
          rw [hmap]
          change Ψ ((pol r).1, ((pol r).2 : ℝ)) = d (φ (pol r).1, 0)
          rw [hr1, hd, show (1 : ℝ) = 0 + 1 by ring, hper]
          congr 2
          ring
        by_cases h1 : ((pol q).2 : ℝ) = 1
        · exact Or.inr ⟨0, φ (pol q).1, hseam q h1⟩
        by_cases h1' : ((pol q').2 : ℝ) = 1
        · exact Or.inr ⟨0, φ (pol q').1, hqq.trans (hseam q' h1')⟩
        left
        have hlt : ((pol q).2 : ℝ) < 1 := lt_of_le_of_ne (pol q).2.property.2 h1
        have hlt' : ((pol q').2 : ℝ) < 1 := lt_of_le_of_ne (pol q').2.property.2 h1'
        have hΨq : Ψ ((pol q).1, ((pol q).2 : ℝ)) = Ψ ((pol q').1, ((pol q').2 : ℝ)) :=
          (hmap q).symm.trans (hqq.trans (hmap q'))
        have hq := @hinj 0 ((pol q).1, ((pol q).2 : ℝ))
          ⟨mem_univ _, (pol q).2.property.1, by simpa using hlt⟩ ((pol q').1, ((pol q').2 : ℝ))
          ⟨mem_univ _, (pol q').2.property.1, by simpa using hlt'⟩ hΨq
        obtain ⟨hq1, hq2⟩ := Prod.ext_iff.mp hq
        have hpq : pol q = pol q' := Prod.ext hq1 (Subtype.ext hq2)
        rw [pol.injective hpq]
      external_exhausted := by rw [hW, Geometrization.GraphPresentation.BoundaryTori.empty_image]
      external_seam_disjoint := fun i => i.elim0 }
  exact ⟨D, rfl, rfl, fun _ => rfl,
    fun _ => ⟨Diffeomorph.refl annulusCircleCarrier.{u}.model annulusCircleCarrier.{u}.Carrier ∞⟩⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

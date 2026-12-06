module

import DifferentialGeometry.Topology.ThreeManifold.StandardSphere.CliffordCoordinates.Basic
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.LinearSeams
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusBigonIsotopy
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusCurveRelativePush
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusCurveStraightening
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MobiusBlockPresentation
public import DifferentialGeometry.Analysis.Complex.Circle
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.CStarAlgebra.Classes
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

open AnnulusStraightening

theorem exists_isotopic_height_one_of_forall_ne (φ : TDiff) (h : torusMatrix φ = 1)
    {s : Circle} (hs : ∀ z, heightOnCircle φ z ≠ s) :
    ∃ ψ : TDiff, IsotopicDiffeomorph φ ψ ∧ ∀ z, heightOnCircle ψ z = 1 :=
  exists_isotopic_height_one_of_forall_ne_of_push exists_isotopic_annulus_push φ h hs

theorem exists_isotopic_height_one (φ : TDiff) (h : torusMatrix φ = 1) :
    ∃ ψ : TDiff, IsotopicDiffeomorph φ ψ ∧ ∀ z, heightOnCircle ψ z = 1 :=
  exists_isotopic_height_one_of_push exists_isotopic_annulus_push φ h

theorem isotopic_refl_of_torusMatrix_eq_one (φ : TDiff) (h : torusMatrix φ = 1) :
    IsotopicDiffeomorph φ torusRefl :=
  isotopic_refl_of_torusMatrix_eq_one_of_push exists_isotopic_annulus_push
    exists_isotopic_beta_push φ h

theorem torusMappingClassLinear_holds : TorusMappingClassLinear :=
  torusMappingClassLinear_of_isotopic_refl isotopic_refl_of_torusMatrix_eq_one

theorem exists_collar_concordance (φ : TDiff) :
    ∃ Θ : (Torus × ℝ) ≃ₘ⟮signedCollarModel, signedCollarModel⟯ (Torus × ℝ),
      (∀ x s, s ≤ 1 / 4 →
        Θ (x, s) = (φ ((linearTorusDiffeomorph (torusUnit φ)).symm x), s)) ∧
      ∀ x s, 1 / 2 ≤ s → Θ (x, s) = (x, s) := by
  set hL := torusMappingClassLinear_holds
  refine ⟨sliceDiffeomorph (collarTwist hL φ) (contMDiff_collarTwist hL φ)
    (contMDiff_collarTwist_symm hL φ) (fun s : ℝ => s) contMDiff_id, fun x s hs => ?_,
    fun x s hs => ?_⟩
  · change (collarTwist hL φ s x, s) = _
    conv_lhs => rw [← (linearTorusDiffeomorph (torusUnit φ)).apply_symm_apply x]
    rw [collarTwist_apply_linear hL φ hs]
  · change (collarTwist hL φ s x, s) = _
    rw [collarTwist_of_ge hL φ hs]

def extCut (r : ℝ) : ℝ := Real.smoothTransition (2 - 2 * r)

theorem contDiff_extCut : ContDiff ℝ ∞ extCut :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

theorem extCut_of_le {r : ℝ} (hr : r ≤ 1 / 2) : extCut r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem extCut_of_ge {r : ℝ} (hr : 1 ≤ r) : extCut r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

def extMap (G : ℝ → TDiff) (x : ℂ × Circle) : ℂ × Circle :=
  (((‖x.1‖ : ℝ) : ℂ) * ((G (extCut ‖x.1‖) (unitOf x.1, x.2)).1 : ℂ),
    (G (extCut ‖x.1‖) (unitOf x.1, x.2)).2)

theorem extMap_of_lt {G : ℝ → TDiff} (hG1 : ∀ p, G 1 p = p) {x : ℂ × Circle}
    (hx : ‖x.1‖ < 1 / 2) : extMap G x = x := by
  simp only [extMap, extCut_of_le hx.le, hG1]
  refine Prod.ext ?_ rfl
  change ((‖x.1‖ : ℝ) : ℂ) * (unitOf x.1 : ℂ) = x.1
  rw [← Complex.real_smul]
  exact norm_smul_unitOf x.1

theorem extMap_real_mul (G : ℝ → TDiff) {r : ℝ} (hr : 1 ≤ r) (u w : Circle) :
    extMap G ((r : ℂ) * (u : ℂ), w) = ((r : ℂ) * ((G 0 (u, w)).1 : ℂ), (G 0 (u, w)).2) := by
  have hcoe : unitOf ((r : ℂ) * (u : ℂ)) = u := by
    rw [← Complex.real_smul]
    exact unitOf_smul (by linarith : (0 : ℝ) < r) u
  simp only [extMap, DifferentialGeometry.Analysis.norm_real_mul_circle (by linarith : (0 : ℝ) ≤ r),
    hcoe, extCut_of_ge hr]

theorem extMap_extMap {G H : ℝ → TDiff} (hG1 : ∀ p, G 1 p = p)
    (hHG : ∀ t p, H t (G t p) = p) (x : ℂ × Circle) : extMap H (extMap G x) = x := by
  have hH1 : ∀ p, H 1 p = p := fun p => by
    conv_lhs => rw [← hG1 p]
    exact hHG 1 p
  by_cases hx : ‖x.1‖ < 1 / 2
  · rw [extMap_of_lt hG1 hx, extMap_of_lt hH1 hx]
  · push Not at hx
    have hpos : 0 < ‖x.1‖ := by linarith
    set t := extCut ‖x.1‖
    set q := G t (unitOf x.1, x.2) with hq
    have he : extMap G x = (((‖x.1‖ : ℝ) : ℂ) * (q.1 : ℂ), q.2) := rfl
    rw [he]
    have hcoe : unitOf (((‖x.1‖ : ℝ) : ℂ) * (q.1 : ℂ)) = q.1 := by
      rw [← Complex.real_smul]
      exact unitOf_smul hpos q.1
    simp only [extMap, DifferentialGeometry.Analysis.norm_real_mul_circle hpos.le, hcoe]
    change (((‖x.1‖ : ℝ) : ℂ) * ((H t (q.1, q.2)).1 : ℂ), (H t (q.1, q.2)).2) = x
    rw [show ((q.1, q.2) : Torus) = q from rfl, hq, hHG]
    refine Prod.ext ?_ rfl
    change ((‖x.1‖ : ℝ) : ℂ) * (unitOf x.1 : ℂ) = x.1
    rw [← Complex.real_smul]
    exact norm_smul_unitOf x.1

theorem contMDiff_extMap {G : ℝ → TDiff}
    (hG : ContMDiff (𝓘(ℝ).prod torusModel) torusModel ∞ (fun q : ℝ × Torus => G q.1 q.2))
    (hG1 : ∀ p, G 1 p = p) : ContMDiff PlaneCircleModel PlaneCircleModel ∞ (extMap G) := by
  intro x
  by_cases hx : ‖x.1‖ < 1 / 2
  · refine contMDiffAt_id.congr_of_eventuallyEq ?_
    have ho : IsOpen {q : ℂ × Circle | ‖q.1‖ < 1 / 2} :=
      isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
    filter_upwards [ho.mem_nhds hx] with q hq
    exact extMap_of_lt hG1 hq
  · push Not at hx
    have hz : x.1 ≠ 0 := fun h0 => by rw [h0, norm_zero] at hx; linarith
    have hfst : ContMDiffAt PlaneCircleModel 𝓘(ℝ, ℂ) ∞ (fun q : ℂ × Circle => q.1) x :=
      contMDiff_fst.contMDiffAt
    have hn : ContMDiffAt PlaneCircleModel 𝓘(ℝ, ℝ) ∞ (fun q : ℂ × Circle => ‖q.1‖) x :=
      (contDiffAt_norm ℝ hz).contMDiffAt.comp x hfst
    have hu : ContMDiffAt PlaneCircleModel (𝓡 1) ∞ (fun q : ℂ × Circle => unitOf q.1) x :=
      (contMDiffOn_unitOf.contMDiffAt (isOpen_ne.mem_nhds hz)).comp x hfst
    have hχ : ContMDiffAt PlaneCircleModel 𝓘(ℝ, ℝ) ∞
        (fun q : ℂ × Circle => extCut ‖q.1‖) x :=
      contDiff_extCut.contMDiff.contMDiffAt.comp x hn
    have harg : ContMDiffAt PlaneCircleModel (𝓘(ℝ).prod torusModel) ∞
        (fun q : ℂ × Circle => (extCut ‖q.1‖, ((unitOf q.1, q.2) : Torus))) x :=
      hχ.prodMk (hu.prodMk contMDiff_snd.contMDiffAt)
    have hp : ContMDiffAt PlaneCircleModel torusModel ∞
        (fun q : ℂ × Circle => G (extCut ‖q.1‖) (unitOf q.1, q.2)) x :=
      hG.contMDiffAt.comp x harg
    have hofn : ContMDiffAt PlaneCircleModel 𝓘(ℝ, ℂ) ∞
        (fun q : ℂ × Circle => ((‖q.1‖ : ℝ) : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp x hn
    have hpc : ContMDiffAt PlaneCircleModel 𝓘(ℝ, ℂ) ∞
        (fun q : ℂ × Circle => ((G (extCut ‖q.1‖) (unitOf q.1, q.2)).1 : ℂ)) x :=
      contMDiff_circle_coe.contMDiffAt.comp x (contMDiff_fst.contMDiffAt.comp x hp)
    have hmul : ContMDiffAt PlaneCircleModel 𝓘(ℝ, ℂ) ∞ (fun q : ℂ × Circle =>
        ((‖q.1‖ : ℝ) : ℂ) * ((G (extCut ‖q.1‖) (unitOf q.1, q.2)).1 : ℂ)) x :=
      (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.contMDiffAt.comp x (hofn.prodMk_space hpc)
    exact hmul.prodMk (contMDiff_snd.contMDiffAt.comp x hp)

theorem exists_solidTorus_extension (ψ : TDiff) (h : torusMatrix ψ = 1) :
    ∃ Θ : (ℂ × Circle) ≃ₘ⟮PlaneCircleModel, PlaneCircleModel⟯ (ℂ × Circle),
      ∀ (r : ℝ) (u w : Circle), 1 ≤ r →
        Θ ((r : ℂ) * (u : ℂ), w) = ((r : ℂ) * ((ψ (u, w)).1 : ℂ), (ψ (u, w)).2) := by
  obtain ⟨F, hF, hF', h0, h1⟩ := isotopic_refl_of_torusMatrix_eq_one ψ h
  have hF1 : ∀ p, F 1 p = p := fun p => by rw [h1]; rfl
  have hF1' : ∀ p, (F 1).symm p = p := fun p => by rw [h1]; rfl
  refine ⟨{ toFun := extMap F
            invFun := extMap (fun t => (F t).symm)
            left_inv := extMap_extMap hF1 fun t p => (F t).symm_apply_apply p
            right_inv := extMap_extMap hF1' fun t p => (F t).apply_symm_apply p
            contMDiff_toFun := contMDiff_extMap hF hF1
            contMDiff_invFun := contMDiff_extMap (G := fun t => (F t).symm) hF' hF1' },
    fun r u w hr => ?_⟩
  change extMap F _ = _
  rw [extMap_real_mul F hr, h0]

end DifferentialGeometry.Topology.ThreeManifold.Seifert

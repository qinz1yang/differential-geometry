module

public import DifferentialGeometry.Geometry.Thurston.Models.ConeModelSolidTorus
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryLift
public import DifferentialGeometry.Analysis.Calculus.Complex.TubeLift
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Notation.Prod
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.CStarAlgebra.Classes
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.IsApply
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CongrExclamation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Neighborhoods

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Complex Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry
open scoped Topology ComplexConjugate ContDiff Manifold

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace ClosedTriangle

open TwoConeFold

theorem isLocalDiffeomorphAt_flatBaseLift {f : ℂ → ℂ} {Ψ : ℂ → Circle} {O : Set ℂ}
    (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (hΨ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 1) ∞ Ψ O)
    {ℓ : ℝ} (hℓ : ℓ ≠ 0) {p : ModelCoordinates} (hp : planeOf p ∈ O)
    (hdet : (fderiv ℝ f (planeOf p)).det ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 3) PlaneCircleModel ∞
      (fun x => (f (planeOf x), eC (x 2 / ℓ) * Ψ (planeOf x))) p := by
  set U : Set ModelCoordinates := planeOf ⁻¹' O with hUdef
  have hU : IsOpen U := hO.preimage ScrewGroup.contDiff_planeOf.continuous
  have hmaps : MapsTo planeOf U O := fun x hx => hx
  have hproj : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x : ModelCoordinates => x 2 / ℓ) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).div_const ℓ).contMDiff
  have hs2 : ContMDiff (𝓡 3) (𝓡 1) ∞ (fun x : ModelCoordinates => eC (x 2 / ℓ)) :=
    contMDiff_eC.comp hproj
  have hGs : ContMDiffOn (𝓡 3) PlaneCircleModel ∞
      (fun x => (f (planeOf x), eC (x 2 / ℓ) * Ψ (planeOf x))) U := by
    refine ContMDiffOn.prodMk ?_ ?_
    · exact (hf.comp ScrewGroup.contDiff_planeOf.contDiffOn hmaps).contMDiffOn
    · exact hs2.contMDiffOn.mul (hΨ.comp ScrewGroup.contDiff_planeOf.contMDiff.contMDiffOn hmaps)
  have hfz : HasFDerivAt f (fderiv ℝ f (planeOf p)) (planeOf p) :=
    ((hf.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hΨc : ContDiffAt ℝ ∞ (fun z => (Ψ z : ℂ)) (planeOf p) := by
    have := contMDiff_circle_coe.contMDiffAt.comp (planeOf p) (hΨ.contMDiffAt (hO.mem_nhds hp))
    exact contMDiffAt_iff_contDiffAt.mp this
  have hΨd : HasFDerivAt (fun z => (Ψ z : ℂ)) (fderiv ℝ (fun z => (Ψ z : ℂ)) (planeOf p))
      (planeOf p) :=
    (hΨc.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨Le, he, hLe⟩ := hasFDerivAt_eC_comp (hasFDerivAt_div_two (ℓ := ℓ) p)
  have h1 := hfz.comp p (hasFDerivAt_planeOf p)
  have h2 := he.mul (hΨd.comp p (hasFDerivAt_planeOf p))
  refine isLocalDiffeomorphAt_of_plane hU hp hGs (h1.prodMk h2) ?_
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hv
  obtain ⟨hv1, hv2⟩ := hv
  rw [ContinuousLinearMap.comp_apply] at hv1
  have hz0 : planeOfL v = 0 :=
    injective_of_det_ne_zero' hdet (hv1.trans (map_zero _).symm)
  rw [planeOfL_apply] at hz0
  obtain ⟨h0, h1'⟩ := planeOf_eq_zero hz0
  have key : (eC (p 2 / ℓ) : ℂ) * fderiv ℝ (fun z => (Ψ z : ℂ)) (planeOf p) (planeOfL v) +
      (Ψ (planeOf p) : ℂ) * Le v = 0 := hv2
  rw [planeOfL_apply, hz0, map_zero, mul_zero, zero_add, hLe] at key
  have hne : ((2 * Real.pi : ℝ) : ℂ) * I * (eC (p 2 / ℓ) : ℂ) * (Ψ (planeOf p) : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ I_ne_zero) (Circle.coe_ne_zero _))
      (Circle.coe_ne_zero _)
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have h2v : (((ℓ⁻¹ • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) v : ℝ) : ℂ) = 0 := by
    have : ((2 * Real.pi : ℝ) : ℂ) * I * (eC (p 2 / ℓ) : ℂ) * (Ψ (planeOf p) : ℂ) *
        (((ℓ⁻¹ • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) v : ℝ) : ℂ) = 0 := by
      rw [← key]
      ring
    exact (mul_eq_zero.mp this).resolve_left hne
  have h2r : ℓ⁻¹ * v 2 = 0 := by
    have : ((ℓ⁻¹ • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) v : ℝ) = 0 := by
      exact_mod_cast h2v
    simpa using this
  have hv2' : v 2 = 0 := (mul_eq_zero.mp h2r).resolve_left (inv_ne_zero hℓ)
  exact eq_zero_of_coords h0 h1' hv2'

end ClosedTriangle

end DifferentialGeometry.Topology.ThreeManifold.Seifert

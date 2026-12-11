module

public import DifferentialGeometry.Geometry.Thurston.Models.ConeModelSolidTorus
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryLift
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TubeLift
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ProductLift
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometrySphMoebius
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometrySphPhase
import DifferentialGeometry.Analysis.Complex.SmoothMul
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Notation.Prod
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.CStarAlgebra.Classes
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Neighborhoods

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Complex
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Topology ContDiff Manifold ComplexConjugate

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert




theorem isLocalDiffeomorphAt_tubeLift_of_hasDerivAt {g : ℂ → ℂ} {g' : ℂ} (hg' : g' ≠ 0) (a : ℤ)
    {P : ℕ} (hP : P ≠ 0) {ℓ : ℝ} (hℓ : ℓ ≠ 0) {β : ℂ → ℝ} {O : Set ℂ} (hO : IsOpen O)
    (hg : ContDiffOn ℝ ∞ g O) (hβ : ContDiffOn ℝ ∞ β O) {p : ModelCoordinates}
    (hp : SolidTorus.planeOf p ∈ O) (hgd : HasDerivAt g g' (SolidTorus.planeOf p)) :
    IsLocalDiffeomorphAt (𝓡 3) PlaneCircleModel ∞
      (fun x => (g (SolidTorus.planeOf x) * (eC (a * (x 2 / ℓ + β (SolidTorus.planeOf x))) : ℂ),
        eC (P * (x 2 / ℓ + β (SolidTorus.planeOf x))))) p := by
  set U : Set ModelCoordinates := SolidTorus.planeOf ⁻¹' O with hUdef
  have hU : IsOpen U := hO.preimage ScrewGroup.contDiff_planeOf.continuous
  have hmaps : MapsTo SolidTorus.planeOf U O := fun x hx => hx
  have hproj : ContDiff ℝ ∞ (fun x : ModelCoordinates => x 2 / ℓ) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).div_const ℓ
  have ht : ContDiffOn ℝ ∞ (fun x : ModelCoordinates => x 2 / ℓ + β (SolidTorus.planeOf x)) U :=
    hproj.contDiffOn.add (hβ.comp ScrewGroup.contDiff_planeOf.contDiffOn hmaps)
  have hω : ContDiffOn ℝ ∞ (fun x => g (SolidTorus.planeOf x)) U :=
    hg.comp ScrewGroup.contDiff_planeOf.contDiffOn hmaps
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun w : Circle => (w : ℂ)) := contMDiff_circle_coe
  have hGs : ContMDiffOn (𝓡 3) PlaneCircleModel ∞
      (fun x => (g (SolidTorus.planeOf x) * (eC (a * (x 2 / ℓ + β (SolidTorus.planeOf x))) : ℂ),
        eC (P * (x 2 / ℓ + β (SolidTorus.planeOf x))))) U := by
    refine ContMDiffOn.prodMk ?_ ?_
    · have h2 : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞
          (fun x => (eC (a * (x 2 / ℓ + β (SolidTorus.planeOf x))) : ℂ)) U :=
        hcoe.comp_contMDiffOn (contMDiff_eC.comp_contMDiffOn
          (contDiffOn_const.mul ht).contMDiffOn)
      exact Analysis.Complex.contMDiff_mul_prod.comp_contMDiffOn (hω.contMDiffOn.prodMk_space h2)
    · exact contMDiff_eC.comp_contMDiffOn (contDiffOn_const.mul ht).contMDiffOn
  set Lg : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) g').restrictScalars ℝ
    with hLg
  have hLg_apply (w : ℂ) : Lg w = w * g' := by simp [hLg]
  have hωf : HasFDerivAt (fun x => g (SolidTorus.planeOf x)) (Lg ∘L planeOfL) p :=
    (hgd.hasFDerivAt.restrictScalars ℝ).comp p (hasFDerivAt_planeOf p)
  have hβd : HasFDerivAt β (fderiv ℝ β (SolidTorus.planeOf p)) (SolidTorus.planeOf p) :=
    ((hβ.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  set Lt : ModelCoordinates →L[ℝ] ℝ :=
    ℓ⁻¹ • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) + fderiv ℝ β (SolidTorus.planeOf p) ∘L planeOfL
    with hLt
  have htd : HasFDerivAt (fun x : ModelCoordinates => x 2 / ℓ + β (SolidTorus.planeOf x)) Lt p :=
    (hasFDerivAt_div_two p).add (hβd.comp p (hasFDerivAt_planeOf p))
  obtain ⟨L₁, hL₁, hL₁v⟩ := hasFDerivAt_eC_comp (htd.const_mul (a : ℝ))
  obtain ⟨L₂, hL₂, hL₂v⟩ := hasFDerivAt_eC_comp (htd.const_mul (P : ℝ))
  have hf1 := hωf.mul hL₁
  refine isLocalDiffeomorphAt_of_plane hU hp hGs (hf1.prodMk hL₂) ?_
  rw [injective_iff_map_eq_zero]
  intro w hw
  rw [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hw
  obtain ⟨hw1, hw2⟩ := hw
  have h2 : L₂ w = 0 := hw2
  rw [hL₂v] at h2
  have htw0 : Lt w = 0 := by
    have hne : ((2 * Real.pi : ℝ) : ℂ) * I *
        (eC ((P : ℝ) * (p 2 / ℓ + β (SolidTorus.planeOf p))) : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ I_ne_zero) (Circle.coe_ne_zero _)
      exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    have := (mul_eq_zero.mp h2).resolve_left hne
    have e : (((P : ℝ) • Lt) w) = (P : ℝ) * Lt w := rfl
    rw [e] at this
    have hPt : (P : ℝ) * Lt w = 0 := by exact_mod_cast this
    rcases mul_eq_zero.mp hPt with h | h
    · exact absurd h (by exact_mod_cast hP)
    · exact h
  have h1 : g (SolidTorus.planeOf p) * L₁ w +
      (eC ((a : ℝ) * (p 2 / ℓ + β (SolidTorus.planeOf p))) : ℂ) * Lg (planeOfL w) = 0 := by
    have := hw1
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  rw [hL₁v, hLg_apply] at h1
  have hzw : planeOfL w = 0 := by
    have hat : ((((a : ℝ) • Lt) w : ℝ) : ℂ) = 0 := by
      have e : (((a : ℝ) • Lt) w) = (a : ℝ) * Lt w := rfl
      rw [e, htw0, mul_zero, ofReal_zero]
    rw [hat, mul_zero, mul_zero, zero_add] at h1
    have hne : (eC ((a : ℝ) * (p 2 / ℓ + β (SolidTorus.planeOf p))) : ℂ) * g' ≠ 0 :=
      mul_ne_zero (Circle.coe_ne_zero _) hg'
    have : (eC ((a : ℝ) * (p 2 / ℓ + β (SolidTorus.planeOf p))) : ℂ) * g' * planeOfL w = 0 := by
      rw [← h1]; ring
    exact (mul_eq_zero.mp this).resolve_left hne
  have hzw' := hzw
  rw [planeOfL_apply] at hzw'
  obtain ⟨h0, h1'⟩ := planeOf_eq_zero hzw'
  have h2' : w 2 = 0 := by
    have := htw0
    rw [hLt, add_apply, ContinuousLinearMap.comp_apply, hzw, map_zero,
      add_zero] at this
    have h3 : ℓ⁻¹ * w 2 = 0 := by simpa using this
    exact (mul_eq_zero.mp h3).resolve_left (inv_ne_zero hℓ)
  exact eq_zero_of_coords h0 h1' h2'



def discV (v z : ℂ) : ℂ := (z - v) / (1 + conj v * z)

def sphTubeS (ℓ : ℝ) (β : ℂ → ℝ) (x : ModelCoordinates) : ℝ := x 2 / ℓ + β (SolidTorus.planeOf x)

def sphTube (v μ : ℂ) (a : ℤ) (P : ℕ) (ℓ : ℝ) (β : ℂ → ℝ) (x : ModelCoordinates) :
    ℂ × Circle :=
  (μ * discV v (SolidTorus.planeOf x) * (eC (a * sphTubeS ℓ β x) : ℂ), eC (P * sphTubeS ℓ β x))

theorem hasDerivAt_discV (v : ℂ) {z : ℂ} (hz : 1 + conj v * z ≠ 0) :
    HasDerivAt (discV v) ((1 + conj v * v) / (1 + conj v * z) ^ 2) z := by
  have h1 : HasDerivAt (fun z : ℂ => z - v) 1 z := (hasDerivAt_id z).sub_const v
  have h2 : HasDerivAt (fun z : ℂ => 1 + conj v * z) (conj v) z := by
    simpa using ((hasDerivAt_id z).const_mul (conj v)).const_add 1
  refine (h1.div h2 hz).congr_deriv ?_
  congr 1
  ring

theorem differentiableOn_discV (v : ℂ) {O : Set ℂ} (hO : ∀ z ∈ O, 1 + conj v * z ≠ 0) :
    DifferentiableOn ℂ (discV v) O :=
  fun z hz => (hasDerivAt_discV v (hO z hz)).differentiableAt.differentiableWithinAt

theorem isLocalDiffeomorphAt_sphTube {v μ : ℂ} (hμ : μ ≠ 0) (a : ℤ) {P : ℕ} (hP : P ≠ 0)
    {ℓ : ℝ} (hℓ : ℓ ≠ 0) {β : ℂ → ℝ} {O : Set ℂ} (hO : IsOpen O)
    (hOv : ∀ z ∈ O, 1 + conj v * z ≠ 0) (hβ : ContDiffOn ℝ ∞ β O) {p : ModelCoordinates}
    (hp : SolidTorus.planeOf p ∈ O) :
    IsLocalDiffeomorphAt (𝓡 3) PlaneCircleModel ∞ (sphTube v μ a P ℓ β) p := by
  have hv : 1 + conj v * v ≠ 0 := by
    rw [mul_comm, mul_conj]
    have : (0 : ℝ) < 1 + normSq v := by have := normSq_nonneg v; linarith
    exact_mod_cast this.ne'
  have hg : ContDiffOn ℝ ∞ (fun z => μ * discV v z) O :=
    (((differentiableOn_discV v hOv).const_mul μ).contDiffOn hO).restrict_scalars ℝ
  have hgd : HasDerivAt (fun z => μ * discV v z)
      (μ * ((1 + conj v * v) / (1 + conj v * SolidTorus.planeOf p) ^ 2)) (SolidTorus.planeOf p) :=
    (hasDerivAt_discV v (hOv _ hp)).const_mul μ
  exact isLocalDiffeomorphAt_tubeLift_of_hasDerivAt
    (mul_ne_zero hμ (div_ne_zero hv (pow_ne_zero 2 (hOv _ hp)))) a hP hℓ hO hg hβ hp hgd

theorem sphTubeS_eq_centred (ℓ : ℝ) (v : ℂ) (β : ℂ → ℝ) (x : ModelCoordinates) :
    sphTubeS ℓ (fun z => -psiS v z / ℓ + β z) x = centred v x 2 / ℓ + β (SolidTorus.planeOf x) := by
  simp only [sphTubeS, centred, SolidTorus.ofPlane_apply_two, psiS]
  ring

theorem planeOf_centred (v : ℂ) (x : ModelCoordinates) :
    SolidTorus.planeOf (centred v x) = discV v (SolidTorus.planeOf x) := by
  rw [centred, SolidTorus.planeOf_ofPlane]
  rfl

theorem disc_screwChart {v : ℂ} {θ s : ℝ} {x : ModelCoordinates}
    (hx : 1 + conj v * SolidTorus.planeOf x ≠ 0)
    (hy : 1 - conj v * SolidTorus.planeOf (screwDiffeomorph θ s (centred v x)) ≠ 0)
    (hx' : 1 + conj v * SolidTorus.planeOf (screwChart v θ s x) ≠ 0) :
    discV v (SolidTorus.planeOf (screwChart v θ s x)) = exp (θ * I) * discV v (SolidTorus.planeOf x) := by
  rw [← planeOf_centred, ← planeOf_centred]
  exact (centred_screwChart hx hy hx').1

theorem sphTube_screwChart {v μ : ℂ} {a b q : ℤ} {p : ℕ} (hp : 0 < p)
    (hbez : (p : ℤ) * b - a * q = 1) {ℓ : ℝ} (hℓ : ℓ ≠ 0) {n : ℤ}
    (hn : 2 * Real.pi = n * ℓ) {β : ℂ → ℝ} {x : ModelCoordinates}
    (hx : 1 + conj v * SolidTorus.planeOf x ≠ 0)
    (hy : 1 - conj v * SolidTorus.planeOf (screwDiffeomorph (-2 * Real.pi / p) (-ℓ * q / p)
      (centred v x)) ≠ 0)
    (hx' : 1 + conj v * SolidTorus.planeOf (screwChart v (-2 * Real.pi / p) (-ℓ * q / p) x) ≠ 0)
    (hβ : β (SolidTorus.planeOf (screwChart v (-2 * Real.pi / p) (-ℓ * q / p) x)) = β (SolidTorus.planeOf x)) :
    sphTube v μ a p ℓ (fun z => -psiS v z / ℓ + β z)
        (screwChart v (-2 * Real.pi / p) (-ℓ * q / p) x) =
      sphTube v μ a p ℓ (fun z => -psiS v z / ℓ + β z) x := by
  obtain ⟨hdisc, m, hm⟩ := centred_screwChart hx hy hx'
  rw [planeOf_centred, planeOf_centred] at hdisc
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hS : sphTubeS ℓ (fun z => -psiS v z / ℓ + β z)
      (screwChart v (-2 * Real.pi / p) (-ℓ * q / p) x) =
        sphTubeS ℓ (fun z => -psiS v z / ℓ + β z) x + (-(q : ℝ) / p + (n * m : ℤ)) := by
    rw [sphTubeS_eq_centred, sphTubeS_eq_centred, hm, hβ, hn]
    push_cast
    field_simp
    ring
  have hrot : exp (((-2 * Real.pi / p : ℝ) : ℂ) * I) = (eC (-1 / p) : ℂ) := by
    rw [eC, Circle.coe_exp]
    congr 1
    push_cast
    ring
  have hbezR : (1 : ℝ) + a * q = p * b := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hbez
    push_cast at this
    linarith
  unfold sphTube
  rw [hdisc, hS]
  congr 1
  · rw [hrot]
    have e : (a : ℝ) * (sphTubeS ℓ (fun z => -psiS v z / ℓ + β z) x +
        (-(q : ℝ) / p + ((n * m : ℤ) : ℝ))) = a * sphTubeS ℓ (fun z => -psiS v z / ℓ + β z) x +
          (-(a * q) / p + ((a * (n * m) : ℤ) : ℝ)) := by
      push_cast
      ring
    rw [e, eC_add, eC_add, eC_int, mul_one]
    have e2 : (-1 / (p : ℝ)) + -((a : ℝ) * q) / p = ((-b : ℤ) : ℝ) := by
      push_cast
      field_simp
      linarith
    calc μ * ((eC (-1 / p) : ℂ) * discV v (SolidTorus.planeOf x)) *
          ((eC (a * sphTubeS ℓ (fun z => -psiS v z / ℓ + β z) x) : ℂ) *
            (eC (-(a * q) / p) : ℂ))
        = μ * discV v (SolidTorus.planeOf x) * (eC (a * sphTubeS ℓ (fun z => -psiS v z / ℓ + β z) x) : ℂ) *
            ((eC (-1 / p) * eC (-(a * q) / p) : Circle) : ℂ) := by
          push_cast
          ring
      _ = _ := by rw [← eC_add, e2, eC_int, Circle.coe_one, mul_one]
  · have e : (p : ℝ) * (sphTubeS ℓ (fun z => -psiS v z / ℓ + β z) x +
        (-(q : ℝ) / p + ((n * m : ℤ) : ℝ))) = p * sphTubeS ℓ (fun z => -psiS v z / ℓ + β z) x +
          ((-q + p * (n * m) : ℤ) : ℝ) := by
      push_cast
      field_simp
    rw [e, eC_add, eC_int, mul_one]





end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts
public import DifferentialGeometry.Analysis.Complex.UnitCircle
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryHypPhase
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryHypSectors
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ProductLift
public import DifferentialGeometry.Analysis.Complex.Argument
public import DifferentialGeometry.Analysis.Calculus.Determinant
public import DifferentialGeometry.Analysis.Complex.Derivative
public import DifferentialGeometry.Analysis.Complex.DiskAutomorphism.Basic
import DifferentialGeometry.Analysis.Complex.DiskAutomorphism.PoincareDisk
import DifferentialGeometry.Analysis.Complex.SmoothMul
import all DifferentialGeometry.Geometry.Thurston.Models.CoordinateMetrics
import all Mathlib.Algebra.Algebra.Rat
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Notation.Prod
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.CStarAlgebra.Classes
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.LinearCombination.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Tactic.Ring.RingNF
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldSphGerms
public import DifferentialGeometry.Analysis.Complex.DiskAutomorphism.Smooth

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Complex
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry
open scoped Topology ComplexConjugate ContDiff Manifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert






private theorem contMDiffOn_hypTubeLift {g : ℂ → ℂ} {O : Set ℂ}
    (hg : ContDiffOn ℝ ∞ g O) (a : ℤ) (P : ℕ) (ℓ : ℝ) {β : ℂ → ℝ}
    (hβ : ContDiffOn ℝ ∞ β O) :
    ContMDiffOn (𝓡 3) PlaneCircleModel ∞
      (fun x => (g (SolidTorus.planeOf x) * (eC (a * (x 2 / ℓ + β (SolidTorus.planeOf x))) : ℂ),
        eC (P * (x 2 / ℓ + β (SolidTorus.planeOf x))))) (SolidTorus.planeOf ⁻¹' O) := by
  have hmaps : MapsTo SolidTorus.planeOf (SolidTorus.planeOf ⁻¹' O) O := fun x hx => hx
  have hproj : ContDiff ℝ ∞ (fun x : ModelCoordinates => x 2 / ℓ) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).div_const ℓ
  have ht : ContDiffOn ℝ ∞ (fun x : ModelCoordinates => x 2 / ℓ + β (SolidTorus.planeOf x))
      (SolidTorus.planeOf ⁻¹' O) :=
    hproj.contDiffOn.add (hβ.comp ScrewGroup.contDiff_planeOf.contDiffOn hmaps)
  have hω : ContDiffOn ℝ ∞ (fun x => g (SolidTorus.planeOf x)) (SolidTorus.planeOf ⁻¹' O) :=
    hg.comp ScrewGroup.contDiff_planeOf.contDiffOn hmaps
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun w : Circle => (w : ℂ)) := contMDiff_circle_coe
  refine ContMDiffOn.prodMk ?_ ?_
  · have h2 : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞
        (fun x => (eC (a * (x 2 / ℓ + β (SolidTorus.planeOf x))) : ℂ)) (SolidTorus.planeOf ⁻¹' O) :=
      hcoe.comp_contMDiffOn (contMDiff_eC.comp_contMDiffOn
        (contDiffOn_const.mul ht).contMDiffOn)
    exact Analysis.Complex.contMDiff_mul_prod.comp_contMDiffOn (hω.contMDiffOn.prodMk_space h2)
  · exact contMDiff_eC.comp_contMDiffOn (contDiffOn_const.mul ht).contMDiffOn

theorem isLocalDiffeomorphAt_hypTubeLift {g : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O)
    (hg : ContDiffOn ℝ ∞ g O) (a : ℤ) {P : ℕ} (hP : P ≠ 0) {ℓ : ℝ} (hℓ : ℓ ≠ 0) {β : ℂ → ℝ}
    (hβ : ContDiffOn ℝ ∞ β O) {p : ModelCoordinates} (hp : SolidTorus.planeOf p ∈ O)
    (hdg : Function.Injective (fderiv ℝ g (SolidTorus.planeOf p))) :
    IsLocalDiffeomorphAt (𝓡 3) PlaneCircleModel ∞
      (fun x => (g (SolidTorus.planeOf x) * (eC (a * (x 2 / ℓ + β (SolidTorus.planeOf x))) : ℂ),
        eC (P * (x 2 / ℓ + β (SolidTorus.planeOf x))))) p := by
  set U : Set ModelCoordinates := SolidTorus.planeOf ⁻¹' O with hUdef
  have hU : IsOpen U := hO.preimage ScrewGroup.contDiff_planeOf.continuous
  have hGs : ContMDiffOn (𝓡 3) PlaneCircleModel ∞
      (fun x => (g (SolidTorus.planeOf x) * (eC (a * (x 2 / ℓ + β (SolidTorus.planeOf x))) : ℂ),
        eC (P * (x 2 / ℓ + β (SolidTorus.planeOf x))))) U := contMDiffOn_hypTubeLift hg a P ℓ hβ
  have hgd : HasFDerivAt g (fderiv ℝ g (SolidTorus.planeOf p)) (SolidTorus.planeOf p) :=
    ((hg.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hωf : HasFDerivAt (fun x => g (SolidTorus.planeOf x)) (fderiv ℝ g (SolidTorus.planeOf p) ∘L planeOfL) p :=
    hgd.comp p (hasFDerivAt_planeOf p)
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
      (eC ((a : ℝ) * (p 2 / ℓ + β (SolidTorus.planeOf p))) : ℂ) *
        fderiv ℝ g (SolidTorus.planeOf p) (planeOfL w) = 0 := hw1
  rw [hL₁v] at h1
  have hzw : planeOfL w = 0 := by
    have hat : ((((a : ℝ) • Lt) w : ℝ) : ℂ) = 0 := by
      have e : (((a : ℝ) • Lt) w) = (a : ℝ) * Lt w := rfl
      rw [e, htw0, mul_zero, ofReal_zero]
    rw [hat, mul_zero, mul_zero, zero_add] at h1
    have hd0 : fderiv ℝ g (SolidTorus.planeOf p) (planeOfL w) = 0 :=
      (mul_eq_zero.mp h1).resolve_left (Circle.coe_ne_zero _)
    exact hdg (hd0.trans (map_zero _).symm)
  have hzw' := hzw
  rw [planeOfL_apply] at hzw'
  obtain ⟨h0, h1'⟩ := planeOf_eq_zero hzw'
  have h2' : w 2 = 0 := by
    have := htw0
    rw [hLt, add_apply, ContinuousLinearMap.comp_apply, hzw, map_zero,
      add_zero] at this
    change ℓ⁻¹ * w 2 = 0 at this
    exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hℓ)
  exact eq_zero_of_coords h0 h1' h2'

theorem hyp_base_le {m : ConnectionModel} (hm : m = .hyperbolicProduct ∨ m = .universalSL2) :
    m.baseCurvature ≤ 0 := by
  rcases hm with rfl | rfl <;> norm_num [ConnectionModel.baseCurvature]

def pnatOf {p : ℕ} (h : 2 ≤ p) : ℕ+ := ⟨p, by omega⟩

theorem coe_pnatOf {p : ℕ} (h : 2 ≤ p) : ((pnatOf h : ℕ) : ℝ) = p := rfl

structure HypDatum where
  σ : CompactShape
  hσ : σ.curv = .hyperbolic
  D : σ.FoldData
  q₁ : ℤ
  q₂ : ℤ
  q₃ : ℤ
  a₁ : ℤ
  a₂ : ℤ
  a₃ : ℤ
  b₁ : ℤ
  b₂ : ℤ
  b₃ : ℤ
  bez₁ : (σ.p₁ : ℤ) * b₁ - a₁ * q₁ = 1
  bez₂ : (σ.p₂ : ℤ) * b₂ - a₂ * q₂ = 1
  bez₃ : (σ.p₃ : ℤ) * b₃ - a₃ * q₃ = 1
  m : ConnectionModel
  hm : m = .hyperbolicProduct ∨ m = .universalSL2
  ℓ : ℝ
  ℓ_ne : ℓ ≠ 0
  ψ₁ : ℂ → ℝ
  ψ₂ : ℂ → ℝ
  contDiffOn_ψ₁ : ContDiffOn ℝ ∞ ψ₁ (Metric.ball 0 1)
  contDiffOn_ψ₂ : ContDiffOn ℝ ∞ ψ₂ (Metric.ball 0 1)
  two_screwOne : ∀ x : ModelCoordinates,
    screwAt m (hyp_base_le hm) (hypVertex σ.vertexOne) (pnatOf σ.two_le_p₁) q₁ ℓ x 2 =
      x 2 - ℓ * q₁ / (pnatOf σ.two_le_p₁ : ℕ) +
        ψ₁ (hb (screwAt m (hyp_base_le hm) (hypVertex σ.vertexOne) (pnatOf σ.two_le_p₁) q₁ ℓ x)) -
          ψ₁ (hb x)
  two_screwTwo : ∀ x : ModelCoordinates,
    screwAt m (hyp_base_le hm) (hypVertex σ.vertexTwo) (pnatOf σ.two_le_p₂) q₂ ℓ x 2 =
      x 2 - ℓ * q₂ / (pnatOf σ.two_le_p₂ : ℕ) +
        ψ₂ (hb (screwAt m (hyp_base_le hm) (hypVertex σ.vertexTwo) (pnatOf σ.two_le_p₂) q₂ ℓ x)) -
          ψ₂ (hb x)
  ψ₂_conj : ∀ w : ℂ, ‖w‖ < 1 → ψ₂ (conj w) = -ψ₂ w
  ψ₁_refl : ∀ w : ℂ, ‖w‖ < 1 → ψ₁ (σ.refl 1 w) = -ψ₁ w
  wallTwo : ∀ w : ℂ, ‖w‖ < 1 → (ψ₁ w - ψ₂ w) + (ψ₁ (σ.refl 2 w) - ψ₂ (σ.refl 2 w)) =
    ℓ * -((q₁ : ℝ) / σ.p₁ + (q₂ : ℝ) / σ.p₂ + (q₃ : ℝ) / σ.p₃)

namespace HypDatum

variable (K : HypDatum)

def k₁ : ℝ := (K.q₁ : ℝ) / K.σ.p₁

def k₂ : ℝ := (K.q₂ : ℝ) / K.σ.p₂

def k₃ : ℝ := (K.q₃ : ℝ) / K.σ.p₃

def phase : HypPhase := ⟨K.k₁, K.k₂, K.k₃, K.ℓ, K.ψ₁, K.ψ₂⟩

def c₀ : ℝ := K.ℓ * (K.k₁ + K.k₂)

def psiC (z : ℂ) : Circle := Circle.exp (-(K.phase.theta z (K.D.f z)))

def liftP (x : ModelCoordinates) : ℂ × Circle :=
  (K.D.f (hb x), eC (x 2 / K.ℓ) * K.psiC (hb x))

protected def liftM (x : ModelCoordinates) : ℂ × Circle := conjPair (K.liftP (ClosedTriangleGeometryFlatLifts.reflectMap K.c₀ x))

def betaOne (z : ℂ) : ℝ :=
  -(K.ψ₁ z / K.ℓ) -
    (K.k₂ * phaseArg (-(3 / 2)) (CompactShape.sphApexOne K.σ z) - Real.pi * K.phase.e) / (2 * Real.pi)

def betaTwo (z : ℂ) : ℝ :=
  -(K.ψ₂ z / K.ℓ) - K.k₁ * phaseArg (3 / 2) (CompactShape.sphApexTwo K.σ z) / (2 * Real.pi)

def betaThree : ℝ := K.k₃ + K.phase.e / 2

def sOne (x : ModelCoordinates) : ℝ := x 2 / K.ℓ + K.betaOne (hb x)

def sTwo (x : ModelCoordinates) : ℝ := x 2 / K.ℓ + K.betaTwo (hb x)

def sThree (x : ModelCoordinates) : ℝ := x 2 / K.ℓ + K.betaThree

def tubeOne (x : ModelCoordinates) : ℂ × Circle :=
  (K.σ.rotOne (hb x) * (eC (K.a₁ * K.sOne x) : ℂ), eC (K.σ.p₁ * K.sOne x))

def tubeTwo (x : ModelCoordinates) : ℂ × Circle :=
  (K.σ.rotTwo (hb x) * (eC (K.a₂ * K.sTwo x) : ℂ), eC (K.σ.p₂ * K.sTwo x))

def tubeThree (x : ModelCoordinates) : ℂ × Circle :=
  ((Circle.exp (Real.pi / K.σ.p₃) : ℂ) * hb x * (eC (K.a₃ * K.sThree x) : ℂ),
    eC (K.σ.p₃ * K.sThree x))

theorem p₁_pos : 0 < K.σ.p₁ := by have := K.σ.two_le_p₁; omega

theorem p₂_pos : 0 < K.σ.p₂ := by have := K.σ.two_le_p₂; omega

theorem p₃_pos : 0 < K.σ.p₃ := by have := K.σ.two_le_p₃; omega

theorem k₁_mul : K.k₁ * K.σ.p₁ = K.q₁ := by
  rw [k₁, div_mul_cancel₀ _ (by exact_mod_cast K.p₁_pos.ne')]

theorem k₂_mul : K.k₂ * K.σ.p₂ = K.q₂ := by
  rw [k₂, div_mul_cancel₀ _ (by exact_mod_cast K.p₂_pos.ne')]

theorem k₃_mul : K.k₃ * K.σ.p₃ = K.q₃ := by
  rw [k₃, div_mul_cancel₀ _ (by exact_mod_cast K.p₃_pos.ne')]

theorem phase_e : K.phase.e = -(K.k₁ + K.k₂ + K.k₃) := rfl

@[simp] theorem phase_k₁ : K.phase.k₁ = K.k₁ := rfl

@[simp] theorem phase_k₂ : K.phase.k₂ = K.k₂ := rfl

@[simp] theorem phase_k₃ : K.phase.k₃ = K.k₃ := rfl

@[simp] theorem phase_ℓ : K.phase.ℓ = K.ℓ := rfl

@[simp] theorem phase_ψ₁ : K.phase.ψ₁ = K.ψ₁ := rfl

@[simp] theorem phase_ψ₂ : K.phase.ψ₂ = K.ψ₂ := rfl

theorem wallTwo' {w : ℂ} (hw : ‖w‖ < 1) :
    (K.phase.ψ₁ w - K.phase.ψ₂ w) + (K.phase.ψ₁ (K.σ.refl 2 w) - K.phase.ψ₂ (K.σ.refl 2 w)) =
      K.phase.ℓ * K.phase.e := K.wallTwo w hw

theorem norm_rotOne_pow_le {z : ℂ} (hd : z ∈ ClosedTriangleGeometryHypDiscs.discOne K.D) : ‖K.σ.rotOne z‖ ^ K.σ.p₁ ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) ((le_of_lt hd.2).trans (by linarith [ClosedTriangleGeometryHypDiscs.radOne_le_half K.D]))

theorem norm_rotTwo_pow_le {z : ℂ} (hd : z ∈ ClosedTriangleGeometryHypDiscs.discTwo K.D) : ‖K.σ.rotTwo z‖ ^ K.σ.p₂ ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) ((le_of_lt hd.2).trans (by linarith [ClosedTriangleGeometryHypDiscs.radTwo_le_half K.D]))

theorem liftP_eq_seamFwd_tubeOne {x : ModelCoordinates} (hd : hb x ∈ ClosedTriangleGeometryHypDiscs.discOne K.D)
    (hs : K.σ.rotOne (hb x) ≠ 0 ∧ -(K.σ.θ₁ / 2) < arg (K.σ.rotOne (hb x)) ∧
      arg (K.σ.rotOne (hb x)) < 3 * K.σ.θ₁ / 2) :
    K.liftP x = seamFwd ((3 / 2 : ℝ) : ℂ) K.σ.p₁ K.σ.p₁ K.q₁ K.a₁ K.b₁ (K.tubeOne x) := by
  obtain ⟨hne, h1, h2⟩ := hs
  obtain ⟨b1, b2⟩ := Complex.mul_arg_bounds (_root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactShape.θ₁_mul_sph K.σ) h1 h2
  set z := hb x with hz
  set η := K.σ.rotOne z with hη
  have hap := seamFwd_apex (c := ((3 / 2 : ℝ) : ℂ)) (P := K.σ.p₁) (p := K.σ.p₁) (q := K.q₁)
    (a := K.a₁) (b := K.b₁) K.bez₁ rfl η hne (K.sOne x)
  have hfz : K.D.f z = 3 / 2 + η ^ K.σ.p₁ / 2 := (ClosedTriangleGeometryHypDiscs.f_of_mem_discOne K.hσ hd).2
  have hθ := K.phase.theta_vertexOne (z := z) hfz hne (K.norm_rotOne_pow_le hd) b1 b2.le
  unfold tubeOne
  change _ = seamFwd ((3 / 2 : ℝ) : ℂ) K.σ.p₁ K.σ.p₁ K.q₁ K.a₁ K.b₁
    (η * (Circle.exp (2 * Real.pi * (K.a₁ * K.sOne x)) : ℂ),
      Circle.exp (2 * Real.pi * (K.σ.p₁ * K.sOne x)))
  rw [hap]
  unfold liftP
  rw [← hz]
  congr 1
  · rw [hfz]
    push_cast
    ring
  have hapex : CompactShape.sphApexOne K.σ z = 3 / 2 + η ^ K.σ.p₁ / 2 := rfl
  rw [psiC, hθ, hfz, show ∀ z : ℂ, unitOf z = Complex.unitOf z from fun z => rfl, Complex.unitOf_zpow_eq_exp_arg hne, eC, ← Circle.exp_add, ← Circle.exp_add]
  congr 1
  have hk := K.k₁_mul
  have hℓ := K.ℓ_ne
  simp only [sOne, betaOne, ← hz, hapex, phase_k₁, phase_k₂, phase_ℓ, phase_ψ₁]
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  push_cast
  field_simp
  linear_combination (-(K.ℓ * arg η)) * hk

theorem liftP_eq_seamFwd_tubeTwo {x : ModelCoordinates} (hd : hb x ∈ ClosedTriangleGeometryHypDiscs.discTwo K.D)
    (hs : K.σ.rotTwo (hb x) ≠ 0 ∧ -(K.σ.θ₂ / 2) < arg (K.σ.rotTwo (hb x)) ∧
      arg (K.σ.rotTwo (hb x)) < 3 * K.σ.θ₂ / 2) :
    K.liftP x = seamFwd ((-(3 / 2) : ℝ) : ℂ) K.σ.p₂ K.σ.p₂ K.q₂ K.a₂ K.b₂ (K.tubeTwo x) := by
  obtain ⟨hne, h1, h2⟩ := hs
  obtain ⟨b1, b2⟩ := Complex.mul_arg_bounds (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactShape.θ₂_mul_sph K.σ) h1 h2
  set z := hb x with hz
  set η := K.σ.rotTwo z with hη
  have hap := seamFwd_apex (c := ((-(3 / 2) : ℝ) : ℂ)) (P := K.σ.p₂) (p := K.σ.p₂) (q := K.q₂)
    (a := K.a₂) (b := K.b₂) K.bez₂ rfl η hne (K.sTwo x)
  have hfz : K.D.f z = -(3 / 2) + η ^ K.σ.p₂ / 2 := (ClosedTriangleGeometryHypDiscs.f_of_mem_discTwo K.hσ hd).2
  have hθ := K.phase.theta_vertexTwo (z := z) hfz hne (K.norm_rotTwo_pow_le hd) b1 b2.le
  unfold tubeTwo
  change _ = seamFwd ((-(3 / 2) : ℝ) : ℂ) K.σ.p₂ K.σ.p₂ K.q₂ K.a₂ K.b₂
    (η * (Circle.exp (2 * Real.pi * (K.a₂ * K.sTwo x)) : ℂ),
      Circle.exp (2 * Real.pi * (K.σ.p₂ * K.sTwo x)))
  rw [hap]
  unfold liftP
  rw [← hz]
  congr 1
  · rw [hfz]
    push_cast
    ring
  have hapex : CompactShape.sphApexTwo K.σ z = -(3 / 2) + η ^ K.σ.p₂ / 2 := rfl
  rw [psiC, hθ, hfz, show ∀ z : ℂ, unitOf z = Complex.unitOf z from fun z => rfl, Complex.unitOf_zpow_eq_exp_arg hne, eC, ← Circle.exp_add, ← Circle.exp_add]
  congr 1
  have hk := K.k₂_mul
  have hℓ := K.ℓ_ne
  simp only [sTwo, betaTwo, ← hz, hapex, phase_k₁, phase_k₂, phase_ℓ, phase_ψ₂]
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  push_cast
  field_simp
  linear_combination (-(K.ℓ * arg η)) * hk

theorem normSq_f_of_mem_discThree {z : ℂ} (hd : z ∈ ClosedTriangleGeometryHypDiscs.discThree K.D) (h0 : z ≠ 0) :
    9 ≤ normSq (K.D.f z) := by
  have h := ClosedTriangleGeometryHypSectors.norm_f_of_mem_discThree hd h0
  rw [normSq_eq_norm_sq]
  nlinarith

theorem liftP_eq_outerFwd_tubeThree {x : ModelCoordinates} (hd : hb x ∈ ClosedTriangleGeometryHypDiscs.discThree K.D)
    (hs : hb x ≠ 0 ∧ -(K.σ.θ₃ / 2) < arg (hb x) ∧ arg (hb x) < 3 * K.σ.θ₃ / 2) :
    K.liftP x = outerFwd K.σ.p₃ K.σ.p₃ K.q₃ K.a₃ K.b₃ (K.tubeThree x) := by
  obtain ⟨hne, h1, h2⟩ := hs
  obtain ⟨b1, b2⟩ := Complex.mul_arg_bounds (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactShape.θ₃_mul K.σ) h1 h2
  set z := hb x with hz
  have hap := outerFwd_apex (P := K.σ.p₃) (p := K.σ.p₃) (q := K.q₃) (a := K.a₃) (b := K.b₃)
    K.bez₃ K.p₃_pos.ne' rfl z hne (K.sThree x)
  have hfz : K.D.f z = DifferentialGeometry.Geometry.Euclidean.compactOuterGerm K.σ.p₃ z := (ClosedTriangleGeometryHypDiscs.f_of_mem_discThree hd hne).2
  have hn9 := K.normSq_f_of_mem_discThree hd hne
  have hθ := K.phase.theta_outer (z := z) hn9
  have hzp : ‖z‖ ^ K.σ.p₃ < 7 := by
    have : ‖z‖ ^ K.σ.p₃ ≤ 1 := pow_le_one₀ (norm_nonneg _)
      ((le_of_lt hd).trans (by linarith [ClosedTriangleGeometryHypDiscs.radThree_le_half K.D]))
    linarith
  have hφ := phaseArg_compactOuterGerm hne hzp b1.le b2
  unfold tubeThree
  change _ = outerFwd K.σ.p₃ K.σ.p₃ K.q₃ K.a₃ K.b₃
    ((Circle.exp (Real.pi / K.σ.p₃) : ℂ) * z *
      (Circle.exp (2 * Real.pi * (K.a₃ * K.sThree x)) : ℂ),
      Circle.exp (2 * Real.pi * (K.σ.p₃ * K.sThree x)))
  rw [hap]
  unfold liftP
  rw [← hz]
  congr 1
  rw [psiC, hθ, hfz, hφ, show ∀ z : ℂ, unitOf z = Complex.unitOf z from fun z => rfl, Complex.unitOf_zpow_eq_exp_arg hne, eC, ← Circle.exp_add,
    ← Circle.exp_add, ← Circle.exp_add]
  congr 1
  have hk := K.k₃_mul
  have hℓ := K.ℓ_ne
  have hp3 : (K.σ.p₃ : ℝ) ≠ 0 := by exact_mod_cast K.p₃_pos.ne'
  simp only [sThree, betaThree, phase_k₃, phase_e]
  push_cast
  field_simp
  linear_combination (-(Real.pi * K.ℓ) - K.σ.p₃ * K.ℓ * arg z) * hk

theorem hb_reflectMap (c : ℝ) (x : ModelCoordinates) : hb (ClosedTriangleGeometryFlatLifts.reflectMap c x) = conj (hb x) := by
  rw [hb, ClosedTriangleGeometryFlatLifts.planeOf_reflectMap, Complex.poincareDisk_conj]
  rfl

theorem liftM_eq_liftP {x : ModelCoordinates} (hV : hb x ∈ K.D.V 0)
    (hre : (K.D.f (hb x)).re < -(3 / 2)) : K.liftM x = K.liftP x := by
  set z := hb x with hz
  have hz1 : ‖z‖ < 1 := ClosedTriangleGeometryHypPatches.norm_lt_one_of_mem_V K.hσ hV
  have hfl : K.D.f (conj z) = conj (K.D.f z) := K.D.f_refl 0 z hV
  have hθ := K.phase.theta_wallZero (z := z) (z' := conj z) hre (K.ψ₂_conj z hz1)
  unfold HypDatum.liftM liftP conjPair
  rw [hb_reflectMap, ← hz, hfl, Complex.conj_conj, ClosedTriangleGeometryFlatLifts.reflectMap_two]
  congr 1
  rw [psiC, hfl, mul_inv, ← Circle.exp_neg, neg_neg, eC, eC, ← Circle.exp_neg, ← Circle.exp_add,
    psiC, ← Circle.exp_add]
  congr 1
  have hℓ := K.ℓ_ne
  simp only [c₀, phase_k₁, phase_k₂] at hθ ⊢
  field_simp
  linear_combination K.ℓ * hθ

theorem apexTwo_conj (z : ℂ) : CompactShape.sphApexTwo K.σ (conj z) = conj (CompactShape.sphApexTwo K.σ z) := by
  have hr : K.σ.rotTwo (conj z) = exp (2 * (K.σ.θ₂ : ℂ) * I) * conj (K.σ.rotTwo z) :=
    Seifert.rotTwo_refl_zero K.hσ z
  simp only [CompactShape.sphApexTwo, hr, mul_pow, _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.exp_pow_eq_one (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactShape.θ₂_mul_sph K.σ), one_mul,
    map_add, map_div₀, map_pow, map_ofNat, map_neg]

theorem apexOne_refl_one (z : ℂ) :
    CompactShape.sphApexOne K.σ (K.σ.refl 1 z) = conj (CompactShape.sphApexOne K.σ z) := by
  simp only [CompactShape.sphApexOne, Seifert.rotOne_refl_one K.hσ, map_add, map_div₀, map_pow, map_ofNat]

theorem re_apexTwo_lt {z : ℂ} (hd : z ∈ ClosedTriangleGeometryHypDiscs.discTwo K.D) : (CompactShape.sphApexTwo K.σ z).re < 3 / 2 := by
  have := ClosedTriangleGeometryHypSectors.re_f_of_mem_discTwo K.hσ hd
  rw [(ClosedTriangleGeometryHypDiscs.f_of_mem_discTwo K.hσ hd).2] at this
  change (CompactShape.sphApexTwo K.σ z).re ≤ -1 at this
  linarith

theorem re_apexOne_gt {z : ℂ} (hd : z ∈ ClosedTriangleGeometryHypDiscs.discOne K.D) : -(3 / 2) < (CompactShape.sphApexOne K.σ z).re := by
  have := ClosedTriangleGeometryHypSectors.re_f_of_mem_discOne K.hσ hd
  rw [(ClosedTriangleGeometryHypDiscs.f_of_mem_discOne K.hσ hd).2] at this
  change 1 ≤ (CompactShape.sphApexOne K.σ z).re at this
  linarith

theorem betaTwo_conj {z : ℂ} (hd : z ∈ ClosedTriangleGeometryHypDiscs.discTwo K.D) :
    K.betaTwo (conj z) = -K.betaTwo z - K.k₁ := by
  simp only [betaTwo, K.apexTwo_conj, phaseArg_conj_of_gt (K.re_apexTwo_lt hd),
    K.ψ₂_conj z hd.1]
  have hℓ := K.ℓ_ne
  field_simp
  ring

theorem betaOne_refl_one {z : ℂ} (hd : z ∈ ClosedTriangleGeometryHypDiscs.discOne K.D) :
    K.betaOne (K.σ.refl 1 z) = -K.betaOne z + K.phase.e := by
  simp only [betaOne, K.apexOne_refl_one, phaseArg_conj_of_lt (K.re_apexOne_gt hd),
    K.ψ₁_refl z hd.1]
  have hℓ := K.ℓ_ne
  field_simp
  ring

theorem conjPair_tubeTwo_reflect {x : ModelCoordinates} (hd : hb x ∈ ClosedTriangleGeometryHypDiscs.discTwo K.D) :
    conjPair (K.tubeTwo (ClosedTriangleGeometryFlatLifts.reflectMap K.c₀ x)) = K.tubeTwo x := by
  set z := hb x with hz
  have hβ := K.betaTwo_conj hd
  have hk := K.k₂_mul
  have hℓ := K.ℓ_ne
  have hθp := Real.eq_pi_div_of_mul_eq_pi K.p₂_pos (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactShape.θ₂_mul_sph K.σ)
  have hsum : K.sTwo (ClosedTriangleGeometryFlatLifts.reflectMap K.c₀ x) = -K.sTwo x + K.k₂ := by
    simp only [sTwo, hb_reflectMap, ClosedTriangleGeometryFlatLifts.reflectMap_two, ← hz, hβ, c₀]
    field_simp
    ring
  unfold tubeTwo conjPair
  rw [hsum, hb_reflectMap, ← hz]
  apply Prod.ext
  · change conj (K.σ.rotTwo (conj z) * (eC (K.a₂ * (-K.sTwo x + K.k₂)) : ℂ)) =
      K.σ.rotTwo z * (eC (K.a₂ * K.sTwo x) : ℂ)
    have hr : K.σ.rotTwo (conj z) = exp (2 * (K.σ.θ₂ : ℂ) * I) * conj (K.σ.rotTwo z) :=
      Seifert.rotTwo_refl_zero K.hσ z
    have e1 : conj (exp (2 * (K.σ.θ₂ : ℂ) * I)) = (Circle.exp (-(2 * K.σ.θ₂)) : ℂ) := by
      rw [Circle.coe_exp, ← Complex.exp_conj]
      congr 1
      rw [map_mul, map_mul, conj_I, conj_ofReal, map_ofNat]
      push_cast
      ring
    rw [hr, map_mul, map_mul, Complex.conj_conj, e1, ← Circle.coe_inv_eq_conj, ← eC_neg]
    have key : Circle.exp (-(2 * K.σ.θ₂)) * eC (-(K.a₂ * (-K.sTwo x + K.k₂))) =
        eC (K.a₂ * K.sTwo x) := by
      rw [eC, eC, ← Circle.exp_add]
      have hb : ((K.σ.p₂ : ℝ) * K.b₂ - K.a₂ * K.q₂) = 1 := by exact_mod_cast K.bez₂
      have : -(2 * K.σ.θ₂) + 2 * Real.pi * -(K.a₂ * (-K.sTwo x + K.k₂)) =
          2 * Real.pi * (K.a₂ * K.sTwo x) + ((-K.b₂ : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hθp, k₂]
        have hp0 : (K.σ.p₂ : ℝ) ≠ 0 := by exact_mod_cast K.p₂_pos.ne'
        push_cast
        field_simp
        linear_combination hb
      rw [this, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    have := congrArg (fun w : Circle => (w : ℂ) * K.σ.rotTwo z) key
    simp only [Circle.coe_mul] at this
    linear_combination this
  · change (eC (K.σ.p₂ * (-K.sTwo x + K.k₂)))⁻¹ = eC (K.σ.p₂ * K.sTwo x)
    rw [← eC_neg]
    have : -(K.σ.p₂ * (-K.sTwo x + K.k₂)) = K.σ.p₂ * K.sTwo x + ((-K.q₂ : ℤ) : ℝ) := by
      push_cast
      linear_combination -hk
    rw [this, eC_add, eC_int, mul_one]

theorem conjPair_tubeThree_reflect (x : ModelCoordinates) :
    conjPair (K.tubeThree (ClosedTriangleGeometryFlatLifts.reflectMap K.c₀ x)) = K.tubeThree x := by
  have hk := K.k₃_mul
  have hℓ := K.ℓ_ne
  have hsum : K.sThree (ClosedTriangleGeometryFlatLifts.reflectMap K.c₀ x) = -K.sThree x + K.k₃ := by
    simp only [sThree, betaThree, ClosedTriangleGeometryFlatLifts.reflectMap_two, c₀, phase_e]
    field_simp
    ring
  unfold tubeThree conjPair
  rw [hsum, hb_reflectMap]
  apply Prod.ext
  · change conj ((Circle.exp (Real.pi / K.σ.p₃) : ℂ) * conj (hb x) *
      (eC (K.a₃ * (-K.sThree x + K.k₃)) : ℂ)) =
      (Circle.exp (Real.pi / K.σ.p₃) : ℂ) * hb x * (eC (K.a₃ * K.sThree x) : ℂ)
    rw [map_mul, map_mul, Complex.conj_conj, ← Circle.coe_inv_eq_conj, ← Circle.coe_inv_eq_conj,
      ← Circle.exp_neg, ← eC_neg]
    have key : Circle.exp (-(Real.pi / K.σ.p₃)) * eC (-(K.a₃ * (-K.sThree x + K.k₃))) =
        Circle.exp (Real.pi / K.σ.p₃) * eC (K.a₃ * K.sThree x) := by
      rw [eC, eC, ← Circle.exp_add, ← Circle.exp_add]
      have hb : ((K.σ.p₃ : ℝ) * K.b₃ - K.a₃ * K.q₃) = 1 := by exact_mod_cast K.bez₃
      have : -(Real.pi / K.σ.p₃) + 2 * Real.pi * -(K.a₃ * (-K.sThree x + K.k₃)) =
          (Real.pi / K.σ.p₃ + 2 * Real.pi * (K.a₃ * K.sThree x)) +
            ((-K.b₃ : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [k₃]
        have hp0 : (K.σ.p₃ : ℝ) ≠ 0 := by exact_mod_cast K.p₃_pos.ne'
        push_cast
        field_simp
        linear_combination 2 * hb
      rw [this, Circle.exp_add _ (((-K.b₃ : ℤ) : ℝ) * (2 * Real.pi)), Circle.exp_int_mul_two_pi,
        mul_one]
    have := congrArg (fun w : Circle => (w : ℂ) * hb x) key
    simp only [Circle.coe_mul] at this
    linear_combination this
  · change (eC (K.σ.p₃ * (-K.sThree x + K.k₃)))⁻¹ = eC (K.σ.p₃ * K.sThree x)
    rw [← eC_neg]
    have : -(K.σ.p₃ * (-K.sThree x + K.k₃)) = K.σ.p₃ * K.sThree x + ((-K.q₃ : ℤ) : ℝ) := by
      push_cast
      linear_combination -hk
    rw [this, eC_add, eC_int, mul_one]

def rotThreeInv (x : ModelCoordinates) : ModelCoordinates :=
  SolidTorus.ofPlane ((Circle.exp (2 * K.σ.θ₃) : ℂ) * SolidTorus.planeOf x) (x 2 + K.ℓ * K.k₃)

theorem hb_rotThreeInv (x : ModelCoordinates) :
    hb (K.rotThreeInv x) = K.σ.refl 1 (conj (hb x)) := by
  rw [rotThreeInv, hb, SolidTorus.planeOf_ofPlane, Complex.poincareDisk_mul_circle]
  change (Circle.exp (2 * K.σ.θ₃) : ℂ) * hb x = exp (2 * (K.σ.θ₃ : ℂ) * I) * conj (conj (hb x))
  rw [Complex.conj_conj, Circle.coe_exp]
  push_cast
  ring_nf

theorem conjPair_tubeOne_reflect {x : ModelCoordinates} (hd : conj (hb x) ∈ ClosedTriangleGeometryHypDiscs.discOne K.D) :
    conjPair (K.tubeOne (ClosedTriangleGeometryFlatLifts.reflectMap K.c₀ x)) = K.tubeOne (K.rotThreeInv x) := by
  set w := conj (hb x) with hw
  have hβ := K.betaOne_refl_one hd
  have hℓ := K.ℓ_ne
  have hsum : K.sOne (ClosedTriangleGeometryFlatLifts.reflectMap K.c₀ x) = -K.sOne (K.rotThreeInv x) := by
    simp only [sOne, hb_reflectMap, ClosedTriangleGeometryFlatLifts.reflectMap_two, K.hb_rotThreeInv, ← hw, hβ, c₀, phase_e]
    simp only [rotThreeInv, SolidTorus.ofPlane_apply_two]
    field_simp
    ring
  unfold tubeOne conjPair
  rw [hsum, hb_reflectMap, ← hw]
  apply Prod.ext
  · change conj (K.σ.rotOne w * (eC (K.a₁ * -K.sOne (K.rotThreeInv x)) : ℂ)) =
      K.σ.rotOne (hb (K.rotThreeInv x)) * (eC (K.a₁ * K.sOne (K.rotThreeInv x)) : ℂ)
    rw [map_mul, ← Circle.coe_inv_eq_conj, ← eC_neg, K.hb_rotThreeInv, ← hw,
      Seifert.rotOne_refl_one K.hσ]
    congr 3
    ring
  · change (eC (K.σ.p₁ * -K.sOne (K.rotThreeInv x)))⁻¹ = eC (K.σ.p₁ * K.sOne (K.rotThreeInv x))
    rw [← eC_neg]
    congr 1
    ring

section Smooth

omit K in
theorem mainSet_ne_vertex {σ : CompactShape} (hσ : σ.curv = .hyperbolic) {D : σ.FoldData} {z : ℂ}
    (hm : z ∈ ClosedTriangleGeometryHypPatches.mainSet D) : z ≠ σ.vertexOne ∧ z ≠ σ.vertexTwo := by
  have hk := ClosedTriangleGeometryHypPatches.kap_pos D hσ
  rcases hm with ((h | h) | h) | h
  · exact ⟨(σ.ne_of_mem_openTriangle h).2.1, (σ.ne_of_mem_openTriangle h).2.2⟩
  · obtain ⟨-, -, h2, -⟩ := h
    constructor <;> rintro rfl
    · rw [σ.wallSide_two_vertexOne] at h2; linarith
    · rw [CompactFoldHypTriangle.wallSide_two_vertexTwo hσ] at h2; linarith
  · obtain ⟨-, h0, h2, -⟩ := h
    constructor <;> rintro rfl
    · rw [σ.wallSide_two_vertexOne] at h2; linarith
    · rw [CompactShape.wallSide_zero_vertexTwo_sph] at h0; linarith
  · obtain ⟨-, h0, h1, -⟩ := h
    constructor <;> rintro rfl
    · rw [CompactShape.wallSide_one_vertexOne_sph] at h1; linarith
    · rw [CompactShape.wallSide_zero_vertexTwo_sph] at h0; linarith

omit K in
theorem mainSet_phase {σ : CompactShape} {D : σ.FoldData} {z : ℂ}
    (hm : z ∈ ClosedTriangleGeometryHypPatches.mainSet D) : D.f z ∈ phaseDomain (3 / 2) ∧ D.f z ∈ phaseDomain (-(3 / 2)) ∧
      (D.f z ∈ phaseDomain 0 ∨ normSq (D.f z) < 121 / 16) := by
  rcases hm with ((h | h) | h) | h
  · have := D.im_f_pos h.1 h.2
    exact ⟨mem_phaseDomain_iff.2 (Or.inl this), mem_phaseDomain_iff.2 (Or.inl this),
      Or.inl (mem_phaseDomain_iff.2 (Or.inl this))⟩
  · have hre := h.2.2.2.2.2.1
    exact ⟨mem_phaseDomain_of_re_ne (by linarith), mem_phaseDomain_of_re_ne (by linarith),
      Or.inl (mem_phaseDomain_of_re_ne (by linarith))⟩
  · have hre := h.2.2.2.2.2.1
    exact ⟨mem_phaseDomain_of_re_ne (by linarith), mem_phaseDomain_of_re_ne (by linarith),
      Or.inl (mem_phaseDomain_of_re_ne (by linarith))⟩
  · have h1 := h.2.2.2.2.2.1
    have h2 := h.2.2.2.2.2.2.1
    have h3 := h.2.2.2.2.2.2.2.1
    exact ⟨mem_phaseDomain_of_re_ne (by linarith), mem_phaseDomain_of_re_ne (by linarith),
      Or.inr (by linarith)⟩

theorem norm_lt_one_of_mem_U {z : ℂ} (hz : z ∈ K.D.U) : ‖z‖ < 1 := by
  have := K.D.U_subset_plane hz
  rw [CompactShape.plane_hyp K.hσ, mem_ball_zero_iff] at this
  exact this

theorem contMDiffOn_psiC : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 1) ∞ K.psiC (ClosedTriangleGeometryHypPatches.mainSet K.D) := by
  intro z hz
  have hU := ClosedTriangleGeometryHypPatches.mainSet_subset_U K.D hz
  have hb : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (K.norm_lt_one_of_mem_U hU)
  have hf : ContDiffAt ℝ ∞ K.D.f z := K.D.contDiffOn_f.contDiffAt (K.D.isOpen_U.mem_nhds hU)
  obtain ⟨h1, h2, h3⟩ := mainSet_phase hz
  have hθ := K.phase.contDiffAt_theta (z₀ := z) h1 h2 h3
    (K.contDiffOn_ψ₁.contDiffAt (Metric.isOpen_ball.mem_nhds hb))
    (K.contDiffOn_ψ₂.contDiffAt (Metric.isOpen_ball.mem_nhds hb))
  have hc : ContDiffAt ℝ ∞ (fun w => -(K.phase.theta w (K.D.f w))) z :=
    (hθ.comp z (contDiffAt_id.prodMk hf)).neg
  exact (contMDiff_circleExp.contMDiffAt.comp z hc.contMDiffAt).contMDiffWithinAt

theorem isLocalDiffeomorphAt_liftP {x : ModelCoordinates} (hm : hb x ∈ ClosedTriangleGeometryHypPatches.mainSet K.D) :
    IsLocalDiffeomorphAt (𝓡 3) PlaneCircleModel ∞ K.liftP x := by
  obtain ⟨hne1, hne2⟩ := mainSet_ne_vertex K.hσ hm
  have hU := ClosedTriangleGeometryHypPatches.mainSet_subset_U K.D hm
  set O := Complex.poincareDisk ⁻¹' ClosedTriangleGeometryHypPatches.mainSet K.D with hO
  have hOo : IsOpen O := (ClosedTriangleGeometryHypPatches.isOpen_mainSet K.hσ).preimage Complex.contDiff_poincareDisk.continuous
  have hmaps : MapsTo Complex.poincareDisk O (ClosedTriangleGeometryHypPatches.mainSet K.D) := fun p hp => hp
  have hfO : ContDiffOn ℝ ∞ (K.D.f ∘ Complex.poincareDisk) O :=
    (K.D.contDiffOn_f.mono (ClosedTriangleGeometryHypPatches.mainSet_subset_U K.D)).comp Complex.contDiff_poincareDisk.contDiffOn hmaps
  have hΨ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 1) ∞ (K.psiC ∘ Complex.poincareDisk) O :=
    K.contMDiffOn_psiC.comp Complex.contDiff_poincareDisk.contMDiff.contMDiffOn hmaps
  have hfd : DifferentiableAt ℝ K.D.f (Complex.poincareDisk (SolidTorus.planeOf x)) :=
    (K.D.contDiffOn_f.contDiffAt (K.D.isOpen_U.mem_nhds hU)).differentiableAt (by simp)
  have hdet : (fderiv ℝ (K.D.f ∘ Complex.poincareDisk) (SolidTorus.planeOf x)).det ≠ 0 := by
    rw [Analysis.det_fderiv_comp_poincareDisk hfd]
    exact mul_ne_zero (K.D.det_fderiv_pos _ hU hne1 hne2).ne'
      (Complex.det_fderiv_poincareDisk_ne_zero _)
  exact DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.isLocalDiffeomorphAt_flatBaseLift hOo hfO hΨ K.ℓ_ne hm hdet

theorem isLocalDiffeomorphAt_liftM {x : ModelCoordinates}
    (hm : conj (hb x) ∈ ClosedTriangleGeometryHypPatches.mainSet K.D) :
    IsLocalDiffeomorphAt (𝓡 3) PlaneCircleModel ∞ K.liftM x := by
  have hm' : hb (ClosedTriangleGeometryFlatLifts.reflectDiffeo K.c₀ x) ∈ ClosedTriangleGeometryHypPatches.mainSet K.D := by
    rw [ClosedTriangleGeometryFlatLifts.reflectDiffeo_apply, hb_reflectMap]; exact hm
  have h1 := IsLocalDiffeomorphAt.comp (hf := (ClosedTriangleGeometryFlatLifts.reflectDiffeo K.c₀).isLocalDiffeomorph x)
    (hg := K.isLocalDiffeomorphAt_liftP hm')
  exact IsLocalDiffeomorphAt.comp (hf := h1) (hg := Seifert.FilledPantsGeometryOverlap.conjPairDiffeo.isLocalDiffeomorph _)

theorem hasDerivAt_rotOne {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt K.σ.rotOne d z := by
  have hd := CompactFoldHypShape.one_sub_conj_vertexOne_mul_ne_zero K.hσ hz
  have hm := (by
    convert Complex.hasDerivAt_diskMoebius hd using 1
    rw [Complex.normSq_eq_conj_mul_self] : HasDerivAt (Complex.diskMoebius K.σ.vertexOne)
      ((1 - conj K.σ.vertexOne * K.σ.vertexOne) / (1 - conj K.σ.vertexOne * z) ^ 2) z)
  have e : K.σ.rotOne = fun w => -exp (-((K.σ.θ₃ : ℂ) * I)) * Complex.diskMoebius K.σ.vertexOne w :=
    funext (CompactFoldHypShape.rotOne_eq_mul_mob K.hσ)
  refine ⟨_, ?_, e ▸ hm.const_mul (-exp (-((K.σ.θ₃ : ℂ) * I)))⟩
  have hv : (1 : ℂ) - conj K.σ.vertexOne * K.σ.vertexOne ≠ 0 :=
    Complex.one_sub_conj_mul_self_ne_zero (CompactFoldHypShape.normSq_vertexOne_ne_one K.hσ)
  exact mul_ne_zero (neg_ne_zero.2 (Complex.exp_ne_zero _)) (div_ne_zero hv (pow_ne_zero 2 hd))

theorem hasDerivAt_rotTwo {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt K.σ.rotTwo d z := by
  have hd : 1 - conj K.σ.vertexTwo * z ≠ 0 := by
    rw [(show conj K.σ.vertexTwo = K.σ.vertexTwo from Complex.conj_ofReal _)]
    exact CompactFoldHypShape.one_sub_vertexTwo_mul_ne_zero K.hσ hz
  have hm := (by
    convert Complex.hasDerivAt_diskMoebius hd using 1
    rw [Complex.normSq_eq_conj_mul_self] : HasDerivAt (Complex.diskMoebius K.σ.vertexTwo)
      ((1 - conj K.σ.vertexTwo * K.σ.vertexTwo) / (1 - conj K.σ.vertexTwo * z) ^ 2) z)
  have e : K.σ.rotTwo = fun w => -exp ((K.σ.θ₂ : ℂ) * I) * Complex.diskMoebius K.σ.vertexTwo w :=
    funext (CompactFoldHypShape.rotTwo_eq_mul_mob K.hσ)
  refine ⟨_, ?_, e ▸ hm.const_mul (-exp ((K.σ.θ₂ : ℂ) * I))⟩
  have hv : (1 : ℂ) - conj K.σ.vertexTwo * K.σ.vertexTwo ≠ 0 :=
    Complex.one_sub_conj_mul_self_ne_zero (CompactFoldHypShape.normSq_vertexTwo_ne_one K.hσ)
  exact mul_ne_zero (neg_ne_zero.2 (Complex.exp_ne_zero _)) (div_ne_zero hv (pow_ne_zero 2 hd))

theorem contDiffOn_rotOne : ContDiffOn ℝ ∞ K.σ.rotOne (Metric.ball 0 1) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  have hm := Complex.contDiffAt_diskMoebius (CompactFoldHypShape.one_sub_conj_vertexOne_mul_ne_zero K.hσ hz)
  have e : K.σ.rotOne = fun w => -exp (-((K.σ.θ₃ : ℂ) * I)) * Complex.diskMoebius K.σ.vertexOne w :=
    funext (CompactFoldHypShape.rotOne_eq_mul_mob K.hσ)
  rw [e]
  exact (contDiffAt_const.mul hm).contDiffWithinAt

theorem contDiffOn_rotTwo : ContDiffOn ℝ ∞ K.σ.rotTwo (Metric.ball 0 1) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  have hd : 1 - conj K.σ.vertexTwo * z ≠ 0 := by
    rw [(show conj K.σ.vertexTwo = K.σ.vertexTwo from Complex.conj_ofReal _)]
    exact CompactFoldHypShape.one_sub_vertexTwo_mul_ne_zero K.hσ hz
  have hm := Complex.contDiffAt_diskMoebius hd
  have e : K.σ.rotTwo = fun w => -exp ((K.σ.θ₂ : ℂ) * I) * Complex.diskMoebius K.σ.vertexTwo w :=
    funext (CompactFoldHypShape.rotTwo_eq_mul_mob K.hσ)
  rw [e]
  exact (contDiffAt_const.mul hm).contDiffWithinAt

theorem contDiffOn_betaOne : ContDiffOn ℝ ∞ K.betaOne (ClosedTriangleGeometryHypDiscs.discOne K.D) := by
  intro z hz
  have hb : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hz.1
  have hr : ContDiffAt ℝ ∞ K.σ.rotOne z :=
    K.contDiffOn_rotOne.contDiffAt (Metric.isOpen_ball.mem_nhds hb)
  have ha : ContDiffAt ℝ ∞ (CompactShape.sphApexOne K.σ) z :=
    contDiffAt_const.add ((hr.pow _).div_const _)
  have hph := contDiffAt_phaseArg (c := -(3 / 2)) (mem_phaseDomain_of_re_ne
    (ne_of_gt (K.re_apexOne_gt hz)))
  have h := hph.comp z ha
  have hψ := K.contDiffOn_ψ₁.contDiffAt (Metric.isOpen_ball.mem_nhds hb)
  exact (((hψ.div_const _).neg).sub
    (((contDiffAt_const.mul h).sub contDiffAt_const).div_const _)).contDiffWithinAt

theorem contDiffOn_betaTwo : ContDiffOn ℝ ∞ K.betaTwo (ClosedTriangleGeometryHypDiscs.discTwo K.D) := by
  intro z hz
  have hb : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hz.1
  have hr : ContDiffAt ℝ ∞ K.σ.rotTwo z :=
    K.contDiffOn_rotTwo.contDiffAt (Metric.isOpen_ball.mem_nhds hb)
  have ha : ContDiffAt ℝ ∞ (CompactShape.sphApexTwo K.σ) z :=
    contDiffAt_const.add ((hr.pow _).div_const _)
  have hph := contDiffAt_phaseArg (c := 3 / 2) (mem_phaseDomain_of_re_ne
    (ne_of_lt (K.re_apexTwo_lt hz)))
  have h := hph.comp z ha
  have hψ := K.contDiffOn_ψ₂.contDiffAt (Metric.isOpen_ball.mem_nhds hb)
  exact (((hψ.div_const _).neg).sub
    ((contDiffAt_const.mul h).div_const _)).contDiffWithinAt

theorem isLocalDiffeomorphAt_tubeOne {x : ModelCoordinates} (hd : hb x ∈ ClosedTriangleGeometryHypDiscs.discOne K.D) :
    IsLocalDiffeomorphAt (𝓡 3) PlaneCircleModel ∞ K.tubeOne x := by
  set O := Complex.poincareDisk ⁻¹' ClosedTriangleGeometryHypDiscs.discOne K.D with hO
  have hOo : IsOpen O := (ClosedTriangleGeometryHypDiscs.isOpen_discOne K.hσ).preimage Complex.contDiff_poincareDisk.continuous
  have hmaps : MapsTo Complex.poincareDisk O (Metric.ball 0 1) := fun p hp => mem_ball_zero_iff.2 hp.1
  have hg : ContDiffOn ℝ ∞ (K.σ.rotOne ∘ Complex.poincareDisk) O :=
    K.contDiffOn_rotOne.comp Complex.contDiff_poincareDisk.contDiffOn hmaps
  have hβ : ContDiffOn ℝ ∞ (K.betaOne ∘ Complex.poincareDisk) O :=
    K.contDiffOn_betaOne.comp Complex.contDiff_poincareDisk.contDiffOn (fun p hp => hp)
  obtain ⟨d, hd0, hdd⟩ := K.hasDerivAt_rotOne hd.1
  exact isLocalDiffeomorphAt_hypTubeLift hOo hg K.a₁ K.p₁_pos.ne' K.ℓ_ne hβ hd
    (Analysis.Complex.injective_fderiv_comp_poincareDisk hd0 hdd)

theorem isLocalDiffeomorphAt_tubeTwo {x : ModelCoordinates} (hd : hb x ∈ ClosedTriangleGeometryHypDiscs.discTwo K.D) :
    IsLocalDiffeomorphAt (𝓡 3) PlaneCircleModel ∞ K.tubeTwo x := by
  set O := Complex.poincareDisk ⁻¹' ClosedTriangleGeometryHypDiscs.discTwo K.D with hO
  have hOo : IsOpen O := (ClosedTriangleGeometryHypDiscs.isOpen_discTwo K.hσ).preimage Complex.contDiff_poincareDisk.continuous
  have hmaps : MapsTo Complex.poincareDisk O (Metric.ball 0 1) := fun p hp => mem_ball_zero_iff.2 hp.1
  have hg : ContDiffOn ℝ ∞ (K.σ.rotTwo ∘ Complex.poincareDisk) O :=
    K.contDiffOn_rotTwo.comp Complex.contDiff_poincareDisk.contDiffOn hmaps
  have hβ : ContDiffOn ℝ ∞ (K.betaTwo ∘ Complex.poincareDisk) O :=
    K.contDiffOn_betaTwo.comp Complex.contDiff_poincareDisk.contDiffOn (fun p hp => hp)
  obtain ⟨d, hd0, hdd⟩ := K.hasDerivAt_rotTwo hd.1
  exact isLocalDiffeomorphAt_hypTubeLift hOo hg K.a₂ K.p₂_pos.ne' K.ℓ_ne hβ hd
    (Analysis.Complex.injective_fderiv_comp_poincareDisk hd0 hdd)

theorem isLocalDiffeomorphAt_tubeThree (x : ModelCoordinates) :
    IsLocalDiffeomorphAt (𝓡 3) PlaneCircleModel ∞ K.tubeThree x := by
  have hg : ContDiffOn ℝ ∞ ((fun w => (Circle.exp (Real.pi / K.σ.p₃) : ℂ) * w) ∘ Complex.poincareDisk)
      univ := (contDiff_const.mul contDiff_id).comp Complex.contDiff_poincareDisk |>.contDiffOn
  have hdd : HasDerivAt (fun w => (Circle.exp (Real.pi / K.σ.p₃) : ℂ) * w)
      (Circle.exp (Real.pi / K.σ.p₃) : ℂ) (Complex.poincareDisk (SolidTorus.planeOf x)) := by
    simpa using (hasDerivAt_id (Complex.poincareDisk (SolidTorus.planeOf x))).const_mul
      ((Circle.exp (Real.pi / K.σ.p₃) : ℂ))
  have h := isLocalDiffeomorphAt_hypTubeLift isOpen_univ hg K.a₃ K.p₃_pos.ne' K.ℓ_ne
    (β := fun _ => K.betaThree) contDiffOn_const (mem_univ (SolidTorus.planeOf x))
    (Analysis.Complex.injective_fderiv_comp_poincareDisk (Circle.coe_ne_zero _) hdd)
  refine DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_) h
  rfl

end Smooth

section Screws

theorem base_le : K.m.baseCurvature ≤ 0 := hyp_base_le K.hm

def pOne : ℕ+ := pnatOf K.σ.two_le_p₁

def pTwo : ℕ+ := pnatOf K.σ.two_le_p₂

def pThree : ℕ+ := pnatOf K.σ.two_le_p₃

theorem coe_pOne : ((K.pOne : ℕ) : ℝ) = K.σ.p₁ := rfl

theorem coe_pTwo : ((K.pTwo : ℕ) : ℝ) = K.σ.p₂ := rfl

theorem coe_pThree : ((K.pThree : ℕ) : ℝ) = K.σ.p₃ := rfl

def screwOne : ModelCoordinates ≃ₘ⟮𝓡 3, 𝓡 3⟯ ModelCoordinates :=
  screwAt K.m K.base_le (hypVertex K.σ.vertexOne) K.pOne K.q₁ K.ℓ

def screwTwo : ModelCoordinates ≃ₘ⟮𝓡 3, 𝓡 3⟯ ModelCoordinates :=
  screwAt K.m K.base_le (hypVertex K.σ.vertexTwo) K.pTwo K.q₂ K.ℓ

def screwThree : ModelCoordinates ≃ₘ⟮𝓡 3, 𝓡 3⟯ ModelCoordinates :=
  screwAt K.m K.base_le 0 K.pThree K.q₃ K.ℓ

theorem metric_screwOne :
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric K.m.coneProfile.metric K.screwOne = K.m.coneProfile.metric :=
  screwAt_isometry _ _ _ _ _ _

theorem metric_screwTwo :
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric K.m.coneProfile.metric K.screwTwo = K.m.coneProfile.metric :=
  screwAt_isometry _ _ _ _ _ _

theorem metric_screwThree :
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric K.m.coneProfile.metric K.screwThree = K.m.coneProfile.metric :=
  screwAt_isometry _ _ _ _ _ _

theorem two_screwOne' (x : ModelCoordinates) :
    K.screwOne x 2 = x 2 - K.ℓ * K.k₁ + K.ψ₁ (hb (K.screwOne x)) - K.ψ₁ (hb x) := by
  have h := K.two_screwOne x
  rw [show K.ℓ * K.q₁ / ((pnatOf K.σ.two_le_p₁ : ℕ) : ℝ) = K.ℓ * K.k₁ by
    rw [coe_pnatOf, k₁]; ring] at h
  exact h

theorem two_screwTwo' (x : ModelCoordinates) :
    K.screwTwo x 2 = x 2 - K.ℓ * K.k₂ + K.ψ₂ (hb (K.screwTwo x)) - K.ψ₂ (hb x) := by
  have h := K.two_screwTwo x
  rw [show K.ℓ * K.q₂ / ((pnatOf K.σ.two_le_p₂ : ℕ) : ℝ) = K.ℓ * K.k₂ by
    rw [coe_pnatOf, k₂]; ring] at h
  exact h

theorem rotOne_screwOne (x : ModelCoordinates) : K.σ.rotOne (hb (K.screwOne x)) =
    (Circle.exp (-2 * Real.pi / K.σ.p₁) : ℂ) * K.σ.rotOne (hb x) := by
  have h := mob_hb_screwAt K.m K.base_le K.hm (hypVertex K.σ.vertexOne) K.pOne K.q₁ K.ℓ x
  rw [hb_hypVertex (CompactFoldHypShape.norm_vertexOne_lt_one K.hσ)] at h
  rw [CompactFoldHypShape.rotOne_eq_mul_mob K.hσ, CompactFoldHypShape.rotOne_eq_mul_mob K.hσ]
  change _ * Complex.diskMoebius _ (hb (screwAt K.m K.base_le (hypVertex K.σ.vertexOne) K.pOne K.q₁ K.ℓ
    x)) = _
  rw [h, coe_pOne]
  ring

theorem rotTwo_screwTwo (x : ModelCoordinates) : K.σ.rotTwo (hb (K.screwTwo x)) =
    (Circle.exp (-2 * Real.pi / K.σ.p₂) : ℂ) * K.σ.rotTwo (hb x) := by
  have h := mob_hb_screwAt K.m K.base_le K.hm (hypVertex K.σ.vertexTwo) K.pTwo K.q₂ K.ℓ x
  rw [hb_hypVertex (CompactFoldHypShape.norm_vertexTwo_lt_one K.hσ)] at h
  rw [CompactFoldHypShape.rotTwo_eq_mul_mob K.hσ, CompactFoldHypShape.rotTwo_eq_mul_mob K.hσ]
  change _ * Complex.diskMoebius _ (hb (screwAt K.m K.base_le (hypVertex K.σ.vertexTwo) K.pTwo K.q₂ K.ℓ
    x)) = _
  rw [h, coe_pTwo]
  ring

omit K in
theorem coordinateShift_same (k : CoordinateModel)
    (hk : k = .hyperbolicProduct ∨ k = .universalSL2) (a y : ModelCoordinates) :
    coordinateShift k a a y = y := by
  rcases hk with rfl | rfl <;> ext i <;> fin_cases i <;>
    simp [coordinateShift, coordinateShiftLinear]

omit K in
theorem recentre_hyp_zero_apply (m : ConnectionModel) (hm : m.baseCurvature ≤ 0)
    (hmm : m = .hyperbolicProduct ∨ m = .universalSL2) (x : ModelCoordinates) :
    recentre m hm 0 x = x := by
  rcases hmm with rfl | rfl
  · rw [recentre_hyperbolicProduct_apply, coordinateShift_same _ (Or.inl rfl),
      hyperboloidMap_hyperboloidInv]
  · rw [recentre_universalSL2_apply, coordinateShift_same _ (Or.inr rfl),
      hyperboloidMap_hyperboloidInv]

theorem recentre_zero_apply (x : ModelCoordinates) : recentre K.m K.base_le 0 x = x :=
  recentre_hyp_zero_apply K.m K.base_le K.hm x

theorem recentre_zero_symm_apply (x : ModelCoordinates) :
    (recentre K.m K.base_le 0).symm x = x := by
  conv_lhs => rw [← K.recentre_zero_apply x]
  exact (recentre K.m K.base_le 0).symm_apply_apply x

theorem screwThree_apply (x : ModelCoordinates) :
    K.screwThree x = screwDiffeomorph (-2 * Real.pi / K.pThree) (-K.ℓ * K.q₃ / K.pThree) x := by
  change recentre K.m K.base_le 0 (screwDiffeomorph _ _ ((recentre K.m K.base_le 0).symm x)) = _
  rw [K.recentre_zero_apply, K.recentre_zero_symm_apply]

theorem hb_screwThree (x : ModelCoordinates) :
    hb (K.screwThree x) = (Circle.exp (-2 * Real.pi / K.σ.p₃) : ℂ) * hb x := by
  rw [K.screwThree_apply, hb_screwDiffeomorph, coe_pThree]

theorem planeOf_screwThree (x : ModelCoordinates) :
    SolidTorus.planeOf (K.screwThree x) = (Circle.exp (-2 * Real.pi / K.σ.p₃) : ℂ) * SolidTorus.planeOf x := by
  rw [K.screwThree_apply, DifferentialGeometry.Geometry.screwDiffeomorph_apply, SolidTorus.planeOf_add_fibreShift, SolidTorus.planeOf_planeRotation,
    coe_pThree]

theorem two_screwThree (x : ModelCoordinates) : K.screwThree x 2 = x 2 - K.ℓ * K.k₃ := by
  rw [K.screwThree_apply, DifferentialGeometry.Geometry.screwDiffeomorph_apply]
  simp only [PiLp.add_apply, planeRotation_apply_two, fibreShift_apply_two, coe_pThree, k₃]
  ring

theorem screwThree_rotThreeInv (x : ModelCoordinates) : K.screwThree (K.rotThreeInv x) = x := by
  apply SolidTorus.modelCoordinates_ext
  · rw [planeOf_screwThree, rotThreeInv, SolidTorus.planeOf_ofPlane, ← mul_assoc, ← Circle.coe_mul,
      ← Circle.exp_add]
    have hθ := Real.eq_pi_div_of_mul_eq_pi K.p₃_pos (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactShape.θ₃_mul K.σ)
    rw [show -2 * Real.pi / K.σ.p₃ + 2 * K.σ.θ₃ = 0 by rw [hθ]; ring, Circle.exp_zero,
      Circle.coe_one, one_mul]
  · rw [two_screwThree, rotThreeInv, SolidTorus.ofPlane_apply_two]
    ring

theorem screwThree_symm (x : ModelCoordinates) : K.screwThree.symm x = K.rotThreeInv x := by
  conv_lhs => rw [← K.screwThree_rotThreeInv x]
  exact K.screwThree.symm_apply_apply _

end Screws

end HypDatum





end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

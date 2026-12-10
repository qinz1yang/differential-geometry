module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import DifferentialGeometry.Geometry.Thurston.Models.ConeModel
public import DifferentialGeometry.Geometry.Thurston.Transport
public import DifferentialGeometry.Topology.LoopSpace.RadialLoopExtension
public import Mathlib.RingTheory.SimpleRing.Principal
public import DifferentialGeometry.Topology.ThreeManifold.SolidTorus.MonodromyQuotient
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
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
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Geometry.Manifold.Instances.Quotient
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.LinearCombination.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Order.Group
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry


namespace ScrewGroup

variable {θ ℓ : ℝ}

theorem norm_untwist_fst (x : ModelCoordinates) :
    ‖(untwist θ ℓ x).1‖ = ‖DifferentialGeometry.Topology.ThreeManifold.SolidTorus.planeOf x‖ := by
  simp only [untwist, norm_mul, Circle.norm_coe, one_mul]

end ScrewGroup

namespace ScrewGroup

variable {θ ℓ : ℝ} [Fact (ℓ ≠ 0)]

@[simp] theorem untwistDiffeo_mk (x : ModelCoordinates) :
    _root_.DifferentialGeometry.Topology.ThreeManifold.SolidTorus.untwistDiffeo θ ℓ (Quotient.mk'' x) = untwist θ ℓ x := by
  change (isLocalDiffeomorph_untwistQuotient.diffeomorphOfBijective
    bijective_untwistQuotient) (Quotient.mk'' x) = untwist θ ℓ x
  rw [IsLocalDiffeomorph.diffeomorphOfBijective.eq_1]
  rfl

end ScrewGroup

def openUnitDisc : TopologicalSpace.Opens ℂ := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

instance : LocallyCompactSpace openUnitDisc := Metric.isOpen_ball.locallyCompactSpace

theorem mem_openUnitDisc {v : ℂ} : v ∈ openUnitDisc ↔ ‖v‖ < 1 := by
  change v ∈ Metric.ball (0 : ℂ) 1 ↔ _
  rw [Metric.mem_ball, dist_zero_right]

def discMap (w : ℂ) : ℂ := (√(1 + ‖w‖ ^ 2))⁻¹ • w

def discInv (v : ℂ) : ℂ := (√(1 - ‖v‖ ^ 2))⁻¹ • v

theorem norm_discMap_sq (w : ℂ) : ‖discMap w‖ ^ 2 = ‖w‖ ^ 2 / (1 + ‖w‖ ^ 2) := by
  have h : 0 ≤ 1 + ‖w‖ ^ 2 := by positivity
  rw [discMap, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt h]
  ring

theorem norm_discMap_lt (w : ℂ) : ‖discMap w‖ < 1 := by
  have h := norm_discMap_sq w
  have h1 : ‖w‖ ^ 2 / (1 + ‖w‖ ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  nlinarith [norm_nonneg (discMap w)]

theorem discInv_discMap (w : ℂ) : discInv (discMap w) = w := by
  have ha : 0 < √(1 + ‖w‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h1 : 1 - ‖discMap w‖ ^ 2 = (√(1 + ‖w‖ ^ 2))⁻¹ ^ 2 := by
    rw [norm_discMap_sq, inv_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [discInv, h1, Real.sqrt_sq (inv_nonneg.2 ha.le), inv_inv, discMap, smul_smul,
    mul_inv_cancel₀ ha.ne', one_smul]

theorem discMap_discInv {v : ℂ} (hv : ‖v‖ < 1) : discMap (discInv v) = v := by
  have hv2 : ‖v‖ ^ 2 < 1 := by nlinarith [norm_nonneg v]
  have ha : 0 < √(1 - ‖v‖ ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hne : 1 - ‖v‖ ^ 2 ≠ 0 := by linarith
  have h1 : 1 + ‖discInv v‖ ^ 2 = (√(1 - ‖v‖ ^ 2))⁻¹ ^ 2 := by
    rw [discInv, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by linarith)]
    field_simp
    ring
  rw [discMap, h1, Real.sqrt_sq (inv_nonneg.2 ha.le), inv_inv, discInv, smul_smul,
    mul_inv_cancel₀ ha.ne', one_smul]

theorem contDiff_discMap : ContDiff ℝ ∞ discMap := by
  have hs : ContDiff ℝ ∞ fun w : ℂ => √(1 + ‖w‖ ^ 2) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun w => by positivity
  exact (hs.inv fun w => (Real.sqrt_pos.2 (by positivity)).ne').smul contDiff_id

theorem contDiffAt_discInv {v : ℂ} (hv : ‖v‖ < 1) : ContDiffAt ℝ ∞ discInv v := by
  have hv2 : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have hs : ContDiffAt ℝ ∞ (fun w : ℂ => √(1 - ‖w‖ ^ 2)) v :=
    (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt hv2.ne'
  exact (hs.inv (Real.sqrt_pos.2 hv2).ne').smul contDiffAt_id

def discDiffeo : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ openUnitDisc where
  toFun w := ⟨discMap w, mem_openUnitDisc.2 (norm_discMap_lt w)⟩
  invFun v := discInv v
  left_inv w := discInv_discMap w
  right_inv v := Subtype.ext (discMap_discInv (mem_openUnitDisc.1 v.2))
  contMDiff_toFun w := (ContMDiffAt.subtypeVal_comp_iff openUnitDisc _ w).1
    contDiff_discMap.contMDiff.contMDiffAt
  contMDiff_invFun v := contMDiffAt_subtype_iff.2
    (contDiffAt_discInv (mem_openUnitDisc.1 v.2)).contMDiffAt

@[simp] theorem discDiffeo_apply_coe (w : ℂ) : (discDiffeo w : ℂ) = discMap w :=
  rfl

@[simp] theorem discDiffeo_symm_apply (v : openUnitDisc) : discDiffeo.symm v = discInv v :=
  rfl

def solidTorusDiffeo (p : ℕ+) (q : ℤ) :
    FibredSolidTorus p q ≃ₘ⟮𝓡 3, 𝓘(ℝ, ℂ).prod (𝓡 1)⟯ openUnitDisc × Circle :=
  (_root_.DifferentialGeometry.Topology.ThreeManifold.SolidTorus.untwistDiffeo _ _).trans
    (discDiffeo.prodCongr (Diffeomorph.refl (𝓡 1) Circle ∞))

theorem ScrewGroup.mk_eq_mk_iff {θ ℓ : ℝ} {x y : ModelCoordinates} :
    (Quotient.mk'' x : DifferentialGeometry.Topology.ThreeManifold.SolidTorus.ScrewQuotient θ ℓ) = Quotient.mk'' y ↔ ∃ γ : ScrewGroup θ ℓ, γ • y = x := by
  rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]

section SolidTorus

variable (p : ℕ+) (q : ℤ)

theorem solidTorusDiffeo_mk (x : ModelCoordinates) :
    solidTorusDiffeo p q (Quotient.mk'' x) =
      (discDiffeo ((Circle.exp (-(2 * Real.pi * q * x 2)) : ℂ) * DifferentialGeometry.Topology.ThreeManifold.SolidTorus.planeOf x),
        Circle.exp (2 * Real.pi * p * x 2)) := by
  have hp : (p : ℝ) ≠ 0 := by positivity
  change (discDiffeo (ScrewGroup.untwist (2 * Real.pi * q / p) (1 / p) x).1,
    (ScrewGroup.untwist (2 * Real.pi * q / p) (1 / p) x).2) = _
  simp only [ScrewGroup.untwist]
  rw [show 2 * Real.pi * q / p * x 2 / (1 / p) = 2 * Real.pi * q * x 2 by field_simp,
    show 2 * Real.pi * x 2 / (1 / p) = 2 * Real.pi * p * x 2 by field_simp]

theorem solidTorusDiffeo_core (t : ℝ) :
    solidTorusDiffeo p q (Quotient.mk'' (fibreShift t)) =
      (discDiffeo 0, Circle.exp (2 * Real.pi * p * t)) := by
  rw [solidTorusDiffeo_mk]
  have h0 : DifferentialGeometry.Topology.ThreeManifold.SolidTorus.planeOf (fibreShift t) = 0 := by apply Complex.ext <;> simp
  simp [h0]

theorem mk_fibreShift_eq_mk_fibreShift_iff (t s : ℝ) :
    (Quotient.mk'' (fibreShift t) : FibredSolidTorus p q) = Quotient.mk'' (fibreShift s) ↔
      ∃ n : ℤ, s = t + n / p := by
  rw [ScrewGroup.mk_eq_mk_iff]
  constructor
  · rintro ⟨γ, hγ⟩
    have h2 := congrArg (fun y : ModelCoordinates => y 2) hγ
    simp only [ScrewGroup.smul_apply_two, fibreShift_apply_two] at h2
    refine ⟨-γ.shift, ?_⟩
    push_cast
    linear_combination h2
  · rintro ⟨n, rfl⟩
    refine ⟨⟨-n⟩, ?_⟩
    rw [ScrewGroup.smul_fibreShift]
    congr 1
    push_cast
    ring

theorem mk_add_fibreShift_eq_mk_iff (hpq : IsCoprime (p : ℤ) q) {x : ModelCoordinates}
    (hx : DifferentialGeometry.Topology.ThreeManifold.SolidTorus.planeOf x ≠ 0) (s : ℝ) :
    (Quotient.mk'' (x + fibreShift s) : FibredSolidTorus p q) = Quotient.mk'' x ↔
      ∃ n : ℤ, s = n := by
  have hp : (p : ℝ) ≠ 0 := by positivity
  rw [ScrewGroup.mk_eq_mk_iff]
  constructor
  · rintro ⟨γ, hγ⟩
    have h2 := congrArg (fun y : ModelCoordinates => y 2) hγ
    simp only [ScrewGroup.smul_apply_two] at h2
    have h2' : x 2 + 1 / p * γ.shift = x 2 + s := by
      rw [h2]
      simp
    have hplane := congrArg DifferentialGeometry.Topology.ThreeManifold.SolidTorus.planeOf hγ
    rw [ScrewGroup.planeOf_smul, DifferentialGeometry.Topology.ThreeManifold.SolidTorus.planeOf_add_fibreShift] at hplane
    have hone : Circle.exp (2 * Real.pi * q / p * γ.shift) = 1 := by
      apply Subtype.ext
      have h := mul_right_cancel₀ hx (hplane.trans (one_mul _).symm)
      exact h
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 hone
    have hdiv : (p : ℤ) ∣ q * γ.shift := by
      refine ⟨k, ?_⟩
      have hk' : (q : ℝ) * γ.shift = p * k := by
        field_simp at hk
        linarith
      exact_mod_cast hk'
    obtain ⟨j, hj⟩ := hpq.dvd_of_dvd_mul_left hdiv
    refine ⟨j, ?_⟩
    have hj' : (γ.shift : ℝ) = p * j := by exact_mod_cast hj
    rw [hj'] at h2'
    field_simp at h2'
    linarith
  · rintro ⟨j, rfl⟩
    refine ⟨⟨p * j⟩, ?_⟩
    apply DifferentialGeometry.Topology.ThreeManifold.SolidTorus.modelCoordinates_ext
    · rw [ScrewGroup.planeOf_smul, DifferentialGeometry.Topology.ThreeManifold.SolidTorus.planeOf_add_fibreShift]
      rw [show 2 * Real.pi * q / p * (((p : ℤ) * j : ℤ) : ℝ) = ((q * j : ℤ) : ℝ) * (2 * Real.pi) by
        push_cast; field_simp, Circle.exp_int_mul_two_pi, Circle.coe_one, one_mul]
    · rw [ScrewGroup.smul_apply_two]
      simp only [PiLp.add_apply, fibreShift_apply_two]
      push_cast
      field_simp

theorem screwHelix_int (z : ℂ) (n : ℤ) :
    DifferentialGeometry.Topology.ThreeManifold.SolidTorus.ofPlane ((Circle.exp (2 * Real.pi * q * n / p) : ℂ) * z) (n / p) =
      (⟨n⟩ : FibredSolidTorusGroup p q) • DifferentialGeometry.Topology.ThreeManifold.SolidTorus.ofPlane z 0 := by
  apply DifferentialGeometry.Topology.ThreeManifold.SolidTorus.modelCoordinates_ext
  · rw [ScrewGroup.planeOf_smul, DifferentialGeometry.Topology.ThreeManifold.SolidTorus.planeOf_ofPlane, DifferentialGeometry.Topology.ThreeManifold.SolidTorus.planeOf_ofPlane]
    congr 3
    ring
  · rw [ScrewGroup.smul_apply_two]
    simp only [DifferentialGeometry.Topology.ThreeManifold.SolidTorus.ofPlane_apply_two]
    ring

theorem solidTorusDiffeo_symm_apply (w : openUnitDisc) (s : ℝ) :
    (solidTorusDiffeo p q).symm (w, Circle.exp (2 * Real.pi * s)) =
      Quotient.mk'' (DifferentialGeometry.Topology.ThreeManifold.SolidTorus.ofPlane ((Circle.exp (2 * Real.pi * q * s / p) : ℂ) * discInv w) (s / p)) := by
  have hp : (p : ℝ) ≠ 0 := by positivity
  have h : solidTorusDiffeo p q (Quotient.mk''
      (DifferentialGeometry.Topology.ThreeManifold.SolidTorus.ofPlane ((Circle.exp (2 * Real.pi * q * s / p) : ℂ) * discInv w) (s / p))) =
      (w, Circle.exp (2 * Real.pi * s)) := by
    rw [solidTorusDiffeo_mk, DifferentialGeometry.Topology.ThreeManifold.SolidTorus.planeOf_ofPlane, DifferentialGeometry.Topology.ThreeManifold.SolidTorus.ofPlane_apply_two,
      show 2 * Real.pi * q * (s / p) = 2 * Real.pi * q * s / p by ring,
      DifferentialGeometry.Topology.ThreeManifold.SolidTorus.circleExp_neg_mul_circleExp, ← discDiffeo_symm_apply, Diffeomorph.apply_symm_apply,
      show 2 * Real.pi * p * (s / p) = 2 * Real.pi * s by field_simp]
  rw [← h, Diffeomorph.symm_apply_apply]

def coneSolidTorusMetric (m : ConnectionModel) :
    SmoothRiemannianMetric (𝓘(ℝ, ℂ).prod (𝓡 1)) (openUnitDisc × Circle) :=
  DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (fibredSolidTorusMetric m p q) (solidTorusDiffeo p q).symm

theorem coneSolidTorusAtlas (m : ConnectionModel) :
    HasThurstonAtlas (coneSolidTorusMetric p q m) m.thurston :=
  (fibredSolidTorusAtlas m p q).pullback (solidTorusDiffeo p q).symm

def coneSolidTorusGeometry (m : ConnectionModel) (hm : m.baseCurvature ≤ 0) :
    letI : LocallyCompactSpace openUnitDisc :=
      IsOpen.locallyCompactSpace Metric.isOpen_ball
    GeometricStructure (𝓘(ℝ, ℂ).prod (𝓡 1)) (openUnitDisc × Circle) := by
  letI : LocallyCompactSpace openUnitDisc :=
    IsOpen.locallyCompactSpace Metric.isOpen_ball
  exact (fibredSolidTorusGeometry m hm p q).pullback (solidTorusDiffeo p q).symm

theorem coneSolidTorusGeometry_model (m : ConnectionModel) (hm : m.baseCurvature ≤ 0) :
    letI : LocallyCompactSpace openUnitDisc :=
      IsOpen.locallyCompactSpace Metric.isOpen_ball
    (coneSolidTorusGeometry p q m hm).model = m.thurston := by
  rfl

theorem coneSolidTorusGeometry_metric (m : ConnectionModel) (hm : m.baseCurvature ≤ 0) :
    letI : LocallyCompactSpace openUnitDisc :=
      IsOpen.locallyCompactSpace Metric.isOpen_ball
    (coneSolidTorusGeometry p q m hm).metric = coneSolidTorusMetric p q m := by
  rfl

end SolidTorus

end DifferentialGeometry.Geometry

module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ConeFoldApex
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryIsometries
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometrySeam
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PantsFoldDiffeo
public import DifferentialGeometry.Analysis.Complex.LocalPower
import DifferentialGeometry.Analysis.Complex.SmoothMul
import all Mathlib.Algebra.Algebra.Rat
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Notation.Prod
import all Mathlib.Algebra.Order.Archimedean.Real.Hom
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.CStarAlgebra.Classes
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.IsApply
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.LinearAlgebra.Complex.FiniteDimensional
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.DedekindDomain.Basic
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.CongrExclamation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Complex Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry
open scoped Topology ComplexConjugate ContDiff Manifold

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace TwoConeFold

def eC (t : ℝ) : Circle := Circle.exp (2 * Real.pi * t)

def conjPair (y : ℂ × Circle) : ℂ × Circle := (conj y.1, y.2⁻¹)

def zOf (p : ModelCoordinates) : ℂ := (logPoint p : ℂ)

theorem eC_add (s t : ℝ) : eC (s + t) = eC s * eC t := by
  rw [eC, mul_add, Circle.exp_add]
  rfl

theorem eC_neg (t : ℝ) : eC (-t) = (eC t)⁻¹ := by
  rw [eC, mul_neg, Circle.exp_neg]
  rfl

theorem eC_int (n : ℤ) : eC n = 1 := by
  rw [eC, show 2 * Real.pi * (n : ℝ) = (n : ℝ) * (2 * Real.pi) by ring,
    Circle.exp_int_mul_two_pi]

theorem eC_zpow (t : ℝ) (n : ℤ) : eC t ^ n = eC (n * t) := by
  rw [eC, eC, ← Circle.exp_intCast_mul]
  congr 1
  ring

theorem conjPair_conjPair (y : ℂ × Circle) : conjPair (conjPair y) = y := by
  simp [conjPair]

theorem unitOf_conj'' (w : ℂ) : unitOf (conj w) = (unitOf w)⁻¹ := by
  by_cases hw : w = 0
  · simp [hw, unitOf]
  apply Circle.ext
  rw [coe_unitOf (by simpa using hw), Circle.coe_inv_eq_conj, coe_unitOf hw]
  simp [Complex.real_smul]

theorem seamFwd_conjPair (c : ℝ) (P : ℕ) (p q a b : ℤ) (y : ℂ × Circle) :
    seamFwd c P p q a b (conjPair y) = conjPair (seamFwd c P p q a b y) := by
  have h1 : unitOf (conj y.1) ^ p * (y.2⁻¹) ^ (-a) = (unitOf y.1 ^ p * y.2 ^ (-a))⁻¹ := by
    rw [unitOf_conj'']
    simp only [inv_zpow, mul_inv]
  have h2 : unitOf (conj y.1) ^ (-q) * (y.2⁻¹) ^ b = (unitOf y.1 ^ (-q) * y.2 ^ b)⁻¹ := by
    rw [unitOf_conj'']
    simp only [inv_zpow, mul_inv]
  apply Prod.ext
  · change (c : ℂ) + ((‖conj y.1‖ ^ P / 2 : ℝ) : ℂ) *
      ((unitOf (conj y.1) ^ p * (y.2⁻¹) ^ (-a) : Circle) : ℂ) =
        conj ((c : ℂ) + ((‖y.1‖ ^ P / 2 : ℝ) : ℂ) * ((unitOf y.1 ^ p * y.2 ^ (-a) : Circle) : ℂ))
    rw [h1, Circle.coe_inv_eq_conj, norm_conj, map_add, map_mul, conj_ofReal, conj_ofReal]
  · change unitOf (conj y.1) ^ (-q) * (y.2⁻¹) ^ b = (unitOf y.1 ^ (-q) * y.2 ^ b)⁻¹
    exact h2

theorem seamBwd_conjPair (c : ℝ) (P : ℕ) (p q a b : ℤ) (y : ℂ × Circle) :
    seamBwd c P p q a b (conjPair y) = conjPair (seamBwd c P p q a b y) := by
  have hsub : conj y.1 - c = conj (y.1 - c) := by simp [conj_ofReal]
  have h1 : unitOf (conj y.1 - c) ^ b * (y.2⁻¹) ^ a = (unitOf (y.1 - c) ^ b * y.2 ^ a)⁻¹ := by
    rw [hsub, unitOf_conj'']
    simp only [inv_zpow, mul_inv]
  have h2 : unitOf (conj y.1 - c) ^ q * (y.2⁻¹) ^ p = (unitOf (y.1 - c) ^ q * y.2 ^ p)⁻¹ := by
    rw [hsub, unitOf_conj'']
    simp only [inv_zpow, mul_inv]
  apply Prod.ext
  · change ((((2 * ‖conj y.1 - c‖) ^ ((P : ℝ)⁻¹) : ℝ)) : ℂ) *
      ((unitOf (conj y.1 - c) ^ b * (y.2⁻¹) ^ a : Circle) : ℂ) =
        conj ((((2 * ‖y.1 - c‖) ^ ((P : ℝ)⁻¹) : ℝ) : ℂ) *
          ((unitOf (y.1 - c) ^ b * y.2 ^ a : Circle) : ℂ))
    rw [h1, Circle.coe_inv_eq_conj, hsub, norm_conj, map_mul, conj_ofReal]
  · change unitOf (conj y.1 - c) ^ q * (y.2⁻¹) ^ p = (unitOf (y.1 - c) ^ q * y.2 ^ p)⁻¹
    exact h2

theorem coe_logPoint_flipMap (c : ℝ) (p : ModelCoordinates) :
    zOf (flipMap c p) = -conj (zOf p) := by
  apply Complex.ext <;> simp [zOf, logPoint, UpperHalfPlane.coe_mk, flipMap_zero, flipMap_one]

theorem isLocalDiffeomorphAt_of_plane {G : ModelCoordinates → ℂ × Circle}
    {U : Set ModelCoordinates} (hU : IsOpen U) {p : ModelCoordinates} (hp : p ∈ U)
    (hG : ContMDiffOn (𝓡 3) PlaneCircleModel ∞ G U) {L : ModelCoordinates →L[ℝ] ℂ × ℂ}
    (hL : HasFDerivAt (fun x => circlePlaneMap (G x)) L p) (hinj : Function.Injective L) :
    IsLocalDiffeomorphAt (𝓡 3) PlaneCircleModel ∞ G p := by
  have hGd : MDifferentiableAt (𝓡 3) PlaneCircleModel G p :=
    (hG.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hcd : MDifferentiableAt PlaneCircleModel 𝓘(ℝ, ℂ × ℂ) circlePlaneMap (G p) :=
    contMDiff_circlePlaneMap.contMDiffAt.mdifferentiableAt (by simp)
  have hchain := mfderiv_comp p hcd hGd
  have hmf : mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) (circlePlaneMap ∘ G) p = L := by
    rw [mfderiv_eq_fderiv]
    exact hL.fderiv
  rw [hmf] at hchain
  let D : ModelCoordinates →L[ℝ] ℂ × EuclideanSpace ℝ (Fin 1) :=
    mfderiv (𝓡 3) PlaneCircleModel G p
  have hinjG : Function.Injective D := by
    intro v w hvw
    apply hinj
    rw [hchain]
    exact congrArg (mfderiv PlaneCircleModel 𝓘(ℝ, ℂ × ℂ) circlePlaneMap (G p)) hvw
  have hrank : Module.finrank ℝ ModelCoordinates =
      Module.finrank ℝ (ℂ × EuclideanSpace ℝ (Fin 1)) := by
    rw [finrank_euclideanSpace_fin]
    exact finrank_planeCircleModel.symm
  let A : ModelCoordinates ≃L[ℝ] (ℂ × EuclideanSpace ℝ (Fin 1)) :=
    (LinearMap.linearEquivOfInjective (D : ModelCoordinates →ₗ[ℝ] ℂ × EuclideanSpace ℝ (Fin 1))
      hinjG hrank).toContinuousLinearEquiv
  refine Manifold.isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
    G hG hU p hp A ?_
  have hA : (A : ModelCoordinates →L[ℝ] ℂ × EuclideanSpace ℝ (Fin 1)) = D :=
    ContinuousLinearMap.ext fun v => rfl
  rw [hA]
  exact hGd.hasMFDerivAt

theorem injective_of_det_ne_zero' {f : ℂ →L[ℝ] ℂ} (h : f.det ≠ 0) : Function.Injective f := by
  have hu : IsUnit (f : ℂ →ₗ[ℝ] ℂ) :=
    (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
  exact LinearMap.ker_eq_bot.1 ((LinearMap.isUnit_iff_ker_eq_bot _).1 hu)

theorem logPointDeriv_eq_zero {p v : ModelCoordinates} (h : logPointDeriv p v = 0) :
    v 0 = 0 ∧ v 1 = 0 := by
  rw [logPointDeriv_apply] at h
  have h0 : v 0 = 0 := by simpa using congrArg Complex.re h
  have h1 : (exp ((p 1 : ℝ) : ℂ)).re = 0 ∨ v 1 = 0 := by simpa using congrArg Complex.im h
  refine ⟨h0, h1.resolve_left ?_⟩
  rw [exp_ofReal_re]
  exact (Real.exp_pos _).ne'

theorem hasFDerivAt_eC_two (p : ModelCoordinates) :
    ∃ L : ModelCoordinates →L[ℝ] ℂ, HasFDerivAt (fun x : ModelCoordinates => (eC (x 2) : ℂ)) L p ∧
      ∀ v, L v = ((2 * Real.pi : ℝ) : ℂ) * I * (eC (p 2) : ℂ) * ((v 2 : ℝ) : ℂ) := by
  have h1 : HasFDerivAt (fun x : ModelCoordinates => ((2 * Real.pi * x 2 : ℝ) : ℂ) * I)
      ((Complex.ofRealCLM ∘L ((2 * Real.pi) • PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2)).smulRight I)
      p := by
    have := (Complex.ofRealCLM.hasFDerivAt.comp p
      (((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2).hasFDerivAt).const_smul (2 * Real.pi)))
    convert this.mul_const I using 1
    · funext x
      simp [smul_eq_mul]
    · ext v
      simp [ContinuousLinearMap.smulRight_apply]
      ring
  refine ⟨_, h1.cexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => Circle.coe_exp (2 * Real.pi * x 2)), ?_⟩
  intro v
  simp only [Fin.isValue, ofReal_mul, ofReal_ofNat, ContinuousLinearMap.comp_smulₛₗ,
    Real.ringHom_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, PiLp.proj_apply, ofRealCLM_apply, real_smul, smul_eq_mul]
  rw [eC, Circle.coe_exp]
  push_cast
  ring

theorem hasFDerivAt_eC_comp {g : ModelCoordinates → ℝ} {g' : ModelCoordinates →L[ℝ] ℝ}
    {p : ModelCoordinates} (hg : HasFDerivAt g g' p) :
    ∃ L : ModelCoordinates →L[ℝ] ℂ, HasFDerivAt (fun x => (eC (g x) : ℂ)) L p ∧
      ∀ v, L v = ((2 * Real.pi : ℝ) : ℂ) * I * (eC (g p) : ℂ) * ((g' v : ℝ) : ℂ) := by
  have h1 : HasFDerivAt (fun x : ModelCoordinates => ((2 * Real.pi * g x : ℝ) : ℂ) * I)
      ((Complex.ofRealCLM ∘L ((2 * Real.pi) • g')).smulRight I) p := by
    have := Complex.ofRealCLM.hasFDerivAt.comp p (hg.const_smul (2 * Real.pi))
    convert this.mul_const I using 1
    · funext x
      simp [smul_eq_mul]
    · ext v
      simp [ContinuousLinearMap.smulRight_apply]
      ring
  refine ⟨_, h1.cexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => Circle.coe_exp (2 * Real.pi * g x)), ?_⟩
  intro v
  simp only [ofReal_mul, ofReal_ofNat, ContinuousLinearMap.comp_smulₛₗ, Real.ringHom_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ofRealCLM_apply, real_smul, smul_eq_mul]
  rw [eC, Circle.coe_exp]
  push_cast
  ring

theorem hasFDerivAt_zOf (p : ModelCoordinates) : HasFDerivAt zOf (logPointDeriv p) p :=
  hasFDerivAt_logPoint p

theorem contDiff_zOf : ContDiff ℝ ∞ zOf := contDiff_coe_logPoint

theorem eq_zero_of_coords {v : ModelCoordinates} (h0 : v 0 = 0) (h1 : v 1 = 0) (h2 : v 2 = 0) :
    v = 0 := by
  ext i
  fin_cases i <;> simp [h0, h1, h2]

theorem contMDiff_eC : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ eC :=
  contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff

theorem isLocalDiffeomorphAt_baseLift {f : ℂ → ℂ} {Ψ : ℂ → Circle} {O : Set ℂ} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) (hΨ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 1) ∞ Ψ O) {p : ModelCoordinates}
    (hp : zOf p ∈ O) (hdet : (fderiv ℝ f (zOf p)).det ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 3) PlaneCircleModel ∞
      (fun x => (f (zOf x), eC (x 2) * Ψ (zOf x))) p := by
  set U : Set ModelCoordinates := zOf ⁻¹' O with hUdef
  have hU : IsOpen U := hO.preimage contDiff_zOf.continuous
  have hmaps : MapsTo zOf U O := fun x hx => hx
  have hproj : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x : ModelCoordinates => x 2) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).contMDiff
  have hs2 : ContMDiff (𝓡 3) (𝓡 1) ∞ (fun x : ModelCoordinates => eC (x 2)) :=
    contMDiff_eC.comp hproj
  have hGs : ContMDiffOn (𝓡 3) PlaneCircleModel ∞
      (fun x => (f (zOf x), eC (x 2) * Ψ (zOf x))) U := by
    refine ContMDiffOn.prodMk ?_ ?_
    · exact (hf.comp contDiff_zOf.contDiffOn hmaps).contMDiffOn
    · exact hs2.contMDiffOn.mul (hΨ.comp contDiff_zOf.contMDiff.contMDiffOn hmaps)
  have hfz : HasFDerivAt f (fderiv ℝ f (zOf p)) (zOf p) :=
    ((hf.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hΨc : ContDiffAt ℝ ∞ (fun z => (Ψ z : ℂ)) (zOf p) := by
    have := contMDiff_circle_coe.contMDiffAt.comp (zOf p) (hΨ.contMDiffAt (hO.mem_nhds hp))
    exact contMDiffAt_iff_contDiffAt.mp this
  have hΨd : HasFDerivAt (fun z => (Ψ z : ℂ)) (fderiv ℝ (fun z => (Ψ z : ℂ)) (zOf p)) (zOf p) :=
    (hΨc.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨Le, he, hLe⟩ := hasFDerivAt_eC_comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := p))
  have h1 := hfz.comp p (hasFDerivAt_zOf p)
  have h2 := he.mul (hΨd.comp p (hasFDerivAt_zOf p))
  refine isLocalDiffeomorphAt_of_plane hU hp hGs (h1.prodMk h2) ?_
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hv
  obtain ⟨hv1, hv2⟩ := hv
  rw [ContinuousLinearMap.comp_apply] at hv1
  have hz0 : logPointDeriv p v = 0 :=
    injective_of_det_ne_zero' hdet (hv1.trans (map_zero _).symm)
  obtain ⟨h0, h1'⟩ := logPointDeriv_eq_zero hz0
  have key : (eC (p 2) : ℂ) * fderiv ℝ (fun z => (Ψ z : ℂ)) (zOf p) (logPointDeriv p v) +
      (Ψ (zOf p) : ℂ) * Le v = 0 := hv2
  rw [hz0, map_zero, mul_zero, zero_add, hLe] at key
  have hne : ((2 * Real.pi : ℝ) : ℂ) * I * (eC (p 2) : ℂ) * (Ψ (zOf p) : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ I_ne_zero) (Circle.coe_ne_zero _))
      (Circle.coe_ne_zero _)
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have h2v : ((v 2 : ℝ) : ℂ) = 0 := by
    have : ((2 * Real.pi : ℝ) : ℂ) * I * (eC (p 2) : ℂ) * (Ψ (zOf p) : ℂ) *
        ((v 2 : ℝ) : ℂ) = 0 := by
      rw [← key]
      change _ = (Ψ (zOf p) : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * I * (eC (p 2) : ℂ) * ((v 2 : ℝ) : ℂ))
      ring
    exact (mul_eq_zero.mp this).resolve_left hne
  exact eq_zero_of_coords h0 h1' (by exact_mod_cast h2v)

theorem contDiffAt_coneDisc' {v z : ℂ} (hv : 0 < v.im) (hz : 0 < z.im) :
    ContDiffAt ℝ ∞ (Hyperbolic.coneDisc v) z :=
  (contDiffAt_coneDisc hv hz).restrict_scalars ℝ

theorem isLocalDiffeomorphAt_tubeLift {v : ℂ} (hv : 0 < v.im) {μ : ℂ} (hμ : μ ≠ 0) (a : ℤ)
    {P : ℕ} (hP : P ≠ 0) {β : ℂ → ℝ} {O : Set ℂ} (hO : IsOpen O) (hOup : O ⊆ {z | 0 < z.im})
    (hβ : ContDiffOn ℝ ∞ β O) {p : ModelCoordinates} (hp : zOf p ∈ O) :
    IsLocalDiffeomorphAt (𝓡 3) PlaneCircleModel ∞
      (fun x => (μ * Hyperbolic.coneDisc v (zOf x) * (eC (a * (x 2 + β (zOf x))) : ℂ),
        eC (P * (x 2 + β (zOf x))))) p := by
  set U : Set ModelCoordinates := zOf ⁻¹' O with hUdef
  have hU : IsOpen U := hO.preimage contDiff_zOf.continuous
  have hmaps : MapsTo zOf U O := fun x hx => hx
  have hproj : ContDiff ℝ ∞ (fun x : ModelCoordinates => x 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have ht : ContDiffOn ℝ ∞ (fun x : ModelCoordinates => x 2 + β (zOf x)) U :=
    hproj.contDiffOn.add (hβ.comp contDiff_zOf.contDiffOn hmaps)
  have hω : ContDiffOn ℝ ∞ (fun x => Hyperbolic.coneDisc v (zOf x)) U := fun x hx =>
    ((contDiffAt_coneDisc' hv (hOup (hmaps hx))).comp x contDiff_zOf.contDiffAt).contDiffWithinAt
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun w : Circle => (w : ℂ)) := contMDiff_circle_coe
  have hGs : ContMDiffOn (𝓡 3) PlaneCircleModel ∞
      (fun x => (μ * Hyperbolic.coneDisc v (zOf x) * (eC (a * (x 2 + β (zOf x))) : ℂ),
        eC (P * (x 2 + β (zOf x))))) U := by
    refine ContMDiffOn.prodMk ?_ ?_
    · have h1 : ContDiffOn ℝ ∞ (fun x => μ * Hyperbolic.coneDisc v (zOf x)) U := contDiffOn_const.mul hω
      have h2 : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun x => (eC (a * (x 2 + β (zOf x))) : ℂ)) U :=
        hcoe.comp_contMDiffOn (contMDiff_eC.comp_contMDiffOn
          (contDiffOn_const.mul ht).contMDiffOn)
      exact Analysis.Complex.contMDiff_mul_prod.comp_contMDiffOn (h1.contMDiffOn.prodMk_space h2)
    · exact contMDiff_eC.comp_contMDiffOn (contDiffOn_const.mul ht).contMDiffOn
  have hzp : 0 < (zOf p).im := hOup hp
  have hd := hasDerivAt_coneDisc hv hzp
  set d := (v - conj v) / (zOf p - conj v) ^ 2 with hddef
  have hdne : d ≠ 0 :=
    div_ne_zero (Hyperbolic.sub_conj_ne_zero hv hv) (pow_ne_zero _ (Hyperbolic.sub_conj_ne_zero hv hzp))
  have hωf : HasFDerivAt (Hyperbolic.coneDisc v)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d).restrictScalars ℝ) (zOf p) :=
    hd.hasFDerivAt.restrictScalars ℝ
  have hβd : HasFDerivAt β (fderiv ℝ β (zOf p)) (zOf p) :=
    ((hβ.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have htd : HasFDerivAt (fun x : ModelCoordinates => x 2 + β (zOf x))
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) + fderiv ℝ β (zOf p) ∘L logPointDeriv p) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.add (hβd.comp p (hasFDerivAt_zOf p))
  obtain ⟨L₁, hL₁, hL₁v⟩ := hasFDerivAt_eC_comp (htd.const_mul (a : ℝ))
  obtain ⟨L₂, hL₂, hL₂v⟩ := hasFDerivAt_eC_comp (htd.const_mul (P : ℝ))
  have hf1 := ((hωf.comp p (hasFDerivAt_zOf p)).const_mul μ).mul hL₁
  refine isLocalDiffeomorphAt_of_plane hU hp hGs (hf1.prodMk hL₂) ?_
  rw [injective_iff_map_eq_zero]
  intro w hw
  rw [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hw
  obtain ⟨hw1, hw2⟩ := hw
  set tw := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) + fderiv ℝ β (zOf p) ∘L logPointDeriv p) w
    with htw
  have h2 : L₂ w = 0 := hw2
  rw [hL₂v] at h2
  have htw0 : tw = 0 := by
    have hne : ((2 * Real.pi : ℝ) : ℂ) * I * (eC ((P : ℝ) * (p 2 + β (zOf p))) : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ I_ne_zero) (Circle.coe_ne_zero _)
      exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    have hPt := Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hne)
    change (P : ℝ) * tw = 0 at hPt
    exact (mul_eq_zero.mp hPt).resolve_left (by exact_mod_cast hP)
  have h1 : (μ * Hyperbolic.coneDisc v (zOf p)) * L₁ w +
      (eC ((a : ℝ) * (p 2 + β (zOf p))) : ℂ) * (μ * (logPointDeriv p w * d)) = 0 := by
    change (μ * Hyperbolic.coneDisc v (zOf p)) * L₁ w +
      (eC ((a : ℝ) * (p 2 + β (zOf p))) : ℂ) * (μ * (logPointDeriv p w * d)) = 0 at hw1
    exact hw1
  rw [hL₁v] at h1
  have hzw : logPointDeriv p w = 0 := by
    have hat : ((((a : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) +
        fderiv ℝ β (zOf p) ∘L logPointDeriv p)) w : ℝ) : ℂ) = 0 := by
      have e : (((a : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) +
          fderiv ℝ β (zOf p) ∘L logPointDeriv p)) w) = (a : ℝ) * tw := rfl
      rw [e, htw0, mul_zero, ofReal_zero]
    rw [hat, mul_zero, mul_zero, zero_add] at h1
    have hzmul : logPointDeriv p w * d = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (Circle.coe_ne_zero _))).resolve_left hμ
    exact (mul_eq_zero.mp hzmul).resolve_right hdne
  obtain ⟨h0, h1'⟩ := logPointDeriv_eq_zero hzw
  have h2' : w 2 = 0 := by
    have := htw0
    rw [htw] at this
    change w 2 + fderiv ℝ β (zOf p) (logPointDeriv p w) = 0 at this
    simpa only [hzw, map_zero, add_zero] using this
  exact eq_zero_of_coords h0 h1' h2'

end TwoConeFold

end DifferentialGeometry.Topology.ThreeManifold.Seifert

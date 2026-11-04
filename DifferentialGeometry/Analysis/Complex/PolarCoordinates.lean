module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Topology

attribute [local instance] finrank_real_complex_fact'

namespace DifferentialGeometry.Analysis

def puncturedComplex : TopologicalSpace.Opens ℂ := ⟨{z | z ≠ 0}, isOpen_ne⟩

def radialScale (a : Circle → ℝ) (v : Circle) (y : ℝ) : ℝ :=
  (a v * y + Real.sqrt ((a v * y) ^ 2 + 4)) / 2

def radialHeightOf (a : Circle → ℝ) (v : Circle) (r : ℝ) : ℝ :=
  (r - r⁻¹) / a v

def radialPoint (a : Circle → ℝ) (v : Circle) (y : ℝ) : ℂ :=
  (radialScale a v y : ℂ) * (v : ℂ)

theorem radialScale_pos (a : Circle → ℝ) (v : Circle) (y : ℝ) :
    0 < radialScale a v y := by
  have hs := Real.sqrt_nonneg ((a v * y) ^ 2 + 4)
  have hsq := Real.sq_sqrt (show 0 ≤ (a v * y) ^ 2 + 4 by positivity)
  dsimp only [radialScale]
  nlinarith [sq_nonneg (Real.sqrt ((a v * y) ^ 2 + 4) + a v * y)]

theorem radialScale_quadratic (a : Circle → ℝ) (v : Circle) (y : ℝ) :
    radialScale a v y ^ 2 - a v * y * radialScale a v y = 1 := by
  have hsq := Real.sq_sqrt (show 0 ≤ (a v * y) ^ 2 + 4 by positivity)
  dsimp only [radialScale]
  nlinarith

theorem radialScale_sub_inv (a : Circle → ℝ) (v : Circle) (y : ℝ) :
    radialScale a v y - (radialScale a v y)⁻¹ = a v * y := by
  have hr := (radialScale_pos a v y).ne'
  apply (mul_right_inj' hr).mp
  rw [mul_sub, mul_inv_cancel₀ hr]
  nlinarith [radialScale_quadratic a v y]

theorem radialScale_eq_of_sub_inv {a : Circle → ℝ} {v : Circle}
    {y r : ℝ} (hr : 0 < r) (h : r - r⁻¹ = a v * y) : radialScale a v y = r := by
  have hR := radialScale_pos a v y
  have heq := (radialScale_sub_inv a v y).trans h.symm
  have hprod : (radialScale a v y - r) * (radialScale a v y * r + 1) = 0 := by
    have hc := congrArg (fun t : ℝ => t * (radialScale a v y * r)) heq
    field_simp at hc
    nlinarith [hc]
  have hp : 0 < radialScale a v y * r + 1 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hp.ne')

theorem radialScale_radialHeightOf {a : Circle → ℝ} (ha : ∀ v, 0 < a v) (v : Circle)
    {r : ℝ} (hr : 0 < r) : radialScale a v (radialHeightOf a v r) = r := by
  apply radialScale_eq_of_sub_inv hr
  rw [radialHeightOf]
  field_simp [(ha v).ne']

theorem radialPoint_radialHeightOf {a : Circle → ℝ} (ha : ∀ v, 0 < a v) (v : Circle)
    {r : ℝ} (hr : 0 < r) :
    radialPoint a v (radialHeightOf a v r) = (r : ℂ) * (v : ℂ) := by
  rw [radialPoint, radialScale_radialHeightOf ha v hr]

theorem norm_radialPoint (a : Circle → ℝ) (v : Circle) (y : ℝ) :
    ‖radialPoint a v y‖ = radialScale a v y := by
  simp only [radialPoint, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (radialScale_pos a v y).le]

theorem radialPoint_ne_zero (a : Circle → ℝ) (v : Circle) (y : ℝ) :
    radialPoint a v y ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (radialScale_pos a v y).ne')
    (Circle.coe_ne_zero v)

def circleOf (z : ℂ) : Circle :=
  if hz : z = 0 then 1 else
    ⟨(‖z‖⁻¹ : ℝ) • z, by
      rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
        norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)⟩

theorem coe_circleOf {z : ℂ} (hz : z ≠ 0) :
    (circleOf z : ℂ) = (‖z‖⁻¹ : ℝ) • z := by
  simp only [circleOf, hz, ↓reduceDIte]

theorem circleOf_mul {r : ℝ} (hr : 0 < r) (v : Circle) :
    circleOf ((r : ℂ) * (v : ℂ)) = v := by
  apply Circle.ext
  rw [coe_circleOf (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')
      (Circle.coe_ne_zero v)), norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne', Complex.ofReal_one, one_mul]

theorem norm_mul_circleOf {z : ℂ} (hz : z ≠ 0) :
    (‖z‖ : ℂ) * (circleOf z : ℂ) = z := by
  rw [coe_circleOf hz, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), Complex.ofReal_one, one_mul]

theorem contMDiff_radialScale {a : Circle → ℝ}
    (hsm : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ a) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : Circle × ℝ => radialScale a p.1 p.2) := by
  have h : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : Circle × ℝ => a p.1 * p.2) :=
    (hsm.comp contMDiff_fst).mul contMDiff_snd
  have hs : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : Circle × ℝ => Real.sqrt ((a p.1 * p.2) ^ 2 + 4)) := by
    intro p
    exact (Real.contDiffAt_sqrt (by positivity)).comp_contMDiffAt
      ((h.pow 2).add contMDiff_const).contMDiffAt
  exact (h.add hs).div₀ contMDiff_const (fun p => by norm_num)

theorem contMDiff_radialPoint {a : Circle → ℝ}
    (hsm : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ a) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      (fun p : Circle × ℝ => radialPoint a p.1 p.2) := by
  have hr : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      (fun p : Circle × ℝ => (radialScale a p.1 p.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp (contMDiff_radialScale hsm)
  have hv : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      (fun p : Circle × ℝ => (p.1 : ℂ)) :=
    contMDiff_coe_sphere.comp contMDiff_fst
  exact (contDiff_fst.mul contDiff_snd).comp_contMDiff (hr.prodMk_space hv)

private theorem contMDiffOn_sphere_of_val' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} [Fact (Module.finrank ℝ E = k + 1)] {F G X : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    [TopologicalSpace X] [ChartedSpace G X] [IsManifold J ∞ X] {g : X → sphere (0 : E) 1} {s : Set X}
    (hs : IsOpen s) (hg : ContMDiffOn J 𝓘(ℝ, E) ∞ (fun x => (g x : E)) s) :
    ContMDiffOn J (𝓡 k) ∞ g s := by
  intro x hx
  let U : TopologicalSpace.Opens X := ⟨s, hs⟩
  have h₁ : ContMDiff J 𝓘(ℝ, E) ∞ (fun y : U => (g y : E)) := fun y =>
    contMDiffAt_subtype_iff.mpr (hg.contMDiffAt (hs.mem_nhds y.2))
  have h₂ := ContMDiff.codRestrict_sphere (n := k) h₁ (fun y => (g y).2)
  have h₃ : ContMDiffAt J (𝓡 k) ∞ (fun y : U => g y) ⟨x, hx⟩ := h₂ ⟨x, hx⟩
  exact (contMDiffAt_subtype_iff.mp h₃).contMDiffWithinAt

theorem contMDiff_circleOf :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 1) ∞ (fun z : puncturedComplex => circleOf z.1) := by
  have hval : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun z : puncturedComplex => (circleOf z.1 : ℂ)) Set.univ := by
    intro z _
    have hz : (z : ℂ) ≠ 0 := z.2
    have hd : ContDiffAt ℝ ∞ (fun w : ℂ => (‖w‖⁻¹ : ℝ) • w) (z : ℂ) :=
      ((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)).smul contDiffAt_id
    have hcomp : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
        (fun w : puncturedComplex => (‖(w : ℂ)‖⁻¹ : ℝ) • (w : ℂ)) z :=
      hd.contMDiffAt.comp z contMDiff_subtype_val.contMDiffAt
    exact hcomp.contMDiffWithinAt.congr_of_eventuallyEq
      (by filter_upwards with w; exact coe_circleOf w.2)
      (coe_circleOf z.2)
  have h := contMDiffOn_sphere_of_val' (E := ℂ) (k := 1) (J := 𝓘(ℝ, ℂ)) isOpen_univ hval
  exact contMDiffOn_univ.mp h

def radialHeight (a : Circle → ℝ) (z : puncturedComplex) : ℝ :=
  radialHeightOf a (circleOf z.1) ‖(z : ℂ)‖

theorem contMDiff_radialHeight {a : Circle → ℝ} (ha : ∀ v, 0 < a v)
    (hsm : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ a) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (radialHeight a) := by
  intro z
  change ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞
    (fun w : puncturedComplex => (‖(w : ℂ)‖ - ‖(w : ℂ)‖⁻¹) / a (circleOf w.1)) z
  have hz : (z : ℂ) ≠ 0 := z.2
  have hnorm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun w : ℂ => ‖w‖) (z : ℂ) :=
    (contDiffAt_norm ℝ hz).contMDiffAt
  have hn : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun w : puncturedComplex => ‖(w : ℂ)‖) z :=
    hnorm.comp z contMDiff_subtype_val.contMDiffAt
  have hni : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞
      (fun w : puncturedComplex => ‖(w : ℂ)‖⁻¹) z :=
    hn.inv₀ (norm_ne_zero_iff.mpr hz)
  have hc : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞
      (fun w : puncturedComplex => circleOf w.1) z :=
    contMDiff_circleOf.contMDiffAt
  have ha' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞
      (fun w : puncturedComplex => a (circleOf w.1)) z :=
    hsm.contMDiffAt.comp z hc
  exact (hn.sub hni).div₀ ha' (ha _).ne'

theorem circleOf_radialPoint {a : Circle → ℝ} (v : Circle) (y : ℝ) :
    circleOf (radialPoint a v y) = v := by
  change circleOf ((radialScale a v y : ℂ) * (v : ℂ)) = v
  exact circleOf_mul (radialScale_pos a v y) v

theorem radialHeight_radialPoint {a : Circle → ℝ} (ha : ∀ v, 0 < a v) (v : Circle) (y : ℝ) :
    radialHeight a ⟨radialPoint a v y, radialPoint_ne_zero a v y⟩ = y := by
  change radialHeightOf a (circleOf (radialPoint a v y)) ‖(radialPoint a v y : ℂ)‖ = y
  rw [circleOf_radialPoint v y, norm_radialPoint a v y, radialHeightOf, radialScale_sub_inv a v y]
  field_simp [(ha v).ne']

theorem radialPoint_radialHeight {a : Circle → ℝ} (ha : ∀ v, 0 < a v) (z : puncturedComplex) :
    radialPoint a (circleOf z.1) (radialHeight a z) = z := by
  change radialPoint a (circleOf z.1) (radialHeightOf a (circleOf z.1) ‖(z : ℂ)‖) = z
  rw [radialPoint_radialHeightOf ha _ (norm_pos_iff.mpr z.2), norm_mul_circleOf z.2]

noncomputable def radialDiffeomorph (a : Circle → ℝ) (ha : ∀ v, 0 < a v)
    (hsm : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ a) :
    (Circle × ℝ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℝ), 𝓘(ℝ, ℂ)⟯ puncturedComplex where
  toFun p := ⟨radialPoint a p.1 p.2, radialPoint_ne_zero a p.1 p.2⟩
  invFun z := (circleOf z.1, radialHeight a z)
  left_inv p := by
    apply Prod.ext
    · exact circleOf_radialPoint p.1 p.2
    · exact radialHeight_radialPoint ha p.1 p.2
  right_inv z := by
    apply Subtype.ext
    exact radialPoint_radialHeight ha z
  contMDiff_toFun := by
    change ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      (fun p : Circle × ℝ => (⟨radialPoint a p.1 p.2,
        radialPoint_ne_zero a p.1 p.2⟩ : puncturedComplex))
    rw [← ContMDiff.subtypeVal_comp_iff puncturedComplex]
    change ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      (fun p : Circle × ℝ => radialPoint a p.1 p.2)
    exact contMDiff_radialPoint hsm
  contMDiff_invFun := by
    change ContMDiff 𝓘(ℝ, ℂ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : puncturedComplex => (circleOf z.1, radialHeight a z))
    exact contMDiff_circleOf.prodMk (contMDiff_radialHeight ha hsm)

theorem exists_diffeomorph_circle_prod_real_puncturedComplex (a : Circle → ℝ)
    (ha : ∀ v, 0 < a v) (hsm : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ a) :
    ∃ e : (Circle × ℝ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℝ), 𝓘(ℝ, ℂ)⟯ puncturedComplex,
      ∀ v y, (e (v, y) : ℂ) =
        ((a v * y + Real.sqrt ((a v * y) ^ 2 + 4)) / 2 : ℝ) * (v : ℂ) := by
  refine ⟨radialDiffeomorph a ha hsm, ?_⟩
  intro v y
  rfl

end DifferentialGeometry.Analysis

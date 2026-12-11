module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.InverseFunction
public import DifferentialGeometry.Topology.PlanarJordan.DiskUnion
public import DifferentialGeometry.Topology.PlanarJordan.Regions
public import DifferentialGeometry.Topology.PlanarJordan.LocalSides
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Complex.Convex
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Module.Convex
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.LinearAlgebra.Complex.FiniteDimensional
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.Neighborhoods
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

public section

set_option autoImplicit false
noncomputable section

open Set Filter Complex Metric
open scoped Topology ContDiff Manifold ComplexConjugate

namespace DifferentialGeometry.Topology.Planar

private theorem contDiffOn_seamMap {c : ℝ → ℂ} {t₀ ε : ℝ}
    (hc : ContDiffOn ℝ ∞ c (Metric.ball t₀ ε)) :
    ContDiffOn ℝ ∞ (fun z : ℂ => c (t₀ + z.re) + (z.im : ℂ) * (I * deriv c (t₀ + z.re)))
      ((fun z : ℂ => t₀ + z.re) ⁻¹' Metric.ball t₀ ε) := by
  have hdc : ContDiffOn ℝ ∞ (deriv c) (Metric.ball t₀ ε) :=
    hc.deriv_of_isOpen Metric.isOpen_ball (by simp)
  have hre : ContDiff ℝ ∞ (fun z : ℂ => t₀ + z.re) := contDiff_const.add reCLM.contDiff
  have hmaps : MapsTo (fun z : ℂ => t₀ + z.re)
      ((fun z : ℂ => t₀ + z.re) ⁻¹' Metric.ball t₀ ε) (Metric.ball t₀ ε) := fun _ hz => hz
  have h1 : ContDiffOn ℝ ∞ (fun z : ℂ => c (t₀ + z.re))
      ((fun z : ℂ => t₀ + z.re) ⁻¹' Metric.ball t₀ ε) := hc.comp hre.contDiffOn hmaps
  have h2 : ContDiffOn ℝ ∞ (fun z : ℂ => deriv c (t₀ + z.re))
      ((fun z : ℂ => t₀ + z.re) ⁻¹' Metric.ball t₀ ε) := hdc.comp hre.contDiffOn hmaps
  have him : ContDiff ℝ ∞ (fun z : ℂ => (z.im : ℂ)) := ofRealCLM.contDiff.comp imCLM.contDiff
  exact h1.add (him.contDiffOn.mul (contDiffOn_const.mul h2))

private theorem hasFDerivAt_seamMap {c : ℝ → ℂ} {t₀ : ℝ} (hd : DifferentiableAt ℝ c t₀)
    (hdd : DifferentiableAt ℝ (deriv c) t₀) :
    HasFDerivAt (fun z : ℂ => c (t₀ + z.re) + (z.im : ℂ) * (I * deriv c (t₀ + z.re)))
      (ContinuousLinearMap.mul ℝ ℂ (deriv c t₀)) 0 := by
  have hre : HasFDerivAt (fun z : ℂ => t₀ + z.re) reCLM 0 := by
    have h := (hasFDerivAt_const t₀ (0 : ℂ)).add reCLM.hasFDerivAt
    rw [zero_add] at h
    exact h
  have hpt : t₀ + (0 : ℂ).re = t₀ := by simp
  have hc : HasFDerivAt c ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv c t₀)) (t₀ + (0 : ℂ).re) := by
    rw [hpt]; exact hd.hasDerivAt.hasFDerivAt
  have hdc : HasFDerivAt (deriv c) ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv (deriv c) t₀))
      (t₀ + (0 : ℂ).re) := by
    rw [hpt]; exact hdd.hasDerivAt.hasFDerivAt
  have h1 := HasFDerivAt.comp (0 : ℂ) hc hre
  have h2 := (HasFDerivAt.comp (0 : ℂ) hdc hre).const_mul I
  have him : HasFDerivAt (fun z : ℂ => (z.im : ℂ)) (ofRealCLM.comp imCLM) 0 :=
    (ofRealCLM.comp imCLM).hasFDerivAt
  have h3 := h1.add (him.mul h2)
  refine h3.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = (v.re : ℂ) + (v.im : ℂ) * I := (re_add_im v).symm
  simp only [zero_im, ofReal_zero, zero_smul, Function.comp_apply, zero_re, add_zero, zero_add,
    add_apply, ContinuousLinearMap.comp_apply, reCLM_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, real_smul, smul_apply, imCLM_apply, ofRealCLM_apply, smul_eq_mul,
    ContinuousLinearMap.mul_apply']
  conv_rhs => rw [hv]
  ring

private theorem isInvertible_mul {a : ℂ} (ha : a ≠ 0) :
    (ContinuousLinearMap.mul ℝ ℂ a).IsInvertible :=
  ⟨ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.mul ℝ ℂ a)
    (ContinuousLinearMap.mul ℝ ℂ a⁻¹) (fun v => by simp [ha]) (fun v => by simp [ha]), rfl⟩

theorem exists_seamPartialDiffeomorph_of_contDiffOn {c : ℝ → ℂ} {t₀ : ℝ}
    (hreg : ∃ ε > 0, ContDiffOn ℝ ∞ c (Metric.ball t₀ ε))
    (hderiv : deriv c t₀ ≠ 0) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞,
      (0 : ℂ) ∈ Φ.source ∧
      EqOn (fun z : ℂ => c (t₀ + z.re) + (z.im : ℂ) * (I * deriv c (t₀ + z.re)))
        Φ Φ.source := by
  obtain ⟨ε, hε, hc⟩ := hreg
  let seam : ℂ → ℂ := fun z => c (t₀ + z.re) + (z.im : ℂ) * (I * deriv c (t₀ + z.re))
  let V : Set ℂ := (fun z : ℂ => t₀ + z.re) ⁻¹' Metric.ball t₀ ε
  have hV : IsOpen V := Metric.isOpen_ball.preimage (continuous_const.add continuous_re)
  have h0V : (0 : ℂ) ∈ V := by simp [V, hε]
  have hball : Metric.ball t₀ ε ∈ 𝓝 t₀ := Metric.ball_mem_nhds t₀ hε
  have hdc : ContDiffOn ℝ ∞ (deriv c) (Metric.ball t₀ ε) :=
    hc.deriv_of_isOpen Metric.isOpen_ball (by simp)
  have hL := hasFDerivAt_seamMap ((hc.contDiffAt hball).differentiableAt (by simp))
    ((hdc.contDiffAt hball).differentiableAt (by simp))
  have hΘ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ seam V :=
    contMDiffOn_iff_contDiffOn.mpr (contDiffOn_seamMap hc)
  have hinv : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) seam 0).IsInvertible := by
    rw [mfderiv_eq_fderiv, hL.fderiv]
    exact isInvertible_mul hderiv
  exact DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    hV h0V hΘ hinv

theorem seam_chart_of_sides_of_partialDiffeomorph {Ω : Set ℂ} (hΩ : IsClosed Ω) {w : ℂ} {δ : ℝ}
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞) (A : ℂ ≃L[ℝ] ℂ)
    (hsrc : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, A z ∈ Φ.source)
    (himg : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Φ (A z) ∈ Metric.ball w δ) (h0 : Φ (A 0) = w)
    (hup : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, 0 < z.im → Φ (A z) ∈ Ωᶜ)
    (hreal : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z.im = 0 → Φ (A z) ∈ frontier Ω)
    (hdown : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z.im < 0 → Φ (A z) ∈ interior Ω) :
    ∃ χ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞,
      Metric.closedBall (0 : ℂ) 1 ⊆ χ.source ∧
      χ '' Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball w δ ∧ χ 0 = w ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, 0 ≤ z.im → χ z ∉ interior Ω) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, z.im ≤ 0 → χ z ∈ Ω) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, z.im < 0 → χ z ∈ interior Ω) ∧
      ∀ z, χ z = Φ (A z) := by
  let χ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ :=
    A.toDiffeomorph.toPartialDiffeomorph.trans Φ
  have hχ : ∀ z, χ z = Φ (A z) := fun z => rfl
  refine ⟨χ, fun z hz => ⟨mem_univ _, hsrc z hz⟩, ?_, ?_, ?_, ?_, ?_, hχ⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [hχ]
    exact himg z hz
  · rw [hχ]
    exact h0
  · intro z hz him hint
    rw [hχ] at hint
    rcases him.lt_or_eq with hpos | hzero
    · exact hup z hz hpos (interior_subset hint)
    · exact disjoint_interior_frontier.ne_of_mem hint (hreal z hz hzero.symm) rfl
  · intro z hz him
    rw [hχ]
    rcases him.lt_or_eq with hneg | hzero
    · exact interior_subset (hdown z hz hneg)
    · exact hΩ.frontier_subset (hreal z hz hzero)
  · intro z hz him
    rw [hχ]
    exact hdown z hz him

theorem exists_seam_chart_of_regular_boundary_point_with_axis {Ω : Set ℂ} {c : ℝ → ℂ}
    {t₀ δ : ℝ} (hΩ : IsCompact Ω)
    (hJordan : ∃ Φ : ℂ ≃ₜ ℂ, Φ '' Metric.closedBall 0 1 = Ω)
    (hfr : frontier Ω = Set.range c)
    (hreg : ∃ ε > 0, ContDiffOn ℝ ∞ c (Metric.ball t₀ ε))
    (hderiv : deriv c t₀ ≠ 0) (hδ : 0 < δ) :
    ∃ χ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞,
      Metric.closedBall (0 : ℂ) 1 ⊆ χ.source ∧
      χ '' Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (c t₀) δ ∧ χ 0 = c t₀ ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, 0 ≤ z.im → χ z ∉ interior Ω) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, z.im ≤ 0 → χ z ∈ Ω) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, z.im < 0 → χ z ∈ interior Ω) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, χ z ∈ frontier Ω ↔ z.im = 0) ∧
      ∃ R > 0, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z.im = 0 →
        χ z = c (t₀ + R * z.re) := by
  obtain ⟨Φ, h0Φ, hΦeq⟩ := exists_seamPartialDiffeomorph_of_contDiffOn hreg hderiv
  have hΦ0 : Φ 0 = c t₀ := by
    have hseam0 : (fun z : ℂ => c (t₀ + z.re) + (z.im : ℂ) * (I * deriv c (t₀ + z.re))) 0 =
        c t₀ := by simp
    exact (hΦeq h0Φ).symm.trans hseam0
  obtain ⟨ε, hε, hcball⟩ := hreg
  obtain ⟨F, hF⟩ := hJordan
  let e : ℂ ≃ₗᵢ[ℝ] Schoenflies.Plane := Complex.orthonormalBasisOneI.repr
  let eH : ℂ ≃ₜ Schoenflies.Plane := e.toHomeomorph
  let Ω' : Set Schoenflies.Plane := eH '' Ω
  let F' : Schoenflies.Plane ≃ₜ Schoenflies.Plane := eH.symm.trans (F.trans eH)
  have heBallSymm : eH.symm '' Metric.closedBall (0 : Schoenflies.Plane) 1 =
      Metric.closedBall (0 : ℂ) 1 := by
    change e.symm '' Metric.closedBall (0 : Schoenflies.Plane) 1 = Metric.closedBall (0 : ℂ) 1
    have h := e.symm.image_closedBall (0 : Schoenflies.Plane) 1
    rw [show e.symm (0 : Schoenflies.Plane) = 0 by simp] at h
    exact h
  have hF' : F' '' Metric.closedBall (0 : Schoenflies.Plane) 1 = Ω' := by
    calc
      F' '' Metric.closedBall (0 : Schoenflies.Plane) 1 =
          eH '' (F '' (eH.symm '' Metric.closedBall (0 : Schoenflies.Plane) 1)) := by
        change (eH ∘ F ∘ eH.symm) '' Metric.closedBall (0 : Schoenflies.Plane) 1 =
          eH '' (F '' (eH.symm '' Metric.closedBall (0 : Schoenflies.Plane) 1))
        rw [Set.image_comp, Set.image_comp]
      _ = eH '' (F '' Metric.closedBall (0 : ℂ) 1) := by rw [heBallSymm]
      _ = Ω' := by rw [hF]
  let φ' : Ω' ≃ₜ Metric.closedBall (0 : Schoenflies.Plane) 1 :=
    ((Homeomorph.image F' (Metric.closedBall (0 : Schoenflies.Plane) 1)).trans
      (Homeomorph.setCongr hF')).symm
  have hCj' : Schoenflies.IsJordanCurve (frontier Ω') :=
    DifferentialGeometry.Topology.PlanarJordan.isJordanCurve_frontier_of_homeomorphClosedBall φ'
  have hCsep' : Schoenflies.IsSeparating (frontier Ω') :=
    Schoenflies.jordan_curve_theorem hCj'
  have hinsideΩ' : interior Ω' = Schoenflies.inside (frontier Ω') :=
    DifferentialGeometry.Topology.PlanarJordan.interior_eq_inside_frontier_of_homeomorphClosedBall φ'
  have hfrontierImage : frontier Ω' = eH '' frontier Ω := (eH.image_frontier Ω).symm
  have hΩsplit : interior Ω ∪ frontier Ω = Ω := by
    rw [← closure_eq_interior_union_frontier, hΩ.isClosed.closure_eq]
  obtain ⟨ρ₀, hρ₀, hρ₀sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (Φ.open_source.mem_nhds h0Φ)
  let η : ℝ := min ρ₀ (ε / 2)
  have hη : 0 < η := lt_min hρ₀ (half_pos hε)
  have hηρ₀ : η ≤ ρ₀ := min_le_left _ _
  have hηε : η / 2 < ε := by
    have h : η ≤ ε / 2 := min_le_right _ _
    linarith
  let f : ℝ → ℂ := fun x => c (t₀ + x)
  let l : ℝ := -η / 2
  let r : ℝ := η / 2
  have hlr : l < r := by dsimp [l, r]; linarith
  have hfcont : ContinuousOn f (Icc l r) := by
    have hmaps : MapsTo (fun x : ℝ => t₀ + x) (Icc l r) (Metric.ball t₀ ε) := by
      intro x hx
      rw [Metric.mem_ball, Real.dist_eq]
      have hxabs : |x| ≤ η / 2 := by
        rw [abs_le]
        have hx1 : l ≤ x := hx.1
        have hx2 : x ≤ r := hx.2
        dsimp [l, r] at hx1 hx2
        exact ⟨by linarith, by linarith⟩
      have hd : |t₀ + x - t₀| = |x| := by rw [add_sub_cancel_left]
      rw [hd]
      linarith
    exact hcball.continuousOn.comp (by fun_prop) hmaps
  have hfinj : InjOn f (Icc l r) := by
    intro x hx y hy hxy
    have hxρ : (x : ℂ) ∈ Metric.closedBall (0 : ℂ) ρ₀ := by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      have hxabs : |x| ≤ η / 2 := by
        rw [abs_le]
        have hx1 : l ≤ x := hx.1
        have hx2 : x ≤ r := hx.2
        dsimp [l, r] at hx1 hx2
        exact ⟨by linarith, by linarith⟩
      linarith
    have hyρ : (y : ℂ) ∈ Metric.closedBall (0 : ℂ) ρ₀ := by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      have hyabs : |y| ≤ η / 2 := by
        rw [abs_le]
        have hy1 : l ≤ y := hy.1
        have hy2 : y ≤ r := hy.2
        dsimp [l, r] at hy1 hy2
        exact ⟨by linarith, by linarith⟩
      linarith
    have hxsrc : (x : ℂ) ∈ Φ.source := hρ₀sub hxρ
    have hysrc : (y : ℂ) ∈ Φ.source := hρ₀sub hyρ
    have hΦx : Φ (x : ℂ) = f x := by simpa [f] using (hΦeq hxsrc).symm
    have hΦy : Φ (y : ℂ) = f y := by simpa [f] using (hΦeq hysrc).symm
    have hxy' : (x : ℂ) = (y : ℂ) :=
      Φ.toPartialEquiv.injOn hxsrc hysrc (hΦx.trans (hxy.trans hΦy.symm))
    exact Complex.ofReal_injective hxy'
  let f' : ℝ → Schoenflies.Plane := fun x => eH (f x)
  have hf'cont : ContinuousOn f' (Icc l r) :=
    eH.continuous.comp_continuousOn hfcont
  have hf'inj : InjOn f' (Icc l r) := by
    intro x hx y hy hxy
    exact hfinj hx hy (eH.injective hxy)
  let A' : Set Schoenflies.Plane := f' '' Icc l r
  have hA'arc : Schoenflies.IsArcBetween A' (f' l) (f' r) := by
    let g : ℝ → ℝ := fun t => l + t * (r - l)
    have hgcont : ContinuousOn g (Icc (0 : ℝ) 1) := by fun_prop
    have hgmaps : MapsTo g (Icc (0 : ℝ) 1) (Icc l r) := by
      intro t ht
      constructor <;> dsimp [g] <;> nlinarith [ht.1, ht.2, hlr]
    have hcomp : ContinuousOn (f' ∘ g) (Icc (0 : ℝ) 1) := hf'cont.comp hgcont hgmaps
    have hinj : InjOn (f' ∘ g) (Icc (0 : ℝ) 1) := by
      intro s hs t ht hst
      have hgs : g s ∈ Icc l r := hgmaps hs
      have hgt : g t ∈ Icc l r := hgmaps ht
      have hgl : g s = g t := hf'inj hgs hgt hst
      have hrl : 0 < r - l := sub_pos.mpr hlr
      dsimp [g] at hgl
      nlinarith
    have hgimage : g '' Icc (0 : ℝ) 1 = Icc l r := by
      dsimp [g]
      rw [show (fun t : ℝ => l + t * (r - l)) = Schoenflies.reparam l r by rfl]
      rw [Schoenflies.image_reparam_I, uIcc_of_le hlr.le]
    refine ⟨f' ∘ g, hcomp, hinj, ?_, ?_, ?_⟩
    · change (f' ∘ g) '' Icc (0 : ℝ) 1 = f' '' Icc l r
      rw [Set.image_comp, hgimage]
    · dsimp [g]
      simp
    · dsimp [g]
      simp
  have hrange_f : Set.range f = Set.range c := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨t₀ + x, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t - t₀, by dsimp [f]; congr 1; ring⟩
  have hfr' : frontier Ω' = Set.range f' := by
    rw [hfrontierImage, hfr, ← hrange_f]
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨f x, ⟨x, rfl⟩, rfl⟩
  have hA'C : A' ⊆ frontier Ω' := by
    rw [hfr']
    exact image_subset_range f' _
  have hpC' : f' l ∈ frontier Ω' := hA'C ⟨l, ⟨le_rfl, hlr.le⟩, rfl⟩
  have hqC' : f' r ∈ frontier Ω' := hA'C ⟨r, ⟨hlr.le, le_rfl⟩, rfl⟩
  have hpq' : f' l ≠ f' r := by
    intro h
    exact hlr.ne (hf'inj ⟨le_rfl, hlr.le⟩ ⟨hlr.le, le_rfl⟩ h)
  obtain ⟨A₁, A₂, hcut⟩ := Schoenflies.exists_isCutPair hCj' hpC' hqC' hpq'
  obtain ⟨B, hBarc, hABunion, hABinter⟩ :
      ∃ B : Set Schoenflies.Plane, Schoenflies.IsArcBetween B (f' l) (f' r) ∧
        A' ∪ B = frontier Ω' ∧ A' ∩ B = {f' l, f' r} := by
    rcases DifferentialGeometry.Topology.PlanarJordan.eq_or_eq_of_isArcBetween_subset_isCutPair
      hcut hA'arc hA'C with hA | hA
    · refine ⟨A₂, hcut.snd, ?_, ?_⟩
      · rw [hA, hcut.union_eq]
      · rw [hA, hcut.inter_eq]
    · refine ⟨A₁, hcut.fst, ?_, ?_⟩
      · rw [hA, Set.union_comm, hcut.union_eq]
      · rw [hA, Set.inter_comm, hcut.inter_eq]
  have hBne : B.Nonempty := hBarc.isArc.nonempty
  have hBclosed : IsClosed B := hBarc.isArc.isClosed
  have hzeroI : (0 : ℝ) ∈ Ioo l r := by
    constructor <;> dsimp [l, r] <;> linarith
  have haA : f' 0 ∈ A' := ⟨0, ⟨hzeroI.1.le, hzeroI.2.le⟩, rfl⟩
  have haB : f' 0 ∉ B := by
    intro hb
    have hpair : f' 0 ∈ ({f' l, f' r} : Set Schoenflies.Plane) := by
      rw [← hABinter]
      exact ⟨haA, hb⟩
    rcases hpair with h | h
    · have hz := hf'inj ⟨hzeroI.1.le, hzeroI.2.le⟩ ⟨le_rfl, hlr.le⟩ h
      have hl0 : l < 0 := by dsimp [l]; linarith
      exact (ne_of_lt hl0) hz.symm
    · have hz := hf'inj ⟨hzeroI.1.le, hzeroI.2.le⟩ ⟨hlr.le, le_rfl⟩ h
      have h0r : 0 < r := by dsimp [r]; linarith
      exact (ne_of_lt h0r) hz
  let d : ℝ := Metric.infDist (f' 0) B
  have hd : 0 < d := (hBclosed.notMem_iff_infDist_pos hBne).mp haB
  have hΦcont : ContinuousAt Φ 0 :=
    Φ.contMDiffOn_toFun.continuousOn.continuousAt (Φ.open_source.mem_nhds h0Φ)
  obtain ⟨ρimg, hρimg, hρimgb⟩ :=
    Metric.continuousAt_iff.mp hΦcont (min δ d) (lt_min hδ hd)
  let R : ℝ := min (η / 2) (ρimg / 4)
  have hR : 0 < R := lt_min (half_pos hη) (div_pos hρimg (by norm_num))
  have hRη : R < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  have hRρ₀ : R < ρ₀ := hRη.trans_le hηρ₀
  have hRρimg : R < ρimg := (min_le_right _ _).trans_lt (by linarith only [hρimg])
  have hRtwo : 2 * R ≤ ρ₀ := by
    have h : R ≤ η / 2 := min_le_left _ _
    nlinarith only [h, hηρ₀]
  have hRimg2 : 2 * R < ρimg := by
    have h : R ≤ ρimg / 4 := min_le_right _ _
    nlinarith only [h, hρimg]
  let W : Set ℂ := Φ '' Metric.ball (0 : ℂ) (2 * R)
  have hWpos : 0 < 2 * R := by positivity
  have hWopen : IsOpen W :=
    Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source Metric.isOpen_ball
      (fun z hz => hρ₀sub (by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hzR : ‖z‖ < 2 * R := by simpa using hz
        exact (hzR.trans_le hRtwo).le))
  have hWmem : f 0 ∈ W := by
    refine ⟨0, Metric.mem_ball_self hWpos, ?_⟩
    exact hΦ0.trans (by simp [f])
  have hfrontW : ∀ z ∈ Metric.ball (0 : ℂ) (2 * R), Φ z ∈ frontier Ω ↔ z.im = 0 := by
    intro z hz
    constructor
    · intro hzC
      have hdist : dist (eH (Φ z)) (f' 0) < d := by
        have hzR : dist z 0 < ρimg := by
          rw [dist_zero_right]
          have hz2 : ‖z‖ < 2 * R := by simpa using hz
          exact hz2.trans_le hRimg2.le
        have hΦ0f : Φ 0 = f 0 := by rw [hΦ0]; simp [f]
        have hdistC : dist (Φ z) (f 0) < d := by
          simpa only [hΦ0f] using (hρimgb hzR).trans_le (min_le_right _ _)
        calc dist (eH (Φ z)) (f' 0) = dist (eH (Φ z)) (eH (f 0)) := rfl
          _ = dist (Φ z) (f 0) := e.toIsometryEquiv.dist_eq _ _
          _ < d := hdistC
      have hzC' : eH (Φ z) ∈ frontier Ω' := by
        rw [hfrontierImage]
        exact ⟨Φ z, hzC, rfl⟩
      have hmem : eH (Φ z) ∈ A' ∪ B := by
        rw [hABunion]
        exact hzC'
      have hnotB : eH (Φ z) ∉ B := by
        intro hb
        have hle : d ≤ dist (f' 0) (eH (Φ z)) := Metric.infDist_le_dist_of_mem hb
        have hle' : d ≤ dist (eH (Φ z)) (f' 0) := by simpa only [dist_comm] using hle
        exact (not_lt_of_ge hle') hdist
      obtain ⟨x, hx, hxeq⟩ := hmem.resolve_right hnotB
      have hxsrc : (x : ℂ) ∈ Φ.source := hρ₀sub (by
        rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
        have hxabs : |x| ≤ η / 2 := by
          rw [abs_le]
          have hx1 : l ≤ x := hx.1
          have hx2 : x ≤ r := hx.2
          dsimp [l, r] at hx1 hx2
          exact ⟨by linarith, by linarith⟩
        linarith)
      have hzsrc : z ∈ Φ.source := hρ₀sub (by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hz2 : ‖z‖ < 2 * R := by simpa using hz
        exact (hz2.trans_le hRtwo).le)
      have hΦx : Φ (x : ℂ) = f x := by simpa [f] using (hΦeq hxsrc).symm
      have hfxeq : f x = Φ z := eH.injective (by simpa only [f'] using hxeq)
      have hxz : (x : ℂ) = z := Φ.toPartialEquiv.injOn hxsrc hzsrc (hΦx.trans hfxeq)
      rw [← hxz, Complex.ofReal_im]
    · intro him
      rw [hfr]
      refine ⟨t₀ + z.re, ?_⟩
      have hzsrc : z ∈ Φ.source := hρ₀sub (by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hz2 : ‖z‖ < 2 * R := by simpa using hz
        exact (hz2.trans_le hRtwo).le)
      have hseamz := hΦeq hzsrc
      change c (t₀ + z.re) + (z.im : ℂ) * (I * deriv c (t₀ + z.re)) = Φ z at hseamz
      rw [him, Complex.ofReal_zero, zero_mul, add_zero] at hseamz
      exact hseamz
  have hWsource {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (2 * R)) : z ∈ Φ.source :=
    hρ₀sub (by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hz2 : ‖z‖ < 2 * R := by simpa using hz
      exact (hz2.trans_le hRtwo).le)
  have himage_inter (P : Set ℂ) :
      Φ '' (Metric.ball (0 : ℂ) (2 * R) ∩ P) =
        W ∩ {y : ℂ | Φ.symm y ∈ P} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨z, hz.1, rfl⟩, ?_⟩
      change Φ.toPartialEquiv.symm (Φ.toPartialEquiv z) ∈ P
      rw [Φ.toPartialEquiv.left_inv (hWsource hz.1)]
      exact hz.2
    · rintro ⟨⟨z, hz, rfl⟩, hyP⟩
      refine ⟨z, ⟨hz, ?_⟩, rfl⟩
      change Φ.toPartialEquiv.symm (Φ.toPartialEquiv z) ∈ P at hyP
      rwa [Φ.toPartialEquiv.left_inv (hWsource hz)] at hyP
  have hballPos : IsPreconnected
      (Φ '' (Metric.ball (0 : ℂ) (2 * R) ∩ {z : ℂ | 0 < z.im})) :=
    ((convex_ball (0 : ℂ) (2 * R)).inter (convex_halfSpace_im_gt 0)).isPreconnected.image Φ
      (Φ.contMDiffOn_toFun.continuousOn.mono (fun z hz => hWsource hz.1))
  have hballNeg : IsPreconnected
      (Φ '' (Metric.ball (0 : ℂ) (2 * R) ∩ {z : ℂ | z.im < 0})) :=
    ((convex_ball (0 : ℂ) (2 * R)).inter (convex_halfSpace_im_lt 0)).isPreconnected.image Φ
      (Φ.contMDiffOn_toFun.continuousOn.mono (fun z hz => hWsource hz.1))
  have hinsideTransfer {y : ℂ} : eH y ∈ interior Ω' ↔ y ∈ interior Ω := by
    rw [← eH.image_interior Ω]
    constructor
    · rintro ⟨w, hw, hwe⟩
      exact eH.injective hwe ▸ hw
    · intro hy
      exact ⟨y, hy, rfl⟩
  let W' : Set Schoenflies.Plane := eH '' W
  let g' : Schoenflies.Plane → ℝ := fun p => (Φ.symm (e.symm p)).im
  have hW'open : IsOpen W' := eH.isOpen_image.mpr hWopen
  have hW'mem : f' 0 ∈ W' := ⟨f 0, hWmem, rfl⟩
  have hgW (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) (2 * R)) :
      g' (eH (Φ z)) = z.im := by
    dsimp [g']
    change (Φ.toPartialEquiv.symm (e.symm (e (Φ.toPartialEquiv z)))).im = z.im
    rw [e.symm_apply_apply]
    rw [Φ.toPartialEquiv.left_inv (hWsource hz)]
  have hzeroW' : ∀ p ∈ W', p ∈ frontier Ω' ↔ g' p = 0 := by
    rintro p ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hy
    rw [hfrontierImage]
    constructor
    · rintro ⟨w, hw, hwp⟩
      have hzw : Φ z = w := eH.injective hwp.symm
      rw [← hzw] at hw
      rw [hgW z hz]
      exact (hfrontW z hz).mp hw
    · intro hg
      refine ⟨Φ z, (hfrontW z hz).mpr ?_, rfl⟩
      rw [hgW z hz] at hg
      exact hg
  have hposW' : IsPreconnected (W' ∩ {p : Schoenflies.Plane | 0 < g' p}) := by
    have heq : eH '' (Φ '' (Metric.ball (0 : ℂ) (2 * R) ∩ {z : ℂ | 0 < z.im})) =
        W' ∩ {p : Schoenflies.Plane | 0 < g' p} := by
      ext p
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        refine ⟨⟨Φ z, ⟨z, hz.1, rfl⟩, rfl⟩, ?_⟩
        change 0 < g' (eH (Φ z))
        rw [hgW z hz.1]
        exact hz.2
      · rintro ⟨⟨y, hy, rfl⟩, hp⟩
        obtain ⟨z, hz, rfl⟩ := hy
        have hzpos : 0 < z.im := by
          change 0 < g' (eH (Φ z)) at hp
          rwa [hgW z hz] at hp
        exact ⟨Φ z, ⟨z, ⟨hz, hzpos⟩, rfl⟩, rfl⟩
    rw [← heq]
    exact hballPos.image eH eH.continuous.continuousOn
  have hnegW' : IsPreconnected (W' ∩ {p : Schoenflies.Plane | g' p < 0}) := by
    have heq : eH '' (Φ '' (Metric.ball (0 : ℂ) (2 * R) ∩ {z : ℂ | z.im < 0})) =
        W' ∩ {p : Schoenflies.Plane | g' p < 0} := by
      ext p
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        refine ⟨⟨Φ z, ⟨z, hz.1, rfl⟩, rfl⟩, ?_⟩
        change g' (eH (Φ z)) < 0
        rw [hgW z hz.1]
        exact hz.2
      · rintro ⟨⟨y, hy, rfl⟩, hp⟩
        obtain ⟨z, hz, rfl⟩ := hy
        have hzneg : z.im < 0 := by
          change g' (eH (Φ z)) < 0 at hp
          rwa [hgW z hz] at hp
        exact ⟨Φ z, ⟨z, ⟨hz, hzneg⟩, rfl⟩, rfl⟩
    rw [← heq]
    exact hballNeg.image eH eH.continuous.continuousOn
  have hside := Schoenflies.IsSeparating.local_side_sign hCsep' hW'open
    (hfr' ▸ Set.mem_range_self 0) hW'mem g' hzeroW' hposW' hnegW'
  have hside' : (∀ z ∈ Metric.ball (0 : ℂ) (2 * R), Φ z ∈ interior Ω ↔ 0 < z.im) ∨
      (∀ z ∈ Metric.ball (0 : ℂ) (2 * R), Φ z ∈ interior Ω ↔ z.im < 0) := by
    rcases hside with hposSide | hnegSide
    · left
      intro z hz
      have hzW' : eH (Φ z) ∈ W' := ⟨Φ z, ⟨z, hz, rfl⟩, rfl⟩
      have hp := hposSide (eH (Φ z)) hzW'
      have hp' : eH (Φ z) ∈ interior Ω' ↔ 0 < g' (eH (Φ z)) := by
        simpa only [hinsideΩ'.symm] using hp
      rw [← hinsideTransfer]
      rw [hp']
      rw [hgW z hz]
    · right
      intro z hz
      have hzW' : eH (Φ z) ∈ W' := ⟨Φ z, ⟨z, hz, rfl⟩, rfl⟩
      have hp := hnegSide (eH (Φ z)) hzW'
      have hp' : eH (Φ z) ∈ interior Ω' ↔ g' (eH (Φ z)) < 0 := by
        simpa only [hinsideΩ'.symm] using hp
      rw [← hinsideTransfer]
      rw [hp']
      rw [hgW z hz]
  let S : ℂ ≃L[ℝ] ℂ := (LinearEquiv.smulOfNeZero ℝ ℂ R hR.ne').toContinuousLinearEquiv
  have hS : ∀ z, S z = ((R : ℝ) : ℂ) * z := fun z => by
    change (R : ℝ) • z = _
    rw [Complex.real_smul]
  have hSre (z : ℂ) : (S z).re = R * z.re := by rw [hS, re_ofReal_mul]
  have hSim (z : ℂ) : (S z).im = R * z.im := by rw [hS, im_ofReal_mul]
  have hSnorm (z : ℂ) : ‖S z‖ = R * ‖z‖ := by
    rw [hS, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have hnorm_radius (A : ℂ ≃L[ℝ] ℂ) (hA : ∀ z, ‖A z‖ = R * ‖z‖)
      {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) : ‖A z‖ ≤ R := by
    have hz1 : ‖z‖ ≤ 1 := by simpa using hz
    rw [hA]
    nlinarith [norm_nonneg z]
  have hsource_of_norm {z : ℂ} (hz : ‖z‖ ≤ R) : z ∈ Φ.source :=
    hρ₀sub (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hz.trans hRρ₀.le)
  have himage_of_norm {z : ℂ} (hz : ‖z‖ ≤ R) :
      Φ z ∈ Metric.ball (c t₀) δ := by
    refine Metric.mem_ball.mpr ?_
    have hzimg : dist z 0 < ρimg := by
      rw [dist_zero_right]
      exact hz.trans_lt hRρimg
    rw [← hΦ0]
    exact lt_of_lt_of_le (hρimgb hzimg) (min_le_left _ _)
  rcases hside' with hinsidePos | hinsideNeg
  · let A : ℂ ≃L[ℝ] ℂ := conjCLE.trans S
    have hA : ∀ z, A z = ((R : ℝ) : ℂ) * conj z := fun z => hS (conj z)
    have hAre (z : ℂ) : (A z).re = R * z.re := by rw [hA, re_ofReal_mul, conj_re]
    have hAim (z : ℂ) : (A z).im = -R * z.im := by rw [hA, im_ofReal_mul, conj_im]; ring
    have hAnorm (z : ℂ) : ‖A z‖ = R * ‖z‖ := by
      rw [hA, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, norm_conj]
    have hUp : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, 0 < z.im → Φ (A z) ∈ Ωᶜ := by
      intro z hz hzim
      have hnorm := hnorm_radius A hAnorm hz
      have hAzW : A z ∈ Metric.ball (0 : ℂ) (2 * R) := by
        rw [Metric.mem_ball, dist_zero_right]
        nlinarith [hR]
      have hAW : Φ (A z) ∈ W := ⟨A z, hAzW, rfl⟩
      have hnotI : Φ (A z) ∉ interior Ω := by
        intro hi
        have hp := (hinsidePos (A z) hAzW).mp hi
        rw [hAim] at hp
        nlinarith
      have hnotC : Φ (A z) ∉ frontier Ω := by
        intro hc
        have him := (hfrontW (A z) hAzW).mp hc
        rw [hAim] at him
        nlinarith
      intro hmem
      have hu : Φ (A z) ∈ interior Ω ∪ frontier Ω := by
        rw [hΩsplit]
        exact hmem
      exact hu.elim hnotI hnotC
    have hReal : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z.im = 0 →
        Φ (A z) ∈ frontier Ω := by
      intro z hz him
      rw [hfr]
      refine ⟨t₀ + R * z.re, ?_⟩
      have hnorm := hnorm_radius A hAnorm hz
      have hsrc : A z ∈ Φ.source := hsource_of_norm hnorm
      have hseam := hΦeq hsrc
      change c (t₀ + (A z).re) + ((A z).im : ℂ) * (I * deriv c (t₀ + (A z).re)) =
        Φ (A z) at hseam
      rw [hAim, him] at hseam
      simp only [mul_zero, Complex.ofReal_zero, zero_mul, add_zero] at hseam
      rw [hAre] at hseam
      exact hseam
    have hDown : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z.im < 0 →
        Φ (A z) ∈ interior Ω := by
      intro z hz hzim
      have hnorm := hnorm_radius A hAnorm hz
      have hAzW : A z ∈ Metric.ball (0 : ℂ) (2 * R) := by
        rw [Metric.mem_ball, dist_zero_right]
        nlinarith [hR]
      have hAW : Φ (A z) ∈ W := ⟨A z, hAzW, rfl⟩
      exact (hinsidePos (A z) hAzW).mpr (by rw [hAim]; nlinarith)
    have hA0 : A 0 = 0 := by rw [hA]; simp
    obtain ⟨χ, h1, h2, h3, h4, h5, h6, hχ⟩ :=
      seam_chart_of_sides_of_partialDiffeomorph hΩ.isClosed Φ A
        (fun z hz => hsource_of_norm (hnorm_radius A hAnorm hz))
        (fun z hz => himage_of_norm (hnorm_radius A hAnorm hz))
        (by rw [hA0, hΦ0]) hUp hReal hDown
    have hfrontχ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, χ z ∈ frontier Ω ↔ z.im = 0 := by
      intro z hz
      have hnorm := hnorm_radius A hAnorm hz
      have hAzW : A z ∈ Metric.ball (0 : ℂ) (2 * R) := by
        rw [Metric.mem_ball, dist_zero_right]
        nlinarith [hR]
      rw [hχ z]
      constructor
      · intro hc
        have him := (hfrontW (A z) hAzW).mp hc
        rw [hAim] at him
        nlinarith
      · intro hz
        exact (hfrontW (A z) hAzW).mpr (by rw [hAim]; nlinarith)
    refine ⟨χ, h1, h2, h3, h4, h5, h6, hfrontχ, R, hR, ?_⟩
    intro z hz him
    have hnorm := hnorm_radius A hAnorm hz
    have hsrc : A z ∈ Φ.source := hsource_of_norm hnorm
    have hseam := hΦeq hsrc
    change c (t₀ + (A z).re) + ((A z).im : ℂ) * (I * deriv c (t₀ + (A z).re)) =
      Φ (A z) at hseam
    rw [hAim, him] at hseam
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, add_zero] at hseam
    rw [hAre] at hseam
    rw [hχ z]
    exact hseam.symm
  · let A : ℂ ≃L[ℝ] ℂ := S
    have hA : ∀ z, A z = S z := fun z => rfl
    have hAre (z : ℂ) : (A z).re = R * z.re := hSre z
    have hAim (z : ℂ) : (A z).im = R * z.im := hSim z
    have hAnorm (z : ℂ) : ‖A z‖ = R * ‖z‖ := hSnorm z
    have hUp : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, 0 < z.im → Φ (A z) ∈ Ωᶜ := by
      intro z hz hzim
      have hnorm := hnorm_radius A hAnorm hz
      have hAzW : A z ∈ Metric.ball (0 : ℂ) (2 * R) := by
        rw [Metric.mem_ball, dist_zero_right]
        nlinarith [hR]
      have hAW : Φ (A z) ∈ W := ⟨A z, hAzW, rfl⟩
      have hnotI : Φ (A z) ∉ interior Ω := by
        intro hi
        have hp := (hinsideNeg (A z) hAzW).mp hi
        rw [hAim] at hp
        nlinarith
      have hnotC : Φ (A z) ∉ frontier Ω := by
        intro hc
        have him := (hfrontW (A z) hAzW).mp hc
        rw [hAim] at him
        nlinarith
      intro hmem
      have hu : Φ (A z) ∈ interior Ω ∪ frontier Ω := by
        rw [hΩsplit]
        exact hmem
      exact hu.elim hnotI hnotC
    have hReal : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z.im = 0 →
        Φ (A z) ∈ frontier Ω := by
      intro z hz him
      rw [hfr]
      refine ⟨t₀ + R * z.re, ?_⟩
      have hnorm := hnorm_radius A hAnorm hz
      have hsrc : A z ∈ Φ.source := hsource_of_norm hnorm
      have hseam := hΦeq hsrc
      change c (t₀ + (A z).re) + ((A z).im : ℂ) * (I * deriv c (t₀ + (A z).re)) =
        Φ (A z) at hseam
      rw [hAim, him] at hseam
      simp only [mul_zero, Complex.ofReal_zero, zero_mul, add_zero] at hseam
      rw [hAre] at hseam
      exact hseam
    have hDown : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z.im < 0 →
        Φ (A z) ∈ interior Ω := by
      intro z hz hzim
      have hnorm := hnorm_radius A hAnorm hz
      have hAzW : A z ∈ Metric.ball (0 : ℂ) (2 * R) := by
        rw [Metric.mem_ball, dist_zero_right]
        nlinarith [hR]
      have hAW : Φ (A z) ∈ W := ⟨A z, hAzW, rfl⟩
      exact (hinsideNeg (A z) hAzW).mpr (by rw [hAim]; nlinarith)
    have hA0 : A 0 = 0 := by rw [hA, hS]; simp
    obtain ⟨χ, h1, h2, h3, h4, h5, h6, hχ⟩ :=
      seam_chart_of_sides_of_partialDiffeomorph hΩ.isClosed Φ A
        (fun z hz => hsource_of_norm (hnorm_radius A hAnorm hz))
        (fun z hz => himage_of_norm (hnorm_radius A hAnorm hz))
        (by rw [hA0, hΦ0]) hUp hReal hDown
    have hfrontχ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, χ z ∈ frontier Ω ↔ z.im = 0 := by
      intro z hz
      have hnorm := hnorm_radius A hAnorm hz
      have hAzW : A z ∈ Metric.ball (0 : ℂ) (2 * R) := by
        rw [Metric.mem_ball, dist_zero_right]
        nlinarith [hR]
      rw [hχ z]
      constructor
      · intro hc
        have him := (hfrontW (A z) hAzW).mp hc
        rw [hAim] at him
        nlinarith
      · intro hz
        exact (hfrontW (A z) hAzW).mpr (by rw [hAim]; nlinarith)
    refine ⟨χ, h1, h2, h3, h4, h5, h6, hfrontχ, R, hR, ?_⟩
    intro z hz him
    have hnorm := hnorm_radius A hAnorm hz
    have hsrc : A z ∈ Φ.source := hsource_of_norm hnorm
    have hseam := hΦeq hsrc
    change c (t₀ + (A z).re) + ((A z).im : ℂ) * (I * deriv c (t₀ + (A z).re)) =
      Φ (A z) at hseam
    rw [hAim, him] at hseam
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, add_zero] at hseam
    rw [hAre] at hseam
    rw [hχ z]
    exact hseam.symm

end DifferentialGeometry.Topology.Planar

namespace DifferentialGeometry.Topology.Planar

theorem exists_seam_chart_of_regular_boundary_point {Ω : Set ℂ} {c : ℝ → ℂ} {t₀ δ : ℝ}
    (hΩ : IsCompact Ω)
    (hJordan : ∃ Φ : ℂ ≃ₜ ℂ, Φ '' Metric.closedBall 0 1 = Ω)
    (hfr : frontier Ω = Set.range c)
    (hreg : ∃ ε > 0, ContDiffOn ℝ ∞ c (Metric.ball t₀ ε))
    (hderiv : deriv c t₀ ≠ 0) (hδ : 0 < δ) :
    ∃ χ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞,
      Metric.closedBall (0 : ℂ) 1 ⊆ χ.source ∧
      χ '' Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (c t₀) δ ∧ χ 0 = c t₀ ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, 0 ≤ z.im → χ z ∉ interior Ω) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, z.im ≤ 0 → χ z ∈ Ω) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, z.im < 0 → χ z ∈ interior Ω) := by
  obtain ⟨χ, h1, h2, h3, h4, h5, h6, -, -⟩ :=
    DifferentialGeometry.Topology.Planar.exists_seam_chart_of_regular_boundary_point_with_axis
      hΩ hJordan hfr hreg hderiv hδ
  exact ⟨χ, h1, h2, h3, h4, h5, h6⟩

end DifferentialGeometry.Topology.Planar

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

theorem exists_contDiff_strictMono_inverse_antiderivative {f : ℝ → ℝ} (r₀ : ℝ)
    (hr₀ : 0 < r₀) (hf : ContDiff ℝ ∞ f) (hpos : ∀ r, 0 < r → 0 < f r)
    (htop : Tendsto (fun r => ∫ t in r₀..r, (f t)⁻¹) atTop atTop)
    (hbot : Tendsto (fun r => ∫ t in r₀..r, (f t)⁻¹) (𝓝[>] 0) atBot) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ StrictMono g ∧ (∀ z, 0 < g z) ∧
      (∀ z, deriv g z = f (g z)) ∧
      (∀ r > 0, g (∫ t in r₀..r, (f t)⁻¹) = r) := by
  let F : ℝ → ℝ := fun r => ∫ t in r₀..r, (f t)⁻¹
  have hcont : ContinuousOn (fun t : ℝ => (f t)⁻¹) (Ioi 0) :=
    (hf.contDiffOn.inv (fun t ht => (hpos t ht).ne')).continuousOn
  have hderiv : ∀ r, 0 < r → HasDerivAt F ((f r)⁻¹) r := by
    intro r hr
    have hinter : IntervalIntegrable (fun t : ℝ => (f t)⁻¹) volume r₀ r :=
      (hcont.mono (fun t ht => ?_)).intervalIntegrable
    · exact intervalIntegral.integral_hasDerivAt_right hinter
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hcont r hr)
        (hcont.continuousAt (isOpen_Ioi.mem_nhds hr))
    · exact (lt_min hr₀ hr).trans_le ht.1
  have hFcont : ContDiffOn ℝ ∞ F (Ioi 0) := by
    apply (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mpr
    refine ⟨fun r hr => (hderiv r hr).differentiableAt.differentiableWithinAt, ?_⟩
    exact (hf.contDiffOn.inv (fun r hr => (hpos r hr).ne')).congr
      (fun r hr => (hderiv r hr).deriv)
  have hFmono : StrictMonoOn F (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0) hFcont.continuousOn
    intro r hr
    rw [interior_Ioi] at hr
    rw [(hderiv r hr).deriv]
    exact inv_pos.mpr (hpos r hr)
  let L : ℝ → ℝ := fun t => F (Real.exp t)
  have hLcont : ContDiff ℝ ∞ L := by
    rw [← contDiffOn_univ]
    exact hFcont.comp Real.contDiff_exp.contDiffOn
      (fun t _ => Real.exp_pos t)
  have hLderiv (t : ℝ) : HasDerivAt L ((f (Real.exp t))⁻¹ * Real.exp t) t := by
    change HasDerivAt (fun t => F (Real.exp t))
      ((f (Real.exp t))⁻¹ * Real.exp t) t
    exact (hderiv (Real.exp t) (Real.exp_pos t)).comp t (Real.hasDerivAt_exp t)
  have hLderiv_pos (t : ℝ) : 0 < (f (Real.exp t))⁻¹ * Real.exp t :=
    mul_pos (inv_pos.mpr (hpos (Real.exp t) (Real.exp_pos t))) (Real.exp_pos t)
  have hLmono : StrictMono L := by
    intro x y hxy
    exact hFmono (Real.exp_pos x) (Real.exp_pos y) (Real.exp_lt_exp.mpr hxy)
  have hLtop : Tendsto L atTop atTop := htop.comp Real.tendsto_exp_atTop
  have hLbot : Tendsto L atBot atBot := hbot.comp Real.tendsto_exp_atBot_nhdsGT
  let E : ℝ ≃o ℝ := hLmono.orderIsoOfSurjective L
    (hLcont.continuous.surjective hLtop hLbot)
  let e : ℝ ≃ₜ ℝ := E.toHomeomorph
  have he_apply (t : ℝ) : e t = L t := rfl
  have hsymm_apply (z : ℝ) : e.symm z = E.symm z := rfl
  have hsymm : ContDiff ℝ ∞ (e.symm : ℝ → ℝ) :=
    e.contDiff_symm_deriv (fun t => (hLderiv_pos t).ne') hLderiv hLcont
  let g : ℝ → ℝ := fun z => Real.exp (e.symm z)
  have hgcont : ContDiff ℝ ∞ g := Real.contDiff_exp.comp hsymm
  have hgmono : StrictMono g := by
    intro x y hxy
    exact Real.exp_lt_exp.mpr (E.symm.strictMono hxy)
  have hsymm_deriv (z : ℝ) :
      HasDerivAt e.symm ((f (Real.exp (e.symm z)))⁻¹ * Real.exp (e.symm z))⁻¹ z := by
    have hleft : HasDerivAt e
        ((f (Real.exp (e.symm z)))⁻¹ * Real.exp (e.symm z)) (e.symm z) := by
      change HasDerivAt L ((f (Real.exp (e.symm z)))⁻¹ * Real.exp (e.symm z)) (e.symm z)
      exact hLderiv (e.symm z)
    exact HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt
      hleft (hLderiv_pos (e.symm z)).ne'
      (Filter.Eventually.of_forall (fun t => e.apply_symm_apply t))
  have hderivg (z : ℝ) : deriv g z = f (g z) := by
    have hcomp : HasDerivAt g
        (Real.exp (e.symm z) *
          ((f (Real.exp (e.symm z)))⁻¹ * Real.exp (e.symm z))⁻¹) z :=
      (Real.hasDerivAt_exp (e.symm z)).comp z (hsymm_deriv z)
    rw [hcomp.deriv]
    change Real.exp (e.symm z) *
        ((f (Real.exp (e.symm z)))⁻¹ * Real.exp (e.symm z))⁻¹ =
      f (Real.exp (e.symm z))
    have hfne : f (Real.exp (e.symm z)) ≠ 0 :=
      (hpos (Real.exp (e.symm z)) (Real.exp_pos _)).ne'
    have hexpne : Real.exp (e.symm z) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hfne, hexpne]
  refine ⟨g, hgcont, hgmono, fun z => Real.exp_pos _, hderivg, ?_⟩
  intro r hr
  have harg : F r = L (Real.log r) := by
    change F r = F (Real.exp (Real.log r))
    rw [Real.exp_log hr]
  calc
    g (∫ t in r₀..r, (f t)⁻¹) = g (F r) := rfl
    _ = Real.exp (e.symm (L (Real.log r))) := by rw [harg]
    _ = Real.exp (Real.log r) := by
      change Real.exp (e.symm (e (Real.log r))) = Real.exp (Real.log r)
      rw [e.symm_apply_apply]
    _ = r := Real.exp_log hr

end DifferentialGeometry.Analysis

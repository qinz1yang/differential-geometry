module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import DifferentialGeometry.Analysis.Calculus.Derivative.AlmostEverywhereLipschitz
public import DifferentialGeometry.Analysis.Calculus.ParametricIntegral.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import DifferentialGeometry.Analysis.Calculus.Taylor.VanishingSlope

@[expose] public section

namespace DifferentialGeometry

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Interval Topology

noncomputable section

theorem abs_sub_le_third_of_deriv_eq_zero_of_second_deriv_bound
    {f : ℝ → ℝ} (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f t)
    (hzero : deriv f 0 = 0)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |deriv (deriv f) t| ≤ 2 / 3) :
    |f 1 - f 0| ≤ 1 / 3 := by
  have hon : ContDiffOn ℝ (1 + 1 : ℕ) f (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact fun t ht => (hf t ht).contDiffWithinAt
  obtain ⟨t, ht, heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1)
    (show (0 : ℝ) ≠ 1 by norm_num) hon
  have hd0 := (hf 0 (by simp)).differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0) |>.hasDerivAt
  rw [hzero] at hd0
  have hwithin : derivWithin f (Set.Icc (0 : ℝ) 1) 0 = 0 := by
    apply hd0.hasDerivWithinAt.derivWithin
    exact (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) 0 (by simp)
  have hTaylor : taylorWithinEval f 1 (Set.uIcc (0 : ℝ) 1) 0 1 = f 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, taylorWithinEval_succ]
    simp [iteratedDerivWithin_one, hwithin]
  rw [hTaylor] at heq
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
    have hto : t ∈ Set.Ioo (0 : ℝ) 1 := by simpa only [Set.uIoo_of_lt (by norm_num : (0 : ℝ) < 1)] using ht
    exact ⟨hto.1.le, hto.2.le⟩
  have hb := hbound t ht'
  norm_num only [Nat.factorial_succ, Nat.factorial_zero, Nat.cast_mul, Nat.cast_one,
    Nat.cast_ofNat, one_mul, mul_one, sub_zero, one_pow] at heq
  rw [iteratedDeriv_succ, iteratedDeriv_one] at heq
  rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [hb]

namespace Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_quadratic_value_linear_derivative_bound_of_fderiv_eq_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {φ : ℂ → X} (hφ : ContDiffAt ℝ 2 φ 0) (hD : fderiv ℝ φ 0 = 0) :
    ∃ K > 0, ∀ᶠ w in 𝓝 (0 : ℂ),
      ‖φ w - φ 0‖ ≤ K * ‖w‖ ^ 2 ∧ ‖fderiv ℝ φ w‖ ≤ K * ‖w‖ := by
  let f : ℝ × ℂ → X := fun q => φ q.2
  have hf : ContDiffAt ℝ 2 f (0, 0) := hφ.comp (0, 0) contDiffAt_snd
  have hdf (w : ℂ) (hw : ContDiffAt ℝ 2 φ w) :
      fderiv ℝ f (0, w) = (fderiv ℝ φ w).comp (ContinuousLinearMap.snd ℝ ℝ ℂ) :=
    ((hw.differentiableAt (by norm_num)).hasFDerivAt.comp (0, w) hasFDerivAt_snd).fderiv
  have hz : (fderiv ℝ f (0, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ) = 0 := by
    rw [hdf 0 hφ, hD]
    simp
  obtain ⟨r, K, hr, _hr1, hK, hb⟩ := exists_local_bounds_of_vanishing_slope_derivative hf hz
  refine ⟨K, hK, ?_⟩
  filter_upwards [ball_mem_nhds (0 : ℂ) hr, hφ.eventually (by norm_num)] with w hw hφw
  have hmem : (0, w) ∈ ball ((0 : ℝ), (0 : ℂ)) r := by
    simpa [mem_ball, dist_eq_norm] using hw
  have h := hb (0, w) hmem
  have hcomp : (fderiv ℝ f (0, w)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ) =
      fderiv ℝ φ w := by
    rw [hdf w hφw]
    ext v
    rfl
  exact ⟨by simpa [f] using h.1, by simpa [hcomp] using h.2.2⟩

private theorem hasDerivAt_second (g : E → ℝ) (hg : ContDiff ℝ 2 g) (x : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (fderiv ℝ g (t • x)) x)
      (((fderiv ℝ (fderiv ℝ g) (t • x)) x) x) t := by
  have hsmul : HasFDerivAt (fun t : ℝ => t • x) ((1 : ℝ →L[ℝ] ℝ).smulRight x) t := by
    exact (hasStrictFDerivAt_id (x := t)).hasFDerivAt.smul_const x
  have hfd : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (t • x)) (t • x) := by
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ g) Set.univ :=
      hg.contDiffOn.fderiv_of_isOpen isOpen_univ (by decide : (1 : WithTop ℕ∞) + 1 ≤ (2 : WithTop ℕ∞))
    have hd : DifferentiableAt ℝ (fderiv ℝ g) (t • x) :=
      ((h1 _ (Set.mem_univ _)).differentiableWithinAt
        (by decide : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt Filter.univ_mem
    exact hd.hasFDerivAt
  have hc : HasFDerivAt (fun t : ℝ => fderiv ℝ g (t • x))
      ((fderiv ℝ (fderiv ℝ g) (t • x)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight x)) t :=
    HasFDerivAt.comp (hg := hfd) (hf := hsmul)
  have hu : HasFDerivAt (fun t : ℝ => x) 0 t :=
    hasFDerivAt_const (𝕜 := ℝ) (c := x) (x := t)
  have hcapp : HasFDerivAt (fun t : ℝ => (fderiv ℝ g (t • x)) x)
      (((fderiv ℝ (fderiv ℝ g) (t • x)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight x)).flip x) t := by
    simpa using hc.clm_apply hu
  have hdeq : (((fderiv ℝ (fderiv ℝ g) (t • x)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight x)).flip x) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (((fderiv ℝ (fderiv ℝ g) (t • x)) x) x) := by
    apply ContinuousLinearMap.ext
    intro s
    rw [ContinuousLinearMap.flip_apply]
    rw [ContinuousLinearMap.comp_apply]
    rw [ContinuousLinearMap.smulRight_apply]
    rw [map_smul]
    simp
  simpa only [hdeq, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul] using
    hcapp.hasDerivAt

private theorem hasDerivAt_first (g : E → ℝ) (hg : ContDiff ℝ 2 g) (x : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => g (t • x)) ((fderiv ℝ g (t • x)) x) t := by
  have hsmul : HasFDerivAt (fun t : ℝ => t • x) ((1 : ℝ →L[ℝ] ℝ).smulRight x) t := by
    exact (hasStrictFDerivAt_id (x := t)).hasFDerivAt.smul_const x
  have hg' : HasFDerivAt g (fderiv ℝ g (t • x)) (t • x) := by
    have hda : DifferentiableAt ℝ g (t • x) :=
      (hg.contDiffAt (x := t • x)).differentiableAt (by decide : (2 : WithTop ℕ∞) ≠ 0)
    exact hda.hasFDerivAt
  have hcomp : HasFDerivAt (fun t : ℝ => g (t • x))
      ((fderiv ℝ g (t • x)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight x)) t :=
    HasFDerivAt.comp (hg := hg') (hf := hsmul)
  have hdeq : ((fderiv ℝ g (t • x)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight x)) =
      (1 : ℝ →L[ℝ] ℝ).smulRight ((fderiv ℝ g (t • x)) x) := by
    apply ContinuousLinearMap.ext
    intro s
    rw [ContinuousLinearMap.comp_apply]
    rw [ContinuousLinearMap.smulRight_apply]
    rw [map_smul]
    rfl
  simpa only [hdeq, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul] using
    hcomp.hasDerivAt

theorem second_order_taylor_integral (g : E → ℝ) (hg : ContDiff ℝ 2 g) (x : E) :
    g x - g 0 = (fderiv ℝ g 0) x + ∫ t in (0 : ℝ)..1,
      (1 - t) * ((fderiv ℝ (fderiv ℝ g) (t • x)) x) x := by
  let h : ℝ → ℝ := fun t => g (t • x)
  let h' : ℝ → ℝ := fun t => (fderiv ℝ g (t • x)) x
  let h'' : ℝ → ℝ := fun t => ((fderiv ℝ (fderiv ℝ g) (t • x)) x) x
  have hh' : ∀ t : ℝ, HasDerivAt h (h' t) t := by
    intro t
    simpa [h, h'] using hasDerivAt_first g hg x t
  have hh'' : ∀ t : ℝ, HasDerivAt h' (h'' t) t := by
    intro t
    simpa [h', h''] using hasDerivAt_second g hg x t
  have hcont' : ContinuousOn h' (Set.Icc (0 : ℝ) 1) := by
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ g) Set.univ :=
      hg.contDiffOn.fderiv_of_isOpen isOpen_univ (by decide : (1 : WithTop ℕ∞) + 1 ≤ (2 : WithTop ℕ∞))
    have hcont : ContinuousOn (fderiv ℝ g) Set.univ := h1.continuousOn
    have hsmul : Continuous (fun t : ℝ => t • x) :=
      continuous_id.smul continuous_const
    have hmain : ContinuousOn (fun t : ℝ => (fderiv ℝ g (t • x)) x) (Set.Icc (0 : ℝ) 1) := by
      intro t ht
      have hcAt : ContinuousAt (fderiv ℝ g) (t • x) :=
        (hcont (t • x) (Set.mem_univ _)).continuousAt Filter.univ_mem
      have hcomp : ContinuousAt (fun t : ℝ => fderiv ℝ g (t • x)) t :=
        ContinuousAt.comp (f := fun t : ℝ => t • x) (x := t) hcAt hsmul.continuousAt
      exact (hcomp.clm_apply (continuousAt_const (x := t) (y := x))).continuousWithinAt
    simpa [h'] using hmain
  have hcont'' : ContinuousOn h'' (Set.Icc (0 : ℝ) 1) := by
    have h0 : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ g)) Set.univ := by
      have h1 : ContDiffOn ℝ 1 (fderiv ℝ g) Set.univ :=
        hg.contDiffOn.fderiv_of_isOpen isOpen_univ (by decide : (1 : WithTop ℕ∞) + 1 ≤ (2 : WithTop ℕ∞))
      exact h1.fderiv_of_isOpen isOpen_univ (by decide : (0 : WithTop ℕ∞) + 1 ≤ (1 : WithTop ℕ∞))
    have hcont : ContinuousOn (fderiv ℝ (fderiv ℝ g)) Set.univ := h0.continuousOn
    have hsmul : Continuous (fun t : ℝ => t • x) :=
      continuous_id.smul continuous_const
    have hmain : ContinuousOn (fun t : ℝ => ((fderiv ℝ (fderiv ℝ g) (t • x)) x) x)
        (Set.Icc (0 : ℝ) 1) := by
      intro t ht
      have hcAt : ContinuousAt (fderiv ℝ (fderiv ℝ g)) (t • x) :=
        (hcont (t • x) (Set.mem_univ _)).continuousAt Filter.univ_mem
      have hcomp : ContinuousAt (fun t : ℝ => fderiv ℝ (fderiv ℝ g) (t • x)) t :=
        ContinuousAt.comp (f := fun t : ℝ => t • x) (x := t) hcAt hsmul.continuousAt
      exact ((hcomp.clm_apply (continuousAt_const (x := t) (y := x))).clm_apply
        (continuousAt_const (x := t) (y := x))).continuousWithinAt
    simpa [h''] using hmain
  have hcontH : ContDiffOn ℝ 1 h (Set.Icc (0 : ℝ) 1) := by
    have hsmul : ContDiff ℝ 2 (fun t : ℝ => t • x) := by
      exact ContDiff.smul
        (ContDiff.of_le (contDiff_id : ContDiff ℝ ⊤ (id : ℝ → ℝ))
          (by decide : (2 : WithTop ℕ∞) ≤ (⊤ : WithTop ℕ∞)))
        (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ => x))
    have hcomp : ContDiff ℝ 2 (fun t : ℝ => g (t • x)) := hg.comp hsmul
    exact (hcomp.contDiffOn.of_le (by decide : (1 : WithTop ℕ∞) ≤ (2 : WithTop ℕ∞))).mono (by
      intro t ht
      exact Set.mem_univ t)
  have hFTC : ∫ t in (0 : ℝ)..1, h' t = h 1 - h 0 := by
    have hFTC' : ∫ t in (0 : ℝ)..1, deriv h t = h 1 - h 0 :=
      intervalIntegral.integral_deriv_of_contDiffOn_Icc hcontH (by norm_num : (0 : ℝ) ≤ 1)
    rw [← hFTC']
    apply intervalIntegral.integral_congr
    intro t ht
    exact (hh' t).deriv.symm
  have hIBP : ∫ t in (0 : ℝ)..1, (1 - t) * h'' t = - h' 0 + ∫ t in (0 : ℝ)..1, h' t := by
    have hu : ∀ x : ℝ, x ∈ [[(0 : ℝ), 1]] → HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      intro x hx
      change HasDerivAt ((fun _ : ℝ => 1) - id) (-1) x
      simpa only [zero_sub] using
        (hasDerivAt_const (c := (1 : ℝ)) (x := x)).sub (hasDerivAt_id x)
    have hv : ∀ x : ℝ, x ∈ [[(0 : ℝ), 1]] → HasDerivAt h' (h'' x) x := by
      intro x hx
      exact hh'' x
    have hu' : IntervalIntegrable (fun _ : ℝ => (-1 : ℝ)) volume (0 : ℝ) 1 :=
      intervalIntegrable_const
    have hv' : IntervalIntegrable h'' volume (0 : ℝ) 1 :=
      ContinuousOn.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont''
    have hIBP' := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    simpa [h''] using hIBP'
  calc
    g x - g 0 = h 1 - h 0 := by
      simp [h]
    _ = ∫ t in (0 : ℝ)..1, h' t := hFTC.symm
    _ = h' 0 + ∫ t in (0 : ℝ)..1, (1 - t) * h'' t := by
      rw [hIBP]
      ring
    _ = (fderiv ℝ g 0) x + ∫ t in (0 : ℝ)..1, (1 - t) * h'' t := by
      simp [h', h'']

theorem second_order_taylor_integral_of_fderiv_eq_zero (g : E → ℝ) (hg : ContDiff ℝ 2 g) (x : E)
    (hx₀ : fderiv ℝ g 0 = 0) :
    g x - g 0 = ∫ t in (0 : ℝ)..1, (1 - t) * ((fderiv ℝ (fderiv ℝ g) (t • x)) x) x := by
  rw [second_order_taylor_integral g hg x, hx₀]
  simp

theorem fderiv_translate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (c y : E) (hg : DifferentiableAt ℝ g (y + c)) :
    fderiv ℝ (fun z : E => g (z + c)) y = fderiv ℝ g (y + c) := by
  have hc : HasFDerivAt (fun z : E => z + c) (1 : E →L[ℝ] E) y := by
    have h := (hasFDerivAt_id (x := y) (𝕜 := ℝ)).add
      (hasFDerivAt_const (x := y) (c := c) (𝕜 := ℝ))
    change HasFDerivAt (id + fun _ : E => c) (1 : E →L[ℝ] E) y
    have hmap : ContinuousLinearMap.id ℝ E + 0 = (1 : E →L[ℝ] E) := by
      ext z
      simp only [ContinuousLinearMap.id_apply, add_zero, one_apply_eq_self]
    rw [hmap] at h
    exact h
  have hcomp : HasFDerivAt (fun z : E => g (z + c))
      (ContinuousLinearMap.comp (fderiv ℝ g (y + c)) (1 : E →L[ℝ] E)) y := by
    exact HasFDerivAt.comp (x := y) (g := g) (g' := fderiv ℝ g (y + c))
      (f := fun z : E => z + c) (f' := (1 : E →L[ℝ] E)) (hg := hg.hasFDerivAt) (hf := hc)
  have hcomp' : HasFDerivAt (fun z : E => g (z + c)) (fderiv ℝ g (y + c)) y := by
    have hmap : (fderiv ℝ g (y + c)).comp (1 : E →L[ℝ] E) = fderiv ℝ g (y + c) := by
      ext z
      rw [ContinuousLinearMap.comp_apply, one_apply_eq_self]
    rw [hmap] at hcomp
    exact hcomp
  exact hcomp'.fderiv

theorem fderiv_fderiv_translate (g : E → ℝ) (hg : ContDiff ℝ 2 g) (c y : E) :
    fderiv ℝ (fderiv ℝ (fun z : E => g (z + c))) y = fderiv ℝ (fderiv ℝ g) (y + c) := by
  have hfun : fderiv ℝ (fun z : E => g (z + c)) = fun z : E => fderiv ℝ g (z + c) := by
    funext z
    exact fderiv_translate g c z (by
      exact ((hg.contDiffAt (x := z + c)).differentiableAt (by decide : (2 : WithTop ℕ∞) ≠ 0)))
  have hd : DifferentiableAt ℝ (fderiv ℝ g) (y + c) := by
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ g) Set.univ :=
      hg.contDiffOn.fderiv_of_isOpen isOpen_univ (by decide : (1 : WithTop ℕ∞) + 1 ≤ (2 : WithTop ℕ∞))
    exact ((h1 (y + c) (Set.mem_univ _)).differentiableWithinAt
      (by decide : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt Filter.univ_mem
  calc
    fderiv ℝ (fderiv ℝ (fun z : E => g (z + c))) y
        = fderiv ℝ (fun z : E => fderiv ℝ g (z + c)) y := by rw [hfun]
    _ = fderiv ℝ (fderiv ℝ g) (y + c) := fderiv_translate (fderiv ℝ g) c y hd

theorem second_order_polynomial_derivatives
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : E) (c : F) (p : E →L[ℝ] F) (B : E →L[ℝ] E →L[ℝ] F) (hB : B.flip = B) :
    let P := fun y => c + p (y - x) + (1 / 2 : ℝ) • B (y - x) (y - x)
    ContDiff ℝ (⊤ : ℕ∞) P ∧ P x = c ∧
      ∀ y, fderiv ℝ P y = p + B (y - x) ∧ fderiv ℝ (fderiv ℝ P) y = B := by
  intro P
  have hP : ContDiff ℝ (⊤ : ℕ∞) P :=
    (contDiff_const.add (p.contDiff.comp (contDiff_id.sub contDiff_const))).add
      (((B.contDiff.comp (contDiff_id.sub contDiff_const)).clm_apply
        (contDiff_id.sub contDiff_const)).const_smul (1 / 2 : ℝ))
  have hderiv (y : E) : HasFDerivAt P (p + B (y - x)) y := by
    have hs := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const x
    have hlin : HasFDerivAt (fun z => c + p (z - x)) p y := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id, id_eq] using
        (p.hasFDerivAt.comp y hs).const_add c
    have hquad : HasFDerivAt (fun z => (1 / 2 : ℝ) • B (z - x) (z - x)) (B (y - x)) y := by
      have h := ((B.hasFDerivAt.comp y hs).clm_apply hs).const_smul (1 / 2 : ℝ)
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id, id_eq, hB, Pi.smul_def,
        ← two_smul ℝ, smul_smul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), one_smul] using h
    exact hlin.fun_add hquad
  refine ⟨hP, by simp [P], fun y => ⟨(hderiv y).fderiv, ?_⟩⟩
  have heq : fderiv ℝ P = fun z => p + B (z - x) := funext fun z => (hderiv z).fderiv
  rw [heq]
  have hd := (B.hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x)).const_add p
  simpa only [Function.comp_def, ContinuousLinearMap.comp_id, id_eq] using hd.fderiv

theorem second_order_taylor_isLittleO
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E → E →L[ℝ] F} {f'' : E →L[ℝ] E →L[ℝ] F} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, HasFDerivAt f (f' y) y) (hD : HasFDerivAt f' f'' x) :
    (fun y => f y - f x - f' x (y - x) - (1 / 2 : ℝ) • f'' (y - x) (y - x))
      =o[𝓝 x] (fun y => ‖y - x‖ ^ 2) := by
  have hsym : f''.flip = f'' := by
    ext v w
    exact (second_derivative_symmetric_of_eventually_of_real hf hD v w).symm
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hf
  let P : E → F := fun y => f y - f x - f' x (y - x) - (1 / 2 : ℝ) • f'' (y - x) (y - x)
  let P' : E → E →L[ℝ] F := fun y => f' y - f' x - f'' (y - x)
  have hP (y : E) (hy : y ∈ Metric.ball x r) : HasFDerivAt P (P' y) y := by
    have hs := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const x
    have hlin : HasFDerivAt (fun z => f' x (z - x)) (f' x) y := by
      simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using
        (f' x).hasFDerivAt.comp y hs
    have hquad : HasFDerivAt (fun z => (1 / 2 : ℝ) • f'' (z - x) (z - x))
        (f'' (y - x)) y := by
      have h := ((f''.hasFDerivAt.comp y hs).clm_apply hs).const_smul (1 / 2 : ℝ)
      simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq, hsym, Pi.smul_def,
        ← two_smul ℝ, smul_smul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), one_smul] using h
    exact (((hball hy).sub_const (f x)).sub hlin).sub hquad
  have hp : P' =o[𝓝[Metric.ball x r] x] (fun y => ‖y - x‖ ^ 1) := by
    simpa only [P', pow_one] using hD.isLittleO.norm_right.mono nhdsWithin_le_nhds
  have h := (convex_ball x r).isLittleO_pow_succ (Metric.mem_ball_self hr)
    (fun y hy => (hP y hy).hasFDerivWithinAt) hp
  rw [Metric.isOpen_ball.nhdsWithin_eq (Metric.mem_ball_self hr)] at h
  simpa only [P, sub_self, map_zero, smul_zero, sub_zero] using h

theorem second_order_taylor_isLittleO_of_hasFDerivWithinAt_fderiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {L : NNReal} {f : E → F} {s : Set E} {x : E}
    (hs : s ∈ 𝓝 x) (hf : LipschitzOnWith L f s)
    {B : E →L[ℝ] E →L[ℝ] F}
    (hD : HasFDerivWithinAt (fderiv ℝ f) B {y | DifferentiableAt ℝ f y} x) :
    (fun y => f y - f x - fderiv ℝ f x (y - x) - (1 / 2 : ℝ) • B (y - x) (y - x))
      =o[𝓝 x] (fun y => ‖y - x‖ ^ 2) := by
  borelize E
  let μ : Measure E := Measure.addHaar
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  have hbound := hD.isLittleO.bound (half_pos hc)
  obtain ⟨r, hr, hrb⟩ := Metric.mem_nhdsWithin_iff.mp hbound
  obtain ⟨R, hR, hRs⟩ := Metric.mem_nhds_iff.mp hs
  filter_upwards [Metric.ball_mem_nhds x (half_pos (lt_min hr hR))] with y hy
  by_cases hxy : y = x
  · subst y
    simp
  have hn : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hsmall : 2 * ‖y - x‖ < min r R := by
    have hh : ‖y - x‖ < min r R / 2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hy
    linarith
  have hbs : Metric.ball x (2 * ‖y - x‖) ⊆ s := by
    intro z hz
    exact hRs (lt_trans hz (hsmall.trans_le (min_le_right r R)))
  have hLip := hf.mono hbs
  have hdiff : ∀ᵐ z ∂μ.restrict (Metric.ball x (2 * ‖y - x‖)), DifferentiableAt ℝ f z := by
    filter_upwards [hLip.ae_differentiableWithinAt Metric.isOpen_ball.measurableSet,
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz hzb
    exact hz.differentiableAt (Metric.isOpen_ball.mem_nhds hzb)
  have hest : ∀ᵐ z ∂μ.restrict (Metric.ball x (2 * ‖y - x‖)),
      ‖fderiv ℝ f z - (fderiv ℝ f x - B x) - B z‖ ≤ c * ‖y - x‖ := by
    filter_upwards [hdiff, ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hzd hzb
    have hzr : z ∈ Metric.ball x r := lt_trans hzb (hsmall.trans_le (min_le_left r R))
    have h := hrb ⟨hzr, hzd⟩
    have heq : fderiv ℝ f z - (fderiv ℝ f x - B x) - B z =
        fderiv ℝ f z - fderiv ℝ f x - B (z - x) := by rw [map_sub]; abel
    rw [heq]
    calc
      _ ≤ c / 2 * ‖z - x‖ := h
      _ ≤ c / 2 * (2 * ‖y - x‖) :=
        mul_le_mul_of_nonneg_left (by simpa only [Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.mp hzb).le) (by positivity)
      _ = c * ‖y - x‖ := by ring
  have hh := norm_sub_quadratic_le_of_ae_norm_fderiv_sub_le Metric.isOpen_ball (convex_ball _ _)
    hLip (fderiv ℝ f x - B x) B (C := ⟨c * ‖y - x‖, by positivity⟩) hest
    (Metric.mem_ball_self (by positivity : 0 < 2 * ‖y - x‖))
    (show y ∈ Metric.ball x (2 * ‖y - x‖) by rw [Metric.mem_ball, dist_eq_norm]; linarith)
  have heq : f y - f x - (fderiv ℝ f x - B x) (y - x) - B x (y - x) =
      f y - f x - fderiv ℝ f x (y - x) := by rw [sub_apply]; abel
  rw [heq] at hh
  change ‖f y - f x - fderiv ℝ f x (y - x) - (1 / 2 : ℝ) • B (y - x) (y - x)‖ ≤
    (c * ‖y - x‖) * ‖y - x‖ at hh
  change ‖f y - f x - fderiv ℝ f x (y - x) - (1 / 2 : ℝ) • B (y - x) (y - x)‖ ≤
    c * ‖‖y - x‖ ^ 2‖
  rw [Real.norm_of_nonneg (sq_nonneg ‖y - x‖)]
  nlinarith only [hh]

theorem fderiv_fderiv_comp_affine
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} (A : E →L[ℝ] F) (c : F) (y v w : E)
    (hf : ContDiffAt ℝ 2 f (c + A y)) :
    fderiv ℝ (fderiv ℝ (fun z => f (c + A z))) y v w =
      fderiv ℝ (fderiv ℝ f) (c + A y) (A v) (A w) := by
  have hg (z : E) : HasFDerivAt (fun q => c + A q) A z := A.hasFDerivAt.const_add c
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) (c + A y) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have heq : fderiv ℝ (fun z => f (c + A z)) =ᶠ[𝓝 y]
      (fun z => (fderiv ℝ f (c + A z)).comp A) := by
    filter_upwards [(hg y).continuousAt (hf.eventually (by norm_num))] with z hz
    change ContDiffAt ℝ 2 f (c + A z) at hz
    exact ((hz.differentiableAt (by norm_num)).hasFDerivAt.comp z (hg z)).fderiv
  rw [heq.fderiv_eq]
  have hdcomp : DifferentiableAt ℝ (fun z => fderiv ℝ f (c + A z)) y :=
    hdf.comp y (hg y).differentiableAt
  rw [fderiv_clm_comp hdcomp (differentiableAt_const A)]
  have hd : fderiv ℝ (fun z => fderiv ℝ f (c + A z)) y =
      (fderiv ℝ (fderiv ℝ f) (c + A y)).comp A :=
    (hdf.hasFDerivAt.comp y (hg y)).fderiv
  rw [hd]
  simp

namespace Calculus

open Asymptotics

theorem coefficient_zero_of_monomial_littleO {c : ℝ} {n : ℕ}
    (h : (fun t : ℝ => c * t ^ n) =o[𝓝 (0 : ℝ)] (fun t => t ^ n)) : c = 0 := by
  by_contra hc
  have hcpos : 0 < |c| := abs_pos.mpr hc
  have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖c * t ^ n‖ ≤ |c| / 2 * ‖t ^ n‖ :=
    (h.bound (half_pos hcpos)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, htpos⟩ := (hb.and (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t)).exists
  have hp : 0 < t ^ n := pow_pos htpos n
  simp only [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos htpos] at ht
  nlinarith

theorem taylor_eq_last_of_lower_zero (f : ℝ → ℝ) (n : ℕ)
    (h : ∀ j < n, iteratedDeriv j f 0 = 0) (t : ℝ) :
    taylorWithinEval f n univ 0 t =
      (n.factorial : ℝ)⁻¹ * iteratedDeriv n f 0 * t ^ n := by
  rw [taylor_within_apply, Finset.sum_range_succ]
  have hsum : ∑ j ∈ Finset.range n,
      ((j.factorial : ℝ)⁻¹ * (t - 0) ^ j) • iteratedDerivWithin j f univ 0 = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [iteratedDerivWithin_univ, h j (Finset.mem_range.mp hj), smul_zero]
  rw [hsum]
  simp only [zero_add, sub_zero, iteratedDerivWithin_univ, smul_eq_mul]
  ring

theorem scalar_jets_of_monomial_asymptotic {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) {n : ℕ} {c : ℝ}
    (h : (fun t : ℝ => f t - c * t ^ n) =o[𝓝 (0 : ℝ)] (fun t => t ^ n)) :
    (∀ j < n, iteratedDeriv j f 0 = 0) ∧
      (n.factorial : ℝ)⁻¹ * iteratedDeriv n f 0 = c := by
  have hzero : ∀ j < n, iteratedDeriv j f 0 = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hbelow : ∀ i < j, iteratedDeriv i f 0 = 0 :=
        fun i hi => ih i hi (lt_trans hi hj)
      have hp : (fun t : ℝ => t ^ n) =o[𝓝 (0 : ℝ)] (fun t => t ^ j) :=
        isLittleO_pow_pow hj
      have hs : f =o[𝓝 (0 : ℝ)] (fun t => t ^ j) := by
        have hh := (h.trans_isBigO hp.isBigO).add (hp.const_mul_left c)
        simpa only [sub_add_cancel] using hh
      have ht := taylor_isLittleO_univ (hf.of_le (m := (j : ℕ∞ω)) (by simp))
        (x₀ := (0 : ℝ))
      simp only [sub_zero, taylor_eq_last_of_lower_zero f j hbelow] at ht
      have hc : (j.factorial : ℝ)⁻¹ * iteratedDeriv j f 0 = 0 := by
        apply coefficient_zero_of_monomial_littleO (n := j)
        have hh := hs.sub ht
        simpa only [sub_sub_cancel] using hh
      exact (mul_eq_zero.mp hc).resolve_left (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero j))
  refine ⟨hzero, ?_⟩
  have ht := taylor_isLittleO_univ (hf.of_le (m := (n : ℕ∞ω)) (by simp))
    (x₀ := (0 : ℝ))
  simp only [sub_zero, taylor_eq_last_of_lower_zero f n hzero] at ht
  have hc : (n.factorial : ℝ)⁻¹ * iteratedDeriv n f 0 - c = 0 := by
    apply coefficient_zero_of_monomial_littleO (n := n)
    convert h.sub ht using 1
    ext t
    ring
  exact sub_eq_zero.mp hc

theorem scalar_jets_of_derivative_factor {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hvalue : f 0 = 0) {k : ℕ} {c : ℝ → ℝ}
    (hc : ContinuousAt c 0)
    (hfactor : deriv f =ᶠ[𝓝 (0 : ℝ)] (fun t => t ^ k * c t)) :
    (∀ j ≤ k, iteratedDeriv j f 0 = 0) ∧
      ((k + 1).factorial : ℝ)⁻¹ * iteratedDeriv (k + 1) f 0 =
        c 0 / ((k + 1 : ℕ) : ℝ) := by
  have hs : (fun t => c t - c 0) =o[𝓝 (0 : ℝ)] (fun _ => (1 : ℝ)) := by
    apply (isLittleO_one_iff ℝ).mpr
    simpa only [sub_self] using hc.tendsto.sub_const (c 0)
  have hm := hs.mul_isBigO (isBigO_refl (fun t : ℝ => t ^ k) (𝓝 0))
  have ha : (fun t => deriv f t - c 0 * t ^ k) =o[𝓝 (0 : ℝ)]
      (fun t => t ^ k) := by
    apply hm.congr'
    · filter_upwards [hfactor] with t ht
      rw [ht]
      ring
    · exact Eventually.of_forall (fun t => one_mul (t ^ k))
  have hg : ContDiff ℝ ∞ (deriv f) := hf.deriv'
  obtain ⟨hlower, htop⟩ := scalar_jets_of_monomial_asymptotic hg ha
  refine ⟨?_, ?_⟩
  · intro j hj
    cases j with
    | zero => simpa using hvalue
    | succ j =>
      rw [iteratedDeriv_succ']
      exact hlower j (by omega)
  · calc
      _ = (((k + 1 : ℕ) : ℝ))⁻¹ *
          ((k.factorial : ℝ)⁻¹ * iteratedDeriv k (deriv f) 0) := by
        rw [iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
        ring
      _ = c 0 / ((k + 1 : ℕ) : ℝ) := by rw [htop]; ring

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def hadamardFactor (f : ℝ → F) (a : ℝ) (x : ℝ) : F :=
  ∫ t in (0 : ℝ)..1, deriv f (a + t * (x - a))

theorem hadamardFactor_contDiff (f : ℝ → F) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (a : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (hadamardFactor f a) := by
  have hderiv : ContDiff ℝ (⊤ : ℕ∞) (deriv f) :=
    (contDiff_infty_iff_deriv.mp hf).2
  have hH : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => deriv f (a + p.2 * (p.1 - a))) Set.univ := by
    have hinner : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => a + p.2 * (p.1 - a)) := by
      fun_prop
    exact hderiv.comp_contDiffOn hinner.contDiffOn
  have hmain := contDiffOn_paramIntervalIntegral
    (f := fun x : ℝ => fun t : ℝ => deriv f (a + t * (x - a))) hH
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun x : ℝ => ∫ t in (0 : ℝ)..1, deriv f (a + t * (x - a)))
  exact contDiffOn_univ.mp hmain

theorem hadamard_factorization (f : ℝ → F) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (a x : ℝ) :
    f x - f a = (x - a) • hadamardFactor f a x := by
  let w : ℝ := x - a
  let φ : ℝ → F := fun t => f (a + t * w)
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := by
    dsimp [φ]
    have hinner : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => a + t * w) := by
      fun_prop
    exact hf.comp hinner
  have hφ₁ : ContDiffOn ℝ 1 φ (Set.Icc (0 : ℝ) 1) :=
    (hφ.contDiffOn.of_le (by decide : (1 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞))).mono
      (Set.subset_univ _)
  have hFTC : (∫ t in (0 : ℝ)..1, deriv φ t) = φ 1 - φ 0 :=
    intervalIntegral.integral_deriv_of_contDiffOn_Icc hφ₁ (by norm_num)
  have hderivφ : ∀ t : ℝ, deriv φ t = w • deriv f (a + t * w) := by
    intro t
    dsimp [φ]
    have hrewrite : (fun t : ℝ => f (a + t * w)) =
        fun t : ℝ => (fun u : ℝ => f (a + u)) (w * t) := by
      funext t
      rw [mul_comm t w]
    rw [hrewrite]
    rw [deriv_comp_mul_left (c := w) (f := fun u : ℝ => f (a + u)) (x := t)]
    rw [deriv_comp_const_add]
    rw [mul_comm w t]
  calc
    f x - f a = φ 1 - φ 0 := by
      dsimp [φ, w]
      have h1 : a + 1 * (x - a) = x := by ring
      have h0 : a + 0 * (x - a) = a := by ring
      rw [h1, h0]
    _ = ∫ t in (0 : ℝ)..1, deriv φ t := hFTC.symm
    _ = ∫ t in (0 : ℝ)..1, w • deriv f (a + t * w) := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact hderivφ t
    _ = w • ∫ t in (0 : ℝ)..1, deriv f (a + t * w) := by
      rw [intervalIntegral.integral_smul]
    _ = (x - a) • hadamardFactor f a x := by
      simp [hadamardFactor, w]

theorem exists_contDiff_hadamardFactor (f : ℝ → F) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (a : ℝ) :
    ∃ g : ℝ → F, ContDiff ℝ (⊤ : ℕ∞) g ∧
      ∀ x : ℝ, f x - f a = (x - a) • g x :=
  ⟨hadamardFactor f a, hadamardFactor_contDiff f hf a, hadamard_factorization f hf a⟩

private theorem deriv_comp_continuousLinearMap
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] ℝ) {f : ℝ → V} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    deriv (fun s => L (f s)) t = L (deriv f t) := by
  have h := fderiv_comp_deriv (𝕜 := ℝ) (l := L) (f := f) (x := t) L.differentiableAt hf
  simpa only [Function.comp_def, ContinuousLinearMap.fderiv] using h

private theorem continuousLinearMap_iteratedDeriv_comp
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] ℝ) {f : ℝ → V} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t => L (f t)) x = L (iteratedDeriv n f x) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
  have hcomp : iteratedFDeriv ℝ n (fun t => L (f t)) x =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ n f x) := by
    simpa only [Function.comp_def] using
      ContinuousLinearMap.iteratedFDeriv_comp_left (𝕜 := ℝ) (f := f) (x := x) L
        ((hf.contDiffAt (x := x)).of_le (by simp : (n : ℕ∞ω) ≤ ∞)) (i := n) le_rfl
  rw [hcomp]
  simp [ContinuousLinearMap.compContinuousMultilinearMap_coe]

theorem jets_of_derivative_factor {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} (hf : ContDiff ℝ ∞ f) (hvalue : f 0 = 0) {k : ℕ} {c : ℝ → V}
    (hc : ContinuousAt c 0)
    (hfactor : ∀ᶠ t in 𝓝 (0 : ℝ), deriv f t = t ^ k • c t) :
    (∀ j ≤ k, iteratedDeriv j f 0 = 0) ∧
      ((k + 1).factorial : ℝ)⁻¹ • iteratedDeriv (k + 1) f 0 =
        ((k + 1 : ℕ) : ℝ)⁻¹ • c 0 := by
  have hfL (L : V →L[ℝ] ℝ) : ContDiff ℝ ∞ (fun t => L (f t)) :=
    L.contDiff.comp hf
  have hvalueL (L : V →L[ℝ] ℝ) : (fun t => L (f t)) 0 = 0 := by
    simp [hvalue]
  have hcL (L : V →L[ℝ] ℝ) : ContinuousAt (fun t => L (c t)) 0 :=
    L.continuous.continuousAt.comp hc
  have hfactorL (L : V →L[ℝ] ℝ) :
      deriv (fun t => L (f t)) =ᶠ[𝓝 (0 : ℝ)] fun t => t ^ k * L (c t) := by
    filter_upwards [hfactor] with t ht
    rw [deriv_comp_continuousLinearMap L (hf.differentiable (by simp) t), ht, map_smul]
    simp [smul_eq_mul]
  constructor
  · intro j hj
    rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
    intro L
    have hL := scalar_jets_of_derivative_factor (hfL L) (hvalueL L) (hcL L) (hfactorL L)
    rw [← continuousLinearMap_iteratedDeriv_comp L hf j 0]
    simpa using hL.1 j hj
  · rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
    intro L
    have hL := scalar_jets_of_derivative_factor (hfL L) (hvalueL L) (hcL L) (hfactorL L)
    rw [continuousLinearMap_iteratedDeriv_comp L hf (k + 1) 0] at hL
    rw [map_smul, map_smul]
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hL.2

end Calculus

end Analysis

end

end DifferentialGeometry

section

section

open Set
open scoped ContDiff

namespace DifferentialGeometry.Analysis.Calculus

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem hadamard_factorization_of_contDiffOn {f : ℝ → F} {a x : ℝ}
    (hf : ContDiffOn ℝ 1 f (uIcc a x)) :
    f x - f a = (x - a) • hadamardFactor f a x := by
  rw [← intervalIntegral.integral_deriv_of_contDiffOn_uIcc hf]
  symm
  simpa only [hadamardFactor, mul_comm (x - a), zero_mul, one_mul, add_zero,
    add_sub_cancel] using
    intervalIntegral.smul_integral_comp_add_mul (deriv f) (x - a) a
      (a := (0 : ℝ)) (b := 1)

end DifferentialGeometry.Analysis.Calculus

end

section

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.Calculus

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def hadamardFactorWithin (f : ℝ → F) (U : Set ℝ) (a x : ℝ) : F :=
  ∫ t in (0 : ℝ)..1, derivWithin f U (a + t * (x - a))

theorem hadamardFactorWithin_eq_hadamardFactor
    {f g : ℝ → F} {U W : Set ℝ} (hU : UniqueDiffOn ℝ U) (hW : IsOpen W)
    (heq : EqOn f g (W ∩ U)) (hg : DifferentiableOn ℝ g W)
    {a x : ℝ} (hseg : uIcc a x ⊆ W ∩ U) :
    hadamardFactorWithin f U a x = hadamardFactor g a x := by
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa using ht
  have hr : a + t * (x - a) ∈ uIcc a x := by
    simpa only [segment_eq_uIcc, AffineMap.lineMap_apply_ring', add_comm] using
      (lineMap_mem_segment (𝕜 := ℝ) a x ht')
  have hpoint := hseg hr
  have hnear : f =ᶠ[𝓝[U] (a + t * (x - a))] g := by
    filter_upwards [nhdsWithin_le_nhds (hW.mem_nhds hpoint.1),
      self_mem_nhdsWithin] with y hyW hyU
    exact heq ⟨hyW, hyU⟩
  dsimp only
  rw [hnear.derivWithin_eq_of_mem hpoint.2]
  exact ((hg _ hpoint.1).differentiableAt (hW.mem_nhds hpoint.1)).derivWithin
    (hU _ hpoint.2)

theorem hadamardFactorWithin_Ici_zero_eq {f : ℝ → F} {x : ℝ} (hx : 0 < x) :
    hadamardFactorWithin f (Ici 0) 0 x = hadamardFactor f 0 x := by
  apply intervalIntegral.integral_congr_ae
  exact Filter.Eventually.of_forall fun t ht => by
    have ht' : t ∈ Ioc (0 : ℝ) 1 := by simpa only [uIoc_of_le zero_le_one] using ht
    simp only [sub_zero, zero_add]
    exact derivWithin_of_mem_nhds (Ici_mem_nhds (mul_pos ht'.1 hx))

theorem hadamardFactorWithin_self [CompleteSpace F] (f : ℝ → F) (U : Set ℝ) (a : ℝ) :
    hadamardFactorWithin f U a a = derivWithin f U a := by
  simp [hadamardFactorWithin]

end DifferentialGeometry.Analysis.Calculus

end

end

end

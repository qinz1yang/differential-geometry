module

public import DifferentialGeometry.Analysis.Calculus.Derivative.QuadraticDeviation
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

section

noncomputable section

open Filter Set
open scoped Topology NNReal

namespace DifferentialGeometry.Analysis

theorem deriv_deriv_add_mul_sq {φ : ℝ → ℝ} (hφ : ContDiffAt ℝ 2 φ 0) (Q : ℝ) :
    deriv (deriv (fun r => φ r + Q * r ^ 2)) 0 = deriv (deriv φ) 0 + 2 * Q := by
  have hquadratic (r : ℝ) : HasDerivAt (fun s : ℝ => Q * s ^ 2) (Q * (2 * r)) r := by
    simpa using
      ((hasDerivAt_id r).pow 2).const_mul Q
  have hfirst : deriv (fun r => φ r + Q * r ^ 2) =ᶠ[𝓝 (0 : ℝ)]
      (fun r => deriv φ r + Q * (2 * r)) := by
    filter_upwards [hφ.eventually (by norm_num)] with r hr
    exact ((hr.differentiableAt (by norm_num)).hasDerivAt.add (hquadratic r)).deriv
  rw [hfirst.deriv_eq]
  have hφ' : DifferentiableAt ℝ (deriv φ) 0 :=
    (hφ.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hlinear : HasDerivAt (fun r : ℝ => Q * (2 * r)) (2 * Q) 0 := by
    simpa only [id_eq, mul_one, mul_comm Q 2] using
      ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_mul Q
  exact (hφ'.hasDerivAt.add hlinear).deriv

theorem upper_support_add_mul_sq_of_dist_le
    {M : Type*} [PseudoMetricSpace M] {f : M → ℝ} {s : Set M} {L : ℝ≥0}
    (hf : LipschitzOnWith L f s) {β γ : ℝ → M} {φ : ℝ → ℝ} {C D : ℝ}
    (hcenter : β 0 = γ 0)
    (hmem : ∀ᶠ r in 𝓝 (0 : ℝ), β r ∈ s ∧ γ r ∈ s)
    (hdeviation : ∀ᶠ r in 𝓝 (0 : ℝ), dist (β r) (γ r) ≤ C * r ^ 2)
    (hφ : ContDiffAt ℝ 2 φ 0) (htouch : φ 0 = f (γ 0))
    (hupper : (fun r => f (γ r)) ≤ᶠ[𝓝 (0 : ℝ)] φ)
    (hsecond : deriv (deriv φ) 0 ≤ D) :
    ContDiffAt ℝ 2 (fun r => φ r + ((L : ℝ) * C) * r ^ 2) 0 ∧
      (φ 0 + ((L : ℝ) * C) * (0 : ℝ) ^ 2 = f (β 0)) ∧
      ((fun r => f (β r)) ≤ᶠ[𝓝 (0 : ℝ)]
        (fun r => φ r + ((L : ℝ) * C) * r ^ 2)) ∧
      deriv (deriv (fun r => φ r + ((L : ℝ) * C) * r ^ 2)) 0 ≤
        D + 2 * (L : ℝ) * C := by
  refine ⟨hφ.add (by fun_prop), ?_, ?_, ?_⟩
  · simpa only [zero_pow two_ne_zero, mul_zero, add_zero, hcenter] using htouch
  · filter_upwards [hmem, hdeviation, hupper] with r hr hdev hup
    have hdiff : f (β r) - f (γ r) ≤ (L : ℝ) * dist (β r) (γ r) :=
      (le_abs_self _).trans (by
        simpa only [Real.dist_eq] using hf.dist_le_mul (β r) hr.1 (γ r) hr.2)
    have hdiff' := hdiff.trans (mul_le_mul_of_nonneg_left hdev L.coe_nonneg)
    calc
      f (β r) ≤ f (γ r) + (L : ℝ) * (C * r ^ 2) := by linarith
      _ ≤ φ r + (L : ℝ) * (C * r ^ 2) := by linarith only [hup]
      _ = φ r + ((L : ℝ) * C) * r ^ 2 := by ring
  · rw [deriv_deriv_add_mul_sq hφ]
    nlinarith only [hsecond]

end DifferentialGeometry.Analysis

end

end

noncomputable section

open Filter Set
open scoped Topology NNReal

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_affine_upper_support_of_curve_upper_support
    {f : E → ℝ} {s : Set E} {L : ℝ≥0} (hf : LipschitzOnWith L f s)
    {v w : E} (hs : s ∈ 𝓝 v) {γ : ℝ → E} {φ : ℝ → ℝ} {C D : ℝ}
    (hγ : ContDiffAt ℝ 2 γ 0) (hvalue : γ 0 = v) (hvelocity : deriv γ 0 = w)
    (hacceleration : ‖deriv (deriv γ) 0‖ ≤ C * ‖w‖ ^ 2)
    (hφ : ContDiffAt ℝ 2 φ 0) (htouch : φ 0 = f (γ 0))
    (hupper : (fun r => f (γ r)) ≤ᶠ[𝓝 (0 : ℝ)] φ)
    (hsecond : deriv (deriv φ) 0 ≤ D * ‖w‖ ^ 2) :
    ∃ ψ : ℝ → ℝ, ContDiffAt ℝ 2 ψ 0 ∧ ψ 0 = f v ∧
      (fun r => f (v + r • w)) ≤ᶠ[𝓝 (0 : ℝ)] ψ ∧
      deriv (deriv ψ) 0 ≤ (D + 2 * (L : ℝ) * (C + 1)) * ‖w‖ ^ 2 := by
  by_cases hw : w = 0
  · refine ⟨fun _ => f v, contDiffAt_const, rfl, ?_, ?_⟩
    · exact Eventually.of_forall fun r => by simp only [hw, smul_zero, add_zero, le_refl]
    · simp [hw]
  · have hdeviation : ∀ᶠ r in 𝓝 (0 : ℝ),
        dist (v + r • w) (γ r) ≤ ((C + 1) * ‖w‖ ^ 2) * r ^ 2 := by
      simpa only [dist_eq_norm, norm_sub_rev] using
        eventually_norm_sub_affine_le_of_second_deriv_bound_at_zero
          hγ hw hvalue hvelocity hacceleration
    have hline : ContinuousAt (fun r : ℝ => v + r • w) 0 := by fun_prop
    have hlineMem : ∀ᶠ r in 𝓝 (0 : ℝ), v + r • w ∈ s :=
      hline.preimage_mem_nhds (by simpa only [zero_smul, add_zero] using hs)
    have hγMem : ∀ᶠ r in 𝓝 (0 : ℝ), γ r ∈ s :=
      hγ.continuousAt.preimage_mem_nhds (by simpa only [hvalue] using hs)
    obtain ⟨hψ, hψtouch, hψupper, hψsecond⟩ :=
      upper_support_add_mul_sq_of_dist_le hf
        (by simpa only [zero_smul, add_zero] using hvalue.symm)
        (hlineMem.and hγMem) hdeviation hφ htouch hupper hsecond
    refine ⟨_, hψ, ?_, hψupper, ?_⟩
    · simpa only [zero_smul, add_zero] using hψtouch
    · convert hψsecond using 1; ring

end DifferentialGeometry.Analysis

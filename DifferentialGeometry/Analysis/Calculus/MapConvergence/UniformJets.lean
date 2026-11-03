module

public import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition

@[expose] public section

set_option autoImplicit false

open Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

open DifferentialGeometry.CheegerGromovCompactness

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem mapCInfConvergence_zero_of_uniform_sampled_jets
    {U : Set E} (hU : IsOpen U) {J : Set ℝ}
    (f : ℕ → ℝ → E → F) (hf : ∀ n t, t ∈ J → ContDiffOn ℝ ∞ (f n t) U)
    (hunif : ∀ K : Set E, IsCompact K → K ⊆ U → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K, ‖iteratedFDeriv ℝ r (f n t) y‖ ≤ ε)
    (θ : ℕ → ℕ) (hθ : Tendsto θ atTop atTop) (τ : ℕ → ℝ) (hτ : ∀ n, τ n ∈ J) :
    MapCInfConvergenceOnCompacts U (fun n => f (θ n) (τ n)) (fun _ => 0) := by
  intro K hK hKU m
  apply mapCPConvergenceOn_of_tendstoUniformlyOn hU hKU
    (fun n => (hf (θ n) (τ n) (hτ n)).of_le (by exact_mod_cast le_top)) contDiffOn_const
  intro r _hr
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := hunif K hK hKU r (ε / 2) (by positivity)
  filter_upwards [hθ.eventually_ge_atTop N] with n hn
  intro y hy
  have hh := hN (θ n) hn (τ n) (hτ n) y hy
  simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply, dist_eq_norm, zero_sub, norm_neg]
    using hh.trans_lt (by linarith : ε / 2 < ε)

end DifferentialGeometry.Analysis

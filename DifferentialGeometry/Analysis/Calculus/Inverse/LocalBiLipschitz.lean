module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology NNReal ENNReal

namespace DifferentialGeometry.Analysis

namespace HasStrictFDerivAt

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_antilipschitzOnWith {f : E → F} {f' : E →L[ℝ] F} {x : E}
    (hf : HasStrictFDerivAt f f' x) (hinj : Function.Injective f') :
    ∃ W ∈ 𝓝 x, ∃ L : ℝ≥0, ∀ y ∈ W, ∀ z ∈ W,
      edist y z ≤ (L : ℝ≥0∞) * edist (f y) (f z) := by
  obtain ⟨K, hKpos, hK⟩ :=
    (LinearMap.injective_iff_antilipschitz f'.toLinearMap).mp hinj
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hε : ∀ᶠ p : E × E in 𝓝 (x, x),
      ‖f p.1 - f p.2 - f' (p.1 - p.2)‖ ≤ 1 / (2 * K) * ‖p.1 - p.2‖ :=
    Asymptotics.isLittleO_iff.1 (hasStrictFDerivAt_iff_isLittleO.mp hf) (by positivity)
  rw [nhds_prod_eq] at hε
  obtain ⟨W, hW, hWε⟩ := (Filter.eventually_prod_self_iff
    (r := fun a b => ‖f a - f b - f' (a - b)‖ ≤ 1 / (2 * K) * ‖a - b‖)).mp hε
  refine ⟨W, hW, 2 * K, fun y hy z hz => ?_⟩
  have h1 := hWε y hy z hz
  have h2 : dist y z ≤ K * dist (f' y) (f' z) := hK.le_mul_dist y z
  rw [dist_eq_norm, dist_eq_norm, ← map_sub] at h2
  have h3 : ‖f' (y - z)‖ ≤ ‖f y - f z‖ + 1 / (2 * K) * ‖y - z‖ := by
    calc ‖f' (y - z)‖ = ‖(f y - f z) - (f y - f z - f' (y - z))‖ := by rw [sub_sub_cancel]
      _ ≤ ‖f y - f z‖ + ‖f y - f z - f' (y - z)‖ := norm_sub_le _ _
      _ ≤ _ := by gcongr
  have h4 : ‖y - z‖ ≤ 2 * K * ‖f y - f z‖ := by
    have h5 : ‖y - z‖ ≤ K * (‖f y - f z‖ + 1 / (2 * K) * ‖y - z‖) :=
      h2.trans (by gcongr)
    have h6 : K * (‖f y - f z‖ + 1 / (2 * K) * ‖y - z‖) = K * ‖f y - f z‖ + ‖y - z‖ / 2 := by
      field_simp
    linarith
  rw [edist_dist, edist_dist]
  have h7 : dist y z ≤ ((2 * K : ℝ≥0) : ℝ) * dist (f y) (f z) := by
    rw [dist_eq_norm, dist_eq_norm]
    push_cast
    exact h4
  calc ENNReal.ofReal (dist y z) ≤ ENNReal.ofReal (((2 * K : ℝ≥0) : ℝ) * dist (f y) (f z)) :=
        ENNReal.ofReal_le_ofReal h7
    _ = ((2 * K : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (dist (f y) (f z)) := by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]

theorem exists_local_biLipschitz {f : E → F} {f' : E →L[ℝ] F} {x : E}
    (hf : HasStrictFDerivAt f f' x) (hinj : Function.Injective f') :
    ∃ U ∈ 𝓝 x, ∃ K L : ℝ≥0, LipschitzOnWith K f U ∧
      ∀ y ∈ U, ∀ z ∈ U, edist y z ≤ (L : ℝ≥0∞) * edist (f y) (f z) := by
  obtain ⟨U₁, hU₁, hlip⟩ := hf.exists_lipschitzOnWith_of_nnnorm_lt (‖f'‖₊ + 1) (by simp)
  obtain ⟨U₂, hU₂, L, hL⟩ := exists_antilipschitzOnWith hf hinj
  exact ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, ‖f'‖₊ + 1, L, hlip.mono inter_subset_left,
    fun y hy z hz => hL y hy.2 z hz.2⟩

theorem locallyInjOn {f : E → F} {f' : E →L[ℝ] F} {x : E}
    (hf : HasStrictFDerivAt f f' x) (hinj : Function.Injective f') :
    ∃ U ∈ 𝓝 x, Set.InjOn f U := by
  obtain ⟨U, hU, L, hL⟩ := exists_antilipschitzOnWith hf hinj
  refine ⟨U, hU, fun y hy z hz h => ?_⟩
  have h0 : edist y z = 0 := by
    refine le_antisymm ?_ (by simp)
    simpa [h] using hL y hy z hz
  exact edist_eq_zero.mp h0

end HasStrictFDerivAt

end DifferentialGeometry.Analysis

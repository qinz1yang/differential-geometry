module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.MetricSpace.Lipschitz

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
end
section Quantitative

noncomputable section

open Function Set Filter
open scoped Topology NNReal

namespace DifferentialGeometry.Analysis

theorem exists_homeomorph_of_lowerSlope_of_boundedDisplacement {f : ℝ → ℝ}
    (hc : Continuous f) (hb : ∃ B, ∀ x, |f x - x| ≤ B) {τ : ℝ} (hτ : 0 < τ)
    (hl : ∀ x y, x ≤ y → τ * (y - x) ≤ f y - f x) :
    ∃ F : ℝ ≃ₜ ℝ, (∀ x, F x = f x) ∧ LipschitzWith (Real.toNNReal (τ⁻¹)) F.symm := by
  obtain ⟨B, hB⟩ := hb
  have hs : StrictMono f := by
    intro x y hxy
    have h := hl x y hxy.le
    have hpos : 0 < τ * (y - x) := mul_pos hτ (sub_pos.mpr hxy)
    linarith
  have hbounds (x : ℝ) : x - B ≤ f x ∧ f x ≤ x + B := by
    have h := hB x
    obtain ⟨h₁, h₂⟩ := abs_le.mp h
    constructor <;> linarith
  have htop : Tendsto f atTop atTop := tendsto_atTop_mono (fun x => (hbounds x).1)
    (by simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-B) tendsto_id)
  have hbot : Tendsto f atBot atBot := tendsto_atBot_mono (fun x => (hbounds x).2)
    (tendsto_atBot_add_const_right atBot B tendsto_id)
  have hsurj : Surjective f := hc.surjective htop hbot
  let e : ℝ ≃ ℝ := Equiv.ofBijective f ⟨hs.injective, hsurj⟩
  have hL : LipschitzWith (Real.toNNReal (τ⁻¹)) e.symm := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    wlog hxy : x ≤ y generalizing x y
    · rw [dist_comm (e.symm x) (e.symm y), dist_comm x y]
      exact this y x (le_of_not_ge hxy)
    have hinv : e.symm x ≤ e.symm y := hs.le_iff_le.mp (by
      change e (e.symm x) ≤ e (e.symm y)
      simpa only [e.apply_symm_apply] using hxy)
    have hb' := hl (e.symm x) (e.symm y) hinv
    change τ * (e.symm y - e.symm x) ≤ e (e.symm y) - e (e.symm x) at hb'
    rw [e.apply_symm_apply, e.apply_symm_apply] at hb'
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hinv), neg_sub,
      Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub,
      Real.coe_toNNReal _ (inv_nonneg.mpr hτ.le)]
    change e.symm y - e.symm x ≤ τ⁻¹ * (y - x)
    have h := (le_div_iff₀ hτ).mpr (by simpa only [mul_comm] using hb')
    simpa only [div_eq_mul_inv, mul_comm] using h
  refine ⟨{ toEquiv := e, continuous_toFun := hc, continuous_invFun := hL.continuous },
    fun _ => rfl, hL⟩

end DifferentialGeometry.Analysis

end
end Quantitative

module

public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology ENNReal

namespace DifferentialGeometry

private theorem tendsto_of_eventual_multiplicative_comparison
    {ι : Type*} {l : Filter ι} {a b : ι → ℝ} {d : ℝ}
    (ha : Tendsto a l (𝓝 d))
    (hcomparison : ∀ epsilon : ℝ, 0 < epsilon →
      ∀ᶠ i in l, b i ≤ (1 + epsilon) * a i ∧ a i ≤ (1 + epsilon) * b i) :
    Tendsto b l (𝓝 d) := by
  apply Metric.tendsto_nhds.mpr
  intro eta heta
  let K : ℝ := |d| + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  have hdK : d < K := by dsimp only [K]; linarith [le_abs_self d]
  let delta : ℝ := eta / (4 * K)
  have hdelta : 0 < delta := div_pos heta (mul_pos (by norm_num) hK)
  have hdelta_eq : delta * (4 * K) = eta :=
    div_mul_cancel₀ eta (ne_of_gt (mul_pos (by norm_num) hK))
  have hbound := ha.eventually (gt_mem_nhds hdK)
  have hclose := Metric.tendsto_nhds.mp ha (eta / 2) (by linarith)
  filter_upwards [hbound, hclose, hcomparison 1 (by norm_num), hcomparison delta hdelta]
    with i hiK hiclose hiunit hidelta
  have hbK : b i ≤ 2 * K := by nlinarith [hiunit.1]
  have hmulA := mul_le_mul_of_nonneg_left hiK.le hdelta.le
  have hmulB := mul_le_mul_of_nonneg_left hbK hdelta.le
  have hdiff : |b i - a i| ≤ eta / 2 := by
    apply abs_le.mpr
    constructor
    · nlinarith [hidelta.2]
    · nlinarith [hidelta.1]
  rw [Real.dist_eq] at hiclose ⊢
  calc
    |b i - d| ≤ |b i - a i| + |a i - d| := abs_sub_le _ _ _
    _ < eta / 2 + eta / 2 := add_lt_add_of_le_of_lt hdiff hiclose
    _ = eta := by ring

theorem tendsto_ennreal_of_eventually_multiplicative_comparison
    {ι : Type*} {l : Filter ι} {a b : ι → ℝ≥0∞} {d : ℝ}
    (ha : Tendsto (fun i => (a i).toReal) l (𝓝 d))
    (hafinite : ∀ᶠ i in l, a i ≠ ⊤)
    (hcomparison : ∀ epsilon : ℝ, 0 < epsilon →
      ∀ᶠ i in l, b i ≤ ENNReal.ofReal (1 + epsilon) * a i ∧
        a i ≤ ENNReal.ofReal (1 + epsilon) * b i) :
    Tendsto (fun i => (b i).toReal) l (𝓝 d) ∧
      Tendsto b l (𝓝 (ENNReal.ofReal d)) := by
  have hbfinite : ∀ᶠ i in l, b i ≠ ⊤ := by
    filter_upwards [hafinite, hcomparison 1 (by norm_num)] with i hi hc
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hi) hc.1
  have hreal : Tendsto (fun i => (b i).toReal) l (𝓝 d) := by
    apply tendsto_of_eventual_multiplicative_comparison ha
    intro epsilon hepsilon
    filter_upwards [hafinite, hbfinite, hcomparison epsilon hepsilon]
      with i hia hib hic
    have hleft := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hia) hic.1
    have hright := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hib) hic.2
    simpa only [ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 + epsilon)] using And.intro hleft hright
  refine ⟨hreal, ?_⟩
  exact (ENNReal.tendsto_ofReal hreal).congr'
    (hbfinite.mono fun i hi => ENNReal.ofReal_toReal hi)


theorem mul_lt_ofReal {c δ : ℝ} (hc : 0 < c) {d : ℝ≥0∞} (hd : d < ENNReal.ofReal δ) :
    ENNReal.ofReal c * d < ENNReal.ofReal (c * δ) := by
  rw [ENNReal.ofReal_mul hc.le, mul_comm (ENNReal.ofReal c) d,
    mul_comm (ENNReal.ofReal c) (ENNReal.ofReal δ)]
  exact ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top hd

end DifferentialGeometry

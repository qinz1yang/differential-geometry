module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace DifferentialGeometry.Analysis.Integration

private theorem volume_ball_eq_ofReal_pow_mul_unit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    [MeasurableSpace E] [BorelSpace E]
    {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure E) (Metric.ball 0 r) =
      ENNReal.ofReal (r ^ Module.finrank ℝ E) *
        (volume : Measure E) (Metric.ball 0 1) := by
  let _ : Nontrivial E :=
    Module.nontrivial_of_finrank_pos
      (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E)))
  have h1 := InnerProductSpace.volume_ball (0 : E) r
  have h2 := InnerProductSpace.volume_ball (0 : E) 1
  rw [h1, h2, _root_.ENNReal.ofReal_one, one_pow, one_mul,
    ← ENNReal.ofReal_pow hr]

private theorem volume_unitBall_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    [MeasurableSpace E] [BorelSpace E] :
    0 < (volume : Measure E) (Metric.ball 0 1) := by
  let _ : Nontrivial E :=
    Module.nontrivial_of_finrank_pos
      (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E)))
  rw [InnerProductSpace.volume_ball]
  simp only [_root_.ENNReal.ofReal_one, one_pow, one_mul]
  apply ENNReal.ofReal_pos.2
  have hsqrt : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  exact div_pos (pow_pos hsqrt _)
    (Real.Gamma_pos_of_pos (by positivity))

private theorem volume_unitBall_ne_top
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    [MeasurableSpace E] [BorelSpace E] :
    (volume : Measure E) (Metric.ball 0 1) ≠ ⊤ := by
  let _ : Nontrivial E :=
    Module.nontrivial_of_finrank_pos
      (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E)))
  rw [InnerProductSpace.volume_ball]
  simp only [_root_.ENNReal.ofReal_one, one_pow, one_mul]
  exact ENNReal.ofReal_ne_top

private theorem eventually_ball_abs_sub_lt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} (hf : ContinuousAt f 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ Metric.ball 0 r, |f x - f 0| < ε := by
  obtain ⟨δ, hδ, hδP⟩ := Metric.continuousAt_iff.mp hf ε hε
  have hδevent : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < δ :=
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left) (Iio_mem_nhds hδ)
  filter_upwards [hδevent] with r hr
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hxδ : dist x 0 < δ := by
    simpa only [dist_zero_right] using hx.trans hr
  simpa only [Real.dist_eq] using hδP hxδ

private theorem eventually_ratio_bounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : ContinuousAt f 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (f 0 - ε) ≤
        (∫⁻ x in Metric.ball 0 r, ENNReal.ofReal (f x)) /
          (ENNReal.ofReal (r ^ Module.finrank ℝ E) *
            (volume : Measure E) (Metric.ball 0 1)) ∧
      (∫⁻ x in Metric.ball 0 r, ENNReal.ofReal (f x)) /
          (ENNReal.ofReal (r ^ Module.finrank ℝ E) *
            (volume : Measure E) (Metric.ball 0 1)) ≤
        ENNReal.ofReal (f 0 + ε) := by
  filter_upwards [eventually_ball_abs_sub_lt hf hε,
    self_mem_nhdsWithin] with r hb hr
  have hrpos : (0 : ℝ) < r := hr
  have hvol := volume_ball_eq_ofReal_pow_mul_unit (E := E) hrpos.le
  have hpowpos : 0 < r ^ Module.finrank ℝ E :=
    pow_pos hrpos (Module.finrank ℝ E)
  have hdenpos : 0 < ENNReal.ofReal (r ^ Module.finrank ℝ E) *
      (volume : Measure E) (Metric.ball 0 1) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.2 hpowpos).ne'
      (volume_unitBall_pos (E := E)).ne' 
  have hdentop : ENNReal.ofReal (r ^ Module.finrank ℝ E) *
      (volume : Measure E) (Metric.ball 0 1) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_unitBall_ne_top (E := E))
  have hlow : ENNReal.ofReal (f 0 - ε) *
        (ENNReal.ofReal (r ^ Module.finrank ℝ E) *
          (volume : Measure E) (Metric.ball 0 1)) ≤
      ∫⁻ x in Metric.ball 0 r, ENNReal.ofReal (f x) := by
    rw [← hvol]
    calc
      ENNReal.ofReal (f 0 - ε) * (volume : Measure E) (Metric.ball 0 r) =
          ∫⁻ _x in Metric.ball 0 r, ENNReal.ofReal (f 0 - ε) :=
        (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in Metric.ball 0 r, ENNReal.ofReal (f x) := by
        refine setLIntegral_mono' measurableSet_ball ?_
        intro x hx
        have hxlt := (abs_lt.1 (hb x hx)).1
        exact ENNReal.ofReal_le_ofReal (by linarith)
  have hupp : (∫⁻ x in Metric.ball 0 r, ENNReal.ofReal (f x)) ≤
      ENNReal.ofReal (f 0 + ε) *
        (ENNReal.ofReal (r ^ Module.finrank ℝ E) *
          (volume : Measure E) (Metric.ball 0 1)) := by
    rw [← hvol]
    calc
      (∫⁻ x in Metric.ball 0 r, ENNReal.ofReal (f x)) ≤
          ∫⁻ _x in Metric.ball 0 r, ENNReal.ofReal (f 0 + ε) := by
        refine setLIntegral_mono' measurableSet_ball ?_
        intro x hx
        have hxlt := (abs_lt.1 (hb x hx)).2
        exact ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal (f 0 + ε) *
          (volume : Measure E) (Metric.ball 0 r) := setLIntegral_const _ _
  constructor
  · exact (ENNReal.le_div_iff_mul_le (Or.inl hdenpos.ne')
      (Or.inl hdentop)).2 hlow
  · exact (ENNReal.div_le_iff hdenpos.ne' hdentop).2 hupp

theorem tendsto_lintegral_ball_div_volume
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : ContinuousAt f 0) (hf0 : 0 < f 0) :
    Tendsto (fun r : ℝ =>
      (∫⁻ x in Metric.ball 0 r, ENNReal.ofReal (f x)) /
        (ENNReal.ofReal (r ^ Module.finrank ℝ E) *
          (volume : Measure E) (Metric.ball 0 1)))
      (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal (f 0))) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    have hatop : a ≠ ⊤ := ne_top_of_lt (ha.trans ENNReal.ofReal_lt_top)
    have hareal : a.toReal < f 0 := by
      have h := (ENNReal.toReal_lt_toReal hatop ENNReal.ofReal_ne_top).2 ha
      simpa only [ENNReal.toReal_ofReal hf0.le] using h
    let ε : ℝ := min (f 0 / 2) ((f 0 - a.toReal) / 2)
    have hεpos : 0 < ε :=
      lt_min (half_pos hf0) (half_pos (sub_pos.2 hareal))
    have haε : a < ENNReal.ofReal (f 0 - ε) := by
      refine (ENNReal.lt_ofReal_iff_toReal_lt hatop).2 ?_
      have hεle : ε ≤ (f 0 - a.toReal) / 2 := min_le_right _ _
      linarith
    filter_upwards [eventually_ratio_bounds hf hεpos] with r hr
    exact haε.trans_le hr.1
  · intro b hb
    by_cases hbtop : b = ⊤
    · subst b
      have hε : (0 : ℝ) < 1 := by norm_num
      filter_upwards [eventually_ratio_bounds hf hε] with r hr
      exact hr.2.trans_lt ENNReal.ofReal_lt_top
    · have hbreal : f 0 < b.toReal := by
        have h :=
          (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hbtop).2 hb
        simpa only [ENNReal.toReal_ofReal hf0.le] using h
      let ε : ℝ := min (f 0 / 2) ((b.toReal - f 0) / 2)
      have hεpos : 0 < ε :=
        lt_min (half_pos hf0) (half_pos (sub_pos.2 hbreal))
      have hεb : ENNReal.ofReal (f 0 + ε) < b := by
        refine (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hbtop).2 ?_
        have hεle : ε ≤ (b.toReal - f 0) / 2 := min_le_right _ _
        linarith
      filter_upwards [eventually_ratio_bounds hf hεpos] with r hr
      exact hr.2.trans_lt hεb

end DifferentialGeometry.Analysis.Integration

end

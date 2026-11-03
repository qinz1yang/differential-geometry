module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

theorem ae_eq_zero_of_tendsto_eLpNorm_of_ae_eq_zero_off
    {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
    {μ : Measure X} {Ω C : Set X} (hC : MeasurableSet C)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {f : ℕ → X → Y} {g : X → Y}
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - g x) p (μ.restrict Ω))
      atTop (𝓝 0))
    (hf : ∀ n, ∀ᵐ x ∂(μ.restrict Ω), x ∉ C → f n x = 0) :
    ∀ᵐ x ∂(μ.restrict Ω), x ∉ C → g x = 0 := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hmeas : TendstoInMeasure (μ.restrict Ω) f atTop g :=
    tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top hp0 hp_top h
  obtain ⟨ns, -, hns⟩ := hmeas.exists_seq_tendsto_ae
  have hns' : ∀ᵐ x ∂(μ.restrict Ω).restrict Cᶜ,
      Tendsto (fun i => f (ns i) x) atTop (𝓝 (g x)) :=
    hns.filter_mono ae_restrict_le
  have hfall : ∀ᵐ x ∂(μ.restrict Ω).restrict Cᶜ, ∀ i, f (ns i) x = 0 := by
    rw [ae_all_iff]
    intro i
    filter_upwards [(hf (ns i)).filter_mono ae_restrict_le,
      ae_restrict_mem hC.compl] with x hx hxC
    exact hx hxC
  have hzero : ∀ᵐ x ∂(μ.restrict Ω).restrict Cᶜ, g x = 0 := by
    filter_upwards [hns', hfall] with x hx hxall
    have hseq : (fun i => f (ns i) x) = fun _ : ℕ => (0 : Y) := funext hxall
    rw [hseq] at hx
    exact tendsto_nhds_unique hx tendsto_const_nhds
  exact (ae_restrict_iff' hC.compl).1 hzero

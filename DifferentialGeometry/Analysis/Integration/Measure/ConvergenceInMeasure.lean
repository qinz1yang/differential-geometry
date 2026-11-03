module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous

@[expose] public section

open Filter MeasureTheory Topology
open scoped MeasureTheory

namespace MeasureTheory

theorem tendstoInMeasure_ae_unique_of_absolutelyContinuous
    {α E : Type*} [MeasurableSpace α] [EMetricSpace E]
    {μ ν : Measure α} (hμν : μ ≪ ν)
    {f : ℕ → α → E} {g h : α → E}
    (hg : TendstoInMeasure ν f atTop g)
    (hh : TendstoInMeasure μ f atTop h) :
    g =ᵐ[μ] h := by
  obtain ⟨σ, hσ, hσg⟩ := hg.exists_seq_tendsto_ae
  have hσgμ : ∀ᵐ x ∂μ, Tendsto (fun n => f (σ n) x) atTop (𝓝 (g x)) :=
    hμν.ae_le hσg
  obtain ⟨τ, hτ, hτh⟩ := (hh.comp hσ.tendsto_atTop).exists_seq_tendsto_ae
  have hτg : ∀ᵐ x ∂μ, Tendsto (fun n => f (σ (τ n)) x) atTop (𝓝 (g x)) := by
    filter_upwards [hσgμ] with x hx
    exact hx.comp hτ.tendsto_atTop
  filter_upwards [hτg, hτh] with x hgx hhx
  exact tendsto_nhds_unique hgx hhx

end MeasureTheory

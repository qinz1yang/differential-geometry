module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.Basic

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem abs_derivWithin_le_of_forall_Ioo {a t₀ C q : ℝ} {f : ℝ → ℝ}
    (ha : a < t₀) (hf : ContinuousAt f t₀)
    (hderiv : ContinuousAt (fun t => derivWithin f (Iic t) t) t₀)
    (hq : q < f t₀)
    (h : ∀ t ∈ Ioo a t₀, q < f t →
      |derivWithin f (Iic t) t| ≤ C * f t ^ 2) :
    |derivWithin f (Iic t₀) t₀| ≤ C * f t₀ ^ 2 := by
  have hg : ContinuousAt
      (fun t => |derivWithin f (Iic t) t| - C * f t ^ 2) t₀ :=
    hderiv.abs.sub (continuousAt_const.mul (hf.pow 2))
  have hev : ∀ᶠ t in 𝓝[<] t₀,
      |derivWithin f (Iic t) t| - C * f t ^ 2 ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsLT ha,
      nhdsWithin_le_nhds (hf.eventually (lt_mem_nhds hq))]
      with t ht hqt
    linarith [h t ht hqt]
  have hle := le_of_tendsto (hg.tendsto.mono_left nhdsWithin_le_nhds) hev
  linarith

end DifferentialGeometry.Analysis

module

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section

noncomputable section

open Filter
open scoped Topology NNReal

namespace DifferentialGeometry.Analysis

variable {X Y : Type*} [PseudoMetricSpace Y]

theorem uniformCauchySeqOn_nhdsLT_of_lipschitzOnWith
    {a b : ℝ} (hab : a < b) (f : ℝ → X → Y) (U : Set X) (C : ℝ≥0)
    (hC : ∀ x ∈ U, LipschitzOnWith C (fun s => f s x) (Set.Ioo a b)) :
    UniformCauchySeqOn f (𝓝[<] b) U := by
  intro V hV
  obtain ⟨eps, heps, hsub⟩ := Metric.mem_uniformity_dist.mp hV
  have htime : Tendsto (fun t : ℝ => t) (𝓝[<] b) (𝓝 b) := nhdsWithin_le_nhds
  have ht : Tendsto (fun p : ℝ × ℝ => (C : ℝ) * dist p.1 p.2)
      ((𝓝[<] b) ×ˢ (𝓝[<] b)) (𝓝 0) := by
    simpa only [dist_self, mul_zero, Function.comp_def] using
      (tendsto_const_nhds.mul
        ((htime.comp tendsto_fst).dist (htime.comp tendsto_snd)))
  have hnear : ∀ᶠ t in 𝓝[<] b, t ∈ Set.Ioo a b := Ioo_mem_nhdsLT hab
  filter_upwards [ht.eventually (gt_mem_nhds heps),
    hnear.prod_mk hnear] with p hp hmem
  intro x hx
  exact hsub ((hC x hx).dist_le_mul p.1 hmem.1 p.2 hmem.2 |>.trans_lt hp)

end DifferentialGeometry.Analysis

module

public import DifferentialGeometry.Analysis.Integration.Integral.DominatedConvergenceQuadraticWeight

@[expose] public section

namespace DifferentialGeometry.Analysis.Integration.intervalIntegral

open Filter MeasureTheory
open scoped Topology BigOperators Interval

theorem sum_integral_le_of_weighted_bound {ι : Type*} [Fintype ι]
    (L : ι → ℝ → ℝ) (l r : ι → ℝ) (hl : ∀ i, 0 ≤ l i) (hlr : ∀ i, l i < r i)
    (hL : ∀ i, IntervalIntegrable (L i) volume (l i) (r i)) {v R n : ℝ}
    (h : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      (∑ i, ∫ t in max a (l i)..r i, (1 - a ^ 2 / t ^ 2) * L i t) +
        2 * v * R * (v - a) ^ 2 ≤ 2 * n * (v - a)) :
    (∑ i, ∫ t in l i..r i, L i t) + 2 * v ^ 3 * R ≤ 2 * n * v := by
  classical
  have hid : Tendsto (fun a : ℝ => a) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  have hsum : Tendsto
      (fun a : ℝ => ∑ i, ∫ t in max a (l i)..r i, (1 - a ^ 2 / t ^ 2) * L i t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ i, ∫ t in l i..r i, L i t)) := by
    apply tendsto_finsetSum
    intro i _
    exact _root_.intervalIntegral.tendsto_integral_one_sub_sq_div_sq_mul
      (hl i) (hlr i) (hL i)
  have hpoly : Tendsto (fun a : ℝ => 2 * v * R * (v - a) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * v ^ 3 * R)) := by
    have h0 : Tendsto (fun a : ℝ => 2 * v * R * (v - a) ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (2 * v * R * (v - 0) ^ 2)) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.sub hid).pow 2)
    convert h0 using 1
    ring_nf
  have hleft : Tendsto
      (fun a : ℝ =>
        (∑ i, ∫ t in max a (l i)..r i, (1 - a ^ 2 / t ^ 2) * L i t) +
          2 * v * R * (v - a) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 ((∑ i, ∫ t in l i..r i, L i t) + 2 * v ^ 3 * R)) := by
    have h0 := hsum.add hpoly
    convert h0 using 1
  have hright : Tendsto (fun a : ℝ => 2 * n * (v - a))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * n * v)) := by
    have h0 : Tendsto (fun a : ℝ => 2 * n * (v - a))
        (𝓝[>] (0 : ℝ)) (𝓝 (2 * n * (v - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hid)
    convert h0 using 1
    ring_nf
  exact le_of_tendsto_of_tendsto hleft hright h

end DifferentialGeometry.Analysis.Integration.intervalIntegral

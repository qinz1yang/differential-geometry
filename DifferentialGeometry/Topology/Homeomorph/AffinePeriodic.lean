module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.MetricSpace.Lipschitz
public import DifferentialGeometry.Analysis.Calculus.Periodic.Affine
public import DifferentialGeometry.Analysis.Calculus.Inverse.LocalBiLipschitz
public import DifferentialGeometry.Topology.LoopSpace.PeriodicExtension

public section

noncomputable section

open Function Set Filter
open scoped Topology NNReal

namespace DifferentialGeometry.Topology

theorem add_const_slope_bounds_of_Icc {g : AddConstMap ℝ ℝ 1 1} {a m M : ℝ}
    (hbound : ∀ x ∈ Icc a (a + 1), ∀ y ∈ Icc a (a + 1), x ≤ y →
      m * (y - x) ≤ g y - g x ∧ g y - g x ≤ M * (y - x)) :
    ∀ x y : ℝ, x ≤ y → m * (y - x) ≤ g y - g x ∧ g y - g x ≤ M * (y - x) := by
  have hp (x : ℝ) : g (x + 1) = g x + 1 := g.map_add_const' x
  let L : AddConstMap ℝ ℝ 1 (1 - m) :=
    ⟨fun x => g x - m * x, fun x => by rw [hp]; ring⟩
  let U : AddConstMap ℝ ℝ 1 (M - 1) :=
    ⟨fun x => M * x - g x, fun x => by rw [hp]; ring⟩
  have hL : Monotone L := (AddConstMapClass.monotone_iff_Icc (f := L)
    (by norm_num : (0 : ℝ) < 1) a).mpr (by
      intro x hx y hy hxy
      have h := (hbound x hx y hy hxy).1
      change g x - m * x ≤ g y - m * y
      linarith)
  have hU : Monotone U := (AddConstMapClass.monotone_iff_Icc (f := U)
    (by norm_num : (0 : ℝ) < 1) a).mpr (by
      intro x hx y hy hxy
      have h := (hbound x hx y hy hxy).2
      change M * x - g x ≤ M * y - g y
      linarith)
  intro x y hxy
  have hlo := hL hxy
  have hhi := hU hxy
  change g x - m * x ≤ g y - m * y at hlo
  change M * x - g x ≤ M * y - g y at hhi
  constructor <;> linarith

theorem exists_homeomorph_affinePeriodic_of_slope_bounds {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc 0 1)) (hp : f 1 = f 0 + 1) {m M : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M)
    (hlo : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, x ≤ y → m * (y - x) ≤ f y - f x)
    (hhi : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, x ≤ y → f y - f x ≤ M * (y - x)) :
    ∃ F : ℝ ≃ₜ ℝ, (∀ t ∈ Icc 0 1, F t = f t) ∧ (∀ t, F (t + 1) = F t + 1) ∧
      LipschitzWith (Real.toNNReal M) F ∧ LipschitzWith (Real.toNNReal (m⁻¹)) F.symm := by
  obtain ⟨g, hgc, hgf⟩ := AddConstMap.exists_continuous_extension_Icc 0 (by simpa using hc) (by simpa using hp)
  have hgp (t : ℝ) : g (t + 1) = g t + 1 := g.map_add_const' t
  have hgBound : ∀ x y : ℝ, x ≤ y →
      m * (y - x) ≤ g y - g x ∧ g y - g x ≤ M * (y - x) := by
    apply add_const_slope_bounds_of_Icc (a := 0)
    intro x hx y hy hxy
    have hx' : x ∈ Icc (0 : ℝ) 1 := by simpa using hx
    have hy' : y ∈ Icc (0 : ℝ) 1 := by simpa using hy
    rw [hgf hx, hgf hy]
    exact ⟨hlo x hx' y hy' hxy, hhi x hx' y hy' hxy⟩
  have hper : Periodic (fun t => g t - t) 1 := by
    intro t
    change g (t + 1) - (t + 1) = g t - t
    rw [hgp]
    ring
  obtain ⟨B, _, hB⟩ := DifferentialGeometry.Analysis.exists_bound_of_continuous_unit_periodic (hgc.sub continuous_id) hper
  obtain ⟨F, hF, hLi⟩ := DifferentialGeometry.Analysis.exists_homeomorph_of_lowerSlope_of_boundedDisplacement hgc
    ⟨B, fun x => by simpa only [Pi.sub_apply, id_eq, Real.norm_eq_abs] using hB x⟩ hm
    (fun x y hxy => (hgBound x y hxy).1)
  have hFBound : ∀ x y : ℝ, x ≤ y →
      m * (y - x) ≤ F y - F x ∧ F y - F x ≤ M * (y - x) := by
    intro x y hxy
    simpa only [hF] using hgBound x y hxy
  have hmono : StrictMono F := by
    intro x y hxy
    have h := (hFBound x y hxy.le).1
    have hpos : 0 < m * (y - x) := mul_pos hm (sub_pos.mpr hxy)
    linarith
  have hK : LipschitzWith (Real.toNNReal M) F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rcases le_total x y with hxy | hyx
    · simpa only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy),
        abs_of_nonpos (sub_nonpos.mpr (hmono.monotone hxy)), neg_sub,
        Real.coe_toNNReal _ hM] using (hFBound x y hxy).2
    · simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx),
        abs_of_nonneg (sub_nonneg.mpr (hmono.monotone hyx)),
        Real.coe_toNNReal _ hM] using (hFBound y x hyx).2
  refine ⟨F, ?_, ?_, hK, hLi⟩
  · intro t ht
    exact (hF t).trans (hgf (by simpa using ht))
  · intro t
    rw [hF, hF, hgp]

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.Homeomorph

theorem exists_homeomorph_affinePeriodic_of_lowerSlope {f : ℝ → ℝ}
    (hc : Continuous f) (hp : ∀ t, f (t + 1) = f t + 1) {τ : ℝ} (hτ : 0 < τ)
    (hl : ∀ x y, x ≤ y → τ * (y - x) ≤ f y - f x) :
    ∃ (F : ℝ ≃ₜ ℝ) (L : ℝ≥0), (∀ x, F x = f x) ∧ LipschitzWith L F.symm := by
  obtain ⟨B, _, hB⟩ := Analysis.exists_bound_of_continuous_unit_periodic
    (hc.sub continuous_id) (Analysis.affinePeriodic_sub_id hp)
  obtain ⟨F, hF, hL⟩ :=
    DifferentialGeometry.Analysis.exists_homeomorph_of_lowerSlope_of_boundedDisplacement hc
    ⟨B, fun x => by simpa only [Pi.sub_apply, id_eq, Real.norm_eq_abs] using hB x⟩ hτ hl
  exact ⟨F, Real.toNNReal (τ⁻¹), hF, hL⟩

end DifferentialGeometry.Topology.Homeomorph

end

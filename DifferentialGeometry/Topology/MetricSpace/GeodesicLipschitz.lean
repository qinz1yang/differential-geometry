module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import DifferentialGeometry.Topology.MetricSpace.LocalLipschitzComposition

@[expose] public section

set_option autoImplicit false

open Set
open scoped Topology NNReal ENNReal

namespace Metric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]

theorem lipschitzWith_of_locally_lipschitzOnWith
    (hseg : ∀ x y : X, ∃ c : ℝ → X, Continuous c ∧ c 0 = x ∧ c 1 = y ∧
      ∀ s t : ℝ, s ≤ t → dist (c s) (c t) ≤ dist x y * (t - s))
    {f : X → Y} {L : ℝ≥0}
    (hf : ∀ x : X, ∃ U ∈ 𝓝 x, LipschitzOnWith L f U) :
    LipschitzWith L f := by
  intro x y
  by_cases hxy : x = y
  · simp [hxy]
  obtain ⟨c, hc, hc0, hc1, hcd⟩ := hseg x y
  let C : ℝ≥0 := ⟨dist x y, dist_nonneg⟩
  have hC : (C : ℝ≥0∞) = ENNReal.ofReal (dist x y) := by
    rw [ENNReal.coe_nnreal_eq]
    rfl
  have h01 : edist (0 : ℝ) 1 = 1 := by
    rw [edist_dist, Real.dist_eq]
    norm_num
  have hgamma : LipschitzOnWith C c (Icc (0 : ℝ) 1) := by
    intro s hs t ht
    rcases le_total s t with hst | hts
    · calc
        edist (c s) (c t) = ENNReal.ofReal (dist (c s) (c t)) := edist_dist _ _
        _ ≤ ENNReal.ofReal (dist x y * (t - s)) :=
          ENNReal.ofReal_le_ofReal (hcd s t hst)
        _ = (C : ℝ≥0∞) * edist s t := by
          rw [edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub,
            ENNReal.ofReal_mul dist_nonneg, hC]
    · calc
        edist (c s) (c t) = ENNReal.ofReal (dist (c s) (c t)) := edist_dist _ _
        _ = ENNReal.ofReal (dist (c t) (c s)) := by rw [dist_comm]
        _ ≤ ENNReal.ofReal (dist x y * (s - t)) :=
          ENNReal.ofReal_le_ofReal (hcd t s hts)
        _ = (C : ℝ≥0∞) * edist s t := by
          rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts),
            ENNReal.ofReal_mul dist_nonneg, hC]
  have hcomp := DifferentialGeometry.Topology.lipschitzOnWith_comp_of_locally_lipschitzOn
    (a := 0) (b := 1) hgamma (fun z _ => hf z)
  have hbound := hcomp (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  calc
    edist (f x) (f y) = edist ((f ∘ c) 0) ((f ∘ c) 1) := by simp [hc0, hc1]
    _ ≤ ((L * C : ℝ≥0) : ℝ≥0∞) * edist (0 : ℝ) 1 := hbound
    _ = (L : ℝ≥0∞) * edist x y := by
      rw [ENNReal.coe_mul, h01, mul_one, hC, edist_dist]

theorem dist_le_mul_add_of_dist_le_one_of_segments
    (hseg : ∀ x y : X, ∃ c : ℝ → X, Continuous c ∧ c 0 = x ∧ c 1 = y ∧
      ∀ s t : ℝ, s ≤ t → dist (c s) (c t) ≤ dist x y * (t - s))
    {Y : Type*} [PseudoMetricSpace Y] {f : X → Y} {B : ℝ}
    (hf : ∀ x y : X, dist x y ≤ 1 → dist (f x) (f y) ≤ B) (x y : X) :
    dist (f x) (f y) ≤ B * dist x y + B := by
  have hB : 0 ≤ B := by
    simpa only [dist_self] using hf x x (by simp)
  by_cases hd : dist x y = 0
  · have h := hf x y (by rw [hd]; norm_num)
    rw [hd]
    simpa using h
  have hdpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd)
  obtain ⟨c, hc, hc0, hc1, hcd⟩ := hseg x y
  let n : ℕ := ⌈dist x y⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr hdpos
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdn : dist x y ≤ (n : ℝ) := Nat.le_ceil _
  let t : ℕ → ℝ := fun i => (i : ℝ) / n
  have ht0 : t 0 = 0 := by simp [t]
  have htn : t n = 1 := by
    dsimp [t]
    field_simp [ne_of_gt hnpos]
  have hstep (i : ℕ) : dist (c (t i)) (c (t (i + 1))) ≤ 1 := by
    have hle : t i ≤ t (i + 1) := by
      dsimp [t]
      gcongr
      exact Nat.le_succ i
    have hbound := hcd (t i) (t (i + 1)) hle
    have hdiff : t (i + 1) - t i = 1 / n := by
      dsimp [t, Nat.cast_add, Nat.cast_one]
      field_simp [ne_of_gt hnpos]
      norm_num
    rw [hdiff] at hbound
    have hratio : dist x y * (1 / n) ≤ 1 := by
      rw [mul_one_div]
      exact (div_le_one hnpos).mpr hdn
    exact hbound.trans hratio
  have hsum : dist (f (c (t 0))) (f (c (t n))) ≤ (n : ℝ) * B := by
    have h := dist_le_range_sum_of_dist_le (f := fun i => f (c (t i)))
      n (d := fun _ => B) (fun {i} _ => hf _ _ (hstep i))
    simpa using h
  rw [ht0, htn, hc0, hc1] at hsum
  have hceil : (n : ℝ) ≤ dist x y + 1 := (Nat.ceil_lt_add_one dist_nonneg).le
  nlinarith

end Metric

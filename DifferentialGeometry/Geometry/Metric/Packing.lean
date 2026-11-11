module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import DifferentialGeometry.Topology.EMetricSpace.FiniteDistanceLipschitz

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Metric

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {X : Type*} [PseudoEMetricSpace X] [ConnectedSpace X] [MeasurableSpace X]
  [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem edist_lt_of_ball_measure_ge {r v : ℝ} (hr : 0 < r) (hv : 0 < v)
    (hball : ∀ z, ENNReal.ofReal v ≤ μ (_root_.Metric.eball z (ENNReal.ofReal r))) (x y : X) :
    edist x y < ENNReal.ofReal (2 * r * μ.real univ / v) := by
  by_contra hlt
  have hge : ENNReal.ofReal (2 * r * μ.real univ / v) ≤ edist x y := le_of_not_gt hlt
  let M : ℝ := μ.real univ / v
  let m : ℕ := ⌊M⌋₊ + 1
  have hM0 : 0 ≤ M := by
    dsimp only [M]
    exact div_nonneg measureReal_nonneg hv.le
  have hmM : M < (m : ℝ) := by
    have h := Nat.lt_floor_add_one M
    simpa only [m, Nat.cast_add, Nat.cast_one] using h
  have hmpos : 0 < m := Nat.succ_pos _
  have hfloorM : ((m : ℝ) - 1) ≤ M := by
    have h := Nat.floor_le hM0
    dsimp only [m]
    convert h using 1
    push_cast
    ring
  have hcont : Continuous (fun z : X => edist x z) :=
    continuous_edist.comp (continuous_const.prodMk continuous_id)
  have hz : ∀ i : Fin m, ∃ z : X, edist x z = ENNReal.ofReal (2 * r * (i : ℝ)) := by
    intro i
    have hi : (i : ℝ) ≤ (m : ℝ) - 1 := by
      have hi' : (i : ℕ) ≤ m - 1 := Nat.le_pred_of_lt i.2
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hmpos)]
        norm_num
      rw [← hcast]
      exact_mod_cast hi'
    have h2i : 2 * r * (i : ℝ) ≤ 2 * r * M :=
      mul_le_mul_of_nonneg_left (hi.trans hfloorM) (by positivity)
    have hmem : ENNReal.ofReal (2 * r * (i : ℝ)) ∈
        Set.Icc (edist x x) (edist x y) := by
      rw [edist_self]
      refine ⟨zero_le, ?_⟩
      refine (ENNReal.ofReal_le_ofReal h2i).trans ?_
      have hEq : 2 * r * M = 2 * r * μ.real univ / v := by
        dsimp only [M]
        ring
      rw [hEq]
      exact hge
    obtain ⟨z, hz⟩ := intermediate_value_univ x y hcont hmem
    exact ⟨z, hz⟩
  choose z hz using hz
  let B : Fin m → Set X := fun i => _root_.Metric.eball (z i) (ENNReal.ofReal r)
  have hBmeas : ∀ i, MeasurableSet (B i) := fun i => measurableSet_eball
  have hsep : ∀ i j : Fin m, (i : ℕ) < j → ∀ w, w ∈ B i → w ∈ B j → False := by
    intro i j hij w hwi hwj
    change edist w (z i) < ENNReal.ofReal r at hwi
    change edist w (z j) < ENNReal.ofReal r at hwj
    rw [edist_comm w (z i)] at hwi
    have hdi : (edist (z i) w).toReal < r := ENNReal.toReal_lt_of_lt_ofReal hwi
    have hdj : (edist w (z j)).toReal < r := ENNReal.toReal_lt_of_lt_ofReal hwj
    have hsumfin : edist (z i) w + edist w (z j) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ne_top_of_lt hwi, ne_top_of_lt hwj⟩
    have ht : (edist (z i) (z j)).toReal < 2 * r := by
      have hle : edist (z i) (z j) ≤ edist (z i) w + edist w (z j) :=
        edist_triangle _ _ _
      have hle' := ENNReal.toReal_mono hsumfin hle
      rw [ENNReal.toReal_add (ne_top_of_lt hwi) (ne_top_of_lt hwj)] at hle'
      linarith
    have hdiff := EMetric.abs_toReal_edist_sub_le_of_edist_ne_top
      (x := z i) (y := z j) (p := x)
      (by rw [edist_comm (z i) x, hz i]; exact ENNReal.ofReal_ne_top)
      (by rw [edist_comm (z j) x, hz j]; exact ENNReal.ofReal_ne_top)
    rw [edist_comm (z i) x, edist_comm (z j) x, hz i, hz j,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hdiff
    have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have hlow : 2 * r ≤ |2 * r * (i : ℝ) - 2 * r * (j : ℝ)| := by
      rw [abs_of_nonpos]
      · nlinarith
      · nlinarith
    linarith [hdiff, ht]
  have hdisj : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro w hwi hwj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact hsep i j h w hwi hwj
    · exact hsep j i h w hwj hwi
  have hsum : ((m : ℝ≥0∞) * ENNReal.ofReal v) ≤ μ univ := by
    calc
      (m : ℝ≥0∞) * ENNReal.ofReal v = ∑ _i : Fin m, ENNReal.ofReal v := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i, μ (B i) := Finset.sum_le_sum fun i _ => hball (z i)
      _ = μ (⋃ i, B i) := by rw [measure_iUnion hdisj hBmeas, tsum_fintype]
      _ ≤ μ univ := measure_mono (subset_univ _)
  have hreal : (m : ℝ) * v ≤ μ.real univ := by
    have h := ENNReal.toReal_mono (measure_ne_top μ univ) hsum
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hv.le] at h
    simpa only [measureReal_def] using h
  have hmul : μ.real univ < (m : ℝ) * v := by
    have h := mul_lt_mul_of_pos_right hmM hv
    dsimp only [M] at h
    rwa [div_mul_cancel₀ (μ.real univ) hv.ne'] at h
  linarith

end DifferentialGeometry.Geometry.Metric

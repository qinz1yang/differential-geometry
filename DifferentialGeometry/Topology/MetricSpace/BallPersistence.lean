module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Topology

open Filter Set
open scoped _root_.Topology

theorem eventually_mapsTo_closedBall_of_tendsto
    {X : Type*} [PseudoMetricSpace X]
    {Y : ℕ → Type*} [∀ n, PseudoMetricSpace (Y n)]
    {C0 : Set X} {chi : ∀ n, X → Y n} {z : ℕ → X} {zInf : X}
    {y0 : ∀ n, Y n} {R S eta : ℝ}
    (heta : 0 < eta) (hconv : Tendsto z atTop (𝓝 zInf))
    (hbuf : ∀ n, Metric.closedBall (z n) eta ⊆ interior C0)
    (hLip : ∀ n x y, x ∈ Metric.closedBall (z n) eta →
      y ∈ Metric.closedBall (z n) eta →
      dist (chi n x) (chi n y) ≤ Real.sqrt 2 * dist x y)
    (hsource : ∀ n, dist (chi n (z n)) (y0 n) ≤ R) (hRS : R < S) :
    ∃ q > 0, Metric.ball zInf (2 * q) ⊆ interior C0 ∧
      ∀ᶠ n in atTop,
        MapsTo (chi n) (Metric.ball zInf (2 * q)) (Metric.closedBall (y0 n) S) := by
  classical
  let q : ℝ := min (eta / 8) ((S - R) / 8)
  have hq : 0 < q := by
    dsimp only [q]
    exact lt_min (by positivity) (by linarith)
  have hqEta : q ≤ eta / 8 := min_le_left _ _
  have hqGap : q ≤ (S - R) / 8 := min_le_right _ _
  have hzclose : ∀ᶠ n in atTop, dist (z n) zInf < q := by
    rw [eventually_atTop]
    exact (Metric.tendsto_atTop.1 hconv) q hq
  obtain ⟨Nclose, hNclose⟩ := eventually_atTop.mp hzclose
  have hclose0 : dist (z Nclose) zInf < q := hNclose Nclose le_rfl
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  refine ⟨q, hq, ?_, ?_⟩
  · intro w hw
    have hwz : dist w (z Nclose) < eta := by
      have hw2 : dist w zInf < 2 * q := Metric.mem_ball.mp hw
      have htri : dist w (z Nclose) ≤ dist w zInf + dist zInf (z Nclose) :=
        dist_triangle _ _ _
      have hzc : dist zInf (z Nclose) < q := by simpa [dist_comm] using hclose0
      linarith
    exact hbuf Nclose (Metric.mem_closedBall.mpr hwz.le)
  · filter_upwards [hzclose] with n hn
    intro w hw
    have hw2 : dist w zInf < 2 * q := Metric.mem_ball.mp hw
    have hdistn : dist w (z n) < 3 * q := by
      have htri : dist w (z n) ≤ dist w zInf + dist zInf (z n) := dist_triangle _ _ _
      have hzn : dist zInf (z n) < q := by simpa [dist_comm] using hn
      linarith
    have hwmem : w ∈ Metric.closedBall (z n) eta := by
      rw [Metric.mem_closedBall]
      linarith
    have hzmem : z n ∈ Metric.closedBall (z n) eta := Metric.mem_closedBall_self heta.le
    have hlocal : dist (chi n w) (chi n (z n)) < S - R := by
      have hlip := hLip n w (z n) hwmem hzmem
      have hsqrtmul : Real.sqrt 2 * dist w (z n) ≤ 2 * dist w (z n) :=
        mul_le_mul_of_nonneg_right hsqrt dist_nonneg
      have hbound : 2 * dist w (z n) < 3 / 4 * (S - R) := by
        have h1 : 2 * dist w (z n) < 2 * (3 * q) := by linarith
        have h2 : 2 * (3 * q) ≤ 2 * (3 * ((S - R) / 8)) := by nlinarith
        have h3 : 2 * (3 * ((S - R) / 8)) = 3 / 4 * (S - R) := by ring
        linarith
      linarith
    have hdistS : dist (chi n w) (y0 n) < S := by
      have htri : dist (chi n w) (y0 n) ≤
          dist (chi n w) (chi n (z n)) + dist (chi n (z n)) (y0 n) :=
        dist_triangle _ _ _
      have hs := hsource n
      linarith
    exact Metric.mem_closedBall.mpr hdistS.le

end DifferentialGeometry.Topology

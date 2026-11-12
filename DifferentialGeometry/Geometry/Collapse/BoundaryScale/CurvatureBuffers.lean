module

public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Convergence
public import DifferentialGeometry.Geometry.Collapse.CurvatureScaleBalls
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem one_le_curvatureRadius_of_sectional_ball (g : SmoothRiemannianMetric I M) (p : M)
    (hsec : ∀ q ∈ riemannianBallOf g p 1, SectionalBoundedBelowAt g q (-1)) :
    1 ≤ curvatureRadius g p := by
  have h := ofReal_le_curvatureRadius g (p := p) (r := 1) one_pos (by
    intro q hq
    simpa only [one_pow, inv_one] using hsec q hq)
  rwa [_root_.ENNReal.ofReal_one] at h

theorem curvatureRadius_le_of_negative_plane (g : SmoothRiemannianMetric I M) {p q : M}
    {s κ : ℝ} (hs : 0 < s) (hq : riemannianEDistOf g p q ≤ ENNReal.ofReal s)
    (v w : TangentSpace I q)
    (hgram : 0 < g.inner q v v * g.inner q w w - g.inner q v w ^ 2)
    (hκ : (s ^ 2)⁻¹ < κ)
    (hneg : metricRm04StandardAt g q v w w v ≤
      -κ * (g.inner q v v * g.inner q w w - g.inner q v w ^ 2)) :
    curvatureRadius g p ≤ ENNReal.ofReal s := by
  apply curvatureRadius_le_of_not_sectionalBoundedBelowAt g hs hq
  intro hsec
  have h := hsec v w
  nlinarith

theorem curvatureRadius_lt_three_of_negative_plane (g : SmoothRiemannianMetric I M) (p : M)
    (v w : TangentSpace I p)
    (hgram : 0 < g.inner p v v * g.inner p w w - g.inner p v w ^ 2)
    (hneg : metricRm04StandardAt g p v w w v ≤
      -(1 / 8) * (g.inner p v v * g.inner p w w - g.inner p v w ^ 2)) :
    curvatureRadius g p < 3 := by
  have h := curvatureRadius_le_of_negative_plane g (p := p) (s := 29 / 10) (by norm_num)
    (by rw [riemannianEDistOf_self]; exact zero_le) v w hgram (by norm_num) hneg
  refine h.trans_lt ?_
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

theorem curvatureRadius_le_add_three_of_negative_plane (g : SmoothRiemannianMetric I M)
    {p q : M} {D : ℝ} (hD : 0 ≤ D)
    (hq : riemannianEDistOf g p q ≤ ENNReal.ofReal (D + 101 / 100))
    (v w : TangentSpace I q)
    (hgram : 0 < g.inner q v v * g.inner q w w - g.inner q v w ^ 2)
    (hneg : metricRm04StandardAt g q v w w v ≤
      -(1 / 8) * (g.inner q v v * g.inner q w w - g.inner q v w ^ 2)) :
    curvatureRadius g p ≤ ENNReal.ofReal (D + 3) := by
  have hs : (0 : ℝ) < D + 3 := by linarith
  apply curvatureRadius_le_of_negative_plane g hs
    (hq.trans (ENNReal.ofReal_le_ofReal (by linarith))) v w hgram _ hneg
  have h9 : (9 : ℝ) ≤ (D + 3) ^ 2 := by nlinarith
  calc ((D + 3) ^ 2)⁻¹ ≤ (9 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h9
    _ < 1 / 8 := by norm_num

theorem curvatureRadius_ne_top_of_negative_plane (g : SmoothRiemannianMetric I M)
    {p q : M} {D : ℝ} (hD : 0 ≤ D)
    (hq : riemannianEDistOf g p q ≤ ENNReal.ofReal (D + 101 / 100))
    (v w : TangentSpace I q)
    (hgram : 0 < g.inner q v v * g.inner q w w - g.inner q v w ^ 2)
    (hneg : metricRm04StandardAt g q v w w v ≤
      -(1 / 8) * (g.inner q v v * g.inner q w w - g.inner q v w ^ 2)) :
    curvatureRadius g p ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (curvatureRadius_le_add_three_of_negative_plane g hD hq v w hgram hneg)

theorem zeroBall_small_of_negative_plane (g : SmoothRiemannianMetric I M) {z x : M}
    {R₀ V ρ n : ℝ} (hx : x ∈ riemannianBallOf g z R₀) (hR₀ : R₀ ≤ V * ρ) (hρ : 0 < ρ)
    (hVn : V < n) (hscale : ENNReal.ofReal (n * ρ) < curvatureRadius g z)
    (v w : TangentSpace I x)
    (hgram : 0 < g.inner x v v * g.inner x w w - g.inner x v w ^ 2)
    (hneg : metricRm04StandardAt g x v w w v ≤
      -(1 / 8) * (g.inner x v v * g.inner x w w - g.inner x v w ^ 2)) :
    curvatureRadius g z < 3 ∧ ρ < 3 / n ∧ R₀ < 3 * V / n := by
  have hR₀pos : 0 < R₀ := by
    have h : riemannianEDistOf g z x < ENNReal.ofReal R₀ := hx
    exact ENNReal.ofReal_pos.mp (zero_le.trans_lt h)
  have hVpos : 0 < V := pos_of_mul_pos_left (hR₀pos.trans_le hR₀) hρ.le
  have hn : 0 < n := hVpos.trans hVn
  set s := max (V * ρ) (29 / 10) with hsdef
  have hs : 0 < s := lt_max_of_lt_right (by norm_num)
  have hzx : riemannianEDistOf g z x ≤ ENNReal.ofReal s :=
    (le_of_lt hx).trans (ENNReal.ofReal_le_ofReal (hR₀.trans (le_max_left _ _)))
  have hκ : (s ^ 2)⁻¹ < 1 / 8 := by
    have h : (29 / 10 : ℝ) ^ 2 ≤ s ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (le_max_right _ _) 2
    calc (s ^ 2)⁻¹ ≤ ((29 / 10 : ℝ) ^ 2)⁻¹ := inv_anti₀ (by norm_num) h
      _ < 1 / 8 := by norm_num
  have hR := curvatureRadius_le_of_negative_plane g hs hzx v w hgram hκ hneg
  have hns : n * ρ < s :=
    (ENNReal.ofReal_lt_ofReal_iff hs).mp (hscale.trans_le hR)
  have hVρ : V * ρ < n * ρ := mul_lt_mul_of_pos_right hVn hρ
  have hs29 : s = 29 / 10 := by
    rcases max_choice (V * ρ) (29 / 10) with h | h
    · rw [hsdef, h] at hns
      exact absurd hns (not_lt.mpr hVρ.le)
    · exact h
  rw [hs29] at hR hns
  refine ⟨hR.trans_lt ?_, ?_, ?_⟩
  · rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  · rw [lt_div_iff₀ hn]
    linarith
  · rw [lt_div_iff₀ hn]
    nlinarith

end DifferentialGeometry.Geometry.Collapse

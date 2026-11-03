module

public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
public import DifferentialGeometry.Geometry.Metric.CurveLength.Reparameterization
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Filter Topology DifferentialGeometry DifferentialGeometry.Geometry
open Manifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem lin_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : ℝ →L[ℝ] V) (a : ℝ) :
    L a = a • L 1 := by
  have := L.map_smul a (1 : ℝ)
  rwa [smul_eq_mul, mul_one] at this

theorem bil_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (B : V →L[ℝ] V →L[ℝ] ℝ)
    (a : ℝ) (v : V) : B (a • v) (a • v) = a ^ 2 * B v v := by
  simp [map_smul]
  ring

theorem edist_curve_log {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 3) M) (c : ℝ → M) {s1 s2 K : ℝ} (hK0 : 0 ≤ K) (hs1 : 0 < s1) (h12 : s1 ≤ s2)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) 1 c (Icc s1 s2))
    (hK : ∀ σ ∈ Ioo s1 s2,
      Real.sqrt (g.inner (c σ) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c σ 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c σ 1)) ≤ K / σ) :
    riemannianEDistOf g (c s1) (c s2) ≤ ENNReal.ofReal (K * Real.log (s2 / s1)) := by
  have hs2 : 0 < s2 := hs1.trans_le h12
  have hlog : ContDiffOn ℝ 1 Real.log (Icc s1 s2) :=
    Real.contDiffOn_log.mono fun x hx => ne_of_gt (lt_of_lt_of_le hs1 hx.1)
  have hmono : StrictMonoOn Real.log (Icc s1 s2) :=
    Real.strictMonoOn_log.mono fun x hx => lt_of_lt_of_le hs1 hx.1
  have hderiv : ∀ x ∈ Ioo s1 s2, 0 < deriv Real.log x := by
    intro x hx
    rw [Real.deriv_log]
    exact inv_pos.mpr (lt_trans hs1 hx.1)
  have hspeed : ∀ σ ∈ Ioo s1 s2,
      Real.sqrt (g.inner (c σ) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c σ 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c σ 1)) ≤ K * deriv Real.log σ := by
    intro σ hσ
    have h := hK σ hσ
    simpa only [Real.deriv_log, div_eq_mul_inv] using h
  have h := DifferentialGeometry.Geometry.riemannianEDistOf_le_of_speed_le_mul_deriv
    (I := 𝓡 3) g (c := c) (φ := Real.log) (a := s1) (b := s2) (K := K)
    hK0 h12 hc hlog hmono hderiv hspeed
  simpa [Real.log_div hs2.ne' hs1.ne'] using h

end DifferentialGeometry.RicciFlow.LongTime

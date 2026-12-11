module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import DifferentialGeometry.Analysis.ODE.Linear.Reciprocal
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceRicciAlgebra
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.DimensionTwo

open _root_.Bundle Set
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {D : Analysis.TimeInterval.RealTimeInterval}

theorem surfaceMetric_hasDerivAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (hdim : Module.finrank ℝ E = 2) {t : ℝ} (ht : t ∈ D.regular)
    (x : M) (v w : TangentSpace I x) :
    HasDerivAt (fun s : ℝ => (S.metric s).inner x v w)
      (-S.scalar t x * (S.metric t).inner x v w) t := by
  have h := metricDerivAt S hS ⟨t, ht⟩ x v w
  have hr : S.ricciAt t x (vec2 v w) =
      (S.scalar t x / 2) * (S.metric t).inner x v w :=
    metricRicciAt_apply_of_finrank_two (S.metric t) hdim x v w
  change HasDerivAt (fun s : ℝ => (S.metric s).inner x v w)
    ((-2 : ℝ) * S.ricciAt t x (vec2 v w)) t at h
  rw [hr] at h
  have hcoeff : (-2 : ℝ) * ((S.scalar t x / 2) *
      (S.metric t).inner x v w) =
      -S.scalar t x * (S.metric t).inner x v w := by ring
  rw [hcoeff] at h
  exact h

theorem surfaceMetric_eq_scale_of_scalar_profile
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (hdim : Module.finrank ℝ E = 2)
    (hcarrier : D.carrier = Iic (0 : ℝ)) (hregular : D.regular = Iio (0 : ℝ))
    {T : ℝ} (hT : 0 < T)
    (hscalar : ∀ t : ℝ, t ≤ 0 → ∀ x : M, S.scalar t x = 1 / (T - t))
    {t : ℝ} (ht : t ≤ 0) :
    S.metric t = scaleMetric ((T - t) / T)
      (div_pos (by linarith) hT) (S.metric 0) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [scaleMetric_inner]
  refine DifferentialGeometry.Analysis.ODE.eq_linear_scale_of_deriv_eq_neg_div
    (f := fun s : ℝ => (S.metric s).inner x v w) hT ?_ ?_ ht
  · simpa only [← hcarrier] using hS.smoothMetric.coeff_cont x v w
  · intro s hs
    have hsreg : s ∈ D.regular := by simpa only [hregular, mem_Iio] using hs
    have hd := surfaceMetric_hasDerivAt S hS hdim hsreg x v w
    rw [hscalar s hs.le x] at hd
    have hcoeff : -(1 / (T - s)) * (S.metric s).inner x v w =
        -(S.metric s).inner x v w / (T - s) := by ring
    rw [hcoeff] at hd
    exact hd

end DifferentialGeometry.RicciFlow.DimensionTwo

end

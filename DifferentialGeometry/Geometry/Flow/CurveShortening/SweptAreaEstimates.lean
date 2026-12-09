module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic
public import DifferentialGeometry.Geometry.Comparison.Toponogov.SquaredDistanceSupport
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.CompactIntegral

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

section

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def CurveMap.sweptDensity (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (J : Set ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    Real.sqrt (c.normSq g (c.velocity (I := I) J) x t) * c.speed g x t

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem CurveMap.sweptDensity_nonneg (c : CurveMap M)
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (t : ℝ) :
    0 ≤ c.sweptDensity g J t := by
  apply intervalIntegral.integral_nonneg_of_forall (by norm_num : (0 : ℝ) ≤ 1)
  intro x
  exact mul_nonneg (Real.sqrt_nonneg _) (c.speed_nonneg g x t)

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem CurveMap.sweptDensity_congr {c d : CurveMap M}
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (h : ∀ z t, t ∈ J → c z t = d z t) (t : ℝ) (ht : t ∈ J) :
    c.sweptDensity g J t = d.sweptDensity g J t := by
  unfold CurveMap.sweptDensity
  refine intervalIntegral.integral_congr (fun x _ => ?_)
  have hbase : c.lift x t = d.lift x t := h (x : AddCircle (1 : ℝ)) t ht
  have hev : (c.lift x) =ᶠ[𝓝[J] t] (d.lift x) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact h (x : AddCircle (1 : ℝ)) y hy
  have hmd : mfderivWithin 𝓘(ℝ, ℝ) I (c.lift x) J t =
      mfderivWithin 𝓘(ℝ, ℝ) I (d.lift x) J t := hev.mfderivWithin_eq hbase
  have hvel : c.velocity (I := I) J x t = d.velocity (I := I) J x t := by
    unfold CurveMap.velocity
    rw [hmd]
    rfl
  have hXfun : (fun y : ℝ => c.lift y t) = (fun y : ℝ => d.lift y t) :=
    funext (fun y => h (y : AddCircle (1 : ℝ)) t ht)
  have hX : c.X (I := I) x t = d.X (I := I) x t := by
    unfold CurveMap.X
    rw [hXfun]
    rfl
  have hinner : (g t).inner (c.lift x t) (c.velocity (I := I) J x t)
        (c.velocity (I := I) J x t) =
      (g t).inner (d.lift x t) (d.velocity (I := I) J x t)
        (d.velocity (I := I) J x t) :=
    Toponogov.inner_congr_of_base_eq (g t) hbase hvel hvel
  have hnorm : c.normSq g (c.velocity (I := I) J) x t =
      d.normSq g (d.velocity (I := I) J) x t := by
    simpa only [CurveMap.normSq] using hinner
  have hinnerX : (g t).inner (c.lift x t) (c.X (I := I) x t) (c.X (I := I) x t) =
      (g t).inner (d.lift x t) (d.X (I := I) x t) (d.X (I := I) x t) :=
    Toponogov.inner_congr_of_base_eq (g t) hbase hX hX
  have hsp : c.speed g x t = d.speed g x t := by
    simpa only [CurveMap.speed] using congrArg Real.sqrt hinnerX
  rw [hnorm, hsp]

variable [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
variable {D : RealTimeInterval} {a b : ℝ}

end

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

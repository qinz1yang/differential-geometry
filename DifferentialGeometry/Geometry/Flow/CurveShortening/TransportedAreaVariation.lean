module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
public import DifferentialGeometry.Geometry.Metric.Family.Defs
public import DifferentialGeometry.Geometry.Metric.Completeness
public import DifferentialGeometry.Geometry.Operator.Family.Basic
public import DifferentialGeometry.Geometry.Metric.SolutionBasic
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
public import DifferentialGeometry.Geometry.Curvature.Riemann.DiskVariationCurvature
public import DifferentialGeometry.Geometry.Curvature.NegTraceRicci
public import DifferentialGeometry.Geometry.Flow.CurveShortening.DiskArea.PlateauAreaVariationBound
public import DifferentialGeometry.Geometry.MinimalSurface.Variation.DiskMetricVariation
public import DifferentialGeometry.Geometry.Flow.CurveShortening.DiskArea.PlateauUpperComparisonReduction

@[expose] public section

noncomputable section

open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Flow.CurveShortening

section Bridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

omit [FiniteDimensional ℝ E] in
theorem _root_.DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.conformalFactor_nonneg (u : MinimalSurface.Plateau.SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (z : Disk) : 0 ≤ u.conformalFactor g z := by
  rw [MinimalSurface.Plateau.SmoothDisk.conformalFactor]
  by_cases h : u.differential z 1 = 0
  · rw [h]
    simp
  · exact (g.pos (u.map z) (u.differential z 1) h).le

omit [FiniteDimensional ℝ E] in
theorem _root_.DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.conformalFactor_eq_diskMapConformalCoefficient
    (u : MinimalSurface.Plateau.SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    {U : ℂ → Q} (hU : SmoothDiskExtension (E := E) u.map U) (z : Disk) :
    u.conformalFactor g z = diskMapConformalCoefficient g U (z : ℂ) := by
  unfold MinimalSurface.Plateau.SmoothDisk.conformalFactor diskMapConformalCoefficient
  rw [← hU.1 z, MinimalSurface.Plateau.SmoothDisk.differential_eq_diskMapPartial u hU z 1]

theorem _root_.DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.sectionalDensity_eq_diskMapSectionalDensity
    (u : MinimalSurface.Plateau.SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    {U : ℂ → Q} (hU : SmoothDiskExtension (E := E) u.map U) (z : Disk) :
    u.sectionalDensity g z = diskMapSectionalDensity g U (z : ℂ) := by
  have hcoef := MinimalSurface.Plateau.SmoothDisk.conformalFactor_eq_diskMapConformalCoefficient u g hU z
  have hd1 := MinimalSurface.Plateau.SmoothDisk.differential_eq_diskMapPartial u hU z 1
  have hdI := MinimalSurface.Plateau.SmoothDisk.differential_eq_diskMapPartial u hU z Complex.I
  unfold MinimalSurface.Plateau.SmoothDisk.sectionalDensity diskMapSectionalDensity
  by_cases h : 0 < u.conformalFactor g z
  · rw [ite_eq_left h, ← hcoef, ← hU.1 z, ← hd1, ← hdI]
  · rw [ite_eq_right h]
    have h0 : u.conformalFactor g z = 0 :=
      le_antisymm (not_lt.mp h) (MinimalSurface.Plateau.SmoothDisk.conformalFactor_nonneg u g z)
    rw [← hcoef, h0, mul_zero]

end Bridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  [T2Space Q] [CompactSpace Q]

omit [CompactSpace Q] in
theorem _root_.DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.metricVariationDensity_eq_neg_two_mul_sectionalDensity_sub_scalar_mul
    (hdim : Module.finrank ℝ E = 3)
    (u : MinimalSurface.Plateau.SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Q} {J : Set ℝ} {t : ℝ} (ht : J ∈ 𝓝 t)
    {U : ℂ → Q} (hU : SmoothDiskExtension (E := E) u.map U)
    (hderiv : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ X Y : E,
      HasDerivAt (fun r : ℝ => (G r).inner (U z) X Y)
        (-2 * ricciTensor (I := 𝓘(ℝ, E)) (G t) (U z) X Y) t)
    (hconf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, DiskMapConformalAt (G t) U z) :
    ∀ z : Disk,
      u.metricVariationDensity G J t z =
        -(2 * u.sectionalDensity (G t) z +
          metricScalarAt (I := 𝓘(ℝ, E)) (G t) (u.map z) * u.conformalFactor (G t) z) := by
  intro z
  have hz : (z : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := z.property
  have hd1 : derivWithin (fun r : ℝ =>
        (G r).inner (u.map z) (u.differential z 1) (u.differential z 1)) J t =
      deriv (fun r : ℝ => (G r).inner (U (z : ℂ))
        (diskMapPartial U (z : ℂ) 1) (diskMapPartial U (z : ℂ) 1)) t := by
    rw [derivWithin_of_mem_nhds ht]
    congr 1
    funext r
    rw [← hU.1 z, MinimalSurface.Plateau.SmoothDisk.differential_eq_diskMapPartial u hU z 1]
  have hd2 : derivWithin (fun r : ℝ =>
        (G r).inner (u.map z) (u.differential z Complex.I) (u.differential z Complex.I)) J t =
      deriv (fun r : ℝ => (G r).inner (U (z : ℂ))
        (diskMapPartial U (z : ℂ) Complex.I) (diskMapPartial U (z : ℂ) Complex.I)) t := by
    rw [derivWithin_of_mem_nhds ht]
    congr 1
    funext r
    rw [← hU.1 z, MinimalSurface.Plateau.SmoothDisk.differential_eq_diskMapPartial u hU z Complex.I]
  have hmain := diskMapMetricVariationDensity_eq_neg_sectionalDensity_add_half_scalar_mul
    (E := E) (M := Q) hdim (hconf z hz) (hderiv z hz)
  rw [diskMapMetricVariationDensity, ← hd1, ← hd2] at hmain
  have hsum : derivWithin (fun r : ℝ =>
        (G r).inner (u.map z) (u.differential z 1) (u.differential z 1)) J t +
      derivWithin (fun r : ℝ =>
        (G r).inner (u.map z) (u.differential z Complex.I) (u.differential z Complex.I)) J t =
      -(2 * u.sectionalDensity (G t) z +
        metricScalarAt (I := 𝓘(ℝ, E)) (G t) (u.map z) * u.conformalFactor (G t) z) := by
    rw [← MinimalSurface.Plateau.SmoothDisk.sectionalDensity_eq_diskMapSectionalDensity u (G t) hU z,
      ← MinimalSurface.Plateau.SmoothDisk.conformalFactor_eq_diskMapConformalCoefficient u (G t) hU z,
      hU.1 z] at hmain
    linarith
  rw [MinimalSurface.Plateau.SmoothDisk.metricVariationDensity]
  by_cases hpos : 0 < u.conformalFactor (G t) z
  · rw [ite_eq_left hpos]
    exact hsum
  · rw [ite_eq_right hpos]
    have h0 : u.conformalFactor (G t) z = 0 :=
      le_antisymm (not_lt.mp hpos) (MinimalSurface.Plateau.SmoothDisk.conformalFactor_nonneg u (G t) z)
    unfold MinimalSurface.Plateau.SmoothDisk.sectionalDensity
    rw [ite_eq_right hpos, h0, mul_zero, mul_zero, add_zero, neg_zero]

omit [CompactSpace Q] in
theorem _root_.DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.integral_metricVariationDensity_eq_neg_two_mul_sectionalDensity_sub_scalar
    (hdim : Module.finrank ℝ E = 3)
    (u : MinimalSurface.Plateau.SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Q} {J : Set ℝ} {t : ℝ} (ht : J ∈ 𝓝 t)
    {U : ℂ → Q} (hU : SmoothDiskExtension (E := E) u.map U)
    (hderiv : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ X Y : E,
      HasDerivAt (fun r : ℝ => (G r).inner (U z) X Y)
        (-2 * ricciTensor (I := 𝓘(ℝ, E)) (G t) (U z) X Y) t)
    (hconf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, DiskMapConformalAt (G t) U z)
    (hintSectional : IntegrableOn (DifferentialGeometry.Geometry.Measure.diskExtension (u.sectionalDensity (G t)))
      (Metric.closedBall (0 : ℂ) 1))
    (hintScalar : IntegrableOn (DifferentialGeometry.Geometry.Measure.diskExtension (fun z : Disk =>
      metricScalarAt (I := 𝓘(ℝ, E)) (G t) (u.map z) * u.conformalFactor (G t) z))
      (Metric.closedBall (0 : ℂ) 1)) :
    (∫ z in Metric.closedBall (0 : ℂ) 1,
        DifferentialGeometry.Geometry.Measure.diskExtension (u.metricVariationDensity G J t) z) =
      -2 * (∫ z in Metric.closedBall (0 : ℂ) 1,
          DifferentialGeometry.Geometry.Measure.diskExtension (u.sectionalDensity (G t)) z) -
        (∫ z in Metric.closedBall (0 : ℂ) 1,
          DifferentialGeometry.Geometry.Measure.diskExtension (fun z : Disk =>
            metricScalarAt (I := 𝓘(ℝ, E)) (G t) (u.map z) *
              u.conformalFactor (G t) z) z) := by
  have hpt := MinimalSurface.Plateau.SmoothDisk.metricVariationDensity_eq_neg_two_mul_sectionalDensity_sub_scalar_mul
    hdim u ht hU hderiv hconf
  have hae : (fun z => DifferentialGeometry.Geometry.Measure.diskExtension (u.metricVariationDensity G J t) z) =ᵐ[
      volume.restrict (Metric.closedBall (0 : ℂ) 1)]
      (fun z => -(2 * DifferentialGeometry.Geometry.Measure.diskExtension (u.sectionalDensity (G t)) z +
        DifferentialGeometry.Geometry.Measure.diskExtension (fun w : Disk => metricScalarAt (I := 𝓘(ℝ, E)) (G t) (u.map w) *
          u.conformalFactor (G t) w) z)) := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    rw [show DifferentialGeometry.Geometry.Measure.diskExtension (u.metricVariationDensity G J t) z =
        u.metricVariationDensity G J t ⟨z, hz⟩ from dite_eq_left hz,
      show DifferentialGeometry.Geometry.Measure.diskExtension (u.sectionalDensity (G t)) z =
        u.sectionalDensity (G t) ⟨z, hz⟩ from dite_eq_left hz,
      show DifferentialGeometry.Geometry.Measure.diskExtension (fun w : Disk => metricScalarAt (I := 𝓘(ℝ, E)) (G t) (u.map w) *
          u.conformalFactor (G t) w) z =
        metricScalarAt (I := 𝓘(ℝ, E)) (G t) (u.map ⟨z, hz⟩) *
          u.conformalFactor (G t) ⟨z, hz⟩ from dite_eq_left hz]
    exact hpt ⟨z, hz⟩
  rw [integral_congr_ae hae]
  have h2 : IntegrableOn (fun z => 2 * DifferentialGeometry.Geometry.Measure.diskExtension (u.sectionalDensity (G t)) z)
      (Metric.closedBall (0 : ℂ) 1) := hintSectional.const_mul 2
  rw [integral_neg, integral_add h2 hintScalar, integral_const_mul]
  ring

section ScalarMinimum

variable [SigmaCompactSpace Q] [Nonempty Q]
  {F : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓘(ℝ, E)) (M := Q)} {t : ℝ}

omit [T2Space Q] [CompactSpace Q] [SigmaCompactSpace Q] [Nonempty Q] in
theorem scalarMinimum_mul_diskArea_le_integral_scalar_mul
    (u : MinimalSurface.Plateau.SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    (hbdd : BddBelow (Set.range (F.scalar t)))
    (hintA : IntegrableOn (DifferentialGeometry.Geometry.Measure.diskExtension (u.conformalFactor (F.metric t)))
      (Metric.closedBall (0 : ℂ) 1))
    (harea : (∫ z in Metric.closedBall (0 : ℂ) 1,
        DifferentialGeometry.Geometry.Measure.diskExtension (u.conformalFactor (F.metric t)) z) = diskArea (F.metric t) u.map)
    (hintScalar : IntegrableOn (DifferentialGeometry.Geometry.Measure.diskExtension (fun z : Disk =>
      metricScalarAt (I := 𝓘(ℝ, E)) (F.metric t) (u.map z) *
        u.conformalFactor (F.metric t) z)) (Metric.closedBall (0 : ℂ) 1)) :
    AreaEvolution.Basic.scalarMinimum F t * diskArea (F.metric t) u.map ≤
      (∫ z in Metric.closedBall (0 : ℂ) 1, DifferentialGeometry.Geometry.Measure.diskExtension (fun z : Disk =>
        metricScalarAt (I := 𝓘(ℝ, E)) (F.metric t) (u.map z) *
          u.conformalFactor (F.metric t) z) z) := by
  have hpt (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
      AreaEvolution.Basic.scalarMinimum F t *
        DifferentialGeometry.Geometry.Measure.diskExtension (u.conformalFactor (F.metric t)) z ≤
      DifferentialGeometry.Geometry.Measure.diskExtension (fun w : Disk => metricScalarAt (I := 𝓘(ℝ, E)) (F.metric t)
        (u.map w) * u.conformalFactor (F.metric t) w) z := by
    rw [show DifferentialGeometry.Geometry.Measure.diskExtension (u.conformalFactor (F.metric t)) z =
        u.conformalFactor (F.metric t) ⟨z, hz⟩ from dite_eq_left hz,
      show DifferentialGeometry.Geometry.Measure.diskExtension (fun w : Disk => metricScalarAt (I := 𝓘(ℝ, E)) (F.metric t)
          (u.map w) * u.conformalFactor (F.metric t) w) z =
        metricScalarAt (I := 𝓘(ℝ, E)) (F.metric t) (u.map ⟨z, hz⟩) *
          u.conformalFactor (F.metric t) ⟨z, hz⟩ from dite_eq_left hz]
    exact mul_le_mul_of_nonneg_right
      (show AreaEvolution.Basic.scalarMinimum F t ≤ F.scalar t (u.map ⟨z, hz⟩) from by
        simpa only [AreaEvolution.Basic.scalarMinimum] using
          csInf_le hbdd (Set.mem_range_self (u.map ⟨z, hz⟩)))
      (MinimalSurface.Plateau.SmoothDisk.conformalFactor_nonneg u (F.metric t) ⟨z, hz⟩)
  have h2 : IntegrableOn (fun z => AreaEvolution.Basic.scalarMinimum F t *
      DifferentialGeometry.Geometry.Measure.diskExtension (u.conformalFactor (F.metric t)) z) (Metric.closedBall (0 : ℂ) 1) :=
    hintA.const_mul _
  calc AreaEvolution.Basic.scalarMinimum F t * diskArea (F.metric t) u.map
      = AreaEvolution.Basic.scalarMinimum F t *
          (∫ z in Metric.closedBall (0 : ℂ) 1,
            DifferentialGeometry.Geometry.Measure.diskExtension (u.conformalFactor (F.metric t)) z) := by rw [harea]
    _ = ∫ z in Metric.closedBall (0 : ℂ) 1, AreaEvolution.Basic.scalarMinimum F t *
          DifferentialGeometry.Geometry.Measure.diskExtension (u.conformalFactor (F.metric t)) z :=
        (integral_const_mul _ _).symm
    _ ≤ _ := integral_mono_ae h2 hintScalar (by
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
      exact hpt z hz)

end ScalarMinimum

section ConformalAreaDensity

omit [FiniteDimensional ℝ E] [T2Space Q] [CompactSpace Q] in
def _root_.DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.HasConformalAreaDensity (u : MinimalSurface.Plateau.SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) : Prop :=
  IntegrableOn (DifferentialGeometry.Geometry.Measure.diskExtension (u.conformalFactor g)) (Metric.closedBall (0 : ℂ) 1) ∧
    (∫ z in Metric.closedBall (0 : ℂ) 1, DifferentialGeometry.Geometry.Measure.diskExtension (u.conformalFactor g) z) =
      diskArea g u.map

omit [FiniteDimensional ℝ E] [T2Space Q] [CompactSpace Q] in
theorem _root_.DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.hasConformalAreaDensity_const (q : Q)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) :
    (MinimalSurface.Plateau.SmoothDisk.const (I := 𝓘(ℝ, E)) (Q := Q) q).HasConformalAreaDensity g := by
  have hU : SmoothDiskExtension (E := E)
      (MinimalSurface.Plateau.SmoothDisk.const (I := 𝓘(ℝ, E)) (Q := Q) q).map (fun _ : ℂ => q) := by
    refine ⟨fun z => rfl, Set.univ, isOpen_univ, fun z _ => Set.mem_univ z, ?_⟩
    exact contMDiffOn_const
  have hmap : DifferentialGeometry.Geometry.Measure.diskExtension (⇑(MinimalSurface.Plateau.SmoothDisk.const (I := 𝓘(ℝ, E)) (Q := Q) q).map) =
      fun _ => q := by
    funext w
    rw [DifferentialGeometry.Geometry.Measure.diskExtension]
    split_ifs <;> rfl
  have hzero (z : Disk) :
      (MinimalSurface.Plateau.SmoothDisk.const (I := 𝓘(ℝ, E)) (Q := Q) q).conformalFactor g z = 0 := by
    rw [MinimalSurface.Plateau.SmoothDisk.conformalFactor]
    have hd : (MinimalSurface.Plateau.SmoothDisk.const (I := 𝓘(ℝ, E)) (Q := Q) q).differential z 1 = 0 := by
      rw [MinimalSurface.Plateau.SmoothDisk.differential, hmap]
      exact congrArg (fun (L : ℂ →L[ℝ] TangentSpace 𝓘(ℝ, E) q) => L (1 : ℂ))
        (mfderivWithin_const (𝕜 := ℝ) (I := 𝓘(ℝ, ℂ)) (M := ℂ)
          (I' := 𝓘(ℝ, E)) (M' := Q) (s := Metric.closedBall (0 : ℂ) 1)
          (x := (z : ℂ)) (c := q))
    rw [hd]
    simp
  have hfun : (fun z : ℂ => DifferentialGeometry.Geometry.Measure.diskExtension (fun w : Disk =>
      (MinimalSurface.Plateau.SmoothDisk.const (I := 𝓘(ℝ, E)) (Q := Q) q).conformalFactor g w) z) =
      fun _ => (0 : ℝ) := by
    funext z
    rw [DifferentialGeometry.Geometry.Measure.diskExtension]
    split_ifs with hz
    · exact hzero ⟨z, hz⟩
    · exact hzero diskCenter
  have hmap2 : (⇑(MinimalSurface.Plateau.SmoothDisk.const (I := 𝓘(ℝ, E)) (Q := Q) q).map : Disk → Q) =
      fun _ => q := rfl
  refine ⟨?_, ?_⟩
  · have hInt : IntegrableOn (fun z : ℂ => DifferentialGeometry.Geometry.Measure.diskExtension (fun w : Disk =>
        (MinimalSurface.Plateau.SmoothDisk.const (I := 𝓘(ℝ, E)) (Q := Q) q).conformalFactor g w) z)
        (Metric.closedBall (0 : ℂ) 1) := by
      rw [hfun]
      exact integrableOn_zero
    exact hInt
  · rw [integral_congr_ae (Filter.EventuallyEq.of_eq hfun), integral_zero, hmap2, diskArea_const]

end ConformalAreaDensity

section Assembly

variable [SigmaCompactSpace Q] [Nonempty Q]

omit [CompactSpace Q] [SigmaCompactSpace Q] [Nonempty Q] in
theorem _root_.DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.transportedAreaVariation_le_of_metricDerivative
    (hdim : Module.finrank ℝ E = 3)
    (F : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓘(ℝ, E)) (M := Q))
    (u : MinimalSurface.Plateau.SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) {J : Set ℝ} {t : ℝ} (ht : J ∈ 𝓝 t)
    (gamma : DifferentialGeometry.Topology.LoopSpace.RegularLoop 𝓘(ℝ, E) Q) (sigma : MinimalSurface.Plateau.SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma.toContinuousLoop (sigma.map theta))
    {U : ℂ → Q} (hU : SmoothDiskExtension (E := E) u.map U)
    (hderiv : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ X Y : E,
      HasDerivAt (fun r : ℝ => (F.metric r).inner (U z) X Y)
        (-2 * ricciTensor (I := 𝓘(ℝ, E)) (F.metric t) (U z) X Y) t)
    (hconf : ∀ x ∈ Icc (0 : ℝ) 1,
      DiskMapConformalAt (F.metric t) U (circleMap 0 1 (2 * Real.pi * x)))
    (hconfBall : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, DiskMapConformalAt (F.metric t) U z)
    (V : ∀ z : Disk, TangentSpace 𝓘(ℝ, E) (u.map z))
    (hintFlux : IntervalIntegrable (u.boundaryFluxDensity (F.metric t) V) volume (0 : ℝ) 1)
    (hintCurv : IntervalIntegrable
      (u.boundaryCurvatureDensity (F.metric t) gamma sigma htrace) volume (0 : ℝ) 1)
    (hintError : IntervalIntegrable (fun x : ℝ => Real.sqrt
      ((F.metric t).inner (u.map (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))
        (u.boundaryNormalVelocityError (F.metric t) gamma sigma htrace V x)
        (u.boundaryNormalVelocityError (F.metric t) gamma sigma htrace V x)) *
        u.boundarySpeed (F.metric t) x) volume (0 : ℝ) 1)
    (hintSectional : IntegrableOn (DifferentialGeometry.Geometry.Measure.diskExtension (u.sectionalDensity (F.metric t)))
      (Metric.closedBall (0 : ℂ) 1))
    (hintScalar : IntegrableOn (DifferentialGeometry.Geometry.Measure.diskExtension (fun z : Disk =>
      metricScalarAt (I := 𝓘(ℝ, E)) (F.metric t) (u.map z) *
        u.conformalFactor (F.metric t) z)) (Metric.closedBall (0 : ℂ) 1))
    (hbdd : BddBelow (Set.range (F.scalar t)))
    (hintArea : IntegrableOn (DifferentialGeometry.Geometry.Measure.diskExtension (u.conformalFactor (F.metric t)))
      (Metric.closedBall (0 : ℂ) 1))
    (harea : (∫ z in Metric.closedBall (0 : ℂ) 1,
        DifferentialGeometry.Geometry.Measure.diskExtension (u.conformalFactor (F.metric t)) z) = diskArea (F.metric t) u.map)
    (hcurv : 2 * Real.pi ≤
      (∫ z in Metric.closedBall (0 : ℂ) 1, DifferentialGeometry.Geometry.Measure.diskExtension (u.sectionalDensity (F.metric t)) z) +
        ∫ x in (0 : ℝ)..1, u.boundaryCurvatureDensity (F.metric t) gamma sigma htrace x) :
    (1 / 2 : ℝ) * (∫ z in Metric.closedBall (0 : ℂ) 1,
        DifferentialGeometry.Geometry.Measure.diskExtension (u.metricVariationDensity F.metric J t) z) -
        u.boundaryFlux (F.metric t) V ≤
      -2 * Real.pi -
        AreaEvolution.Basic.scalarMinimum F t * diskArea (F.metric t) u.map / 2 +
        u.boundaryAreaError (F.metric t) gamma sigma htrace V := by
  have hMv := MinimalSurface.Plateau.SmoothDisk.integral_metricVariationDensity_eq_neg_two_mul_sectionalDensity_sub_scalar
    (Q := Q) hdim u ht hU hderiv hconfBall hintSectional hintScalar
  have hscal := scalarMinimum_mul_diskArea_le_integral_scalar_mul (F := F) u hbdd
    hintArea harea hintScalar
  exact MinimalSurface.Plateau.SmoothDisk.transportedAreaVariation_le u (F.metric t) gamma sigma htrace hU hconf V
    hintFlux hintCurv hintError
    (∫ z in Metric.closedBall (0 : ℂ) 1, DifferentialGeometry.Geometry.Measure.diskExtension (fun z : Disk =>
      metricScalarAt (I := 𝓘(ℝ, E)) (F.metric t) (u.map z) *
        u.conformalFactor (F.metric t) z) z)
    (AreaEvolution.Basic.scalarMinimum F t)
    (∫ z in Metric.closedBall (0 : ℂ) 1,
      DifferentialGeometry.Geometry.Measure.diskExtension (u.metricVariationDensity F.metric J t) z)
    hMv hcurv hscal

end Assembly

end DifferentialGeometry.Geometry.Flow.CurveShortening

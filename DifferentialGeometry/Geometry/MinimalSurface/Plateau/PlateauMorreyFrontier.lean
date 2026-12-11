module

public import DifferentialGeometry.Analysis.Calculus.Derivative.UpperContact
public import DifferentialGeometry.Geometry.Measure.Area.AttachmentArea
public import DifferentialGeometry.Geometry.Measure.Area.SpanningArea
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PlateauUpperComparisonReduction
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.Defs
public import DifferentialGeometry.Topology.Homotopy.LoopModel.Defs

public section

noncomputable section

open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.MinimalSurface.Plateau

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [hT2 : T2Space Q] [hCompact : CompactSpace Q]
  [hBoundary : I.Boundaryless] [hSigma : SigmaCompactSpace Q]

variable {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

omit [FiniteDimensional ℝ E] hT2 hCompact hBoundary hSigma in
theorem density_family_at_constantDiskCompetitor (g : SmoothRiemannianMetric I Q) (q : Q) :
    ∃ w : ℕ → SmoothDisk (I := I) (Q := Q),
      (∀ j theta, (w j).map (diskBoundary theta) = constantLoops q theta) ∧
        Tendsto (fun j => diskArea g (w j).map) atTop
          (𝓝 (diskArea g (constantDiskCompetitor g q).1.map)) := by
  simpa only [constantDiskCompetitor] using
    exists_smoothDiskApproximation_of_constant (I := I) (Q := Q) g q

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] hT2 hCompact hBoundary hSigma in
theorem SmoothDisk.const_trace (q : Q) (sigma : SmoothWeaklyMonotoneCircleMap) :
    ∀ theta, (SmoothDisk.const (I := I) (Q := Q) q).map (diskBoundary theta) =
      constantLoops q (sigma.map theta) := by
  intro theta
  simp only [SmoothDisk.const]
  rfl

omit [FiniteDimensional ℝ E] hT2 hCompact hBoundary hSigma in
theorem SmoothDisk.const_isConformal (g : SmoothRiemannianMetric I Q) (q : Q) :
    (SmoothDisk.const (I := I) (Q := Q) q).IsConformal g := by
  have hmap : DifferentialGeometry.Geometry.Measure.diskExtension (⇑(SmoothDisk.const (I := I) (Q := Q) q).map) = fun _ => q := by
    funext w
    rw [DifferentialGeometry.Geometry.Measure.diskExtension]
    split_ifs <;> rfl
  intro z
  have hzero (v : ℂ) : (SmoothDisk.const (I := I) (Q := Q) q).differential z v = 0 := by
    rw [SmoothDisk.differential, hmap]
    exact congrArg (fun (L : ℂ →L[ℝ] TangentSpace I q) => L v)
      (mfderivWithin_const (𝕜 := ℝ) (E := ℂ) (H := ℂ) (I := 𝓘(ℝ, ℂ)) (M := ℂ)
        (E' := E) (H' := H) (I' := I) (M' := Q) (s := Metric.closedBall (0 : ℂ) 1)
        (x := (z : ℂ)) (c := q))
  rw [hzero 1, hzero Complex.I]
  simp

end DifferentialGeometry.Geometry.MinimalSurface.Plateau

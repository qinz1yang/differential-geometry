module

public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.Plateau

@[expose] public section

noncomputable section
open DifferentialGeometry.Geometry.Measure.LipschitzDisk

open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.RicciFlow.Extinction
namespace DifferentialGeometry.RicciFlow.Extinction.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
def closedCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∀ i, |y i| ≤ 1}

def openCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∀ i, |y i| < 1}

structure CubeChart (n : ℕ) where
  chart : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) Q
  closedCube_subset_source : closedCube n ⊆ chart.source
  smooth : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ chart chart.source
  smooth_inverse : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ chart.symm chart.target

def CubeChart.pullMetric (g : SmoothRiemannianMetric I Q)
    {n : ℕ} (psi : CubeChart (I := I) (Q := Q) n)
    (y v w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  g.inner (psi.chart y)
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I psi.chart y v)
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I psi.chart y w)

structure HomogeneousCoordinates (g : SmoothRiemannianMetric I Q) (n : ℕ) where
  atPoint : Q → CubeChart (I := I) (Q := Q) n
  centered : ∀ p : Q, (atPoint p).chart 0 = p
  lowerBound : ℝ
  upperBound : ℝ
  lower_pos : 0 < lowerBound
  lower_le_upper : lowerBound ≤ upperBound
  ellipticity : ∀ (p : Q) (y : EuclideanSpace ℝ (Fin n)), y ∈ openCube n →
    ∀ v : EuclideanSpace ℝ (Fin n),
      lowerBound * ‖v‖ ^ 2 ≤ (atPoint p).pullMetric g y v v ∧
        (atPoint p).pullMetric g y v v ≤ upperBound * ‖v‖ ^ 2
  derivative_bounds : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (p : Q) (y : EuclideanSpace ℝ (Fin n)), y ∈ closedCube n →
    ∀ i j : Fin n,
      ‖iteratedFDeriv ℝ k (fun x => (atPoint p).pullMetric g x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) y‖ ≤ C

structure InteriorSmoothDisk where
  map : C(DifferentialGeometry.Geometry.Measure.Disk, Q)
  smooth : ∀ z : DifferentialGeometry.Geometry.Measure.Disk, (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 →
    Nonempty (Width.DiskLocalExtension (I := I) map z)

def InteriorSmoothDisk.differential (u : InteriorSmoothDisk (I := I) (Q := Q))
    (z : DifferentialGeometry.Geometry.Measure.Disk) (v : ℂ) : TangentSpace I (u.map z) := by
  simpa only [DifferentialGeometry.Geometry.Measure.diskExtension_coe] using
    mfderivWithin 𝓘(ℝ, ℂ) I (DifferentialGeometry.Geometry.Measure.diskExtension u.map)
      (Metric.closedBall (0 : ℂ) 1) (z : ℂ) v

def InteriorSmoothDisk.IsConformal (u : InteriorSmoothDisk (I := I) (Q := Q))
    (g : SmoothRiemannianMetric I Q) : Prop :=
  ∀ z : DifferentialGeometry.Geometry.Measure.Disk, (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 →
    g.inner (u.map z) (u.differential z 1) (u.differential z Complex.I) = 0 ∧
    g.inner (u.map z) (u.differential z 1) (u.differential z 1) =
      g.inner (u.map z) (u.differential z Complex.I) (u.differential z Complex.I)

variable [FiniteDimensional ℝ E] [CompleteSpace E]

def InteriorSmoothDisk.IsHarmonic (u : InteriorSmoothDisk (I := I) (Q := Q))
    (g : SmoothRiemannianMetric I Q) : Prop :=
  ∀ z : DifferentialGeometry.Geometry.Measure.Disk, (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 →
    ∀ F : Width.DiskLocalExtension (I := I) u.map z,
      Width.diskLocalTension g F.map (z : ℂ) = 0

end DifferentialGeometry.RicciFlow.Extinction.Width

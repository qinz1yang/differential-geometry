module

public import DifferentialGeometry.Geometry.Measure.Area.AttachmentArea

public section

noncomputable section

open DifferentialGeometry.Geometry.Measure.LipschitzAnnulus DifferentialGeometry.Geometry.Measure.LipschitzDisk

open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

namespace DifferentialGeometry.Geometry.MinimalSurface.Plateau

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

structure DiskLocalExtension (u : Disk → Q) (z : Disk) where
  map : ℂ → Q
  domain : Set ℂ
  isOpen_domain : IsOpen domain
  mem_domain : (z : ℂ) ∈ domain
  smooth : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ map domain
  agrees : EqOn map (DifferentialGeometry.Geometry.Measure.diskExtension u) (domain ∩ Metric.closedBall (0 : ℂ) 1)

structure SmoothDisk where
  map : C(Disk, Q)
  smooth : ∀ z : Disk, Nonempty (DiskLocalExtension (I := I) map z)

@[expose] def SmoothDisk.differential (u : SmoothDisk (I := I) (Q := Q)) (z : Disk)
    (v : ℂ) : TangentSpace I (u.map z) := by
  simpa only [DifferentialGeometry.Geometry.Measure.diskExtension_coe] using
    mfderivWithin 𝓘(ℝ, ℂ) I (DifferentialGeometry.Geometry.Measure.diskExtension u.map)
      (Metric.closedBall (0 : ℂ) 1) (z : ℂ) v

@[expose] def SmoothDisk.IsConformal (u : SmoothDisk (I := I) (Q := Q))
    (g : SmoothRiemannianMetric I Q) : Prop :=
  ∀ z : Disk,
    g.inner (u.map z) (u.differential z 1) (u.differential z Complex.I) = 0 ∧
    g.inner (u.map z) (u.differential z 1) (u.differential z 1) =
      g.inner (u.map z) (u.differential z Complex.I) (u.differential z Complex.I)

variable [FiniteDimensional ℝ E]

@[expose] def diskLocalTension (g : SmoothRiemannianMetric I Q) (F : ℂ → Q) (z : ℂ) :
    TangentSpace I (F z) := by
  have v₁ : TangentSpace I (F z) := by
    simpa only [zero_smul, add_zero] using
      covDerivAlong g (fun t : ℝ => F (z + t • (1 : ℂ)))
        (fun t => mfderiv 𝓘(ℝ, ℂ) I F (z + t • (1 : ℂ)) (1 : ℂ)) 0
  have v₂ : TangentSpace I (F z) := by
    simpa only [zero_smul, add_zero] using
      covDerivAlong g (fun t : ℝ => F (z + t • Complex.I))
        (fun t => mfderiv 𝓘(ℝ, ℂ) I F (z + t • Complex.I) Complex.I) 0
  exact v₁ + v₂

@[expose] def SmoothDisk.IsHarmonic (u : SmoothDisk (I := I) (Q := Q))
    (g : SmoothRiemannianMetric I Q) : Prop :=
  ∀ z : Disk, ∀ F : DiskLocalExtension (I := I) u.map z,
    diskLocalTension g F.map (z : ℂ) = 0

@[expose] def DiskLocalTensionClosureLocality (g : SmoothRiemannianMetric I Q) : Prop :=
  ∀ {F G : ℂ → Q} {U : Set ℂ}, IsOpen U → EqOn F G U → ∀ {z : ℂ}, z ∈ closure U →
    ContMDiffAt 𝓘(ℝ, ℂ) I ∞ F z → ContMDiffAt 𝓘(ℝ, ℂ) I ∞ G z →
    (diskLocalTension g F z : E) = (diskLocalTension g G z : E)

structure SmoothWeaklyMonotoneCircleMap where
  map : C(DifferentialGeometry.Topology.Homotopy.LoopModel.Circle, DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)
  lift : ℝ → ℝ
  smooth_lift : ContDiff ℝ ∞ lift
  monotone_lift : Monotone lift
  increment : ∀ t, lift (t + 1) = lift t + 1
  lift_eq : ∀ t : ℝ, map (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) = (lift t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)

variable [boundarylessI : I.Boundaryless] [t2Q : T2Space Q] [compactQ : CompactSpace Q]
include boundarylessI t2Q compactQ

@[expose] def IsSignedWeaklyMonotoneTrace (u : Disk → Q) (γ : DifferentialGeometry.Topology.Homotopy.LoopModel.ContinuousFreeLoop Q) : Prop :=
  ∃ φ : ℝ → ℝ, Continuous φ ∧
    ((Monotone φ ∧ ∀ t, φ (t + 1) = φ t + 1) ∨
      (Antitone φ ∧ ∀ t, φ (t + 1) = φ t - 1)) ∧
    ∀ t : ℝ, u (diskBoundary (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) = γ (φ t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)

section PlateauTracedisk

omit boundarylessI t2Q compactQ

section ReflectionConformal

end ReflectionConformal

section ReflectionHarmonic

end ReflectionHarmonic

section ReflectionArea

end ReflectionArea

section MonotoneTraceLift

end MonotoneTraceLift

end PlateauTracedisk

end DifferentialGeometry.Geometry.MinimalSurface.Plateau

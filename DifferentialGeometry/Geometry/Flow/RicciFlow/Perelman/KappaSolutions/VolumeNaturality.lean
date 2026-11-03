module

public import Mathlib.Geometry.Manifold.Metrizable
public import DifferentialGeometry.Geometry.Comparison.Volume.DiffeomorphVolume
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

local instance instMeasurableSpaceVolumeNaturality : MeasurableSpace M := borel M
local instance instBorelSpaceVolumeNaturality : BorelSpace M := ⟨rfl⟩
local instance instMeasurableSpaceVolumeNaturality2 : MeasurableSpace N := borel N
local instance instBorelSpaceVolumeNaturality2 : BorelSpace N := ⟨rfl⟩
local instance instIsManifoldVolumeNaturality : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
local instance instIsManifoldVolumeNaturality2 : IsManifold I 1 N := IsManifold.of_le (n := ∞) (by decide)

omit [CompleteSpace E] in
theorem volumeMeasurePreserving_pullbackMetric
    (g : SmoothRiemannianMetric I N) (Phi : M ≃ₘ⟮I, I⟯ N) :
    MeasurePreserving (Phi : M → N)
      (riemannianVolumeMeasure (I := I) (M := M) (Diffeomorph.pullbackMetric g Phi))
      (riemannianVolumeMeasure (I := I) (M := N) g) := by
  exact Geometry.Riemannian.VolumeComparison.measurePreserving_riemannianVolume_pullback g Phi

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

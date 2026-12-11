module

public import Mathlib.Geometry.Manifold.Metrizable
public import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Pullback

open MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [CompleteSpace F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]

local instance upstreamCrossVolumeMeasurableM : MeasurableSpace M := borel M
private local instance upstreamCrossVolumeBorelM : BorelSpace M := ⟨rfl⟩
private local instance upstreamCrossVolumeMeasurableN : MeasurableSpace N := borel N
private local instance upstreamCrossVolumeBorelN : BorelSpace N := ⟨rfl⟩
private local instance upstreamCrossVolumeC1M : IsManifold I 1 M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance upstreamCrossVolumeC1N : IsManifold J 1 N :=
  IsManifold.of_le (n := ∞) (by decide)

omit [CompleteSpace E] [CompleteSpace F] in
theorem volumeMeasurePreserving_pullbackMetricCross
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N) :
    MeasurePreserving (Phi : M → N)
      (riemannianVolumeMeasure (I := I) (M := M)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi))
      (riemannianVolumeMeasure (I := J) (M := N) g) := by
  have h := Analysis.Integration.Measure.riemannianVolumeMeasure_pullback_cross (I := I) (J := J) g Phi
  refine ⟨Phi.continuous.measurable, ?_⟩
  rw [h, Measure.map_map Phi.continuous.measurable Phi.symm.continuous.measurable]
  simp only [Function.comp_def, Phi.apply_symm_apply, Measure.map_id']

end DifferentialGeometry.Geometry.Metric.Pullback

end

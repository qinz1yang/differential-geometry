import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.Construction.ForcingModes
import DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.AbsolutelyContinuous

namespace DifferentialGeometry.RicciFlow

open Bundle
open scoped _root_.Manifold ContDiff NNReal ENNReal _root_.Topology BigOperators
open DifferentialGeometry.RicciFlow.DeTurck
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.RicciFlow.Pullback
open DifferentialGeometry.Analysis.Spectral.MetricRealization

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M]

theorem deturck_interior_time_regularity
    (g_bg : SmoothRiemannianMetric I M) (a : ℕ) {T : ℝ}
    (u : MaximalRegularitySolutionSpace (I := I) (M := M) (a : ℝ) T)
    (u₂ : ℝ → TensorHs (I := I) (M := M) g_bg 0 2 ((a : ℝ) + 2))
    (hderiv_ae : (u.deriv : ℝ → TensorHs (I := I) (M := M) g_bg 0 2 (a : ℝ))
        =ᵐ[timeMeasure T]
      (fun s => scaleLaplacianFun (I := I) (M := M) (u₂ s) +
        deTurckGeometricN (I := I) g_bg a
          (tensorHsInclusion (I := I) (M := M) (g := g_bg) (r := 0) (s := 2)
            (show ((a : ℝ) + 1) ≤ (a : ℝ) + 2 by linarith) (u₂ s))))
    (hRHS_cont : ContinuousOn
      (fun s => scaleLaplacianFun (I := I) (M := M) (u₂ s) +
        deTurckGeometricN (I := I) g_bg a
          (tensorHsInclusion (I := I) (M := M) (g := g_bg) (r := 0) (s := 2)
            (show ((a : ℝ) + 1) ≤ (a : ℝ) + 2 by linarith) (u₂ s))) (Set.Ioo (0 : ℝ) T)) :
    ∀ s ∈ Set.Ioo (0 : ℝ) T,
      HasDerivAt (fun r => (timeH1.toFun u r : TensorHs (I := I) (M := M) g_bg 0 2 (a : ℝ)))
        (scaleLaplacianFun (I := I) (M := M) (u₂ s) +
          deTurckGeometricN (I := I) g_bg a
            (tensorHsInclusion (I := I) (M := M) (g := g_bg) (r := 0) (s := 2)
              (show ((a : ℝ) + 1) ≤ (a : ℝ) + 2 by linarith) (u₂ s))) s := by
  intro s hs
  exact hasDerivAt_toFun_of_deriv_ae_eq_continuousOn (u := u)
    (R := fun s => scaleLaplacianFun (I := I) (M := M) (u₂ s) +
      deTurckGeometricN (I := I) g_bg a
        (tensorHsInclusion (I := I) (M := M) (g := g_bg) (r := 0) (s := 2)
          (show ((a : ℝ) + 1) ≤ (a : ℝ) + 2 by linarith) (u₂ s)))
    hRHS_cont hderiv_ae s hs

end DifferentialGeometry.RicciFlow

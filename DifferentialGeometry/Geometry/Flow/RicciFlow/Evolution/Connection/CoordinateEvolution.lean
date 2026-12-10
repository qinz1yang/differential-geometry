module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Ricci.Derivation.CoordinateRegularity

public section

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle
open DifferentialGeometry.Geometry.Coordinates
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem christoffel_hasDerivAt_of_solution
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) (x₀ : M) (t : D.RegularTime)
    {x : M} (hx : x ∈ coordinateFrameSet (I := I) x₀)
    (i j k : CoordinateIdx (𝕜 := ℝ) E) :
    HasDerivAt
      (fun s : ℝ => Connection.christoffelSymbolInFrame
        (S.connection s) (coordinateFrameAt (I := I) x₀)
        (coordinateFrameAt_isLocalFrame_one (I := I) x₀) x i j k)
      (-(∑ l : CoordinateIdx (𝕜 := ℝ) E,
        coordInv S x₀ t x k l *
          (nablaRicComp S (coordinateFrameAt (I := I) x₀) t x i j l +
            nablaRicComp S (coordinateFrameAt (I := I) x₀) t x j i l -
            nablaRicComp S (coordinateFrameAt (I := I) x₀) t x l i j))) t := by
  have h := coordGammaEvolution S hS x₀
    (coordMetricMix S hS x₀ (coordMetricDeriv S hS x₀)) t x hx i j k
  refine (h.hasDerivAt (D.regular_mem_nhds t.2)).congr_deriv ?_
  simp only [christoffelEvolutionRHSInFrame, christoffelVariationLoweredRHSInFrame,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro l _
  ring

end DifferentialGeometry.RicciFlow

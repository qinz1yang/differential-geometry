module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Connection.Christoffel

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

section Components

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
variable {u : Set M}

omit [DecidableEq Idx] in
omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] in
theorem christoffelEvolutionDiffInFrameOn
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S₁ S₂ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (gInv₁ gInv₂ : Real -> DifferentialGeometry.Geometry.Curvature.Riemann.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (nablaRic₁ nablaRic₂ : Real -> M -> Idx -> Idx -> Idx -> Real)
    (h₁ : ChristoffelEvolutionEquationInFrameOn
      (I := I) S₁ D gInv₁ frame hframe nablaRic₁)
    (h₂ : ChristoffelEvolutionEquationInFrameOn
      (I := I) S₂ D gInv₂ frame hframe nablaRic₂) :
    ∀ (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M), x ∈ u →
      ∀ i j k : Idx,
        HasDerivWithinAt
          (fun s : Real =>
            DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame
                (S₁.connection s) frame hframe x i j k -
              DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame
                (S₂.connection s) frame hframe x i j k)
          (christoffelEvolutionRHSInFrame (M := M) gInv₁ nablaRic₁ (t : Real) x i j k -
            christoffelEvolutionRHSInFrame (M := M) gInv₂ nablaRic₂ (t : Real) x i j k)
          D.carrier
          (t : Real) := by
  intro t x hx i j k
  exact (h₁ t x hx i j k).sub (h₂ t x hx i j k)

omit [Fintype Idx] [DecidableEq Idx] in
omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] in
theorem christoffelDiff_coeff
    (S₁ S₂ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (s : Real) (x : M) (i j k : Idx) :
    DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame
        (S₁.connection s) frame hframe x i j k -
      DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame
        (S₂.connection s) frame hframe x i j k =
    hframe.coeff k x
      ((S₁.connection s (frame j) x) (frame i x) -
        (S₂.connection s (frame j) x) (frame i x)) := by
  simp [DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame, map_sub]

end Components

end DifferentialGeometry.RicciFlow

end

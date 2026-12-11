module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Connection.Christoffel

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff Matrix

namespace DifferentialGeometry
namespace Geometry
namespace Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


variable (I) in
abbrev pointwiseBilin :=
  ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ

def IsPointwiseSymm (B : pointwiseBilin (M := M) I) : Prop :=
  ∀ x : M, ∀ v w : TangentSpace I x, B x v w = B x w v

def frobeniusSqFun (B : pointwiseBilin (M := M) I) (x : M) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    ∑ j : Fin (Module.finrank ℝ E),
      (B x (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x i)
        (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x j))^2

def traceFun (B : pointwiseBilin (M := M) I) (x : M) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    B x (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x i)
      (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x i)

def chartIteratedPartialDeriv
    (α : M) (f : M → ℝ) (i j : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (scalarOnE (I := I) α f)) y

def chartHessianTensor (g : SmoothRiemannianMetric I M)
    (α : M) (f : M → ℝ) (i j : Fin (Module.finrank ℝ E)) (x : M) : ℝ :=
  chartIteratedPartialDeriv (I := I) α f i j (extChartAt I α x) -
    ∑ k : Fin (Module.finrank ℝ E),
      Connection.ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k (extChartAt I α x) *
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α f) (extChartAt I α x)

def hessFun (g : SmoothRiemannianMetric I M) (f : M → ℝ) :
    pointwiseBilin (M := M) I :=
  fun x => LinearMap.mk₂ ℝ
    (fun v w =>
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v) i *
            ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w) j *
            chartHessianTensor (I := I) g x f i j x)
    (fun v₁ v₂ w => by
      classical
      have hrepr : (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr (v₁ + v₂) =
          (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v₁ +
            (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v₂ := map_add _ _ _
      rw [hrepr]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro j _
      simp only [Finsupp.coe_add, Pi.add_apply]
      ring)
    (fun c v w => by
      classical
      have hrepr : (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr (c • v) =
          c • (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v := map_smul _ _ _
      rw [hrepr]
      simp only [smul_eq_mul, Finsupp.coe_smul, Pi.smul_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      ring)
    (fun v w₁ w₂ => by
      classical
      have hrepr : (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr (w₁ + w₂) =
          (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w₁ +
            (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w₂ := map_add _ _ _
      rw [hrepr]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro j _
      simp only [Finsupp.coe_add, Pi.add_apply]
      ring)
    (fun c v w => by
      classical
      have hrepr : (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr (c • w) =
          c • (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w := map_smul _ _ _
      rw [hrepr]
      simp only [smul_eq_mul, Finsupp.coe_smul, Pi.smul_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      ring)

def chartHessFrobeniusSq (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) :
    ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
  ∑ j : Fin (Module.finrank ℝ E),
  ∑ k : Fin (Module.finrank ℝ E),
  ∑ l : Fin (Module.finrank ℝ E),
    chartInvGramMatrix (I := I) g x x i k *
      chartInvGramMatrix (I := I) g x x j l *
        chartHessianTensor (I := I) g x f i j x *
          chartHessianTensor (I := I) g x f k l x

def chartHessTrace (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
  ∑ j : Fin (Module.finrank ℝ E),
    chartInvGramMatrix (I := I) g x x i j *
      chartHessianTensor (I := I) g x f i j x

end Operator
end Geometry
end DifferentialGeometry

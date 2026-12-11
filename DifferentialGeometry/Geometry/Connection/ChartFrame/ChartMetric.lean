module

public import DifferentialGeometry.Analysis.Integration.Measure.Jacobian.Derivative
public import DifferentialGeometry.Analysis.Matrix.Entrywise
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram
public import DifferentialGeometry.Geometry.Operator.DirectionalDerivative
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Defs

public section


noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff Matrix

namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


omit [NeZero (Module.finrank ℝ E)] in
lemma g_inner_eq_chartGramMatrix_basis
    (g : SmoothRiemannianMetric I M) (α : M) (x : M)
    (i j : Fin (Module.finrank ℝ E)) :
    g.inner x
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x) =
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α x i j :=
  (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply (I := I) g α x i j).symm

omit [NeZero (Module.finrank ℝ E)] in
lemma chartBasisVecFiber_recompose
    (α : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (v : TangentSpace I x) :
    v = ∑ i : Fin (Module.finrank ℝ E),
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
          ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ x v)) i •
        DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x := by
  classical
  set T : Bundle.Trivialization E
      (π E (TangentSpace I : M → Type _)) :=
    trivializationAt E (TangentSpace I) α
  have hsymm_apply :
      T.symmL ℝ x (T.continuousLinearMapAt ℝ x v) = v :=
    T.symmL_continuousLinearMapAt (R := ℝ) hx v
  set vE : E := T.continuousLinearMapAt ℝ x v with hvE_def
  set b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E
  have hdecomp : vE = ∑ i, b.repr vE i • b i :=
    (Module.Basis.sum_repr b vE).symm
  have hsymm_sum := congrArg (T.symmL ℝ x) hdecomp
  rw [hsymm_apply] at hsymm_sum
  rw [map_sum] at hsymm_sum
  have hbasis : ∀ i, T.symmL ℝ x (b i) = DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x := by
    intro i; rfl
  rw [hsymm_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, hbasis i]

omit [NeZero (Module.finrank ℝ E)] in
theorem g_inner_eq_chart_sum
    (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (hxsrc : x ∈ (extChartAt I α).source)
    (v w : TangentSpace I x) :
    g.inner x v w =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
              ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ x v)) i *
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
              ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ x w)) j *
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j (extChartAt I α x) := by
  classical
  set T : Bundle.Trivialization E
      (π E (TangentSpace I : M → Type _)) :=
    trivializationAt E (TangentSpace I) α
  set b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E
  set vE : E := T.continuousLinearMapAt ℝ x v
  set wE : E := T.continuousLinearMapAt ℝ x w
  have hv : v = ∑ i, b.repr vE i • DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x :=
    chartBasisVecFiber_recompose (I := I) α hx v
  have hw : w = ∑ j, b.repr wE j • DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x :=
    chartBasisVecFiber_recompose (I := I) α hx w
  have hchart : ∀ i j : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j (extChartAt I α x) =
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α x i j := by
    intro i j
    unfold DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE
    rw [(extChartAt I α).left_inv hxsrc]
  rw [hv, hw]
  have hL :
      g.inner x (∑ i, b.repr vE i • DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x)
        = ∑ i, b.repr vE i •
            g.inner x (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) := by
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul]
  rw [hL]
  rw [sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_apply, smul_eq_mul]
  rw [map_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_smul, smul_eq_mul]
  rw [hchart i j, g_inner_eq_chartGramMatrix_basis (I := I) g α x i j]
  ring

end Connection
end Geometry
end DifferentialGeometry

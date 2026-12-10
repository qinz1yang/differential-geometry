module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.TimeJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.MixedCurvatureConvergence
public import DifferentialGeometry.Analysis.Calculus.TimeJet.PolynomialConvergence
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.MonoidAlgebra.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace

public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Compactness.Metric

open _root_.Bundle Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Analysis.Calculus.MapConvergence DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Coordinates.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

omit [BoundarylessManifold I M] in
theorem mixed_curvature_components_contDiffOn_on_Ioc {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a b t : ℝ} (hcarrier : D.carrier = Icc a b) (hregular : Ioo a b ⊆ D.regular)
    (ht : t ∈ Ioc a b) (p q : ℕ) (x₀ : M) {W : Set E}
    (hWt : W ⊆ (extChartAt I x₀).target)
    (slots : Fin (4 + p) → DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := ℝ) E) :
    ContDiffOn ℝ ∞ (fun y => Evolution.Curvature.mixedCurvatureTensor S D p q t ((extChartAt I x₀).symm y)
      (fun j => chartBasisVecFiber (I := I) x₀ (slots j) ((extChartAt I x₀).symm y))) W := by
  obtain ⟨A, hA⟩ := Evolution.Curvature.exists_curvature_polynomial_field S (p + 2 * q) (4 + p) t
    (Evolution.Curvature.mixedJetPolynomial (Module.finrank ℝ E) p q) (fun x => Evolution.Curvature.mixedCurvatureTensor S D p q t x)
    (fun x basis slots => (Evolution.Curvature.mixed_curvature_polynomial_on_Ioc S hS hcarrier hregular ht p q x basis).2 slots)
  apply (Tensor.tensor_field_chart_components_contDiffOn A x₀ hWt slots).congr
  intro y _hy
  rw [hA]

omit [BoundarylessManifold I M] in
theorem mixed_curvature_components_mapCInf_of_gram_on_closed_interval {D D₀ : Analysis.TimeInterval.RealTimeInterval}
    (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : ∀ n, IsSolutionOn (S n) D)
    (S₀ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS₀ : IsSolutionOn S₀ D₀)
    {a b a₀ b₀ : ℝ} (hcarrier : D.carrier = Icc a b) (hregular : Ioo a b ⊆ D.regular)
    (hcarrier₀ : D₀.carrier = Icc a₀ b₀) (hregular₀ : Ioo a₀ b₀ ⊆ D₀.regular)
    (τ : ℕ → ℝ) (hτ : ∀ n, τ n ∈ Ioc a b) (t₀ : ℝ) (ht₀ : t₀ ∈ Ioc a₀ b₀) (x₀ : M)
    {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I x₀).target)
    (hgram : ∀ i j : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := ℝ) E, MapCInfConvergenceOnCompacts W
      (fun n => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) ((S n).metric (τ n)) x₀ i j)
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S₀.metric t₀) x₀ i j)) (p q : ℕ)
    (slots : Fin (4 + p) → DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := ℝ) E) :
    MapCInfConvergenceOnCompacts W
      (fun n y => Evolution.Curvature.mixedCurvatureTensor (S n) D p q (τ n) ((extChartAt I x₀).symm y)
        (fun j => chartBasisVecFiber (I := I) x₀ (slots j) ((extChartAt I x₀).symm y)))
      (fun y => Evolution.Curvature.mixedCurvatureTensor S₀ D₀ p q t₀ ((extChartAt I x₀).symm y)
        (fun j => chartBasisVecFiber (I := I) x₀ (slots j) ((extChartAt I x₀).symm y))) := by
  classical
  let P := Evolution.Curvature.mixedJetPolynomial (Module.finrank ℝ E) p
  have hpoly := Evolution.Curvature.curvature_jet_polynomial_mapCInf_of_gram S S₀ τ t₀ x₀ hW hWt hgram
    (p + 2 * q) (P q slots)
  have hcomp {D' : Analysis.TimeInterval.RealTimeInterval} (T : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
      (hT : IsSolutionOn T D') {a c s : ℝ}
      (hcar : D'.carrier = Icc a c) (hreg : Ioo a c ⊆ D'.regular) (hs : s ∈ Ioc a c)
      (y : E) (hy : y ∈ W) :
      Evolution.Curvature.mixedCurvatureTensor T D' p q s ((extChartAt I x₀).symm y)
        (fun j => chartBasisVecFiber (I := I) x₀ (slots j) ((extChartAt I x₀).symm y)) =
      MvPolynomial.eval (Evolution.Curvature.chartCurvatureJetPolynomialValues T (p + 2 * q) s x₀ y) (P q slots) := by
    have hb : (extChartAt I x₀).symm y ∈
        (trivializationAt E (TangentSpace I) x₀).baseSet := by
      rw [trivializationAt_baseSet_eq_chartAt_source]
      have hh := (extChartAt I x₀).map_target (hWt hy)
      rwa [extChartAt_source_eq_chartAt_source (I := I)] at hh
    have hh := (Evolution.Curvature.mixed_curvature_polynomial_on_Ioc T hT hcar hreg hs p q
      ((extChartAt I x₀).symm y) (chartBasisFamily (I := I) x₀ hb)).2 slots
    rw [Evolution.Curvature.curvatureJetPolynomialValues_eq_chart T (p + 2 * q) s x₀ hb] at hh
    simpa only [DifferentialGeometry.Geometry.TensorField.Coordinates.component0S_apply, chartBasisFamily_apply] using hh
  exact hpoly.congr hW
    (fun n y hy => hcomp (S n) (hS n) hcarrier hregular (hτ n) y hy)
    (fun y hy => hcomp S₀ hS₀ hcarrier₀ hregular₀ ht₀ y hy)

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem ordinary_metric_time_jet_components_contDiffOn {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {b t : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b) (ht : t ≤ b)
    (q : ℕ) (x₀ : M) {W : Set E} (hWt : W ⊆ (extChartAt I x₀).target)
    (slots : Fin 2 → DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := ℝ) E) :
    ContDiffOn ℝ ∞ (fun y =>
      (iteratedDerivWithin q
        (fun s => metricTensorField (S.metric s) ((extChartAt I x₀).symm y)) (Iic b) t)
        (fun j => chartBasisVecFiber (I := I) x₀ (slots j) ((extChartAt I x₀).symm y))) W := by
  obtain ⟨B, _hB₀, hB⟩ := Evolution.Metric.exists_ancient_ordinary_metric_time_jets S hS hcarrier hregular
  apply (Tensor.tensor_field_chart_components_contDiffOn (B q t) x₀ hWt slots).congr
  intro y _hy
  rw [(hB q t ht ((extChartAt I x₀).symm y)).1]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [BoundarylessManifold I M] in
private theorem ordinary_metric_time_jet_components_mapCInf_of_jets {D D₀ : Analysis.TimeInterval.RealTimeInterval}
    (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (S₀ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (J J₀ : Set ℝ) (τ : ℕ → ℝ) (t₀ : ℝ) (x₀ : M)
    {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I x₀).target)
    (hgram : ∀ i j : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := ℝ) E, MapCInfConvergenceOnCompacts W
      (fun n => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) ((S n).metric (τ n)) x₀ i j)
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S₀.metric t₀) x₀ i j))
    (hformula : ∀ n q (x : M) (basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
      (slots : Fin 2 → Fin (Module.finrank ℝ E)),
      DifferentialGeometry.Geometry.TensorField.Coordinates.component0S (I := I) basis
        (iteratedDerivWithin (q + 1) (fun s => metricTensorField ((S n).metric s) x) J (τ n)) slots =
      MvPolynomial.eval (Evolution.Curvature.curvatureTimePolynomialValues (S n).metric
        (fun r s => Evolution.Curvature.mixedCurvatureTensor (S n) D 0 r s x) basis (τ n))
        (Evolution.Metric.ordinaryMetricJetPolynomial q slots))
    (hformula₀ : ∀ q (x : M) (basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
      (slots : Fin 2 → Fin (Module.finrank ℝ E)),
      DifferentialGeometry.Geometry.TensorField.Coordinates.component0S (I := I) basis
        (iteratedDerivWithin (q + 1) (fun s => metricTensorField (S₀.metric s) x) J₀ t₀) slots =
      MvPolynomial.eval (Evolution.Curvature.curvatureTimePolynomialValues S₀.metric
        (fun r s => Evolution.Curvature.mixedCurvatureTensor S₀ D₀ 0 r s x) basis t₀)
        (Evolution.Metric.ordinaryMetricJetPolynomial q slots))
    (hcurv : ∀ r (slots : Fin 4 → DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := ℝ) E), MapCInfConvergenceOnCompacts W
      (fun n y => Evolution.Curvature.mixedCurvatureTensor (S n) D 0 r (τ n) ((extChartAt I x₀).symm y)
        (fun j => chartBasisVecFiber (I := I) x₀ (slots j) ((extChartAt I x₀).symm y)))
      (fun y => Evolution.Curvature.mixedCurvatureTensor S₀ D₀ 0 r t₀ ((extChartAt I x₀).symm y)
        (fun j => chartBasisVecFiber (I := I) x₀ (slots j) ((extChartAt I x₀).symm y))))
    (hcurvc : ∀ n r (slots : Fin 4 → DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := ℝ) E),
      ContDiffOn ℝ ∞ (fun y => Evolution.Curvature.mixedCurvatureTensor (S n) D 0 r (τ n) ((extChartAt I x₀).symm y)
        (fun j => chartBasisVecFiber (I := I) x₀ (slots j) ((extChartAt I x₀).symm y))) W)
    (hcurvc₀ : ∀ r (slots : Fin 4 → DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := ℝ) E),
      ContDiffOn ℝ ∞ (fun y => Evolution.Curvature.mixedCurvatureTensor S₀ D₀ 0 r t₀ ((extChartAt I x₀).symm y)
        (fun j => chartBasisVecFiber (I := I) x₀ (slots j) ((extChartAt I x₀).symm y))) W)
    (q : ℕ) (slots : Fin 2 → DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := ℝ) E) :
    MapCInfConvergenceOnCompacts W
      (fun n y =>
        (iteratedDerivWithin q
          (fun s => metricTensorField ((S n).metric s) ((extChartAt I x₀).symm y)) J (τ n))
          (fun j => chartBasisVecFiber (I := I) x₀ (slots j) ((extChartAt I x₀).symm y)))
      (fun y =>
        (iteratedDerivWithin q
          (fun s => metricTensorField (S₀.metric s) ((extChartAt I x₀).symm y)) J₀ t₀)
          (fun j => chartBasisVecFiber (I := I) x₀ (slots j) ((extChartAt I x₀).symm y))) := by
  cases q with
  | zero =>
    apply (hgram (slots 0) (slots 1)).congr hW
    · intro n y _hy
      simp only [iteratedDerivWithin_zero, metricTensorField_apply,
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply]
    · intro y _hy
      simp only [iteratedDerivWithin_zero, metricTensorField_apply,
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply]
  | succ q =>
    let v (D' : Analysis.TimeInterval.RealTimeInterval) (T : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (s : ℝ) (y : E) :
        CurvatureTimePolynomialVariable (Module.finrank ℝ E) → ℝ
      | Sum.inl ij => chartInvGramOnE (I := I) (T.metric s) x₀ ij.1 ij.2 y
      | Sum.inr rs => Evolution.Curvature.mixedCurvatureTensor T D' 0 rs.1 s ((extChartAt I x₀).symm y)
          (fun j => chartBasisVecFiber (I := I) x₀ (rs.2 j) ((extChartAt I x₀).symm y))
    have hv (z : CurvatureTimePolynomialVariable (Module.finrank ℝ E)) :
        MapCInfConvergenceOnCompacts W (fun n y => v D (S n) (τ n) y z) (fun y => v D₀ S₀ t₀ y z) := by
      cases z with
      | inl ij =>
        exact DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.mapCInfConvergence_chartInvGram_of_gram (fun n => (S n).metric (τ n))
          (S₀.metric t₀) x₀ hW hWt hgram ij.1 ij.2
      | inr rs => exact hcurv rs.1 rs.2
    have hvc (n : ℕ) (z : CurvatureTimePolynomialVariable (Module.finrank ℝ E)) :
        ContDiffOn ℝ ∞ (fun y => v D (S n) (τ n) y z) W := by
      cases z with
      | inl ij => exact (chartInvGramOnE_contDiffOn (I := I) ((S n).metric (τ n)) x₀ ij.1 ij.2).mono hWt
      | inr rs => exact hcurvc n rs.1 rs.2
    have hvc₀ (z : CurvatureTimePolynomialVariable (Module.finrank ℝ E)) :
        ContDiffOn ℝ ∞ (fun y => v D₀ S₀ t₀ y z) W := by
      cases z with
      | inl ij => exact (chartInvGramOnE_contDiffOn (I := I) (S₀.metric t₀) x₀ ij.1 ij.2).mono hWt
      | inr rs => exact hcurvc₀ rs.1 rs.2
    have hpoly := DifferentialGeometry.Analysis.Calculus.TimeJet.mapCInfConvergence_polynomial_eval
      hW hv hvc hvc₀ (Evolution.Metric.ordinaryMetricJetPolynomial q slots)
    have hcomp {D' : Analysis.TimeInterval.RealTimeInterval} (T : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
        (J' : Set ℝ) (s : ℝ)
        (hformulaT : ∀ (x : M) (basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)),
          DifferentialGeometry.Geometry.TensorField.Coordinates.component0S (I := I) basis
            (iteratedDerivWithin (q + 1) (fun u => metricTensorField (T.metric u) x) J' s) slots =
          MvPolynomial.eval (Evolution.Curvature.curvatureTimePolynomialValues T.metric
            (fun r u => Evolution.Curvature.mixedCurvatureTensor T D' 0 r u x) basis s) (Evolution.Metric.ordinaryMetricJetPolynomial q slots))
        (y : E) (hy : y ∈ W) :
        (iteratedDerivWithin (q + 1)
          (fun s => metricTensorField (T.metric s) ((extChartAt I x₀).symm y)) J' s)
          (fun j => chartBasisVecFiber (I := I) x₀ (slots j) ((extChartAt I x₀).symm y)) =
        MvPolynomial.eval (v D' T s y) (Evolution.Metric.ordinaryMetricJetPolynomial q slots) := by
      have hb : (extChartAt I x₀).symm y ∈
          (trivializationAt E (TangentSpace I) x₀).baseSet := by
        rw [trivializationAt_baseSet_eq_chartAt_source]
        have hh := (extChartAt I x₀).map_target (hWt hy)
        rwa [extChartAt_source_eq_chartAt_source (I := I)] at hh
      have hh := hformulaT ((extChartAt I x₀).symm y) (chartBasisFamily (I := I) x₀ hb)
      have hvalues : Evolution.Curvature.curvatureTimePolynomialValues T.metric
          (fun r s => Evolution.Curvature.mixedCurvatureTensor T D' 0 r s ((extChartAt I x₀).symm y))
          (chartBasisFamily (I := I) x₀ hb) s = v D' T s y := by
        funext z
        cases z with
        | inl ij =>
          have heq := congrFun (Evolution.Curvature.curvatureJetPolynomialValues_eq_chart T 0 s x₀ hb) (Sum.inl ij)
          simpa only [Evolution.Curvature.curvatureTimePolynomialValues, Evolution.Curvature.curvatureJetPolynomialValues,
            Evolution.Curvature.chartCurvatureJetPolynomialValues, v] using heq
        | inr rs =>
          simp only [Evolution.Curvature.curvatureTimePolynomialValues, DifferentialGeometry.Geometry.TensorField.Coordinates.component0S_apply, chartBasisFamily_apply, v]
      rw [hvalues] at hh
      simpa only [DifferentialGeometry.Geometry.TensorField.Coordinates.component0S_apply, chartBasisFamily_apply] using hh
    exact hpoly.congr hW
      (fun n y hy => hcomp (S n) J (τ n) (fun x basis => hformula n q x basis slots) y hy)
      (fun y hy => hcomp S₀ J₀ t₀ (fun x basis => hformula₀ q x basis slots) y hy)

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem ordinary_metric_time_jet_components_mapCInf_of_gram {D D₀ : Analysis.TimeInterval.RealTimeInterval}
    (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : ∀ n, IsSolutionOn (S n) D)
    (S₀ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS₀ : IsSolutionOn S₀ D₀)
    {b b₀ : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (hcarrier₀ : D₀.carrier = Iic b₀) (hregular₀ : D₀.regular = Iio b₀)
    (τ : ℕ → ℝ) (hτ : ∀ n, τ n ≤ b) (t₀ : ℝ) (ht₀ : t₀ ≤ b₀) (x₀ : M)
    {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I x₀).target)
    (hgram : ∀ i j : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := ℝ) E, MapCInfConvergenceOnCompacts W
      (fun n => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) ((S n).metric (τ n)) x₀ i j)
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S₀.metric t₀) x₀ i j)) (q : ℕ)
    (slots : Fin 2 → DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := ℝ) E) :
    MapCInfConvergenceOnCompacts W
      (fun n y =>
        (iteratedDerivWithin q
          (fun s => metricTensorField ((S n).metric s) ((extChartAt I x₀).symm y)) (Iic b) (τ n))
          (fun j => chartBasisVecFiber (I := I) x₀ (slots j) ((extChartAt I x₀).symm y)))
      (fun y =>
        (iteratedDerivWithin q
          (fun s => metricTensorField (S₀.metric s) ((extChartAt I x₀).symm y)) (Iic b₀) t₀)
          (fun j => chartBasisVecFiber (I := I) x₀ (slots j) ((extChartAt I x₀).symm y))) := by
  apply ordinary_metric_time_jet_components_mapCInf_of_jets S S₀ (Iic b) (Iic b₀) τ t₀ x₀ hW hWt hgram
  · intro n q x basis slots
    exact Evolution.Metric.ordinary_metric_time_jet_component_eq_polynomial (S n) (hS n) hcarrier hregular (hτ n)
      x basis q slots
  · intro q x basis slots
    exact Evolution.Metric.ordinary_metric_time_jet_component_eq_polynomial S₀ hS₀ hcarrier₀ hregular₀ ht₀ x basis q slots
  · intro r slots
    exact Evolution.Curvature.mixed_curvature_components_mapCInf_of_gram S hS S₀ hS₀
      hcarrier hregular hcarrier₀ hregular₀ τ hτ t₀ ht₀ x₀ hW hWt hgram 0 r slots
  · intro n r slots
    exact Evolution.Curvature.mixed_curvature_components_contDiffOn (S n) (hS n) hcarrier hregular (hτ n) 0 r x₀ hWt slots
  · intro r slots
    exact Evolution.Curvature.mixed_curvature_components_contDiffOn S₀ hS₀ hcarrier₀ hregular₀ ht₀ 0 r x₀ hWt slots

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem ordinary_metric_time_jet_components_contDiffOn_of_closed_interval {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a c b t : ℝ} (hac : a < c) (hcb : c < b)
    (hcarrier : D.carrier = Icc a b) (hregular : Ioo a b ⊆ D.regular) (ht : t ∈ Icc c b)
    (q : ℕ) (x₀ : M) {W : Set E} (hWt : W ⊆ (extChartAt I x₀).target)
    (slots : Fin 2 → DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := ℝ) E) :
    ContDiffOn ℝ ∞ (fun y =>
      (iteratedDerivWithin q
        (fun s => metricTensorField (S.metric s) ((extChartAt I x₀).symm y)) (Icc c b) t)
        (fun j => chartBasisVecFiber (I := I) x₀ (slots j) ((extChartAt I x₀).symm y))) W := by
  obtain ⟨B, _hB₀, hB⟩ := Evolution.Metric.exists_ordinary_metric_time_jets_on_closed_interval S hS hac hcb hcarrier hregular
  apply (Tensor.tensor_field_chart_components_contDiffOn (B q t) x₀ hWt slots).congr
  intro y _hy
  rw [(hB q t ht ((extChartAt I x₀).symm y)).1]

omit [BoundarylessManifold I M] in
theorem ordinary_metric_time_jet_components_mapCInf_of_gram_on_closed_interval {D D₀ : Analysis.TimeInterval.RealTimeInterval}
    (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : ∀ n, IsSolutionOn (S n) D)
    (S₀ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS₀ : IsSolutionOn S₀ D₀)
    {a c b a₀ c₀ b₀ : ℝ} (hac : a < c) (hcb : c < b) (hac₀ : a₀ < c₀) (hcb₀ : c₀ < b₀)
    (hcarrier : D.carrier = Icc a b) (hregular : Ioo a b ⊆ D.regular)
    (hcarrier₀ : D₀.carrier = Icc a₀ b₀) (hregular₀ : Ioo a₀ b₀ ⊆ D₀.regular)
    (τ : ℕ → ℝ) (hτ : ∀ n, τ n ∈ Icc c b) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc c₀ b₀) (x₀ : M)
    {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I x₀).target)
    (hgram : ∀ i j : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := ℝ) E, MapCInfConvergenceOnCompacts W
      (fun n => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) ((S n).metric (τ n)) x₀ i j)
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S₀.metric t₀) x₀ i j)) (q : ℕ)
    (slots : Fin 2 → DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := ℝ) E) :
    MapCInfConvergenceOnCompacts W
      (fun n y =>
        (iteratedDerivWithin q
          (fun s => metricTensorField ((S n).metric s) ((extChartAt I x₀).symm y)) (Icc c b) (τ n))
          (fun j => chartBasisVecFiber (I := I) x₀ (slots j) ((extChartAt I x₀).symm y)))
      (fun y =>
        (iteratedDerivWithin q
          (fun s => metricTensorField (S₀.metric s) ((extChartAt I x₀).symm y)) (Icc c₀ b₀) t₀)
          (fun j => chartBasisVecFiber (I := I) x₀ (slots j) ((extChartAt I x₀).symm y))) := by
  apply ordinary_metric_time_jet_components_mapCInf_of_jets S S₀ (Icc c b) (Icc c₀ b₀) τ t₀ x₀ hW hWt hgram
  · intro n q x basis slots
    exact Evolution.Metric.ordinary_metric_time_jet_component_eq_polynomial_on_closed_interval
      (S n) (hS n) hac hcb hcarrier hregular (hτ n) x basis q slots
  · intro q x basis slots
    exact Evolution.Metric.ordinary_metric_time_jet_component_eq_polynomial_on_closed_interval
      S₀ hS₀ hac₀ hcb₀ hcarrier₀ hregular₀ ht₀ x basis q slots
  · intro r slots
    exact mixed_curvature_components_mapCInf_of_gram_on_closed_interval S hS S₀ hS₀
      hcarrier hregular hcarrier₀ hregular₀ τ
      (fun n => ⟨hac.trans_le (hτ n).1, (hτ n).2⟩) t₀ ⟨hac₀.trans_le ht₀.1, ht₀.2⟩
      x₀ hW hWt hgram 0 r slots
  · intro n r slots
    exact mixed_curvature_components_contDiffOn_on_Ioc (S n) (hS n) hcarrier hregular
      ⟨hac.trans_le (hτ n).1, (hτ n).2⟩ 0 r x₀ hWt slots
  · intro r slots
    exact mixed_curvature_components_contDiffOn_on_Ioc S₀ hS₀ hcarrier₀ hregular₀
      ⟨hac₀.trans_le ht₀.1, ht₀.2⟩ 0 r x₀ hWt slots

end DifferentialGeometry.RicciFlow.Compactness.Metric

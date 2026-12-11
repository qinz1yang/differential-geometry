module

public import DifferentialGeometry.Analysis.Calculus.TimeJet.Evolution
public import DifferentialGeometry.Analysis.Matrix.NonsingularInverse
public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.CoefficientSectional
public import DifferentialGeometry.Geometry.Curvature.Riemann.FiniteMetric
public import DifferentialGeometry.Geometry.Metric.Scaling.RescaleGeometry

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter Metric Manifold MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Curvature.Riemann

section JetScaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

theorem matrixOf_inv_smul_jet {c : ℝ} (hc : c ≠ 0) (p : Coordinates.MetricJet.MatJet E n) :
    (Matrix.of (c • p.1))⁻¹ = c⁻¹ • (Matrix.of p.1)⁻¹ :=
  Analysis.inv_smul_matrix_of_ne_zero hc (Matrix.of p.1)

theorem jetChristoffel_smul (b : Fin n → E) {c : ℝ} (hc : c ≠ 0) (p : Coordinates.MetricJet.MatJet E n)
    (i j k : Fin n) : Coordinates.MetricJet.jetChristoffel b (c • p) i j k = Coordinates.MetricJet.jetChristoffel b p i j k := by
  simp only [Coordinates.MetricJet.jetChristoffel, matrixOf_inv_smul_jet hc, Matrix.smul_apply, Prod.smul_snd,
    Prod.smul_fst, smul_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp

theorem jetChristoffelDeriv_smul (b : Fin n → E) {c : ℝ} (hc : c ≠ 0) (p : Coordinates.MetricJet.MatJet E n)
    (m i j k : Fin n) : Coordinates.MetricJet.jetChristoffelDeriv b (c • p) m i j k = Coordinates.MetricJet.jetChristoffelDeriv b p m i j k := by
  have hS : ∀ l : Fin n, (∑ a : Fin n, ∑ d : Fin n,
      c⁻¹ * (Matrix.of p.1)⁻¹ k a * (c⁻¹ * (Matrix.of p.1)⁻¹ d l) * (c * (p.2.1 (b m)) a d)) =
      c⁻¹ * ∑ a : Fin n, ∑ d : Fin n,
        (Matrix.of p.1)⁻¹ k a * (Matrix.of p.1)⁻¹ d l * (p.2.1 (b m)) a d := by
    intro l
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    field_simp
  simp only [Coordinates.MetricJet.jetChristoffelDeriv, matrixOf_inv_smul_jet hc, Matrix.smul_apply, Prod.smul_snd,
    Prod.smul_fst, smul_apply, Pi.smul_apply, smul_eq_mul, hS]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp

theorem jetRiemann_smul (b : Fin n → E) {c : ℝ} (hc : c ≠ 0) (p : Coordinates.MetricJet.MatJet E n)
    (i j k l : Fin n) : Coordinates.MetricJet.jetRiemann b (c • p) i j k l = Coordinates.MetricJet.jetRiemann b p i j k l := by
  simp only [Coordinates.MetricJet.jetRiemann, jetChristoffel_smul b hc, jetChristoffelDeriv_smul b hc]

end JetScaling

section CoefficientScaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem jetRm04_smul [FiniteDimensional ℝ E] {c : ℝ} (hc : c ≠ 0) (p : Coordinates.MetricJet.MatJet E (Module.finrank ℝ E)) (X Y Z W : E) :
    DifferentialGeometry.Geometry.Metric.Convergence.Curvature.jetRm04 (c • p) X Y Z W = c * DifferentialGeometry.Geometry.Metric.Convergence.Curvature.jetRm04 p X Y Z W := by
  simp only [DifferentialGeometry.Geometry.Metric.Convergence.Curvature.jetRm04, jetRiemann_smul _ hc, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  refine Finset.sum_congr rfl fun l' _ => ?_
  ring

theorem jet2_const_smul {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] (g : E → F')
    (c : ℝ) (w : E) : Analysis.jet2 (fun y => c • g y) w = c • Analysis.jet2 g w := by
  have h1 : fderiv ℝ (fun y => c • g y) = c • fderiv ℝ g := fderiv_const_smul_field c
  have h2 : fderiv ℝ (fun y => c • fderiv ℝ g y) = c • fderiv ℝ (fun y => fderiv ℝ g y) :=
    fderiv_const_smul_field (f := fun y => fderiv ℝ g y) c
  simp only [Analysis.jet2, h1, Pi.smul_apply, h2, Prod.smul_mk]

theorem coefficientRm04_const_smul [FiniteDimensional ℝ E] (b : E → E →L[ℝ] E →L[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0)
    (w X Y Z W : E) :
    DifferentialGeometry.Geometry.Metric.Convergence.Curvature.coefficientRm04 (fun y => c • b y) w X Y Z W = c * DifferentialGeometry.Geometry.Metric.Convergence.Curvature.coefficientRm04 b w X Y Z W := by
  have hG : DifferentialGeometry.Geometry.Metric.Convergence.Curvature.coefficientGram (fun y => c • b y) = fun y => c • DifferentialGeometry.Geometry.Metric.Convergence.Curvature.coefficientGram b y :=
    funext fun y => map_smul (DifferentialGeometry.Geometry.Metric.Convergence.Curvature.coefficientGramCLM E) c (b y)
  unfold DifferentialGeometry.Geometry.Metric.Convergence.Curvature.coefficientRm04
  rw [hG, jet2_const_smul, jetRm04_smul hc]

theorem coefficientSectional_const_smul [FiniteDimensional ℝ E] (b : E → E →L[ℝ] E →L[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0)
    (x v u : E) :
    Coordinates.MetricJet.coefficientSectional (fun y => c • b y) x v u = c⁻¹ * Coordinates.MetricJet.coefficientSectional b x v u := by
  rw [Coordinates.MetricJet.coefficientSectional_def, Coordinates.MetricJet.coefficientSectional_def, coefficientRm04_const_smul b hc]
  simp only [smul_apply, smul_eq_mul]
  rw [show c * (b x v v) * (c * (b x u u)) - (c * (b x v u)) ^ 2 =
      c ^ 2 * (b x v v * b x u u - (b x v u) ^ 2) by ring, mul_div_mul_comm,
    show c / c ^ 2 = c⁻¹ by field_simp]

end CoefficientScaling

end DifferentialGeometry.Geometry.Curvature.Riemann

namespace Bundle.ContMDiffRiemannianMetric

open Bundle.ContMDiffRiemannianMetric (pullbackCoefficients)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem sectionalCurvature_finiteScaleMetric {n : ℕ∞ω} (c : ℝ) (hc : 0 < c)
    (G : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (p : M)
    (v w : TangentSpace I p) :
    (DifferentialGeometry.finiteScaleMetric c hc G).sectionalCurvature p v w =
      c⁻¹ * G.sectionalCurvature p v w := by
  have hcoef : pullbackCoefficients (DifferentialGeometry.finiteScaleMetric c hc G)
      (extChartAt I p).symm = fun x => c • pullbackCoefficients G (extChartAt I p).symm x := by
    funext x
    rfl
  unfold sectionalCurvature
  rw [hcoef]
  exact DifferentialGeometry.Geometry.Curvature.Riemann.coefficientSectional_const_smul _ hc.ne' _ _ _

end Bundle.ContMDiffRiemannianMetric

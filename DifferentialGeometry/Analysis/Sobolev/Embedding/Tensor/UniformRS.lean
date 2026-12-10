module

public import DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.Uniform
public import DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.GridProductBound

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.LoweringJetTower
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.ReverseSecondDerivative
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq)

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor


open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def morreySobolevConstant (gBase : SmoothRiemannianMetric I M) (Λ : ℝ) (r s : ℕ) : ℝ :=
  let L₁ := max (revJetOneC (E := E) Λ) Λ
  let L₂ := revJetTwoC (E := E) Λ
  morreyUniformConst Λ
    (baseMorreyConst (I := I) (M := M) gBase 0 (r + s))
    (kjetConst (Module.finrank ℝ E) Λ L₁ L₂ (r + s))
    (Module.finrank ℝ E) (r + s)

omit [BoundarylessManifold I M] in
lemma morreySobolevConstant_nonneg (gBase : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ) (r s : ℕ) :
    0 ≤ morreySobolevConstant (I := I) (M := M) gBase Λ r s := by
  have hΛ0 : (0 : ℝ) ≤ Λ := le_trans zero_le_one hΛ
  have hL₁ : 0 ≤ max (revJetOneC (E := E) Λ) Λ :=
    hΛ0.trans (le_max_right _ _)
  have hL₂ : 0 ≤ revJetTwoC (E := E) Λ := by
    dsimp [revJetTwoC]
    exact le_max_left _ _
  unfold morreySobolevConstant
  exact morreyUniformConst_nonneg hΛ0
    (baseMorreyConst_nonneg (I := I) (M := M) gBase 0 (r + s))
    (kjetConst_nonneg hΛ0 hL₁ hL₂ (Module.finrank ℝ E) (r + s))
    (Module.finrank ℝ E) (r + s)

theorem morreyRS_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (r s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        Bounds.MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        Bounds.MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g gBase Λ →
        Bounds.MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g gBase Λ →
        ∀ (S : SmoothCcTensor g r s) (x : M),
          riemannianFiberNormSq (I := I) (M := M) g r s x
              (S.toSection x) ≤
            C ^ 2 * ∑ j ∈ Finset.range 3,
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j S‖ ^ 2 := by
  refine ⟨morreySobolevConstant (I := I) (M := M) gBase Λ r s,
    morreySobolevConstant_nonneg (I := I) (M := M) gBase hΛ r s, ?_⟩
  intro g hEq hjet1 hjet2 S x
  let L₁ := max (revJetOneC (E := E) Λ) Λ
  let L₂ := revJetTwoC (E := E) Λ
  obtain ⟨hL₁, hL₂, hfwd1, hrev1, hrev2⟩ :=
    reverseJetPack (I := I) gBase g hEq hjet1 hjet2
  have hwin : Module.finrank ℝ E / 2 + 2 = 3 := by omega
  have hcov := fibreMorrey_uniform_class (I := I) gBase g
    (Λ' := L₁) (Λ'' := L₂) hEq hfwd1 hrev1 hrev2 hL₁ hL₂ hwin
    (r + s) (lowerCc (I := I) (M := M) g r s S) x
  have hcov3 :
      riemannianFiberNormSq (I := I) (M := M) g 0 (r + s) x
          ((lowerCc (I := I) (M := M) g r s S).toSection x) ≤
        morreySobolevConstant (I := I) (M := M) gBase Λ r s ^ 2 *
          ∑ j ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 (r + s) j
              (lowerCc (I := I) (M := M) g r s S)‖ ^ 2 := by
    simpa only [morreySobolevConstant, L₁, L₂, hwin] using hcov
  calc
    riemannianFiberNormSq (I := I) (M := M) g r s x (S.toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g 0 (r + s) x
          ((lowerCc (I := I) (M := M) g r s S).toSection x) :=
      (lowerCc_riemannianFiberNormSq (I := I) (M := M) g r s S x).symm
    _ ≤ morreySobolevConstant (I := I) (M := M) gBase Λ r s ^ 2 *
        ∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 (r + s) j
            (lowerCc (I := I) (M := M) g r s S)‖ ^ 2 := hcov3
    _ = morreySobolevConstant (I := I) (M := M) gBase Λ r s ^ 2 *
        ∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j S‖ ^ 2 := by
      apply congrArg (fun z : ℝ => morreySobolevConstant (I := I) (M := M) gBase Λ r s ^ 2 * z)
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj2 : j ≤ 2 := by
        have hj3 := Finset.mem_range.mp hj
        omega
      rw [lowerCc_jet_norm (I := I) (M := M) g r s j S hj2]

private lemma grid_two_mul_le
    {Cg C CS CT A B JS JT : ℝ}
    (hC : 0 ≤ C) (hcap : Cg ≤ C)
    (hJS0 : 0 ≤ JS) (hJT0 : 0 ≤ JT)
    (hJS : JS ≤ A ^ 2) (hJT : JT ≤ B ^ 2) :
    Cg * ((CT * B) ^ 2 * JS + (CS * A) ^ 2 * JT) ≤
      C * (CT ^ 2 + CS ^ 2) * A ^ 2 * B ^ 2 := by
  have hinner0 : 0 ≤ (CT * B) ^ 2 * JS + (CS * A) ^ 2 * JT :=
    add_nonneg (mul_nonneg (sq_nonneg _) hJS0) (mul_nonneg (sq_nonneg _) hJT0)
  calc
    Cg * ((CT * B) ^ 2 * JS + (CS * A) ^ 2 * JT)
        ≤ C * ((CT * B) ^ 2 * JS + (CS * A) ^ 2 * JT) :=
      mul_le_mul_of_nonneg_right hcap hinner0
    _ ≤ C * ((CT * B) ^ 2 * A ^ 2 + (CS * A) ^ 2 * B ^ 2) :=
      mul_le_mul_of_nonneg_left
        (add_le_add
          (mul_le_mul_of_nonneg_left hJS (sq_nonneg _))
          (mul_le_mul_of_nonneg_left hJT (sq_nonneg _))) hC
    _ = C * (CT ^ 2 + CS ^ 2) * A ^ 2 * B ^ 2 := by ring

theorem grid_rs_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (r₁ r₂ s₁ s₂ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        Bounds.MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        Bounds.MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g gBase Λ →
        Bounds.MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g gBase Λ →
        ∀ (S : SmoothCcTensor g r₁ s₁) (T : SmoothCcTensor g r₂ s₂)
          (A B : ℝ), 0 ≤ A → 0 ≤ B →
          (∑ j ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r₁ s₁ j S‖ ^ 2) ≤ A ^ 2 →
          (∑ j ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r₂ s₂ j T‖ ^ 2) ≤ B ^ 2 →
          MeasureTheory.Integrable
              (fun x => ∑ i ∈ Finset.range 3,
                riemannianFiberNormSq (I := I) (M := M) g r₁ (s₁ + i) x
                    ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r₁ s₁ i S).toSection x) *
                  ∑ l ∈ Finset.range (3 - i),
                    riemannianFiberNormSq (I := I) (M := M) g r₂ (s₂ + l) x
                      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r₂ s₂ l T).toSection x))
              (riemannianVolumeMeasure (I := I) (M := M) g) ∧
            (∫ x, (∑ i ∈ Finset.range 3,
                riemannianFiberNormSq (I := I) (M := M) g r₁ (s₁ + i) x
                    ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r₁ s₁ i S).toSection x) *
                  ∑ l ∈ Finset.range (3 - i),
                    riemannianFiberNormSq (I := I) (M := M) g r₂ (s₂ + l) x
                      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r₂ s₂ l T).toSection x))
                ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
              C * A ^ 2 * B ^ 2 := by
  obtain ⟨CS, hCS, hMorS⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.morreyRS_uniform (I := I) (M := M) hDim gBase hΛ r₁ s₁
  obtain ⟨CT, hCT, hMorT⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.morreyRS_uniform (I := I) (M := M) hDim gBase hΛ r₂ s₂
  refine ⟨DifferentialGeometry.Analysis.Sobolev.gridRSClassC (E := E) (I := I) (M := M) gBase Λ 2 *
      (CT ^ 2 + CS ^ 2),
    mul_nonneg (DifferentialGeometry.Analysis.Sobolev.gridRSClassC_nonneg (E := E) (I := I) (M := M) gBase Λ 2)
      (add_nonneg (sq_nonneg _) (sq_nonneg _)), ?_⟩
  intro g hEq hjet1 hjet2 S T A B hA hB hSjet hTjet
  have hSpoint : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g r₁ s₁ x (S.toSection x) ≤
        (CS * A) ^ 2 := by
    intro x
    calc
      riemannianFiberNormSq (I := I) (M := M) g r₁ s₁ x (S.toSection x)
          ≤ CS ^ 2 * ∑ j ∈ Finset.range 3,
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r₁ s₁ j S‖ ^ 2 :=
        hMorS g hEq hjet1 hjet2 S x
      _ ≤ CS ^ 2 * A ^ 2 := mul_le_mul_of_nonneg_left hSjet (sq_nonneg _)
      _ = (CS * A) ^ 2 := by ring
  have hTpoint : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g r₂ s₂ x (T.toSection x) ≤
        (CT * B) ^ 2 := by
    intro x
    calc
      riemannianFiberNormSq (I := I) (M := M) g r₂ s₂ x (T.toSection x)
          ≤ CT ^ 2 * ∑ j ∈ Finset.range 3,
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r₂ s₂ j T‖ ^ 2 :=
        hMorT g hEq hjet1 hjet2 T x
      _ ≤ CT ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_left hTjet (sq_nonneg _)
      _ = (CT * B) ^ 2 := by ring
  obtain ⟨hgridInt, hgridBd⟩ :=
    (DifferentialGeometry.Analysis.Sobolev.grid_rs_bound (I := I) (M := M) g r₁ r₂ s₁ s₂ 2).2
      S T (CS * A) (CT * B) (mul_nonneg hCS hA) (mul_nonneg hCT hB)
        hSpoint hTpoint
  refine ⟨hgridInt, le_trans hgridBd ?_⟩
  apply grid_two_mul_le
  · exact DifferentialGeometry.Analysis.Sobolev.gridRSClassC_nonneg (E := E) (I := I) (M := M) gBase Λ 2
  · exact DifferentialGeometry.Analysis.Sobolev.grid_rs_const_le (I := I) (M := M) gBase g hEq 2
  · exact Finset.sum_nonneg (fun j _ => sq_nonneg
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r₁ s₁ j S‖)
  · exact Finset.sum_nonneg (fun j _ => sq_nonneg
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r₂ s₂ j T‖)
  · exact hSjet
  · exact hTjet


end DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor

end

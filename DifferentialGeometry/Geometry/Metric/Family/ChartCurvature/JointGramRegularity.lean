module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Metric.InverseGram
public import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Metric

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff BigOperators Matrix _root_.Topology

namespace DifferentialGeometry.Geometry.Metric.Family.ChartCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem chartGram_det_jointContMDiffOn (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (x₀ : M)
    (hgram : ∀ i j : Fin (Module.finrank ℝ E),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M =>
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2).det)
      (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
  classical
  have hexp : (fun p : ℝ × M =>
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2).det) =
      (fun p : ℝ × M => ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
        (Equiv.Perm.sign σ : ℝ) *
          ∏ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2
            (σ k) k) := by
    funext p
    rw [Matrix.det_apply]
    simp [Units.smul_def]
  rw [hexp]
  refine contMDiffOn_finsetSum (fun σ _ => ?_)
  refine ContMDiffOn.mul (contMDiffOn_const (c := ((Equiv.Perm.sign σ : ℤ) : ℝ))) ?_
  exact contMDiffOn_finsetProd (fun k _ => hgram (σ k) k)

theorem chartGram_adjugate_jointContMDiffOn (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (x₀ : M)
    (hgram : ∀ i j : Fin (Module.finrank ℝ E),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M =>
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2).adjugate i j)
      (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
  classical
  have hexp : (fun p : ℝ × M =>
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2).adjugate i j) =
      (fun p : ℝ × M => ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
        (Equiv.Perm.sign σ : ℝ) *
          ∏ k, (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2).updateRow j
            (Pi.single i (1 : ℝ)) (σ k) k) := by
    funext p
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    simp [Units.smul_def]
  rw [hexp]
  refine contMDiffOn_finsetSum (fun σ _ => ?_)
  refine ContMDiffOn.mul (contMDiffOn_const (c := ((Equiv.Perm.sign σ : ℤ) : ℝ))) ?_
  refine contMDiffOn_finsetProd (fun k _ => ?_)
  by_cases hσk : σ k = j
  · have heq : (fun p : ℝ × M =>
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2).updateRow j
          (Pi.single i (1 : ℝ)) (σ k) k) =
        (fun _ : ℝ × M => (Pi.single
          (M := fun _ : Fin (Module.finrank ℝ E) => ℝ) i (1 : ℝ)) k) := by
      funext p
      rw [hσk, Matrix.updateRow_self]
    rw [heq]
    exact contMDiffOn_const
  · have heq : (fun p : ℝ × M =>
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2).updateRow j
          (Pi.single i (1 : ℝ)) (σ k) k) =
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 (σ k) k) := by
      funext p
      rw [Matrix.updateRow_ne hσk]
    rw [heq]
    exact hgram (σ k) k

theorem chartGram_inverse_jointContMDiffOn (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (x₀ : M)
    (hgram : ∀ i j : Fin (Module.finrank ℝ E),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M =>
        DifferentialGeometry.Geometry.Operator.chartInvGramMatrix (I := I) (g p.1) x₀ p.2 i j)
      (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
  classical
  have hcongr : ∀ p ∈ J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet,
      DifferentialGeometry.Geometry.Operator.chartInvGramMatrix (I := I) (g p.1) x₀ p.2 i j =
        ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2).det)⁻¹ *
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2).adjugate i j := by
    rintro p ⟨-, hp⟩
    unfold DifferentialGeometry.Geometry.Operator.chartInvGramMatrix
    rw [Matrix.inv_def]
    change (Ring.inverse
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2).det •
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2).adjugate) i j = _
    rw [Matrix.smul_apply, smul_eq_mul]
    congr 1
    exact Ring.inverse_eq_inv _
  refine ContMDiffOn.congr ?_ hcongr
  refine ContMDiffOn.mul ?_ (chartGram_adjugate_jointContMDiffOn (I := I) g x₀ hgram i j)
  have hdet := chartGram_det_jointContMDiffOn (I := I) g x₀ hgram
  rintro p ⟨hpJ, hp⟩
  have hdet_ne :
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2).det ≠ 0 :=
    ne_of_gt (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_det_pos (I := I) (g p.1) x₀ hp)
  exact (contDiffAt_inv _ hdet_ne).contMDiffAt.comp_contMDiffWithinAt p (hdet p ⟨hpJ, hp⟩)

theorem metricChart_jointContMDiffWithinAt (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (x₀ : M)
    (hgram : ∀ i j : Fin (Module.finrank ℝ E),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (K : Fin 2 → Fin (Module.finrank ℝ E)) {t : ℝ} (ht : t ∈ J) :
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (I := I) (g p.1) p.2
        (fun a : Fin 2 =>
          DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (K a) p.2))
      (J ×ˢ (Set.univ : Set M)) (t, x₀) := by
  have hfun : (fun p : ℝ × M =>
        DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (I := I) (g p.1) p.2
          (fun a : Fin 2 =>
            DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (K a) p.2)) =
      fun p : ℝ × M =>
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 (K 0) (K 1) := by
    funext p
    rw [DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField_apply,
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply]
  rw [hfun]
  exact (hgram (K 0) (K 1) ((t, x₀) : ℝ × M)
    ⟨ht, FiberBundle.mem_baseSet_trivializationAt' x₀⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin_prod_iff.2 ⟨J, self_mem_nhdsWithin,
      (trivializationAt E (TangentSpace I) x₀).baseSet,
      mem_nhdsWithin_of_mem_nhds
        ((trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
          (FiberBundle.mem_baseSet_trivializationAt' x₀)),
      fun p hp => hp⟩)

end DifferentialGeometry.Geometry.Metric.Family.ChartCurvature

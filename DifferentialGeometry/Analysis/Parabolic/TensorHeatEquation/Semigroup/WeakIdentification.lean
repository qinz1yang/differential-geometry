module

public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.StrongBackwardIdentification
public import DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.Smoothing.Sobolev
public import DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.Semigroup.TimeRegularity
public import DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.StrongPair
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion

public section

section

noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {r s : ℕ} {a b d t : ℝ}

theorem tensorHsInclusion_tensorHeatSemigroupHs (hbd : d ≤ b) (ht : 0 < t)
    (U : Spectral.Tensor.SobolevScale.TensorHs g r s a) :
    Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion hbd
        (tensorHeatSemigroupHs (g := g) (r := r) (s := s) ht (a := a) (b := b) U) =
      tensorHeatSemigroupHs (g := g) (r := r) (s := s) ht (a := a) (b := d) U := by
  apply Spectral.Tensor.SobolevScale.TensorHs.ext
  funext i
  rw [Spectral.Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply, tensorHeatSemigroupHs_coeff, tensorHeatSemigroupHs_coeff]

end DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
end
end

noncomputable section
open MeasureTheory Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.Semigroup

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {r s : ℕ} {a T : ℝ}

end DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.Semigroup
end

noncomputable section
open MeasureTheory Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.Semigroup

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {r s : ℕ} {a T : ℝ}

theorem strongPair_deriv_coeff_eq_neg_lambda_mul
    (u : timeH1 (Tensor.SobolevScale.TensorHs g r s a) T)
    (U : timeL2 (Tensor.SobolevScale.TensorHs g r s (a + 2)) T)
    (hU : timeL2Inclusion (g := g) (r := r) (s := s)
      (show a ≤ a + 2 by linarith) U = timeH1.toTimeL2 _ T u)
    (heq : timeH1.timeDeriv _ T u = timeScaleLaplacian a U) :
    ∀ᵐ t ∂timeMeasure T, ∀ i,
      (Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (g := g) (r := r) (s := s) a).repr (u.deriv t) i =
        -TensorEigenIdx.lambda i *
          (Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (g := g) (r := r) (s := s) a).repr (u.toFun t) i := by
  have hUae : (fun t => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
      (g := g) (r := r) (s := s) (show a ≤ a + 2 by linarith) (U t))
      =ᵐ[timeMeasure T] u.toFun := by
    have h := (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
      (g := g) (r := r) (s := s) (show a ≤ a + 2 by linarith)).coeFn_compLpL
      (p := 2) (μ := timeMeasure T) U
    have hU' : (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
      (g := g) (r := r) (s := s) (show a ≤ a + 2 by linarith)).compLpL
        2 (timeMeasure T) U = timeH1.toTimeL2 _ T u := hU
    rw [hU', timeH1.toTimeL2_apply] at h
    exact h.symm.trans (TimeSobolev.coeFn_ofContinuousOn u.continuousOn_toFun)
  have hderiv : (fun t => u.deriv t) =ᵐ[timeMeasure T]
      fun t => tensorScaleLaplacian (I := I) (M := M) a (U t) := by
    exact (Filter.EventuallyEq.of_eq
      (congrArg (fun f : timeL2 (Tensor.SobolevScale.TensorHs g r s a) T =>
        (f : ℝ → Tensor.SobolevScale.TensorHs g r s a)) heq)).trans
      (timeScaleLaplacian_coeFn (I := I) (M := M) (τ := a) U)
  filter_upwards [hderiv, hUae] with t ht hUt
  intro i
  rw [Tensor.SobolevScale.Embedding.tensorHsHilbertBasis_repr_apply_apply,
    Tensor.SobolevScale.Embedding.tensorHsHilbertBasis_repr_apply_apply, ht, tensorScaleLaplacian_coeff,
    ← hUt, Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply]
  ring

theorem strongPair_toFun_eq_heatSemigroup
    (u : timeH1 (Tensor.SobolevScale.TensorHs g r s a) T)
    (U : timeL2 (Tensor.SobolevScale.TensorHs g r s (a + 2)) T)
    (hU : timeL2Inclusion (g := g) (r := r) (s := s)
      (show a ≤ a + 2 by linarith) U = timeH1.toTimeL2 _ T u)
    (heq : timeH1.timeDeriv _ T u = timeScaleLaplacian a U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    u.toFun t = tensorHeatSemigroupHsExt (I := I) (M := M) g r s a t u.initial := by
  rw [tensorHeatSemigroupHsExt_eq_abstractSpectralSemigroup
    (I := I) (M := M) (g := g) (r := r) (s := s) (σ := a) ht.1]
  exact strongSolution_eq_abstractSpectralSemigroup
    (Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (g := g) (r := r) (s := s) a)
    (fun i => tensor_lambda_nonneg (I := I) (M := M) i) u
    (strongPair_deriv_coeff_eq_neg_lambda_mul u U hU heq) ht

end DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.Semigroup
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.Semigroup

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {r s : ℕ} {a T : ℝ}

theorem strongPair_tensorHeatSemigroupHs_inclusion
    (u : timeH1 (Tensor.SobolevScale.TensorHs g r s a) T)
    (U : timeL2 (Tensor.SobolevScale.TensorHs g r s (a + 2)) T)
    (hU : timeL2Inclusion (g := g) (r := r) (s := s)
      (show a ≤ a + 2 by linarith) U = timeH1.toTimeL2 _ T u)
    (heq : timeH1.timeDeriv _ T u = timeScaleLaplacian a U)
    {b t : ℝ} (hab : a ≤ b) (ht : 0 < t) (htT : t ≤ T) :
    Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion hab
        (tensorHeatSemigroupHs (g := g) (r := r) (s := s) ht
          (a := a) (b := b) u.initial) = u.toFun t := by
  rw [tensorHsInclusion_tensorHeatSemigroupHs,
    ← tensorHeatSemigroupHsExt_of_pos ht]
  exact (strongPair_toFun_eq_heatSemigroup u U hU heq ⟨ht.le, htT⟩).symm

theorem strongPair_field_eq_heatSemigroup_ae
    (u : timeH1 (Tensor.SobolevScale.TensorHs g r s a) T)
    (U : timeL2 (Tensor.SobolevScale.TensorHs g r s (a + 2)) T)
    (hU : timeL2Inclusion (g := g) (r := r) (s := s)
      (show a ≤ a + 2 by linarith) U = timeH1.toTimeL2 _ T u)
    (heq : timeH1.timeDeriv _ T u = timeScaleLaplacian a U) :
    ∀ᵐ t ∂timeMeasure T, ∀ ht : 0 < t,
      U t = tensorHeatSemigroupHs (g := g) (r := r) (s := s) ht
        (a := a) (b := a + 2) u.initial := by
  let x := QuasiLinear.strongCross U u hU
  filter_upwards [x.link, ae_restrict_mem measurableSet_Icc] with t hlink hmem ht
  apply Tensor.SobolevScale.Embedding.tensorHsInclusion_injective (show a ≤ a + 2 by linarith)
  change Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion _ (U t) = _ at hlink ⊢
  rw [hlink]
  exact (strongPair_tensorHeatSemigroupHs_inclusion u U hU heq
    (show a ≤ a + 2 by linarith) ht hmem.2).symm

theorem strongPair_exists_sobolev_smoothing
    (u : timeH1 (Tensor.SobolevScale.TensorHs g r s a) T)
    (U : timeL2 (Tensor.SobolevScale.TensorHs g r s (a + 2)) T)
    (hU : timeL2Inclusion (g := g) (r := r) (s := s)
      (show a ≤ a + 2 by linarith) U = timeH1.toTimeL2 _ T u)
    (heq : timeH1.timeDeriv _ T u = timeScaleLaplacian a U)
    {b t : ℝ} (hab : a ≤ b) (ht : 0 < t) (htT : t ≤ T) (ht1 : t ≤ 1) :
    ∃ V : Tensor.SobolevScale.TensorHs g r s b,
      V = tensorHeatSemigroupHs (g := g) (r := r) (s := s) ht
        (a := a) (b := b) u.initial ∧
      Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion hab V = u.toFun t ∧
      ‖V‖ ≤ Real.sqrt (tensorSmoothingConst (b - a)) *
        t ^ (-((b - a) / 2)) * ‖u.initial‖ := by
  refine ⟨tensorHeatSemigroupHs ht u.initial, rfl,
    strongPair_tensorHeatSemigroupHs_inclusion u U hU heq hab ht htT, ?_⟩
  exact ((tensorHeatSemigroupHs ht).le_opNorm u.initial).trans
    (mul_le_mul_of_nonneg_right (tensorHeatSemigroupHs_opNorm_le hab ht ht1)
      (norm_nonneg _))

theorem strongPair_hasDerivAt
    (u : timeH1 (Tensor.SobolevScale.TensorHs g r s a) T)
    (U : timeL2 (Tensor.SobolevScale.TensorHs g r s (a + 2)) T)
    (hU : timeL2Inclusion (g := g) (r := r) (s := s)
      (show a ≤ a + 2 by linarith) U = timeH1.toTimeL2 _ T u)
    (heq : timeH1.timeDeriv _ T u = timeScaleLaplacian a U)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    HasDerivAt u.toFun
      (tensorScaleLaplacian a
        (tensorHeatSemigroupHs (g := g) (r := r) (s := s) ht.1
          (a := a) (b := a + 2) u.initial)) t := by
  have hsemigroup := hasDerivAt_tensorHeatSemigroupHsExt_eq_tensorScaleLaplacian
    (I := I) (M := M) g r s ht.1 u.initial
  apply hsemigroup.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with q hq
  exact strongPair_toFun_eq_heatSemigroup u U hU heq ⟨hq.1.le, hq.2.le⟩

end DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.Semigroup
end

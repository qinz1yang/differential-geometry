module

public import DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.Semigroup.WeakIdentification

public section

noncomputable section
open MeasureTheory Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.Semigroup

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {r s : ℕ} {a T : ℝ}

theorem strongPair_toFun_eq_heatSemigroup_sub
    (u : timeH1 (Spectral.Tensor.SobolevScale.TensorHs g r s a) T)
    (U : timeL2 (Spectral.Tensor.SobolevScale.TensorHs g r s (a + 2)) T)
    (hU : timeL2Inclusion (g := g) (r := r) (s := s)
      (show a ≤ a + 2 by linarith) U = timeH1.toTimeL2 _ T u)
    (heq : timeH1.timeDeriv _ T u = timeScaleLaplacian a U)
    {t z : ℝ} (hz : z ∈ Icc (0 : ℝ) t) (ht : t ≤ T) :
    u.toFun t = tensorHeatSemigroupHsExt g r s a (t - z) (u.toFun z) := by
  have hzT : z ∈ Icc (0 : ℝ) T := ⟨hz.1, hz.2.trans ht⟩
  have htT' : t ∈ Icc (0 : ℝ) T := ⟨hz.1.trans hz.2, ht⟩
  let b := Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (g := g) (r := r) (s := s) a
  let hb : ∀ i : Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
      0 ≤ Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i :=
    fun i => tensor_lambda_nonneg (I := I) (M := M) i
  have hspec : ∀ᵐ q ∂timeMeasure T, ∀ i,
      b.repr (u.deriv q) i =
        -Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i * b.repr (u.toFun q) i :=
    strongPair_deriv_coeff_eq_neg_lambda_mul u U hU heq
  rw [strongSolution_eq_abstractSpectralSemigroup b hb u hspec htT',
    strongSolution_eq_abstractSpectralSemigroup b hb u hspec hzT,
    tensorHeatSemigroupHsExt_eq_abstractSpectralSemigroup
      (I := I) (M := M) (g := g) (r := r) (s := s) (σ := a)
      (sub_nonneg.mpr hz.2)]
  calc
    (abstractSpectralSemigroup b hb t) u.initial =
        (abstractSpectralSemigroup b hb (t - z + z)) u.initial := by
      rw [sub_add_cancel]
    _ = ((abstractSpectralSemigroup b hb (t - z)).comp
        (abstractSpectralSemigroup b hb z)) u.initial := by
      rw [abstractSpectralSemigroup_apply_add b hb (sub_nonneg.mpr hz.2) hz.1]
    _ = (abstractSpectralSemigroup b hb (t - z))
        ((abstractSpectralSemigroup b hb z) u.initial) := rfl

theorem strongPair_norm_toFun_le (u : timeH1 (Spectral.Tensor.SobolevScale.TensorHs g r s a) T)
    (U : timeL2 (Spectral.Tensor.SobolevScale.TensorHs g r s (a + 2)) T)
    (hU : timeL2Inclusion (g := g) (r := r) (s := s)
      (show a ≤ a + 2 by linarith) U = timeH1.toTimeL2 _ T u)
    (heq : timeH1.timeDeriv _ T u = timeScaleLaplacian a U)
    {t z : ℝ} (hz : z ∈ Icc (0 : ℝ) t) (ht : t ≤ T) :
    ‖u.toFun t‖ ≤ ‖u.toFun z‖ := by
  rw [strongPair_toFun_eq_heatSemigroup_sub u U hU heq hz ht]
  exact ((tensorHeatSemigroupHsExt g r s a (t - z)).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right
      (tensorHeatSemigroupHsExt_opNorm_le_one (sub_nonneg.mpr hz.2))
      (norm_nonneg _)).trans_eq (one_mul _))

theorem strongPair_norm_toFun_sq_le_timeL2
    (u : timeH1 (Spectral.Tensor.SobolevScale.TensorHs g r s a) T)
    (U : timeL2 (Spectral.Tensor.SobolevScale.TensorHs g r s (a + 2)) T)
    (hU : timeL2Inclusion (g := g) (r := r) (s := s)
      (show a ≤ a + 2 by linarith) U = timeH1.toTimeL2 _ T u)
    (heq : timeH1.timeDeriv _ T u = timeScaleLaplacian a U)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) :
    ‖u.toFun t‖ ^ 2 ≤ ‖u.toFunL2‖ ^ 2 / t := by
  let U' : timeL2 (Spectral.Tensor.SobolevScale.TensorHs g r s a) T :=
    timeL2Inclusion (g := g) (r := r) (s := s)
      (show a ≤ a + 2 by linarith) U
  have hrep : (U' : ℝ → Spectral.Tensor.SobolevScale.TensorHs g r s a) =ᵐ[timeMeasure T] u.toFun := by
    change ((timeL2Inclusion (g := g) (r := r) (s := s)
      (show a ≤ a + 2 by linarith) U : timeL2 (Spectral.Tensor.SobolevScale.TensorHs g r s a) T) :
        ℝ → Spectral.Tensor.SobolevScale.TensorHs g r s a) =ᵐ[timeMeasure T] u.toFun
    rw [hU, timeH1.toTimeL2_apply]
    exact TimeSobolev.coeFn_ofContinuousOn u.continuousOn_toFun
  have hspec : ∀ᵐ q ∂timeMeasure T, ∀ i,
      (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (g := g) (r := r) (s := s) a).repr (u.deriv q) i =
        -Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda i *
          (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (g := g) (r := r) (s := s) a).repr (U' q) i := by
    filter_upwards [strongPair_deriv_coeff_eq_neg_lambda_mul u U hU heq, hrep]
      with q hq hUq
    intro i
    rw [hq i, hUq]
  have h := strongSolution_norm_sq_le_timeL2
    (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (g := g) (r := r) (s := s) a)
    (fun i => tensor_lambda_nonneg (I := I) (M := M) i) u U' hrep hspec ht htT
  rw [intervalIntegral_norm_sq_toFun_eq_norm_sq_toFunL2 u (le_trans ht.le htT)] at h
  calc
    ‖u.toFun t‖ ^ 2 ≤ (1 / t) * ‖u.toFunL2‖ ^ 2 := h
    _ = ‖u.toFunL2‖ ^ 2 / t := by ring

end DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.Semigroup
end

noncomputable section
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.Semigroup

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {r s : ℕ} {a T : ℝ}

theorem strongPair_norm_toFun_le_timeL2
    (u : timeH1 (Spectral.Tensor.SobolevScale.TensorHs g r s a) T)
    (U : timeL2 (Spectral.Tensor.SobolevScale.TensorHs g r s (a + 2)) T)
    (hU : timeL2Inclusion (g := g) (r := r) (s := s)
      (show a ≤ a + 2 by linarith) U = timeH1.toTimeL2 _ T u)
    (heq : timeH1.timeDeriv _ T u = timeScaleLaplacian a U)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) :
    ‖u.toFun t‖ ≤ ‖u.toFunL2‖ / Real.sqrt t := by
  have h := strongPair_norm_toFun_sq_le_timeL2 u U hU heq ht htT
  have : (‖u.toFunL2‖ / Real.sqrt t) ^ 2 = ‖u.toFunL2‖ ^ 2 / t := by
    rw [div_pow, Real.sq_sqrt ht.le]
  have := div_nonneg (norm_nonneg u.toFunL2) (Real.sqrt_nonneg t)
  nlinarith [sq_nonneg (‖u.toFun t‖ + ‖u.toFunL2‖ / Real.sqrt t)]

theorem tensorHeatSemigroupHs_apply_norm_le_timeL2
    (u : timeH1 (Spectral.Tensor.SobolevScale.TensorHs g r s a) T)
    (U : timeL2 (Spectral.Tensor.SobolevScale.TensorHs g r s (a + 2)) T)
    (hU : timeL2Inclusion (g := g) (r := r) (s := s)
      (show a ≤ a + 2 by linarith) U = timeH1.toTimeL2 _ T u)
    (heq : timeH1.timeDeriv _ T u = timeScaleLaplacian a U)
    {b t : ℝ} (hab : a ≤ b) (ht : 0 < t) (htT : t ≤ T) (ht2 : t ≤ 2) :
    ‖tensorHeatSemigroupHs (g := g) (r := r) (s := s) ht
      (a := a) (b := b) u.initial‖ ≤
      (Real.sqrt (tensorSmoothingConst (b - a)) *
        (t / 2) ^ (-((b - a) / 2))) * (‖u.toFunL2‖ / Real.sqrt (t / 2)) := by
  have hhalf : 0 < t / 2 := half_pos ht
  have hsplit : tensorHeatSemigroupHs (g := g) (r := r) (s := s) ht
      (a := a) (b := b) u.initial =
      tensorHeatSemigroupHs hhalf (a := a) (b := b) (u.toFun (t / 2)) := by
    rw [strongPair_toFun_eq_heatSemigroup u U hU heq ⟨hhalf.le, by linarith⟩,
      tensorHeatSemigroupHsExt_of_pos hhalf]
    have h := tensorHeatSemigroupHs_add (g := g) (r := r) (s := s)
      hhalf hhalf (a := a) (b := b) (c := a) u.initial
    have htime : t / 2 + t / 2 = t := by ring
    simpa only [htime] using h
  rw [hsplit]
  have hb := (tensorHeatSemigroupHs hhalf (a := a) (b := b)).le_opNorm (u.toFun (t / 2))
  have hs := tensorHeatSemigroupHs_opNorm_le (g := g) (r := r) (s := s)
    hab hhalf (by linarith : t / 2 ≤ 1)
  have hu := strongPair_norm_toFun_le_timeL2 u U hU heq hhalf (by linarith)
  exact hb.trans (mul_le_mul hs hu (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hhalf.le _)))

end DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.Semigroup
end

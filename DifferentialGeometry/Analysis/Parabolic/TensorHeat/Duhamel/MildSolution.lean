module

public import DifferentialGeometry.Analysis.Calculus.Derivative.HilbertBasis
public import DifferentialGeometry.Analysis.Parabolic.AbstractSemigroup.Spectral.Duhamel
public import DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.Semigroup.TimeRegularity
public import DifferentialGeometry.Analysis.Parabolic.AbstractSemigroup.Spectral.DuhamelHolderRegularity
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Basic.GraphNorm
public import DifferentialGeometry.Analysis.Parabolic.AbstractSemigroup.Spectral.DuhamelTimeRegularity

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

namespace TensorHeat.Duhamel

def tensorHeatMildSolutionHs
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ) (t : ℝ) :
    Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ :=
  duhamel (tensorHsBoundedC0Semigroup (I := I) (M := M) g r s σ) T₀ F t

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHeatMildSolutionHs_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ) (t : ℝ) :
    tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ F t =
      tensorHeatSemigroupHsExt (I := I) (M := M) g r s σ t T₀ +
        ∫ τ in (0 : ℝ)..t,
          tensorHeatSemigroupHsExt (I := I) (M := M) g r s σ (t - τ) (F τ) :=
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHeatMildSolutionHs_eq_abstractSpectralDuhamel
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {t : ℝ} (ht : 0 ≤ t) :
    tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ F t =
      abstractSpectralDuhamel
        (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (I := I) (M := M)
          (g := g) (r := r) (s := s) σ)
        (fun i => tensor_lambda_nonneg (I := I) (M := M) i) T₀ F t := by
  rw [tensorHeatMildSolutionHs_apply]
  unfold abstractSpectralDuhamel duhamel
  rw [tensorHeatSemigroupHsExt_eq_abstractSpectralSemigroup
    (I := I) (M := M) ht]
  congr 1
  apply intervalIntegral.integral_congr
  intro τ hτ
  rw [Set.uIcc_of_le ht] at hτ
  exact congrArg (fun A => A (F τ))
    (tensorHeatSemigroupHsExt_eq_abstractSpectralSemigroup
      (I := I) (M := M) (g := g) (r := r) (s := s) (σ := σ)
      (sub_nonneg.mpr hτ.2))

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem tensorHeatMildSolutionHs_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ) :
    tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ F 0 = T₀ :=
  duhamel_zero
    (tensorHsBoundedC0Semigroup (I := I) (M := M) g r s σ) T₀ F

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHeatMildSolutionHs_integrable
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    {F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ} (hF : Continuous F)
    {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun τ : ℝ =>
      tensorHeatSemigroupHsExt (I := I) (M := M) g r s σ (t - τ) (F τ))
      MeasureTheory.volume 0 t :=
  duhamel_integrable
    (tensorHsBoundedC0Semigroup (I := I) (M := M) g r s σ) hF ht

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsInclusion_tensorHeatMildSolutionHs
    (g : SmoothRiemannianMetric I M) (r s : ℕ) {τ σ : ℝ}
    (hτσ : τ ≤ σ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ} (hF : Continuous F)
    {t : ℝ} (ht : 0 ≤ t) :
    Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s) hτσ
        (tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ F t) =
      tensorHeatMildSolutionHs (I := I) (M := M) g r s τ
        (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
          (g := g) (r := r) (s := s) hτσ T₀)
        (fun q => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
          (g := g) (r := r) (s := s) hτσ (F q)) t := by
  rw [tensorHeatMildSolutionHs_apply, tensorHeatMildSolutionHs_apply, map_add,
    tensorHsInclusion_tensorHeatSemigroupHsExt
      (I := I) (M := M) hτσ ht]
  have h_integrable := tensorHeatMildSolutionHs_integrable
    (I := I) (M := M) g r s σ hF ht
  rw [← (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
    (g := g) (r := r) (s := s) hτσ).intervalIntegral_comp_comm h_integrable]
  congr 1
  apply intervalIntegral.integral_congr
  intro q hq
  rw [Set.uIcc_of_le ht] at hq
  exact tensorHsInclusion_tensorHeatSemigroupHsExt
    (I := I) (M := M) hτσ (sub_nonneg.mpr hq.2) (F q)

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHeatMildSolutionHs_continuousOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ} (hF : Continuous F) :
    ContinuousOn
      (tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ F)
      (Set.Ici 0) :=
  duhamel_continuousOn
    (tensorHsBoundedC0Semigroup (I := I) (M := M) g r s σ) T₀ hF

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHeatMildSolutionHs_hasDerivAt_of_strong_data
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (σ + 2))
    {F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (σ + 2)}
    (hF : Continuous F) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun q : ℝ =>
        Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
          (g := g) (r := r) (s := s) (show σ ≤ σ + 2 by linarith)
          (tensorHeatMildSolutionHs (I := I) (M := M)
            g r s (σ + 2) T₀ F q))
      (tensorScaleLaplacian (I := I) (M := M) σ
          (tensorHeatMildSolutionHs (I := I) (M := M)
            g r s (σ + 2) T₀ F t) +
        Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
          (g := g) (r := r) (s := s) (show σ ≤ σ + 2 by linarith)
          (F t)) t := by
  let hσ : σ ≤ σ + 2 := by linarith
  let J := Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
    (g := g) (r := r) (s := s) hσ
  let A := tensorScaleLaplacian (I := I) (M := M)
    (g := g) (r := r) (s := s) σ
  let U := tensorHeatMildSolutionHs (I := I) (M := M)
    g r s (σ + 2) T₀ F
  let b := Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (I := I) (M := M)
    (g := g) (r := r) (s := s) σ
  change HasDerivAt (fun q : ℝ => J (U q)) (A (U t) + J (F t)) t
  have hU : ContinuousOn U (Set.Ici 0) := by
    exact tensorHeatMildSolutionHs_continuousOn
      (I := I) (M := M) g r s (σ + 2) T₀ hF
  have hFJ : Continuous (fun q : ℝ => J (F q)) := J.continuous.comp hF
  have hv : ContinuousOn (fun q : ℝ => A (U q) + J (F q)) (Set.Ioi 0) :=
    (A.continuous.comp_continuousOn
      (hU.mono Set.Ioi_subset_Ici_self)).add hFJ.continuousOn
  have hstate : ∀ q : ℝ, 0 ≤ q →
      abstractSpectralDuhamel b
          (fun i => tensor_lambda_nonneg (I := I) (M := M) i)
          (J T₀) (fun x => J (F x)) q = J (U q) := by
    intro q hq
    have habstract := tensorHeatMildSolutionHs_eq_abstractSpectralDuhamel
      (I := I) (M := M) g r s σ (J T₀) (fun x => J (F x)) hq
    have hinclusion := tensorHsInclusion_tensorHeatMildSolutionHs
      (I := I) (M := M) g r s hσ T₀ hF hq
    exact habstract.symm.trans hinclusion.symm
  refine hasDerivAt_of_inner_hilbertBasis b isOpen_Ioi hv ?_ ht
  intro q hq i
  have hmodal := abstractSpectralDuhamel_hasDerivAt_repr_apply b
    (fun j => tensor_lambda_nonneg (I := I) (M := M) j)
    (J T₀) hFJ hq i
  have heq : (fun x : ℝ =>
      (b.repr (abstractSpectralDuhamel b
        (fun j => tensor_lambda_nonneg (I := I) (M := M) j)
        (J T₀) (fun y => J (F y)) x) :
          TensorEigenIdx (I := I) (M := M) g r s → ℝ) i) =ᶠ[nhds q]
      (fun x : ℝ => ⟪b i, J (U x)⟫_ℝ) := by
    filter_upwards [Ioi_mem_nhds hq] with x hx
    rw [b.repr_apply_apply, hstate x hx.le]
  have hder := hmodal.congr_of_eventuallyEq heq.symm
  apply hder.congr_deriv
  rw [hstate q hq.le]
  rw [← b.repr_apply_apply]
  rw [show b = Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (I := I) (M := M)
      (g := g) (r := r) (s := s) σ from rfl]
  rw [Spectral.Tensor.SobolevScale.Embedding.tensorHsHilbertBasis_repr_apply_apply,
    Spectral.Tensor.SobolevScale.Embedding.tensorHsHilbertBasis_repr_apply_apply,
    Spectral.Tensor.SobolevScale.Embedding.tensorHsHilbertBasis_repr_apply_apply]
  simp only [J, A, Spectral.Tensor.SobolevScale.TensorHs.add_coeff,
    Spectral.Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply, tensorScaleLaplacian_coeff]
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem deriv_tensorHeatMildSolutionHs_eq_tensorScaleLaplacian_add_of_strong_data
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (σ + 2))
    {F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (σ + 2)}
    (hF : Continuous F) {t : ℝ} (ht : 0 < t) :
    deriv
        (fun q : ℝ =>
          Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
            (g := g) (r := r) (s := s) (show σ ≤ σ + 2 by linarith)
            (tensorHeatMildSolutionHs (I := I) (M := M)
              g r s (σ + 2) T₀ F q)) t =
      tensorScaleLaplacian (I := I) (M := M) σ
          (tensorHeatMildSolutionHs (I := I) (M := M)
            g r s (σ + 2) T₀ F t) +
        Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
          (g := g) (r := r) (s := s) (show σ ≤ σ + 2 by linarith)
          (F t) :=
  (tensorHeatMildSolutionHs_hasDerivAt_of_strong_data
    (I := I) (M := M) g r s σ T₀ hF ht).deriv

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHeatMildSolutionHs_differentiableOn_of_strong_data
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (σ + 2))
    {F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (σ + 2)}
    (hF : Continuous F) :
    DifferentiableOn ℝ
      (fun q : ℝ =>
        Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
          (g := g) (r := r) (s := s) (show σ ≤ σ + 2 by linarith)
          (tensorHeatMildSolutionHs (I := I) (M := M)
            g r s (σ + 2) T₀ F q))
      (Set.Ioi 0) := by
  intro t ht
  exact (tensorHeatMildSolutionHs_hasDerivAt_of_strong_data
    (I := I) (M := M) g r s σ T₀ hF ht).differentiableAt.differentiableWithinAt

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHeatMildSolutionHs_zero_forcing
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ t : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ) :
    tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ (fun _ => 0) t =
      tensorHeatSemigroupHsExt (I := I) (M := M) g r s σ t T₀ := by
  rw [tensorHeatMildSolutionHs_apply]
  have hzero : (fun τ : ℝ =>
      tensorHeatSemigroupHsExt (I := I) (M := M) g r s σ (t - τ)
        ((fun _ => 0) τ)) =
      (fun _ => (0 : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)) := by
    funext τ
    exact (tensorHeatSemigroupHsExt (I := I) (M := M)
      g r s σ (t - τ)).map_zero
  rw [hzero, intervalIntegral.integral_zero, add_zero]

end TensorHeat.Duhamel

end Parabolic
end Analysis
end DifferentialGeometry

end

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators NNReal
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial
open DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Basic
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

namespace TensorHeat.Duhamel

def tensorHeatMildSolutionHsHolderDeriv
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ) (t : ℝ) :
    Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ :=
  abstractSpectralDuhamelHolderDeriv
    (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (I := I) (M := M)
      (g := g) (r := r) (s := s) σ)
    (fun i => TensorHeatEquation.tensor_lambda_nonneg (I := I) (M := M) i) T₀ F t

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHeatMildSolutionHsHolderDeriv_coeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ}
    {K α : NNReal} (hα : 0 < α) (hF : HolderWith K α F)
    {t : ℝ} (ht : 0 < t) (i : TensorEigenIdx (I := I) (M := M) g r s) :
    (tensorHeatMildSolutionHsHolderDeriv (I := I) (M := M)
      g r s σ T₀ F t).coeff i =
      -(TensorEigenIdx.lambda (I := I) (M := M) i) *
          (tensorHeatMildSolutionHs (I := I) (M := M)
            g r s σ T₀ F t).coeff i +
        (F t).coeff i := by
  let b := Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (I := I) (M := M)
    (g := g) (r := r) (s := s) σ
  have hrepr := abstractSpectralDuhamelHolderDeriv_repr_apply b
    (fun j => TensorHeatEquation.tensor_lambda_nonneg (I := I) (M := M) j) T₀ hα hF ht i
  rw [← tensorHeatMildSolutionHs_eq_abstractSpectralDuhamel
    (I := I) (M := M) g r s σ T₀ F ht.le] at hrepr
  simp only [b, Spectral.Tensor.SobolevScale.Embedding.tensorHsHilbertBasis_repr_apply_apply] at hrepr
  have hsqrt_ne : Real.sqrt
      (Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ) ≠ 0 :=
    (Real.sqrt_pos.mpr
      (Spectral.Tensor.SobolevScale.tensorSobolevWeight_pos (I := I) (M := M) i σ)).ne'
  apply mul_left_cancel₀ hsqrt_ne
  calc
    Real.sqrt (Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ) *
          (tensorHeatMildSolutionHsHolderDeriv (I := I) (M := M)
            g r s σ T₀ F t).coeff i =
        -(TensorEigenIdx.lambda (I := I) (M := M) i) *
            (Real.sqrt (Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ) *
              (tensorHeatMildSolutionHs (I := I) (M := M)
                g r s σ T₀ F t).coeff i) +
          Real.sqrt (Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ) *
            (F t).coeff i := hrepr
    _ = Real.sqrt (Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ) *
        (-(TensorEigenIdx.lambda (I := I) (M := M) i) *
            (tensorHeatMildSolutionHs (I := I) (M := M)
              g r s σ T₀ F t).coeff i + (F t).coeff i) := by ring

def tensorHeatMildSolutionHsLiftOfHolder
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {K α : NNReal} (hα : 0 < α) (hF : HolderWith K α F)
    (t : ℝ) (ht : 0 < t) :
    Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (σ + 2) := by
  let U := tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ F t
  let D := tensorHeatMildSolutionHsHolderDeriv (I := I) (M := M)
    g r s σ T₀ F t
  let Z := U - D + F t
  have hZcoeff : ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
      Z.coeff i =
        (1 + TensorEigenIdx.lambda (I := I) (M := M) i) * U.coeff i := by
    intro i
    simp only [Z, sub_eq_add_neg, Spectral.Tensor.SobolevScale.TensorHs.add_coeff, Spectral.Tensor.SobolevScale.TensorHs.neg_coeff]
    rw [tensorHeatMildSolutionHsHolderDeriv_coeff
      (I := I) (M := M) g r s σ T₀ hα hF ht]
    ring
  exact tensorHsAddTwoOfOneAddLambdaMul (I := I) (M := M) σ U Z hZcoeff

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem tensorHeatMildSolutionHsLiftOfHolder_coeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {K α : NNReal} (hα : 0 < α) (hF : HolderWith K α F)
    (t : ℝ) (ht : 0 < t) (i : TensorEigenIdx (I := I) (M := M) g r s) :
    (tensorHeatMildSolutionHsLiftOfHolder (I := I) (M := M)
      g r s σ T₀ F hα hF t ht).coeff i =
      (tensorHeatMildSolutionHs (I := I) (M := M)
        g r s σ T₀ F t).coeff i :=
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsInclusion_tensorHeatMildSolutionHsLiftOfHolder
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {K α : NNReal} (hα : 0 < α) (hF : HolderWith K α F)
    (t : ℝ) (ht : 0 < t) :
    Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s) (show σ ≤ σ + 2 by linarith)
        (tensorHeatMildSolutionHsLiftOfHolder (I := I) (M := M)
          g r s σ T₀ F hα hF t ht) =
      tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ F t := by
  apply Spectral.Tensor.SobolevScale.TensorHs.ext
  funext i
  rw [Spectral.Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply,
    tensorHeatMildSolutionHsLiftOfHolder_coeff]

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHeatMildSolutionHsHolderDeriv_eq_tensorScaleLaplacian_add
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ}
    {K α : NNReal} (hα : 0 < α) (hF : HolderWith K α F)
    {t : ℝ} (ht : 0 < t) :
    tensorHeatMildSolutionHsHolderDeriv (I := I) (M := M)
        g r s σ T₀ F t =
      tensorScaleLaplacian (I := I) (M := M) σ
          (tensorHeatMildSolutionHsLiftOfHolder (I := I) (M := M)
            g r s σ T₀ F hα hF t ht) + F t := by
  apply Spectral.Tensor.SobolevScale.TensorHs.ext
  funext i
  rw [tensorHeatMildSolutionHsHolderDeriv_coeff
      (I := I) (M := M) g r s σ T₀ hα hF ht]
  change _ =
    (tensorScaleLaplacian (I := I) (M := M) σ
      (tensorHeatMildSolutionHsLiftOfHolder (I := I) (M := M)
        g r s σ T₀ F hα hF t ht)).coeff i + (F t).coeff i
  rw [tensorScaleLaplacian_coeff,
    tensorHeatMildSolutionHsLiftOfHolder_coeff]

omit [NeZero (Module.finrank ℝ E)] in
private theorem tensorHeatMildSolutionHs_hasDerivAt_holder
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ}
    {K α : NNReal} (hα : 0 < α) (hF : HolderWith K α F)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ F)
      (tensorHeatMildSolutionHsHolderDeriv (I := I) (M := M)
        g r s σ T₀ F t) t := by
  let b := Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (I := I) (M := M)
    (g := g) (r := r) (s := s) σ
  have habstract := abstractSpectralDuhamel_hasDerivAt_of_holder b
    (fun i => TensorHeatEquation.tensor_lambda_nonneg (I := I) (M := M) i) T₀ hα hF ht
  have heq :
      tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ F =ᶠ[𝓝 t]
        abstractSpectralDuhamel b
          (fun i => TensorHeatEquation.tensor_lambda_nonneg (I := I) (M := M) i) T₀ F := by
    filter_upwards [Ioi_mem_nhds ht] with q hq
    exact tensorHeatMildSolutionHs_eq_abstractSpectralDuhamel
      (I := I) (M := M) g r s σ T₀ F hq.le
  simpa only [b, tensorHeatMildSolutionHsHolderDeriv] using
    habstract.congr_of_eventuallyEq heq

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHeatMildSolutionHs_hasDerivAt_of_holder
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ}
    {K α : NNReal} (hα : 0 < α) (hF : HolderWith K α F)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ F)
      (tensorScaleLaplacian (I := I) (M := M) σ
          (tensorHeatMildSolutionHsLiftOfHolder (I := I) (M := M)
            g r s σ T₀ F hα hF t ht) + F t) t := by
  have hcandidate := tensorHeatMildSolutionHs_hasDerivAt_holder
    (I := I) (M := M) g r s σ T₀ hα hF ht
  apply hcandidate.congr_deriv
  exact tensorHeatMildSolutionHsHolderDeriv_eq_tensorScaleLaplacian_add
    (I := I) (M := M) g r s σ T₀ hα hF ht

omit [NeZero (Module.finrank ℝ E)] in
theorem deriv_tensorHeatMildSolutionHs_eq_tensorScaleLaplacian_add_of_holder
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ}
    {K α : NNReal} (hα : 0 < α) (hF : HolderWith K α F)
    {t : ℝ} (ht : 0 < t) :
    deriv (tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ F) t =
      tensorScaleLaplacian (I := I) (M := M) σ
          (tensorHeatMildSolutionHsLiftOfHolder (I := I) (M := M)
            g r s σ T₀ F hα hF t ht) + F t :=
  (tensorHeatMildSolutionHs_hasDerivAt_of_holder
    (I := I) (M := M) g r s σ T₀ hα hF ht).deriv

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHeatMildSolutionHs_differentiableOn_of_holder
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ}
    {K α : NNReal} (hα : 0 < α) (hF : HolderWith K α F) :
    DifferentiableOn ℝ
      (tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ F)
      (Set.Ioi 0) := by
  intro t ht
  exact (tensorHeatMildSolutionHs_hasDerivAt_of_holder
    (I := I) (M := M) g r s σ T₀ hα hF ht).differentiableAt.differentiableWithinAt

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHeatMildSolutionHsHolderDeriv_continuousOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ}
    {K α : NNReal} (hα : 0 < α) (hF : HolderWith K α F) :
    ContinuousOn
      (tensorHeatMildSolutionHsHolderDeriv (I := I) (M := M)
        g r s σ T₀ F)
      (Set.Ioi 0) := by
  let b := Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (I := I) (M := M)
    (g := g) (r := r) (s := s) σ
  change ContinuousOn
    (abstractSpectralDuhamelHolderDeriv b
      (fun i => TensorHeatEquation.tensor_lambda_nonneg (I := I) (M := M) i) T₀ F)
    (Set.Ioi 0)
  exact abstractSpectralDuhamelHolderDeriv_continuousOn b
    (fun i => TensorHeatEquation.tensor_lambda_nonneg (I := I) (M := M) i)
    T₀ hα hF

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHeatMildSolutionHs_contDiffOn_one_of_holder
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ}
    {K α : NNReal} (hα : 0 < α) (hF : HolderWith K α F) :
    ContDiffOn ℝ 1
      (tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ F)
      (Set.Ioi 0) := by
  let b := Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (I := I) (M := M)
    (g := g) (r := r) (s := s) σ
  refine ContDiffOn.congr (abstractSpectralDuhamel_contDiffOn_one_of_holder b
    (fun i => TensorHeatEquation.tensor_lambda_nonneg (I := I) (M := M) i) T₀ hα hF) ?_
  intro t ht
  exact tensorHeatMildSolutionHs_eq_abstractSpectralDuhamel
    (I := I) (M := M) g r s σ T₀ F ht.le

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHeatMildSolutionHsHolderDeriv_coeff_of_holderOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ}
    {T : ℝ} {K α : NNReal} (hα : 0 < α)
    (hF : HolderOnWith K α F (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    (tensorHeatMildSolutionHsHolderDeriv (I := I) (M := M)
      g r s σ T₀ F t).coeff i =
      -(TensorEigenIdx.lambda (I := I) (M := M) i) *
          (tensorHeatMildSolutionHs (I := I) (M := M)
            g r s σ T₀ F t).coeff i +
        (F t).coeff i := by
  let b := Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (I := I) (M := M)
    (g := g) (r := r) (s := s) σ
  have hrepr := abstractSpectralDuhamelHolderDeriv_repr_apply_of_holderOn b
    (fun j => TensorHeatEquation.tensor_lambda_nonneg (I := I) (M := M) j) T₀ hα hF ht i
  rw [← tensorHeatMildSolutionHs_eq_abstractSpectralDuhamel
    (I := I) (M := M) g r s σ T₀ F ht.1.le] at hrepr
  simp only [b, Spectral.Tensor.SobolevScale.Embedding.tensorHsHilbertBasis_repr_apply_apply] at hrepr
  have hsqrt_ne : Real.sqrt
      (Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ) ≠ 0 :=
    (Real.sqrt_pos.mpr
      (Spectral.Tensor.SobolevScale.tensorSobolevWeight_pos (I := I) (M := M) i σ)).ne'
  apply mul_left_cancel₀ hsqrt_ne
  simpa only [tensorHeatMildSolutionHsHolderDeriv, mul_add, mul_left_comm] using hrepr

def tensorHeatMildSolutionHsLiftOfHolderOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {T : ℝ} {K α : NNReal} (hα : 0 < α)
    (hF : HolderOnWith K α F (Set.Icc 0 T))
    (t : ℝ) (ht : t ∈ Set.Ioo 0 T) :
    Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (σ + 2) := by
  let U := tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ F t
  let D := tensorHeatMildSolutionHsHolderDeriv (I := I) (M := M)
    g r s σ T₀ F t
  let Z := U - D + F t
  have hZcoeff : ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
      Z.coeff i =
        (1 + TensorEigenIdx.lambda (I := I) (M := M) i) * U.coeff i := by
    intro i
    simp only [Z, sub_eq_add_neg, Spectral.Tensor.SobolevScale.TensorHs.add_coeff, Spectral.Tensor.SobolevScale.TensorHs.neg_coeff]
    rw [tensorHeatMildSolutionHsHolderDeriv_coeff_of_holderOn
      (I := I) (M := M) g r s σ T₀ hα hF ht]
    ring
  exact tensorHsAddTwoOfOneAddLambdaMul (I := I) (M := M) σ U Z hZcoeff

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem tensorHeatMildSolutionHsLiftOfHolderOn_coeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {T : ℝ} {K α : NNReal} (hα : 0 < α)
    (hF : HolderOnWith K α F (Set.Icc 0 T))
    (t : ℝ) (ht : t ∈ Set.Ioo 0 T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    (tensorHeatMildSolutionHsLiftOfHolderOn (I := I) (M := M)
      g r s σ T₀ F hα hF t ht).coeff i =
      (tensorHeatMildSolutionHs (I := I) (M := M)
        g r s σ T₀ F t).coeff i :=
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsInclusion_tensorHeatMildSolutionHsLiftOfHolderOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {T : ℝ} {K α : NNReal} (hα : 0 < α)
    (hF : HolderOnWith K α F (Set.Icc 0 T))
    (t : ℝ) (ht : t ∈ Set.Ioo 0 T) :
    Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s) (show σ ≤ σ + 2 by linarith)
        (tensorHeatMildSolutionHsLiftOfHolderOn (I := I) (M := M)
          g r s σ T₀ F hα hF t ht) =
      tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ F t := by
  apply Spectral.Tensor.SobolevScale.TensorHs.ext
  funext i
  rw [Spectral.Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply,
    tensorHeatMildSolutionHsLiftOfHolderOn_coeff]

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHeatMildSolutionHsHolderDeriv_eq_tensorScaleLaplacian_add_of_holderOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ}
    {T : ℝ} {K α : NNReal} (hα : 0 < α)
    (hF : HolderOnWith K α F (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    tensorHeatMildSolutionHsHolderDeriv (I := I) (M := M)
        g r s σ T₀ F t =
      tensorScaleLaplacian (I := I) (M := M) σ
          (tensorHeatMildSolutionHsLiftOfHolderOn (I := I) (M := M)
            g r s σ T₀ F hα hF t ht) + F t := by
  apply Spectral.Tensor.SobolevScale.TensorHs.ext
  funext i
  rw [tensorHeatMildSolutionHsHolderDeriv_coeff_of_holderOn
      (I := I) (M := M) g r s σ T₀ hα hF ht]
  change _ =
    (tensorScaleLaplacian (I := I) (M := M) σ
      (tensorHeatMildSolutionHsLiftOfHolderOn (I := I) (M := M)
        g r s σ T₀ F hα hF t ht)).coeff i + (F t).coeff i
  rw [tensorScaleLaplacian_coeff,
    tensorHeatMildSolutionHsLiftOfHolderOn_coeff]

omit [NeZero (Module.finrank ℝ E)] in
private theorem tensorHeatMildSolutionHs_hasDerivAt_holderOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ}
    {T : ℝ} {K α : NNReal} (hα : 0 < α)
    (hF : HolderOnWith K α F (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt
      (tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ F)
      (tensorHeatMildSolutionHsHolderDeriv (I := I) (M := M)
        g r s σ T₀ F t) t := by
  let b := Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (I := I) (M := M)
    (g := g) (r := r) (s := s) σ
  have habstract := abstractSpectralDuhamel_hasDerivAt_of_holderOn b
    (fun i => TensorHeatEquation.tensor_lambda_nonneg (I := I) (M := M) i) T₀ hα hF ht
  have heq :
      tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ F =ᶠ[nhds t]
        abstractSpectralDuhamel b
          (fun i => TensorHeatEquation.tensor_lambda_nonneg (I := I) (M := M) i) T₀ F := by
    filter_upwards [Ioi_mem_nhds ht.1] with q hq
    exact tensorHeatMildSolutionHs_eq_abstractSpectralDuhamel
      (I := I) (M := M) g r s σ T₀ F hq.le
  simpa only [b, tensorHeatMildSolutionHsHolderDeriv] using
    habstract.congr_of_eventuallyEq heq

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHeatMildSolutionHs_hasDerivAt_of_holderOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ}
    {T : ℝ} {K α : NNReal} (hα : 0 < α)
    (hF : HolderOnWith K α F (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt
      (tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ F)
      (tensorScaleLaplacian (I := I) (M := M) σ
          (tensorHeatMildSolutionHsLiftOfHolderOn (I := I) (M := M)
            g r s σ T₀ F hα hF t ht) + F t) t := by
  have hcandidate := tensorHeatMildSolutionHs_hasDerivAt_holderOn
    (I := I) (M := M) g r s σ T₀ hα hF ht
  apply hcandidate.congr_deriv
  exact tensorHeatMildSolutionHsHolderDeriv_eq_tensorScaleLaplacian_add_of_holderOn
    (I := I) (M := M) g r s σ T₀ hα hF ht

omit [NeZero (Module.finrank ℝ E)] in
theorem deriv_tensorHeatMildSolutionHs_eq_tensorScaleLaplacian_add_of_holderOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ}
    {T : ℝ} {K α : NNReal} (hα : 0 < α)
    (hF : HolderOnWith K α F (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    deriv (tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ F) t =
      tensorScaleLaplacian (I := I) (M := M) σ
          (tensorHeatMildSolutionHsLiftOfHolderOn (I := I) (M := M)
            g r s σ T₀ F hα hF t ht) + F t :=
  (tensorHeatMildSolutionHs_hasDerivAt_of_holderOn
    (I := I) (M := M) g r s σ T₀ hα hF ht).deriv

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHeatMildSolutionHs_differentiableOn_of_holderOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ}
    {T : ℝ} {K α : NNReal} (hα : 0 < α)
    (hF : HolderOnWith K α F (Set.Icc 0 T)) :
    DifferentiableOn ℝ
      (tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ F)
      (Set.Ioo 0 T) := by
  intro t ht
  exact (tensorHeatMildSolutionHs_hasDerivAt_of_holderOn
    (I := I) (M := M) g r s σ T₀ hα hF ht).differentiableAt.differentiableWithinAt

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHeatMildSolutionHsHolderDeriv_continuousOn_of_holderOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ}
    {T : ℝ} {K α : NNReal} (hα : 0 < α)
    (hF : HolderOnWith K α F (Set.Icc 0 T)) :
    ContinuousOn
      (tensorHeatMildSolutionHsHolderDeriv (I := I) (M := M)
        g r s σ T₀ F)
      (Set.Ioo 0 T) := by
  let b := Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (I := I) (M := M)
    (g := g) (r := r) (s := s) σ
  change ContinuousOn
    (abstractSpectralDuhamelHolderDeriv b
      (fun i => TensorHeatEquation.tensor_lambda_nonneg (I := I) (M := M) i) T₀ F)
    (Set.Ioo 0 T)
  exact abstractSpectralDuhamelHolderDeriv_continuousOn_of_holderOn b
    (fun i => TensorHeatEquation.tensor_lambda_nonneg (I := I) (M := M) i)
    T₀ hα hF

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHeatMildSolutionHs_contDiffOn_one_of_holderOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ}
    {T : ℝ} {K α : NNReal} (hα : 0 < α)
    (hF : HolderOnWith K α F (Set.Icc 0 T)) :
    ContDiffOn ℝ 1
      (tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ F)
      (Set.Ioo 0 T) := by
  let b := Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (I := I) (M := M)
    (g := g) (r := r) (s := s) σ
  refine ContDiffOn.congr (abstractSpectralDuhamel_contDiffOn_one_of_holderOn b
    (fun i => TensorHeatEquation.tensor_lambda_nonneg (I := I) (M := M) i) T₀ hα hF) ?_
  intro t ht
  exact tensorHeatMildSolutionHs_eq_abstractSpectralDuhamel
    (I := I) (M := M) g r s σ T₀ F ht.1.le

end TensorHeat.Duhamel

end Parabolic
end Analysis
end DifferentialGeometry

end

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial
open DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Basic
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

namespace TensorHeat.Duhamel

def tensorHeatMildSolutionHsDeriv
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (F F' : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ) (t : ℝ) :
    Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ :=
  abstractSpectralDuhamelDeriv
    (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (I := I) (M := M)
      (g := g) (r := r) (s := s) σ)
    (fun i => TensorHeatEquation.tensor_lambda_nonneg (I := I) (M := M) i) T₀ F F' t

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHeatMildSolutionHsDeriv_coeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {F F' : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ}
    (hF : ∀ q, HasDerivAt F (F' q) q) (hF' : Continuous F')
    {t : ℝ} (ht : 0 < t) (i : TensorEigenIdx (I := I) (M := M) g r s) :
    (tensorHeatMildSolutionHsDeriv (I := I) (M := M)
      g r s σ T₀ F F' t).coeff i =
      -(TensorEigenIdx.lambda (I := I) (M := M) i) *
          (tensorHeatMildSolutionHs (I := I) (M := M)
            g r s σ T₀ F t).coeff i +
        (F t).coeff i := by
  have hrepr := abstractSpectralDuhamelDeriv_repr_apply
    (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (I := I) (M := M)
      (g := g) (r := r) (s := s) σ)
    (fun j => TensorHeatEquation.tensor_lambda_nonneg (I := I) (M := M) j) T₀ hF hF' ht i
  rw [← tensorHeatMildSolutionHs_eq_abstractSpectralDuhamel
    (I := I) (M := M) g r s σ T₀ F ht.le] at hrepr
  simp only [Spectral.Tensor.SobolevScale.Embedding.tensorHsHilbertBasis_repr_apply_apply] at hrepr
  have hsqrt_ne : Real.sqrt
      (Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ) ≠ 0 :=
    (Real.sqrt_pos.mpr
      (Spectral.Tensor.SobolevScale.tensorSobolevWeight_pos (I := I) (M := M) i σ)).ne'
  apply mul_left_cancel₀ hsqrt_ne
  exact hrepr.trans (by ring)

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHeatMildSolutionHs_hasDerivAt_tensorHeatMildSolutionHsDeriv
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {F F' : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ}
    (hF : ∀ q, HasDerivAt F (F' q) q) (hF' : Continuous F')
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ F)
      (tensorHeatMildSolutionHsDeriv (I := I) (M := M)
        g r s σ T₀ F F' t) t := by
  let b := Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (I := I) (M := M)
    (g := g) (r := r) (s := s) σ
  have habstract := abstractSpectralDuhamel_hasDerivAt_of_hasDerivAt b
    (fun i => TensorHeatEquation.tensor_lambda_nonneg (I := I) (M := M) i) T₀ hF hF' ht
  have heq :
      tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ F =ᶠ[𝓝 t]
        abstractSpectralDuhamel b
          (fun i => TensorHeatEquation.tensor_lambda_nonneg (I := I) (M := M) i) T₀ F := by
    exact Filter.Eventually.mono (Ioi_mem_nhds ht) fun q hq =>
      tensorHeatMildSolutionHs_eq_abstractSpectralDuhamel
        (I := I) (M := M) g r s σ T₀ F hq.le
  exact habstract.congr_of_eventuallyEq heq

def tensorHeatMildSolutionHsLiftOfHasDerivAt
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (F F' : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (hF : ∀ q, HasDerivAt F (F' q) q) (hF' : Continuous F')
    (t : ℝ) (ht : 0 < t) :
    Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (σ + 2) := by
  let U := tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ F t
  let D := tensorHeatMildSolutionHsDeriv (I := I) (M := M)
    g r s σ T₀ F F' t
  let Z := U - D + F t
  have hZcoeff : ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
      Z.coeff i =
        (1 + TensorEigenIdx.lambda (I := I) (M := M) i) * U.coeff i := by
    intro i
    simp only [Z, sub_eq_add_neg, Spectral.Tensor.SobolevScale.TensorHs.add_coeff, Spectral.Tensor.SobolevScale.TensorHs.neg_coeff]
    rw [tensorHeatMildSolutionHsDeriv_coeff
      (I := I) (M := M) g r s σ T₀ hF hF' ht]
    ring
  exact tensorHsAddTwoOfOneAddLambdaMul (I := I) (M := M) σ U Z hZcoeff

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem tensorHeatMildSolutionHsLiftOfHasDerivAt_coeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (F F' : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (hF : ∀ q, HasDerivAt F (F' q) q) (hF' : Continuous F')
    (t : ℝ) (ht : 0 < t) (i : TensorEigenIdx (I := I) (M := M) g r s) :
    (tensorHeatMildSolutionHsLiftOfHasDerivAt (I := I) (M := M)
      g r s σ T₀ F F' hF hF' t ht).coeff i =
      (tensorHeatMildSolutionHs (I := I) (M := M)
        g r s σ T₀ F t).coeff i :=
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsInclusion_tensorHeatMildSolutionHsLiftOfHasDerivAt
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (F F' : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (hF : ∀ q, HasDerivAt F (F' q) q) (hF' : Continuous F')
    (t : ℝ) (ht : 0 < t) :
    Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s) (show σ ≤ σ + 2 by linarith)
        (tensorHeatMildSolutionHsLiftOfHasDerivAt (I := I) (M := M)
          g r s σ T₀ F F' hF hF' t ht) =
      tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ F t := by
  apply Spectral.Tensor.SobolevScale.TensorHs.ext
  funext i
  rw [Spectral.Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply,
    tensorHeatMildSolutionHsLiftOfHasDerivAt_coeff]

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHeatMildSolutionHs_hasDerivAt_of_hasDerivAt
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {F F' : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ}
    (hF : ∀ q, HasDerivAt F (F' q) q) (hF' : Continuous F')
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ F)
      (tensorScaleLaplacian (I := I) (M := M) σ
          (tensorHeatMildSolutionHsLiftOfHasDerivAt (I := I) (M := M)
            g r s σ T₀ F F' hF hF' t ht) + F t) t := by
  have haux := tensorHeatMildSolutionHs_hasDerivAt_tensorHeatMildSolutionHsDeriv
    (I := I) (M := M) g r s σ T₀ hF hF' ht
  apply haux.congr_deriv
  apply Spectral.Tensor.SobolevScale.TensorHs.ext
  funext i
  rw [tensorHeatMildSolutionHsDeriv_coeff
      (I := I) (M := M) g r s σ T₀ hF hF' ht]
  simp only [Spectral.Tensor.SobolevScale.TensorHs.add_coeff, tensorScaleLaplacian_coeff,
    tensorHeatMildSolutionHsLiftOfHasDerivAt_coeff]

omit [NeZero (Module.finrank ℝ E)] in
theorem deriv_tensorHeatMildSolutionHs_eq_tensorScaleLaplacian_add_of_hasDerivAt
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {F F' : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ}
    (hF : ∀ q, HasDerivAt F (F' q) q) (hF' : Continuous F')
    {t : ℝ} (ht : 0 < t) :
    deriv (tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ F) t =
      tensorScaleLaplacian (I := I) (M := M) σ
          (tensorHeatMildSolutionHsLiftOfHasDerivAt (I := I) (M := M)
            g r s σ T₀ F F' hF hF' t ht) + F t :=
  (tensorHeatMildSolutionHs_hasDerivAt_of_hasDerivAt
    (I := I) (M := M) g r s σ T₀ hF hF' ht).deriv

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHeatMildSolutionHs_differentiableOn_of_hasDerivAt
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {F F' : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ}
    (hF : ∀ q, HasDerivAt F (F' q) q) (hF' : Continuous F') :
    DifferentiableOn ℝ
      (tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ F)
      (Set.Ioi 0) := by
  intro t ht
  exact (tensorHeatMildSolutionHs_hasDerivAt_of_hasDerivAt
    (I := I) (M := M) g r s σ T₀ hF hF' ht).differentiableAt.differentiableWithinAt

def tensorHeatMildSolutionHsLiftOfContDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (hF : ContDiff ℝ 1 F) (t : ℝ) (ht : 0 < t) :
    Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (σ + 2) :=
  tensorHeatMildSolutionHsLiftOfHasDerivAt (I := I) (M := M)
    g r s σ T₀ F (deriv F)
      (fun q => (hF.differentiable one_ne_zero q).hasDerivAt)
      hF.continuous_deriv_one t ht

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem tensorHeatMildSolutionHsLiftOfContDiff_coeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (hF : ContDiff ℝ 1 F) (t : ℝ) (ht : 0 < t)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    (tensorHeatMildSolutionHsLiftOfContDiff (I := I) (M := M)
      g r s σ T₀ F hF t ht).coeff i =
      (tensorHeatMildSolutionHs (I := I) (M := M)
        g r s σ T₀ F t).coeff i :=
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsInclusion_tensorHeatMildSolutionHsLiftOfContDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (hF : ContDiff ℝ 1 F) (t : ℝ) (ht : 0 < t) :
    Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s) (show σ ≤ σ + 2 by linarith)
        (tensorHeatMildSolutionHsLiftOfContDiff (I := I) (M := M)
          g r s σ T₀ F hF t ht) =
      tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ F t := by
  apply Spectral.Tensor.SobolevScale.TensorHs.ext
  funext i
  rw [Spectral.Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply,
    tensorHeatMildSolutionHsLiftOfContDiff_coeff]

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHeatMildSolutionHs_hasDerivAt_of_contDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ}
    (hF : ContDiff ℝ 1 F) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ F)
      (tensorScaleLaplacian (I := I) (M := M) σ
          (tensorHeatMildSolutionHsLiftOfContDiff (I := I) (M := M)
            g r s σ T₀ F hF t ht) + F t) t := by
  simpa only [tensorHeatMildSolutionHsLiftOfContDiff] using
    tensorHeatMildSolutionHs_hasDerivAt_of_hasDerivAt
      (I := I) (M := M) g r s σ T₀
      (fun q => (hF.differentiable one_ne_zero q).hasDerivAt)
      hF.continuous_deriv_one ht

omit [NeZero (Module.finrank ℝ E)] in
theorem deriv_tensorHeatMildSolutionHs_eq_tensorScaleLaplacian_add_of_contDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ}
    (hF : ContDiff ℝ 1 F) {t : ℝ} (ht : 0 < t) :
    deriv (tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ F) t =
      tensorScaleLaplacian (I := I) (M := M) σ
          (tensorHeatMildSolutionHsLiftOfContDiff (I := I) (M := M)
            g r s σ T₀ F hF t ht) + F t :=
  (tensorHeatMildSolutionHs_hasDerivAt_of_contDiff
    (I := I) (M := M) g r s σ T₀ hF ht).deriv

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHeatMildSolutionHs_differentiableOn_of_contDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (T₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    {F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ}
    (hF : ContDiff ℝ 1 F) :
    DifferentiableOn ℝ
      (tensorHeatMildSolutionHs (I := I) (M := M) g r s σ T₀ F)
      (Set.Ioi 0) := by
  intro t ht
  exact (tensorHeatMildSolutionHs_hasDerivAt_of_contDiff
    (I := I) (M := M) g r s σ T₀ hF ht).differentiableAt.differentiableWithinAt

end TensorHeat.Duhamel

end Parabolic
end Analysis
end DifferentialGeometry

end

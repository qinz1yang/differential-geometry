module

public import DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.Smoothing.Sobolev
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.HeatSemigroup.Basic
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert.Defs

@[expose] public section

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert.SmoothCcTensorHs

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Integration.L2.Hilbert
open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem tensorL2Coeff_tensorHeatSemigroup
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (u₀ : TensorL2 r s g)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) :
    Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)
        (tensorHeatSemigroup (I := I) (M := M) g r s t u₀) i =
      Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
        Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)
          u₀ i := by
  rw [Tensor.SobolevScale.tensorL2Coeff_eq_inner, Tensor.SobolevScale.tensorL2Coeff_eq_inner]
  exact tensorHeatSemigroup_inner_eigenbasis
    (I := I) (M := M) g r s ht u₀ i

def baseHZero (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u₀ : TensorL2 r s g) :
    Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s 0 :=
  (Tensor.SobolevScale.tensorHsZeroEquivL2 (I := I) (M := M)
    (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)).symm u₀

private lemma baseHZero_coeff (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u₀ : TensorL2 r s g) (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) :
    (baseHZero (I := I) (M := M) g r s u₀).coeff i =
      Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)
        u₀ i :=
  Tensor.SobolevScale.tensorHsZeroEquivL2_symm_coeff (I := I) (M := M) _ u₀ i

def tensorHeatSemigroupHs (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (σ : ℝ) {t : ℝ} (ht : 0 < t) (u₀ : TensorL2 r s g) :
    Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ :=
  Tensor.SobolevScale.TensorHs.heatHsFun (I := I) (M := M) σ ht
    (baseHZero (I := I) (M := M) g r s u₀)

@[simp] theorem tensorHeatSemigroupHs_coeff (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (σ : ℝ) {t : ℝ} (ht : 0 < t) (u₀ : TensorL2 r s g)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) :
    (tensorHeatSemigroupHs (I := I) (M := M) g r s σ ht u₀).coeff i =
      Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
        Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)
          u₀ i := by
  unfold tensorHeatSemigroupHs
  rw [Tensor.SobolevScale.TensorHs.heatHsFun_coeff, baseHZero_coeff]

theorem heat_semigroup_into_tensorHs (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {σ : ℝ} (hσ : 0 ≤ σ) {t : ℝ} (ht : 0 < t) (u₀ : TensorL2 r s g) :
    Tensor.SobolevScale.tensorHsToL2 (I := I) (M := M) (g := g) (r := r) (s := s)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)
        hσ (tensorHeatSemigroupHs (I := I) (M := M) g r s σ ht u₀) =
      tensorHeatSemigroup (I := I) (M := M) g r s t u₀ := by
  set h_compact :=
    tensorResolventL2_isCompactOperator (I := I) (M := M) g r s
    with hcompact_def
  refine (Tensor.Spectrum.tensorResolventHilbertEigenbasisSigma
    (I := I) (M := M) h_compact).repr.injective ?_
  ext i
  have hlhs :
      ((Tensor.Spectrum.tensorResolventHilbertEigenbasisSigma
          (I := I) (M := M) h_compact).repr
        (Tensor.SobolevScale.tensorHsToL2 (I := I) (M := M) (g := g) (r := r) (s := s)
          h_compact hσ (tensorHeatSemigroupHs (I := I) (M := M) g r s σ ht u₀))) i =
        Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
          Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) h_compact u₀ i := by
    have h := Tensor.SobolevScale.tensorHsToL2_tensorL2Coeff
      (I := I) (M := M) (h_compact := h_compact) hσ
      (tensorHeatSemigroupHs (I := I) (M := M) g r s σ ht u₀) i
    rw [tensorHeatSemigroupHs_coeff] at h
    simpa only [Tensor.SobolevScale.tensorL2Coeff] using h
  have hrhs :
      ((Tensor.Spectrum.tensorResolventHilbertEigenbasisSigma
          (I := I) (M := M) h_compact).repr
        (tensorHeatSemigroup (I := I) (M := M) g r s t u₀)) i =
        Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
          Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) h_compact u₀ i := by
    have h := tensorL2Coeff_tensorHeatSemigroup
      (I := I) (M := M) g r s ht.le u₀ i
    simpa only [Tensor.SobolevScale.tensorL2Coeff] using h
  rw [hlhs, hrhs]

theorem heat_semigroup_into_all_tensorHs (g : SmoothRiemannianMetric I M)
    (r s : ℕ) {t : ℝ} (ht : 0 < t) (u₀ : TensorL2 r s g) :
    ∀ σ : ℝ, ∀ hσ : 0 ≤ σ,
      ∃ v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ,
        Tensor.SobolevScale.tensorHsToL2 (I := I) (M := M) (g := g) (r := r) (s := s)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) g r s) hσ v =
          tensorHeatSemigroup (I := I) (M := M) g r s t u₀ :=
  fun σ hσ =>
    ⟨tensorHeatSemigroupHs (I := I) (M := M) g r s σ ht u₀,
      heat_semigroup_into_tensorHs (I := I) (M := M) g r s hσ ht u₀⟩

def SpectralSmoothRealizesAsSmooth (g : SmoothRiemannianMetric I M)
    (r s : ℕ) : Prop :=
  ∀ u : TensorL2 r s g,
    (∀ σ : ℝ, ∀ hσ : 0 ≤ σ,
      ∃ v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ,
        Tensor.SobolevScale.tensorHsToL2 (I := I) (M := M) (g := g) (r := r) (s := s)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) g r s) hσ v = u) →
    ∃ T : Integration.L2.SmoothSections.SmoothCcTensor g r s, (T : TensorL2 r s g) = u

theorem spectral_smooth_realization_reduction
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (h_gate : SpectralSmoothRealizesAsSmooth (I := I) (M := M) g r s)
    {t : ℝ} (ht : 0 < t) (u₀ : TensorL2 r s g) :
    ∃ T : Integration.L2.SmoothSections.SmoothCcTensor g r s,
      (T : TensorL2 r s g) =
        tensorHeatSemigroup (I := I) (M := M) g r s t u₀ :=
  h_gate _ (fun σ hσ =>
    ⟨tensorHeatSemigroupHs (I := I) (M := M) g r s σ ht u₀,
      heat_semigroup_into_tensorHs (I := I) (M := M) g r s hσ ht u₀⟩)

end Spectral
end Analysis
end DifferentialGeometry

end

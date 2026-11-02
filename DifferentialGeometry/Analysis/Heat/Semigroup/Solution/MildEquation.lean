import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import DifferentialGeometry.Analysis.Heat.Semigroup.Solution.Duhamel
import DifferentialGeometry.Analysis.Parabolic.AbstractSemigroup.Spectral.Duhamel
import DifferentialGeometry.Analysis.Parabolic.AbstractSemigroup.Spectral.DuhamelTimeRegularity

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace HeatEquation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Parabolic

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

private lemma continuous_inner_basis_apply
    (g : SmoothRiemannianMetric I M)
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : Continuous f) (i : EigenIdx (I := I) (M := M) g) :
    Continuous (fun s : ℝ =>
      ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i, f s⟫_ℝ) := by
  set b := resolventHilbertEigenbasisSigma (I := I) (M := M) g
  have h_innerCLM := (innerSL (𝕜 := ℝ)
      (E := Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) (b i)).continuous
  have h_eq : (fun s : ℝ => ⟪b i, f s⟫_ℝ) =
      (fun s : ℝ => (innerSL (𝕜 := ℝ)
        (E := Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) (b i)) (f s)) := by
    funext s; rw [innerSL_apply_apply]
  rw [h_eq]
  exact h_innerCLM.comp hf

private lemma intervalIntegrable_inner_basis_apply
    (g : SmoothRiemannianMetric I M)
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : Continuous f) (i : EigenIdx (I := I) (M := M) g)
    (a b' : ℝ) :
    IntervalIntegrable
      (fun s : ℝ =>
        ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i, f s⟫_ℝ)
      MeasureTheory.volume a b' :=
  (continuous_inner_basis_apply (I := I) (M := M) g hf i).intervalIntegrable a b'

private theorem mildSolution_eq_abstractSpectralDuhamel
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (t : ℝ) :
    mildSolution (I := I) (M := M) g u_0 f t =
      abstractSpectralDuhamel
        (resolventHilbertEigenbasisSigma (I := I) (M := M) g)
        (fun i => lambda_nonneg (I := I) (M := M) (g := g) i) u_0 f t := by
  rfl

theorem mildSolution_inner_basis
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : Continuous f) {t : ℝ} (ht : 0 ≤ t)
    (i : EigenIdx (I := I) (M := M) g) :
    ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
      mildSolution (I := I) (M := M) g u_0 f t⟫_ℝ =
      Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) *
        ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i, u_0⟫_ℝ +
      ∫ s in (0 : ℝ)..t,
        Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * (t - s)) *
          ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i, f s⟫_ℝ := by
  let b := resolventHilbertEigenbasisSigma (I := I) (M := M) g
  let hlam : ∀ i, 0 ≤ EigenIdx.lambda (I := I) (M := M) (g := g) i :=
    fun i => lambda_nonneg (I := I) (M := M) (g := g) i
  have hsol : mildSolution (I := I) (M := M) g u_0 f =
      abstractSpectralDuhamel b hlam u_0 f := by
    funext s
    exact mildSolution_eq_abstractSpectralDuhamel (I := I) (M := M) g u_0 f s
  have h := abstractSpectralDuhamel_repr_apply
    (b := b) (lam := fun i => EigenIdx.lambda (I := I) (M := M) (g := g) i)
    hlam u_0 hf ht i
  rw [← hsol] at h
  simpa only [b.repr_apply_apply] using h

theorem hasDerivAt_mildSolution_inner_basis
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : Continuous f) {t : ℝ} (ht : 0 < t)
    (i : EigenIdx (I := I) (M := M) g) :
    HasDerivAt
      (fun s : ℝ =>
        ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
          mildSolution (I := I) (M := M) g u_0 f s⟫_ℝ)
      (-(EigenIdx.lambda (I := I) (M := M) i) *
        ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
          mildSolution (I := I) (M := M) g u_0 f t⟫_ℝ +
        ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i, f t⟫_ℝ)
      t := by
  let b := resolventHilbertEigenbasisSigma (I := I) (M := M) g
  let hlam : ∀ i, 0 ≤ EigenIdx.lambda (I := I) (M := M) (g := g) i :=
    fun i => lambda_nonneg (I := I) (M := M) (g := g) i
  have hsol : mildSolution (I := I) (M := M) g u_0 f =
      abstractSpectralDuhamel b hlam u_0 f := by
    funext s
    exact mildSolution_eq_abstractSpectralDuhamel (I := I) (M := M) g u_0 f s
  have h := abstractSpectralDuhamel_hasDerivAt_repr_apply
    (b := b) (lam := fun i => EigenIdx.lambda (I := I) (M := M) (g := g) i)
    hlam u_0 hf ht i
  rw [← hsol] at h
  simpa only [b.repr_apply_apply] using h

end HeatEquation
end Analysis
end DifferentialGeometry

end

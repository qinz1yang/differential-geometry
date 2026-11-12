module

public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import DifferentialGeometry.Geometry.Comparison.Volume.Entropy
public import DifferentialGeometry.Geometry.Metric.PositiveApproximation

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.Analysis.Sobolev.Entropy

open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Curvature MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open scoped _root_.Manifold ContDiff ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

private lemma exists_entropyTest_approx [I.Boundaryless] [Nonempty M]
    (g : SmoothRiemannianMetric I M)
    (hdim : 2 ≤ Module.finrank ℝ E) {tau : ℝ} (htau : 0 < tau)
    (hRc : Continuous (fun x : M => metricScalarAt g x))
    (w : EntropyTest g) {eps : ℝ} (heps : 0 < eps) :
    ∃ W' : EntropyTest g, ContMDiff I 𝓘(ℝ, ℝ) ∞ W'.value ∧
      (∀ x : M, 0 < W'.value x) ∧
      entropyValue g tau W' ≤ entropyValue g tau w + eps := by
  obtain ⟨v, hv, hmass, hbound⟩ :=
    HasWeakRiemannianGradLp.exists_smooth_normalized_wform_le (I := I) (M := M)
      (g := g) hdim w.weak_gradient w.value_memLp w.gradient_memLp w.normalized
      hRc tau (by linarith : 0 < eps / 2)
  have hvgradi : Integrable (fun x => g.inner x
      (DifferentialGeometry.Geometry.Operator.gradientFun (I := I) g v x)
      (DifferentialGeometry.Geometry.Operator.gradientFun (I := I) g v x))
      (riemannianVolumeMeasure I M g) :=
    integrable_metric_energy_of_memLp (I := I) (M := M) g
      (DifferentialGeometry.Analysis.Sobolev.Equivalence.memLp_g_norm_gradFun_smooth
        (I := I) (M := M) g 2 hv)
  obtain ⟨v', hv', hv'pos, hv'mass, hbound'⟩ :=
    DifferentialGeometry.RicciFlow.Entropy.exists_pos_wform (I := I) (M := M) g
      hv hmass hvgradi hRc (C := 0) (tau := tau) (δ := eps / 2) htau.le
      (by linarith : 0 < eps / 2)
  have hv'2 : MemLp v' 2 (riemannianVolumeMeasure I M g) :=
    (MemW1pIntrinsicLp_of_contMDiff (I := I) (M := M) g 2 hv').1
  have hgrad2 : MemLp (fun x => Real.sqrt
      (g.inner x (DifferentialGeometry.Geometry.Operator.gradFun g v' x)
        (DifferentialGeometry.Geometry.Operator.gradFun g v' x))) 2
      (riemannianVolumeMeasure I M g) :=
    DifferentialGeometry.Analysis.Sobolev.Equivalence.memLp_g_norm_gradFun_smooth
      (I := I) (M := M) g 2 hv'
  let W' : EntropyTest g :=
    { value := v'
      gradient := fun x => DifferentialGeometry.Geometry.Operator.gradFun g v' x
      value_memLp := hv'2
      weak_gradient := hasWeakRiemannianGradLp_gradFun_of_contMDiff (I := I) (M := M) hv'
      gradient_memLp := hgrad2
      nonnegative := Filter.Eventually.of_forall fun x => (hv'pos x).le
      normalized := hv'mass }
  refine ⟨W', hv', hv'pos, ?_⟩
  have hF' : entropyValue g tau W' =
      (∫ x, 4 * tau * g.inner x
          (DifferentialGeometry.Geometry.Operator.gradFun g v' x)
          (DifferentialGeometry.Geometry.Operator.gradFun g v' x) +
        tau * metricScalarAt g x * v' x ^ 2 - v' x ^ 2 * Real.log (v' x ^ 2)
        ∂(riemannianVolumeMeasure I M g)) -
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * tau) -
        Module.finrank ℝ E := rfl
  have hFw : entropyValue g tau w =
      (∫ x, 4 * tau * g.inner x (w.gradient x) (w.gradient x) +
        tau * metricScalarAt g x * w.value x ^ 2 - w.value x ^ 2 * Real.log (w.value x ^ 2)
        ∂(riemannianVolumeMeasure I M g)) -
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * tau) -
        Module.finrank ℝ E := rfl
  have hb' : (∫ x, 4 * tau * g.inner x
        (DifferentialGeometry.Geometry.Operator.gradFun g v' x)
        (DifferentialGeometry.Geometry.Operator.gradFun g v' x) +
      tau * metricScalarAt g x * v' x ^ 2 - v' x ^ 2 * Real.log (v' x ^ 2)
      ∂(riemannianVolumeMeasure I M g)) ≤
      (∫ x, 4 * tau * g.inner x
          (DifferentialGeometry.Geometry.Operator.gradFun g v x)
          (DifferentialGeometry.Geometry.Operator.gradFun g v x) +
        tau * metricScalarAt g x * v x ^ 2 - v x ^ 2 * Real.log (v x ^ 2)
        ∂(riemannianVolumeMeasure I M g)) + eps / 2 := by
    simpa only [zero_mul, add_zero,
      DifferentialGeometry.Geometry.Connection.gradient_eq_gradFun] using hbound'
  have hb : (∫ x, 4 * tau * g.inner x
        (DifferentialGeometry.Geometry.Operator.gradFun g v x)
        (DifferentialGeometry.Geometry.Operator.gradFun g v x) +
      tau * metricScalarAt g x * v x ^ 2 - v x ^ 2 * Real.log (v x ^ 2)
      ∂(riemannianVolumeMeasure I M g)) ≤
      (∫ x, 4 * tau * g.inner x (w.gradient x) (w.gradient x) +
        tau * metricScalarAt g x * w.value x ^ 2 - w.value x ^ 2 * Real.log (w.value x ^ 2)
        ∂(riemannianVolumeMeasure I M g)) + eps / 2 := hbound
  rw [hF', hFw]
  linarith

theorem muSobolev_eq_muSmooth [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (hdim : 2 ≤ Module.finrank ℝ E)
    {tau : ℝ} (htau : 0 < tau) :
    muSobolev g tau = muSmooth g tau := by
  have hRc : Continuous (fun x : M => metricScalarAt g x) :=
    (metricScalar_smooth (I := I) (M := M) g).continuous
  have hle : muSobolev g tau ≤ muSmooth g tau := by
    unfold muSobolev muSmooth
    refine le_iInf fun w => le_iInf fun h1 => le_iInf fun h2 => ?_
    exact iInf_le (fun w : EntropyTest g => (entropyValue g tau w : EReal)) w
  by_cases hM : Nonempty M
  · have hMne : Nonempty M := hM
    have hge : muSmooth g tau ≤ muSobolev g tau := by
      unfold muSobolev muSmooth
      refine le_iInf fun w : EntropyTest g => ?_
      by_contra hcon
      rw [not_le] at hcon
      obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.mp hcon
      have hwlt : entropyValue g tau w < r := EReal.coe_lt_coe_iff.mp hr1
      obtain ⟨W', hW'smooth, hW'pos, hW'le⟩ :=
        exists_entropyTest_approx (I := I) (M := M) g hdim htau hRc w
          (eps := (r - entropyValue g tau w) / 2) (by linarith)
      have hW'r : entropyValue g tau W' < r := by linarith
      have hchain : (r : EReal) < (entropyValue g tau W' : EReal) :=
        lt_of_lt_of_le hr2 (le_trans (iInf_le _ W')
          (le_trans (iInf_le _ hW'smooth) (iInf_le _ hW'pos)))
      exact absurd hchain (not_lt_of_ge (EReal.coe_le_coe hW'r.le))
    exact le_antisymm hle hge
  · have hMempty : IsEmpty M := not_nonempty_iff.mp hM
    have hempty : IsEmpty (EntropyTest g) := ⟨fun w => by
      have hμ : riemannianVolumeMeasure I M g = 0 :=
        MeasureTheory.Measure.eq_zero_of_isEmpty (riemannianVolumeMeasure I M g)
      have hz : (∫ x, w.value x ^ 2 ∂(riemannianVolumeMeasure I M g)) = 0 := by
        rw [hμ]
        simp
      have hnorm := w.normalized
      rw [hz] at hnorm
      exact zero_ne_one hnorm⟩
    have h1 : muSobolev g tau = ⊤ := by
      unfold muSobolev
      exact iInf_of_empty _
    have h2 : muSmooth g tau = ⊤ := by
      unfold muSmooth
      exact iInf_of_empty _
    rw [h1, h2]

end DifferentialGeometry.Analysis.Sobolev.Entropy

end

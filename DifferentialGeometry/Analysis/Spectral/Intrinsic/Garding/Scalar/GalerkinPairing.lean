module

public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Pairing.FiniteSpectral
public import DifferentialGeometry.Analysis.Elliptic.LaplacianDifference.TameBound

public section

open DifferentialGeometry.Analysis.Spectral

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]


theorem cc_finite_diss
    (q h : SmoothRiemannianMetric I M)
    (k : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      h.inner y v w = q.inner y v w + k y v w)
    (hsmall :
      DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound
        (I := I) q k ((1 : ℝ) / 4)) (n : ℕ) :
    ∃ Cmid : ℝ, 0 ≤ Cmid ∧
      ∀ (T : Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 0)
        (hT : (Function.support T.coeff).Finite),
        2 * ∑ i ∈ hT.toFinset,
            Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
              (T.coeff i *
                Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
                  (tensorResolventL2_isCompactOperator
                    (I := I) (M := M) q 0 0)
                  (SmoothCcTensor.toL2
                    (scalarLapDiffCc (I := I) q h
                      (tensorHsSmoothRepr (I := I) (M := M) T hT))) i) ≤
          ((5 : ℝ) / 3) *
              (∑ i ∈ hT.toFinset,
                Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i ((n + 1 : ℕ) : ℝ) *
                  (T.coeff i) ^ 2) +
            Cmid *
              (∑ i ∈ hT.toFinset,
                Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
                  (T.coeff i) ^ 2) := by
  classical
  obtain ⟨Cmid, hCmid_nn, hmain⟩ :=
    DifferentialGeometry.Analysis.Elliptic.exists_tame_bound_scalarLaplacianDifference
      (I := I) (M := M) q h k htie
      (by norm_num : ((1 : ℝ) / 4) < 1)
      (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4) hsmall (le_refl _) n
  refine ⟨Cmid, hCmid_nn, ?_⟩
  intro T hT
  let U : SmoothCcTensor q 0 0 :=
    tensorHsSmoothRepr (I := I) (M := M) T hT
  let A : SmoothCcTensor q 0 0 := scalarLapDiffCc (I := I) q h U
  let hc := tensorResolventL2_isCompactOperator (I := I) (M := M) q 0 0
  have hrepr
      (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
        (I := I) (M := M) q 0 0) :
      Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) hc (SmoothCcTensor.toL2 U) i =
        T.coeff i := by
    dsimp only [U]
    rw [SmoothCcTensor.toL2_apply,
      tensorHsSmoothRepr_toL2 (I := I) (M := M) (le_refl (0 : ℝ)) T hT,
      Tensor.SobolevScale.tensorHsToL2_tensorL2Coeff (I := I) (M := M) (le_refl (0 : ℝ))]
  have hhs (m : ℕ) :
      CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (m : ℝ) U =
        Tensor.SobolevScale.tensorHsOfFiniteSupport (I := I) (M := M) (m : ℝ) T.coeff hT := by
    apply Tensor.SobolevScale.TensorHs.ext
    funext i
    rw [CovariantJet.ccTensorToHs_coeff, Tensor.SobolevScale.tensorHsOfFiniteSupport_coeff]
    exact hrepr i
  have henergy (m : ℕ) :
      ‖Tensor.SobolevScale.tensorHsOfFiniteSupport (I := I) (M := M) (m : ℝ) T.coeff hT‖ ^ 2 =
        ∑ i ∈ hT.toFinset,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (m : ℝ) * (T.coeff i) ^ 2 := by
    rw [Tensor.SobolevScale.TensorHs.norm_sq_eq_tsum]
    simp only [Tensor.SobolevScale.tensorHsOfFiniteSupport_coeff]
    rw [tsum_eq_sum (s := hT.toFinset)]
    intro i hi
    have hcoeff : T.coeff i = 0 := by
      by_contra hne
      exact hi (hT.mem_toFinset.mpr (Function.mem_support.mpr hne))
    norm_num [hcoeff]
  have hmain' :
      2 * Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) q 0 0
          (oneMinusConnLapSmoothIter (I := I) q 0 0 n U).toFun A.toFun ≤
        ((5 : ℝ) / 3) *
            (∑ i ∈ hT.toFinset,
              Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i ((n + 1 : ℕ) : ℝ) *
                (T.coeff i) ^ 2) +
          Cmid *
            (∑ i ∈ hT.toFinset,
              Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
                (T.coeff i) ^ 2) := by
    have h := hmain U
    rw [hhs (n + 1), hhs n, henergy (n + 1), henergy n] at h
    exact h
  have hpair := finite_cc_pair (I := I) (M := M) q 0 n T hT A
  rw [hpair]
  simpa only [U, A] using hmain'

theorem cc_a2_closure
    (q h : SmoothRiemannianMetric I M)
    (k : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      h.inner y v w = q.inner y v w + k y v w)
    (hsmall :
      DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound
        (I := I) q k ((1 : ℝ) / 4)) (n : ℕ) :
    ∃ Cmid : ℝ, 0 ≤ Cmid ∧
      ∀ (S : Finset
          (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
            (I := I) (M := M) q 0 0))
        (T : Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 0)
        (hT : (Function.support T.coeff).Finite),
        hT.toFinset ⊆ S →
          2 * ∑ i ∈ S,
              Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
                (T.coeff i *
                  Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
                    (tensorResolventL2_isCompactOperator
                      (I := I) (M := M) q 0 0)
                    (SmoothCcTensor.toL2
                      (scalarLapDiffCc (I := I) q h
                        (tensorHsSmoothRepr (I := I) (M := M) T hT))) i) ≤
            ((5 : ℝ) / 3) *
                (∑ i ∈ S,
                  Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i ((n + 1 : ℕ) : ℝ) *
                    (T.coeff i) ^ 2) +
              Cmid *
                (∑ i ∈ S,
                  Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
                    (T.coeff i) ^ 2) := by
  classical
  obtain ⟨Cmid, hCmid, hcore⟩ :=
    cc_finite_diss (I := I) (M := M) q h k htie hsmall n
  refine ⟨Cmid, hCmid, ?_⟩
  intro S T hT hsub
  let A : SmoothCcTensor q 0 0 :=
    scalarLapDiffCc (I := I) q h
      (tensorHsSmoothRepr (I := I) (M := M) T hT)
  have hcoeff {i} (hi : i ∉ hT.toFinset) : T.coeff i = 0 := by
    by_contra hne
    exact hi (hT.mem_toFinset.mpr (Function.mem_support.mpr hne))
  have hlhs :
      (∑ i ∈ hT.toFinset,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
            (T.coeff i * Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) q 0 0)
              (SmoothCcTensor.toL2 A) i)) =
        ∑ i ∈ S,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
            (T.coeff i * Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) q 0 0)
              (SmoothCcTensor.toL2 A) i) := by
    apply Finset.sum_subset hsub
    intro i _ hi
    rw [hcoeff hi, zero_mul, mul_zero]
  have hhi :
      (∑ i ∈ hT.toFinset,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i ((n + 1 : ℕ) : ℝ) *
            (T.coeff i) ^ 2) =
        ∑ i ∈ S,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i ((n + 1 : ℕ) : ℝ) *
            (T.coeff i) ^ 2 := by
    apply Finset.sum_subset hsub
    intro i _ hi
    norm_num [hcoeff hi]
  have hlo :
      (∑ i ∈ hT.toFinset,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
            (T.coeff i) ^ 2) =
        ∑ i ∈ S,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
            (T.coeff i) ^ 2 := by
    apply Finset.sum_subset hsub
    intro i _ hi
    norm_num [hcoeff hi]
  have h := hcore T hT
  rw [← hlhs, ← hhi, ← hlo]
  exact h

end DifferentialGeometry.Analysis.Spectral

end

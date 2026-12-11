module

public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Pairing.FiniteSpectral
public import DifferentialGeometry.Analysis.Sobolev.Absorption

public section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]


theorem cc_a1_uniform
    (q : SmoothRiemannianMetric I M)
    (ζ : ℝ → C^∞⟮I, M; ℝ⟯) {R K : Set ℝ}
    (hK : IsCompact K) (hKR : K ⊆ R)
    (hζ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : M × ℝ => (ζ p.2 : M → ℝ) p.1)
      ((Set.univ : Set M) ×ˢ R)) (n : ℕ) :
    ∃ Cmid : ℝ, 0 ≤ Cmid ∧
      ∀ t, t ∈ K →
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
                        (Tensor.CovGrad.Product.scalarSmul (I := I) (M := M) q 0 0 (ζ t)
                          (tensorHsSmoothRepr (I := I) (M := M) T hT))) i) ≤
              ((1 : ℝ) / 4) *
                  (∑ i ∈ S,
                    Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i
                        ((n + 1 : ℕ) : ℝ) *
                      (T.coeff i) ^ 2) +
                Cmid *
                  (∑ i ∈ S,
                    Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
                      (T.coeff i) ^ 2) := by
  classical
  obtain ⟨Cmid, hCmid_nn, hbound⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_absorption_bound_scalarMul
      (I := I) (M := M) q ζ hK hKR hζ n
  refine ⟨Cmid, hCmid_nn, ?_⟩
  intro t ht S T hT hsub
  let U : SmoothCcTensor q 0 0 :=
    tensorHsSmoothRepr (I := I) (M := M) T hT
  let A : SmoothCcTensor q 0 0 :=
    Tensor.CovGrad.Product.scalarSmul (I := I) (M := M) q 0 0 (ζ t) U
  have hboundU := hbound t ht U
  have hpair := finite_cc_pair (I := I) (M := M) q 0 n T hT A
  have hhiEnergy : ‖CovariantJet.ccTensorToHs (I := I) (M := M) q 0 ((n + 1 : ℕ) : ℝ) U‖ ^ 2 =
      ∑ i ∈ hT.toFinset,
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i ((n + 1 : ℕ) : ℝ) *
          (T.coeff i) ^ 2 := by
    simpa only [U] using
      finite_repr_norm (I := I) (M := M) q 0 (n + 1) T hT
  have hloEnergy : ‖CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (n : ℝ) U‖ ^ 2 =
      ∑ i ∈ hT.toFinset,
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
          (T.coeff i) ^ 2 := by
    simpa only [U] using
      finite_repr_norm (I := I) (M := M) q 0 n T hT
  have hcore :
      2 * ∑ i ∈ hT.toFinset,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
            (T.coeff i * Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) q 0 0)
              (SmoothCcTensor.toL2 A) i) ≤
        ((1 : ℝ) / 4) *
            (∑ i ∈ hT.toFinset,
              Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i
                  ((n + 1 : ℕ) : ℝ) * (T.coeff i) ^ 2) +
          Cmid *
            (∑ i ∈ hT.toFinset,
              Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
                (T.coeff i) ^ 2) := by
    have hhiEnergy' : ‖CovariantJet.ccTensorToHs (I := I) (M := M) q 0 ((n + 1 : ℕ) : ℝ)
        (tensorHsSmoothRepr (I := I) (M := M) T hT)‖ ^ 2 =
        ∑ i ∈ hT.toFinset,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i ((n + 1 : ℕ) : ℝ) *
            (T.coeff i) ^ 2 := by
      simpa only [U] using hhiEnergy
    have hloEnergy' : ‖CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (n : ℝ)
        (tensorHsSmoothRepr (I := I) (M := M) T hT)‖ ^ 2 =
        ∑ i ∈ hT.toFinset,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
            (T.coeff i) ^ 2 := by
      simpa only [U] using hloEnergy
    have hboundU' := hboundU
    dsimp only [U, A] at hboundU'
    rw [hhiEnergy', hloEnergy'] at hboundU'
    calc
      2 * ∑ i ∈ hT.toFinset,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
            (T.coeff i * Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) q 0 0)
              (SmoothCcTensor.toL2 (Tensor.CovGrad.Product.scalarSmul (I := I) (M := M) q 0 0 (ζ t)
                (tensorHsSmoothRepr (I := I) (M := M) T hT))) i)
          = 2 * Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) q 0 0
              (oneMinusConnLapSmoothIter (I := I) q 0 0 n
                (tensorHsSmoothRepr (I := I) (M := M) T hT)).toFun
              (Tensor.CovGrad.Product.scalarSmul (I := I) (M := M) q 0 0 (ζ t)
                (tensorHsSmoothRepr (I := I) (M := M) T hT)).toFun := by
            rw [hpair]
      _ ≤ ((1 : ℝ) / 4) *
            (∑ i ∈ hT.toFinset,
              Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i
                  ((n + 1 : ℕ) : ℝ) * (T.coeff i) ^ 2) +
          Cmid *
            (∑ i ∈ hT.toFinset,
              Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
                (T.coeff i) ^ 2) := hboundU'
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
  have hhigh :
      (∑ i ∈ hT.toFinset,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i ((n + 1 : ℕ) : ℝ) *
            (T.coeff i) ^ 2) =
        ∑ i ∈ S,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i ((n + 1 : ℕ) : ℝ) *
            (T.coeff i) ^ 2 := by
    apply Finset.sum_subset hsub
    intro i _ hi
    norm_num [hcoeff hi]
  have hlow :
      (∑ i ∈ hT.toFinset,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
            (T.coeff i) ^ 2) =
        ∑ i ∈ S,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
            (T.coeff i) ^ 2 := by
    apply Finset.sum_subset hsub
    intro i _ hi
    norm_num [hcoeff hi]
  rw [← hlhs, ← hhigh, ← hlow]
  exact hcore

theorem cc_a1_uniform._proof_1_1 : ∀ n : ℕ, ¬n + 1 + 1 = n + 2 → False := by
  intro n h
  omega

end DifferentialGeometry.Analysis.Spectral

end

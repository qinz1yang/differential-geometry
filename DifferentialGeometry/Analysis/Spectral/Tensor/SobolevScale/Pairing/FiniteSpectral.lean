module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.LinearMap
public import DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum.SlotSwapEquivariance
public import DifferentialGeometry.Analysis.InnerProductSpace.HilbertBasisFunctionalCalculus
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bochner.DirichletGap
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.EigenIdxPos

public section

open DifferentialGeometry.Analysis.Elliptic

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

variable (g : SmoothRiemannianMetric I M)
variable (s : ℕ)

omit [BoundarylessManifold I M] in
private lemma tensorResolventL2_oneMinus (U : SmoothCcTensor g 0 s) :
    tensorResolventL2 (I := I) (M := M) g 0 s
        (SmoothCcTensor.toL2 (oneMinusConnLapSmooth (I := I) g 0 s U)) =
      SmoothCcTensor.toL2 U := by
  classical
  let hc := tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 s
  let b := tensorResolventHilbertEigenbasisSigma (I := I) (M := M) hc
  apply b.repr.injective
  ext i
  have hA : ∀ j, tensorResolventL2 (I := I) (M := M) g 0 s (b j) =
      j.1.val • b j :=
    tensorResolventHilbertEigenbasisSigma_ofCompact_isEigenvector
      (I := I) (M := M) hc
  have hgen := HilbertBasis.repr_aeval_eq_mul_repr b
    (tensorResolventL2 (I := I) (M := M) g 0 s) (fun j => j.1.val) hA
    (Polynomial.X) (SmoothCcTensor.toL2
      (oneMinusConnLapSmooth (I := I) g 0 s U)) i
  rw [Polynomial.aeval_X, Polynomial.eval_X] at hgen
  have hcoeff := oneMinus_coeff (I := I) (M := M) g s hc U i
  change b.repr (SmoothCcTensor.toL2
      (oneMinusConnLapSmooth (I := I) g 0 s U)) i =
    (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) *
      b.repr (SmoothCcTensor.toL2 U) i at hcoeff
  rw [hcoeff] at hgen
  have hval : i.1.val * (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) = 1 := by
    rw [one_add_lambda_eq_inv_val (I := I) (M := M) (g := g) i]
    field_simp [(Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.tensorEigenIdx_val_pos (I := I) (M := M) (g := g) i).ne']
  calc
    b.repr (tensorResolventL2 (I := I) (M := M) g 0 s
        (SmoothCcTensor.toL2 (oneMinusConnLapSmooth (I := I) g 0 s U))) i =
        i.1.val * ((1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) *
          b.repr (SmoothCcTensor.toL2 U) i) := hgen
    _ = b.repr (SmoothCcTensor.toL2 U) i := by
      rw [← mul_assoc, hval, one_mul]

omit [BoundarylessManifold I M] in
private lemma tensorResolventL2_pow_oneMinusIter (n : ℕ) (U : SmoothCcTensor g 0 s) :
    ((tensorResolventL2 (I := I) (M := M) g 0 s) ^ n)
        (SmoothCcTensor.toL2
          (oneMinusConnLapSmoothIter (I := I) g 0 s n U)) =
      SmoothCcTensor.toL2 U := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, oneMinusConnLapSmoothIter_succ]
      change ((tensorResolventL2 (I := I) (M := M) g 0 s) ^ n)
          (tensorResolventL2 (I := I) (M := M) g 0 s
            (SmoothCcTensor.toL2
              (oneMinusConnLapSmooth (I := I) g 0 s
                (oneMinusConnLapSmoothIter (I := I) g 0 s n U)))) =
        SmoothCcTensor.toL2 U
      rw [tensorResolventL2_oneMinus]
      exact ih

omit [BoundarylessManifold I M] in
theorem cc_iter_coeff
    (g : SmoothRiemannianMetric I M) (s n : ℕ)
    (U : SmoothCcTensor g 0 s)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
      (I := I) (M := M) g 0 s) :
    Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 s)
        (SmoothCcTensor.toL2
          (oneMinusConnLapSmoothIter (I := I) g 0 s n U)) i =
      (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
          (I := I) (M := M) i) ^ n *
        Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 s)
          (SmoothCcTensor.toL2 U) i := by
  classical
  let hc := tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 s
  let b := tensorResolventHilbertEigenbasisSigma (I := I) (M := M) hc
  let x := SmoothCcTensor.toL2
    (oneMinusConnLapSmoothIter (I := I) g 0 s n U)
  have hA : ∀ j, tensorResolventL2 (I := I) (M := M) g 0 s (b j) =
      j.1.val • b j :=
    tensorResolventHilbertEigenbasisSigma_ofCompact_isEigenvector
      (I := I) (M := M) hc
  have hgen := HilbertBasis.repr_aeval_eq_mul_repr b
    (tensorResolventL2 (I := I) (M := M) g 0 s) (fun j => j.1.val) hA
    (Polynomial.X ^ n) x i
  simp only [Polynomial.aeval_X_pow, Polynomial.eval_X, Polynomial.eval_pow] at hgen
  rw [tensorResolventL2_pow_oneMinusIter (I := I) (M := M) g s n U] at hgen
  change b.repr x i =
    (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ n *
      b.repr (SmoothCcTensor.toL2 U) i
  have hα : i.1.val ≠ 0 := (Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.tensorEigenIdx_val_pos (I := I) (M := M) (g := g) i).ne'
  have hαn : (i.1.val) ^ n ≠ 0 := pow_ne_zero n hα
  have hx : b.repr x i = ((i.1.val) ^ n)⁻¹ * b.repr (SmoothCcTensor.toL2 U) i := by
    rw [hgen]
    field_simp [hαn]
  rw [hx]
  have hcoef : ((i.1.val) ^ n)⁻¹ =
      (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ n := by
    rw [← inv_pow, ← one_add_lambda_eq_inv_val (I := I) (M := M) (g := g) i]
  rw [hcoef]

omit [BoundarylessManifold I M] in
theorem cc_pair_tsum
    (g : SmoothRiemannianMetric I M) (s n : ℕ)
    (U A : SmoothCcTensor g 0 s) :
    ∑' i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
        (I := I) (M := M) g 0 s,
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
          (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 s)
              (SmoothCcTensor.toL2 U) i *
            Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 s)
              (SmoothCcTensor.toL2 A) i) =
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 s
        (oneMinusConnLapSmoothIter (I := I) g 0 s n U).toFun A.toFun := by
  classical
  rw [DifferentialGeometry.Analysis.Spectral.tensorL2Inner_eq_tsum_l2Coeff_cross (I := I) (M := M) g s
    (oneMinusConnLapSmoothIter (I := I) g 0 s n U) A]
  refine tsum_congr (fun i => ?_)
  rw [cc_iter_coeff (I := I) (M := M) g s n U i]
  have hweight :
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (n : ℝ) =
        (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
          (I := I) (M := M) i) ^ n := by
    unfold Tensor.SobolevScale.tensorSobolevWeight
    rw [Real.rpow_natCast]
  rw [hweight]
  ring

omit [BoundarylessManifold I M] in
theorem cc_pair_tsum_split
    (g : SmoothRiemannianMetric I M) (s a b : ℕ)
    (U A : SmoothCcTensor g 0 s) :
    ∑' i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
        (I := I) (M := M) g 0 s,
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (((a + b : ℕ) : ℝ)) *
          (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 s)
              (SmoothCcTensor.toL2 U) i *
            Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 s)
              (SmoothCcTensor.toL2 A) i) =
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 s
        (oneMinusConnLapSmoothIter (I := I) g 0 s b U).toFun
        (oneMinusConnLapSmoothIter (I := I) g 0 s a A).toFun := by
  classical
  rw [DifferentialGeometry.Analysis.Spectral.tensorL2Inner_eq_tsum_l2Coeff_cross (I := I) (M := M) g s
    (oneMinusConnLapSmoothIter (I := I) g 0 s b U)
    (oneMinusConnLapSmoothIter (I := I) g 0 s a A)]
  refine tsum_congr (fun i => ?_)
  rw [cc_iter_coeff (I := I) (M := M) g s b U i,
    cc_iter_coeff (I := I) (M := M) g s a A i]
  have hweight :
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (((a + b : ℕ) : ℝ)) =
        (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
          (I := I) (M := M) i) ^ (a + b) := by
    unfold Tensor.SobolevScale.tensorSobolevWeight
    rw [Real.rpow_natCast]
  rw [hweight, pow_add]
  ring

omit [BoundarylessManifold I M] in
theorem finite_pair_split
    (g : SmoothRiemannianMetric I M)
    (F : Finset
      (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
        (I := I) (M := M) g 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
      (I := I) (M := M) g 0 2 → ℝ)
    (A : SmoothCcTensor g 0 2) (a b : ℕ) :
    ∑ i ∈ F, Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (((a + b : ℕ) : ℝ)) *
        (c i * Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
          (SmoothCcTensor.toL2 A) i) =
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2
        (oneMinusConnLapSmoothIter (I := I) g 0 2 b
          (finiteEigenCombo (I := I) (M := M) g F c)).toFun
        (oneMinusConnLapSmoothIter (I := I) g 0 2 a A).toFun := by
  classical
  have hcoeff
      (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
        (I := I) (M := M) g 0 2) :
      Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
          (SmoothCcTensor.toL2
            (finiteEigenCombo (I := I) (M := M) g F c)) i =
        (if i ∈ F then c i else 0) := by
    rw [SmoothCcTensor.toL2_apply]
    exact finiteEigenCombo_tensorL2Coeff (I := I) (M := M) g F c i
  have hzero : ∀ i ∉ F,
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (((a + b : ℕ) : ℝ)) *
          (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
              (SmoothCcTensor.toL2
                (finiteEigenCombo (I := I) (M := M) g F c)) i *
            Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
              (SmoothCcTensor.toL2 A) i) = 0 := by
    intro i hi
    rw [hcoeff i, ite_eq_right hi, zero_mul, mul_zero]
  calc
    ∑ i ∈ F, Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (((a + b : ℕ) : ℝ)) *
          (c i * Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
            (SmoothCcTensor.toL2 A) i) =
        ∑ i ∈ F, Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (((a + b : ℕ) : ℝ)) *
          (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
              (SmoothCcTensor.toL2
                (finiteEigenCombo (I := I) (M := M) g F c)) i *
            Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
              (SmoothCcTensor.toL2 A) i) := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [hcoeff i, ite_eq_left hi]
    _ = ∑' i,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (((a + b : ℕ) : ℝ)) *
            (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
                (SmoothCcTensor.toL2
                  (finiteEigenCombo (I := I) (M := M) g F c)) i *
              Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
                (SmoothCcTensor.toL2 A) i) := (tsum_eq_sum hzero).symm
    _ = _ := cc_pair_tsum_split (I := I) (M := M) g 2 a b
      (finiteEigenCombo (I := I) (M := M) g F c) A

omit [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] [BoundarylessManifold I M] in
private theorem connIter_smul
    (g : SmoothRiemannianMetric I M) (r s k : ℕ) (theta : ℝ)
    (T : SmoothCcTensor g r s) :
    oneMinusConnLapSmoothIter (I := I) g r s k (theta • T) =
      theta • oneMinusConnLapSmoothIter (I := I) g r s k T := by
  induction k with
  | zero => simp only [oneMinusConnLapSmoothIter_zero]
  | succ k ih =>
      rw [oneMinusConnLapSmoothIter_succ, ih, oneMinusConnLapSmoothIter_succ]
      unfold oneMinusConnLapSmooth
      have hraw :
          DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s
              (theta • oneMinusConnLapSmoothIter (I := I) g r s k T) =
            theta • DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s
              (oneMinusConnLapSmoothIter (I := I) g r s k T) := by
        change rawConnLapLin (I := I) g r s
              (theta • oneMinusConnLapSmoothIter (I := I) g r s k T) =
            theta • rawConnLapLin (I := I) g r s
              (oneMinusConnLapSmoothIter (I := I) g r s k T)
        exact map_smul (rawConnLapLin (I := I) g r s) theta
          (oneMinusConnLapSmoothIter (I := I) g r s k T)
      rw [hraw, smul_sub]

omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem connIter_ccTensor02Symm
    (g : SmoothRiemannianMetric I M) (k : ℕ) (T : SmoothCcTensor g 0 2) :
    oneMinusConnLapSmoothIter (I := I) g 0 2 k
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g T) =
      Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g
        (oneMinusConnLapSmoothIter (I := I) g 0 2 k T) := by
  induction k with
  | zero => simp only [oneMinusConnLapSmoothIter_zero]
  | succ k ih =>
      have hraw :
          DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g
                (oneMinusConnLapSmoothIter (I := I) g 0 2 k T)) =
            Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2
                (oneMinusConnLapSmoothIter (I := I) g 0 2 k T)) := by
        unfold Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm
        have hsmul :
            DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2
                ((1 / 2 : ℝ) •
                  (oneMinusConnLapSmoothIter (I := I) g 0 2 k T +
                    Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
                      (oneMinusConnLapSmoothIter (I := I) g 0 2 k T))) =
              (1 / 2 : ℝ) • DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2
                (oneMinusConnLapSmoothIter (I := I) g 0 2 k T +
                  Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
                    (oneMinusConnLapSmoothIter (I := I) g 0 2 k T)) := by
          change rawConnLapLin (I := I) g 0 2
                ((1 / 2 : ℝ) •
                  (oneMinusConnLapSmoothIter (I := I) g 0 2 k T +
                    Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
                      (oneMinusConnLapSmoothIter (I := I) g 0 2 k T))) =
              (1 / 2 : ℝ) • rawConnLapLin (I := I) g 0 2
                (oneMinusConnLapSmoothIter (I := I) g 0 2 k T +
                  Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
                    (oneMinusConnLapSmoothIter (I := I) g 0 2 k T))
          exact map_smul (rawConnLapLin (I := I) g 0 2) (1 / 2 : ℝ) _
        have hadd :
            DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2
                (oneMinusConnLapSmoothIter (I := I) g 0 2 k T +
                  Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
                    (oneMinusConnLapSmoothIter (I := I) g 0 2 k T)) =
              DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2
                  (oneMinusConnLapSmoothIter (I := I) g 0 2 k T) +
                DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2
                  (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
                    (oneMinusConnLapSmoothIter (I := I) g 0 2 k T)) := by
          change rawConnLapLin (I := I) g 0 2
                (oneMinusConnLapSmoothIter (I := I) g 0 2 k T +
                  Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
                    (oneMinusConnLapSmoothIter (I := I) g 0 2 k T)) =
              rawConnLapLin (I := I) g 0 2
                  (oneMinusConnLapSmoothIter (I := I) g 0 2 k T) +
                rawConnLapLin (I := I) g 0 2
                  (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
                    (oneMinusConnLapSmoothIter (I := I) g 0 2 k T))
          exact map_add (rawConnLapLin (I := I) g 0 2) _ _
        rw [hsmul, hadd,
          rawTensorConnLapSmooth_domDomCongrSection (I := I) (M := M) g
            (Equiv.swap (0 : Fin 2) 1)]
      rw [oneMinusConnLapSmoothIter_succ, oneMinusConnLapSmoothIter_succ, ih]
      unfold oneMinusConnLapSmooth
      rw [hraw]
      exact (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm_sub (I := I) (M := M) g _ _).symm

theorem finite_symm_scale
    (g : SmoothRiemannianMetric I M)
    (F : Finset
      (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
        (I := I) (M := M) g 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
      (I := I) (M := M) g 0 2 → ℝ)
    (A : SmoothCcTensor g 0 2) (a b : ℕ) (theta : ℝ)
    (hA : Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g A = A) :
    theta * (∑ i ∈ F,
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (((a + b : ℕ) : ℝ)) *
          (c i * Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
            (SmoothCcTensor.toL2 A) i)) =
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2
        (oneMinusConnLapSmoothIter (I := I) g 0 2 b
          (theta • Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g
            (finiteEigenCombo (I := I) (M := M) g F c))).toFun
        (oneMinusConnLapSmoothIter (I := I) g 0 2 a A).toFun := by
  rw [finite_pair_split (I := I) (M := M) g F c A a b]
  have hsymmA :
      Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g
          (oneMinusConnLapSmoothIter (I := I) g 0 2 a A) =
        oneMinusConnLapSmoothIter (I := I) g 0 2 a A := by
    rw [← connIter_ccTensor02Symm (I := I) (M := M) g a A, hA]
  have hsymm_pair (S T : SmoothCcTensor g 0 2) :
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g S).toFun T.toFun =
        Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2
          S.toFun (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g T).toFun := by
    rw [← SmoothCcTensor.inner_def (I := I) (M := M),
      ← SmoothCcTensor.inner_def (I := I) (M := M)]
    unfold Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm
    rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
      inner_domDomCongrSection_swap (I := I) (M := M) g]
  rw [connIter_smul (I := I) (M := M),
    connIter_ccTensor02Symm (I := I) (M := M), SmoothCcTensor.toFun_smul,
    Integration.L2.Pairing.tensorL2Inner_smul_left, hsymm_pair, hsymmA]

omit [BoundarylessManifold I M] in
theorem finite_repr_norm
    (g : SmoothRiemannianMetric I M) (s m : ℕ)
    (T : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 s 0)
    (hT : (Function.support T.coeff).Finite) :
    ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s (m : ℝ)
        (Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.tensorHsSmoothRepr (I := I) (M := M) T hT)‖ ^ 2 =
      ∑ i ∈ hT.toFinset,
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
          (T.coeff i) ^ 2 := by
  classical
  let U : SmoothCcTensor g 0 s :=
    Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.tensorHsSmoothRepr (I := I) (M := M) T hT
  have hrepr
      (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
        (I := I) (M := M) g 0 s) :
      (Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s (m : ℝ) U).coeff i =
        T.coeff i := by
    rw [Sobolev.TensorHilbert.CovariantJet.ccTensorToHs_coeff, SmoothCcTensor.toL2_apply]
    dsimp only [U]
    rw [Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.tensorHsSmoothRepr_toL2 (I := I) (M := M) (le_refl (0 : ℝ)) T hT,
      Tensor.SobolevScale.tensorHsToL2_tensorL2Coeff (I := I) (M := M) (le_refl (0 : ℝ))]
  rw [Tensor.SobolevScale.TensorHs.norm_sq_eq_tsum]
  change
    (∑' i,
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
        ((Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s (m : ℝ) U).coeff i) ^ 2) = _
  calc
    _ = ∑' i,
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
          (T.coeff i) ^ 2 := by
      apply tsum_congr
      intro i
      rw [hrepr i]
    _ = _ := by
      rw [tsum_eq_sum (s := hT.toFinset)]
      intro i hi
      have hcoeff : T.coeff i = 0 := by
        by_contra hne
        exact hi (hT.mem_toFinset.mpr (Function.mem_support.mpr hne))
      norm_num [hcoeff]

omit [BoundarylessManifold I M] in
theorem finite_cc_pair
    (g : SmoothRiemannianMetric I M) (s n : ℕ)
    (T : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 s 0)
    (hT : (Function.support T.coeff).Finite)
    (A : SmoothCcTensor g 0 s) :
    ∑ i ∈ hT.toFinset,
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
          (T.coeff i *
            Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 s)
              (SmoothCcTensor.toL2 A) i) =
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 s
        (oneMinusConnLapSmoothIter (I := I) g 0 s n
          (Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.tensorHsSmoothRepr (I := I) (M := M) T hT)).toFun A.toFun := by
  classical
  let hc := tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 s
  have hrepr
      (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
        (I := I) (M := M) g 0 s) :
      Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) hc
          (SmoothCcTensor.toL2
            (Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.tensorHsSmoothRepr (I := I) (M := M) T hT)) i = T.coeff i := by
    rw [SmoothCcTensor.toL2_apply,
      Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.tensorHsSmoothRepr_toL2 (I := I) (M := M) (le_refl (0 : ℝ)) T hT,
      Tensor.SobolevScale.tensorHsToL2_tensorL2Coeff (I := I) (M := M) (le_refl (0 : ℝ))]
  have hzero : ∀ i ∉ hT.toFinset,
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
          (T.coeff i * Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) hc
            (SmoothCcTensor.toL2 A) i) = 0 := by
    intro i hi
    have hcoeff : T.coeff i = 0 := by
      by_contra hne
      exact hi (hT.mem_toFinset.mpr (Function.mem_support.mpr hne))
    rw [hcoeff, zero_mul, mul_zero]
  calc
    ∑ i ∈ hT.toFinset,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
            (T.coeff i * Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) hc
              (SmoothCcTensor.toL2 A) i) =
        ∑' i,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
            (T.coeff i * Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) hc
              (SmoothCcTensor.toL2 A) i) :=
      (tsum_eq_sum hzero).symm
    _ = Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 s
          (oneMinusConnLapSmoothIter (I := I) g 0 s n
            (Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.tensorHsSmoothRepr (I := I) (M := M) T hT)).toFun A.toFun := by
      simpa only [hrepr] using
        (cc_pair_tsum (I := I) (M := M) g s n
          (Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.tensorHsSmoothRepr (I := I) (M := M) T hT) A)

end DifferentialGeometry.Analysis.Spectral

end

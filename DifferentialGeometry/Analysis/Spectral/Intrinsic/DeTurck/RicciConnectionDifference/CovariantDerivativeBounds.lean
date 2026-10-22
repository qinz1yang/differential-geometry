import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.AdjointBounds
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.Pairing
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.FibreBounds

open DifferentialGeometry.TensorMetric (
  riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_nonneg)

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory DifferentialGeometry.Tensor0SBundle
open scoped BigOperators Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.RicciFlow.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete Real E

private local instance ricTensorRSNormedAddCommGroupOfRiemannianBundle
    (r s : ℕ) [Bundle.RiemannianBundle (fun y : M => TensorRSSpace r s I y)] (x : M) :
    NormedAddCommGroup (TensorRSSpace r s I x) :=
  Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
    (E := fun y : M => TensorRSSpace r s I y) x

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M] in
private lemma ric_symm_eq (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 2)
    (hsymm : ∀ (x : M) (u w : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g S x u w =
        smoothCcTensorBilinForm (I := I) g S x w u) :
    ccTensor02Symm (I := I) (M := M) g S = S := by
  have hswap : domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) S = S := by
    refine smoothCcTensor_ext_of_unitModel (I := I) (M := M) g (fun x => ?_)
    rw [domDomCongrSection_unitModel]
    refine ContinuousMultilinearMap.ext (fun v => ?_)
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    have hv : ∀ u w : TangentSpace I x,
        unitModel (I := I) (M := M) g 2 S x ![u, w] =
          unitModel (I := I) (M := M) g 2 S x ![w, u] := by
      intro u w
      rw [unitModel_eq_ccTensorBilin_local (I := I) (M := M) g S x u w,
        unitModel_eq_ccTensorBilin_local (I := I) (M := M) g S x w u]
      exact hsymm x u w
    have hveta : (fun i => v ((Equiv.swap (0 : Fin 2) 1) i)) = ![v 1, v 0] := by
      funext i
      fin_cases i <;> rfl
    have hveta' : v = ![v 0, v 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hveta]
    conv_rhs => rw [hveta']
    exact hv (v 1) (v 0)
  have htwo : S + S = (2 : Real) • S := (two_smul Real S).symm
  rw [ccTensor02Symm, hswap, htwo, smul_smul,
    show (1 / 2 : Real) * 2 = 1 by norm_num, one_smul]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
  [SigmaCompactSpace M] in
private lemma ric_app_le (g : SmoothRiemannianMetric I M)
    (r s : Nat) (Phi : SmoothCcTensor g r s)
    (W : SmoothCcTensor g 0 r) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 0 s x
        ((operatorFieldApply (I := I) (M := M) g r s Phi W).toSection x) ≤
      riemannianFiberNormSq (I := I) (M := M) g r s x
          (Phi.toSection x) *
        riemannianFiberNormSq (I := I) (M := M) g 0 r x
          (W.toSection x) := by
  rw [operatorFieldApplication_toSection]
  exact riemannianFiberNormSq_compRS_le_mul
    (I := I) (M := M) g 0 r s x (Phi.toSection x) (W.toSection x)

omit [SigmaCompactSpace M] in
private lemma ric_extend2_one (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 2 5 x
        ((covGrad (I := I) (M := M) g 2 4
          (slotExtendIter (I := I) (M := M) g 0 2 2 T)).toSection x) =
      (Module.finrank Real E : Real) ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g 0 3 x
          ((covGrad (I := I) (M := M) g 0 2 T).toSection x) := by
  change riemannianFiberNormSq (I := I) (M := M) g 2 5 x
      ((covGrad (I := I) (M := M) g 2 4
        (slotExtend (I := I) (M := M) g 1 3
          (slotExtend (I := I) (M := M) g 0 2 T))).toSection x) = _
  rw [riemannianFiberNormSq_covGrad_slotExtend_scale (I := I) (M := M) g 1 3
    (slotExtend (I := I) (M := M) g 0 2 T) x]
  rw [riemannianFiberNormSq_covGrad_slotExtend_scale (I := I) (M := M) g 0 2 T x]
  ring

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma ric_perm_riemannianFiberNormSq (g : SmoothRiemannianMetric I M)
    {s : Nat} (Q : SmoothCcTensor g 0 s) (sigma : Equiv.Perm (Fin s))
    (j : Nat) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 0 (s + j) x
        ((iteratedCovGrad (I := I) g 0 s j
          (domDomCongrSection (I := I) g sigma Q)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g 0 (s + j) x
        ((iteratedCovGrad (I := I) g 0 s j Q).toSection x) :=
  riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection
    (I := I) (M := M) g sigma Q j x

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
omit [CompactSpace M] in
private theorem ric_l2_of_riemannianFiberNormSq
    (g : SmoothRiemannianMetric I M) (ra sa rb sb : Nat)
    (A : SmoothCcTensor g ra sa) (B : SmoothCcTensor g rb sb)
    {c : Real} (hc : 0 ≤ c)
    (hpt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g ra sa x
          (A.toSection x) ≤
        c ^ 2 * riemannianFiberNormSq (I := I) (M := M) g rb sb x
          (B.toSection x)) :
    ‖A‖ ≤ c * ‖B‖ := by
  have hint : Integrable
      (fun x => c ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g rb sb x
          (B.toSection x))
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    (integrable_riemannianFiberNormSq_toSection
      (I := I) (M := M) g rb sb B).const_mul (c ^ 2)
  have hsq := normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g ra sa A _ hint hpt
  rw [integral_const_mul,
    ← tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
      (I := I) (M := M) g rb sb B,
    DifferentialGeometry.Analysis.Sobolev.Tensor.tensorL2Norm_toFun_eq_norm]
    at hsq
  have hright : 0 ≤ c * ‖B‖ := mul_nonneg hc (norm_nonneg B)
  apply le_of_sq_le_sq
  · calc
      ‖A‖ ^ 2 ≤ c ^ 2 * ‖B‖ ^ 2 := hsq
      _ = (c * ‖B‖) ^ 2 := by ring
  · exact hright

omit [NeZero (Module.finrank ℝ E)] in
private theorem ric_perm_norm_le
    (g : SmoothRiemannianMetric I M) {s : Nat}
    (Q : SmoothCcTensor g 0 s) (sigma : Equiv.Perm (Fin s)) (j : Nat) :
    ‖iteratedCovGrad (I := I) g 0 s j
        (domDomCongrSection (I := I) g sigma Q)‖ ≤
      ‖iteratedCovGrad (I := I) g 0 s j Q‖ := by
  have h := ric_l2_of_riemannianFiberNormSq (I := I) (M := M) (c := 1)
    g 0 (s + j) 0 (s + j)
    (iteratedCovGrad (I := I) g 0 s j
      (domDomCongrSection (I := I) g sigma Q))
    (iteratedCovGrad (I := I) g 0 s j Q) (by norm_num)
    (fun x => by
      simpa only [one_pow, one_mul] using
        (ric_perm_riemannianFiberNormSq (I := I) (M := M) g Q sigma j x).le)
  simpa only [one_mul] using h

omit [SigmaCompactSpace M] in
theorem ricciPart_bds (g : SmoothRiemannianMetric I M) :
    ∃ C0 C1 : Real, 0 ≤ C0 ∧ 0 ≤ C1 ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (P W : SmoothCcTensor g 0 2)
        (_hWsymm : ∀ (x : M) (u v : TangentSpace I x),
          smoothCcTensorBilinForm (I := I) g W x u v =
            smoothCcTensorBilinForm (I := I) g W x v u)
        (_htie : ∀ (y : M) (u v : TangentSpace I y),
          gm.inner y u v = g.inner y u v +
            ccTensorBilinSymm (I := I) g P y u v)
        {delta : Real}, delta ≤ 1 / 2 → 0 ≤ delta →
        metricCauchySchwarzBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) delta →
        metricCauchySchwarzBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g W) delta →
        (∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 0 3 x
              ((iteratedCovGrad (I := I) g 0 2 1 P).toSection x) ≤
            riemannianFiberNormSq (I := I) (M := M) g 0 3 x
              ((iteratedCovGrad (I := I) g 0 2 1 W).toSection x)) →
        ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 0 4 x
              ((ricciCovariantDerivativeConnectionDifferenceFluxReindex (I := I) (M := M) g gm W).toSection x) ≤
              C0 * delta ^ 2 *
                riemannianFiberNormSq (I := I) (M := M) g 0 2 x
                  (W.toSection x) ∧
            riemannianFiberNormSq (I := I) (M := M) g 0 5 x
              ((covGrad (I := I) (M := M) g 0 4
                (ricciCovariantDerivativeConnectionDifferenceFluxReindex (I := I) (M := M) g gm W)).toSection x) ≤
              C1 * delta ^ 2 *
                riemannianFiberNormSq (I := I) (M := M) g 0 3 x
                  ((iteratedCovGrad (I := I) g 0 2 1 W).toSection x) := by
  classical
  obtain ⟨K, hK0, hslot1⟩ := slotInsertionCoefficient_covariantDerivative_bound (I := I) (M := M) g
  let d : Real := Module.finrank Real E
  let F : Real := (2 * d) ^ 2
  let D0 : Real := K * (d ^ 2 + 1)
  let C0 : Real := 4 * d ^ 4 * F
  let C1 : Real := 8 * d ^ 4 * (D0 + F)
  have hF0 : 0 ≤ F := sq_nonneg _
  have hD00 : 0 ≤ D0 := mul_nonneg hK0 (by positivity)
  have hC00 : 0 ≤ C0 := by
    dsimp only [C0]
    exact mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hF0
  have hC10 : 0 ≤ C1 := by
    dsimp only [C1]
    exact mul_nonneg (mul_nonneg (by norm_num) (by positivity))
      (add_nonneg hD00 hF0)
  refine ⟨C0, C1, hC00, hC10, ?_⟩
  intro gm P W hWsymm htie delta hdelta hdelta0 hPbound hWbound hgrad x
  let W0 : Real := riemannianFiberNormSq (I := I) (M := M) g 0 2 x
    (W.toSection x)
  let W1 : Real := riemannianFiberNormSq (I := I) (M := M) g 0 3 x
    ((iteratedCovGrad (I := I) g 0 2 1 W).toSection x)
  let P1 : Real := riemannianFiberNormSq (I := I) (M := M) g 0 3 x
    ((iteratedCovGrad (I := I) g 0 2 1 P).toSection x)
  let WR : SmoothCcTensor g 0 2 :=
    secondSlotInsertionCoefficient (I := I) (M := M) g
      (metricComparisonEndomorphismField (I := I) (M := M) g gm) 0 W
  let Phi : SmoothCcTensor g 2 4 :=
    slotExtendIter (I := I) (M := M) g 0 2 2 WR
  let Q : SmoothCcTensor g 0 4 :=
    fourTensorProductCoefficient (I := I) (M := M) g W WR
  let U : SmoothCcTensor g 0 5 :=
    operatorFieldApply (I := I) (M := M) g 2 5
      (covGrad (I := I) (M := M) g 2 4 Phi) W
  let V : SmoothCcTensor g 0 5 :=
    operatorFieldApply (I := I) (M := M) g 3 5
      (slotExtend (I := I) (M := M) g 2 4 Phi)
      (covGrad (I := I) (M := M) g 0 2 W)
  have hWfix : ccTensor02Symm (I := I) (M := M) g W = W :=
    ric_symm_eq (I := I) (M := M) g W hWsymm
  have hW0raw := symmC0_riemannianFiberNormSq_le
    (I := I) (M := M) g W hdelta0 hWbound x
  rw [hWfix] at hW0raw
  have hW0 : W0 ≤ d ^ 2 * delta ^ 2 := by
    simpa only [W0, d] using hW0raw
  have hdeltaOne : delta ≤ 1 := hdelta.trans (by norm_num)
  have hdeltaFac : 0 ≤ (1 - delta) * (1 + delta) :=
    mul_nonneg (sub_nonneg.mpr hdeltaOne) (by linarith [hdelta0])
  have hdeltaSq : delta ^ 2 ≤ 1 := by nlinarith
  have hW0coarse : W0 ≤ d ^ 2 := by
    calc
      W0 ≤ d ^ 2 * delta ^ 2 := hW0
      _ ≤ d ^ 2 * 1 := mul_le_mul_of_nonneg_left hdeltaSq (sq_nonneg d)
      _ = d ^ 2 := mul_one _
  have hW00 : 0 ≤ W0 := riemannianFiberNormSq_nonneg
    (I := I) (M := M) g 0 2 x _
  have hW10 : 0 ≤ W1 := riemannianFiberNormSq_nonneg
    (I := I) (M := M) g 0 3 x _
  have hP1W1 : P1 ≤ W1 := by
    simpa only [P1, W1] using hgrad x
  have hWR0 : riemannianFiberNormSq (I := I) (M := M) g 0 2 x
      (WR.toSection x) ≤ F * W0 := by
    simpa only [WR, F, d, W0] using
      slotInsertionCoefficient_norm_bound (I := I) (M := M) g gm P htie hdelta hdelta0
        hPbound 0 W x
  have hWR1raw := hslot1 gm P htie hdelta hdelta0 hPbound 0 W x
  have hWR1 : riemannianFiberNormSq (I := I) (M := M) g 0 3 x
      ((covGrad (I := I) (M := M) g 0 2 WR).toSection x) ≤
        D0 * W1 := by
    have hraw : riemannianFiberNormSq (I := I) (M := M) g 0 3 x
        ((covGrad (I := I) (M := M) g 0 2 WR).toSection x) ≤
          K * (P1 * W0 + W1) := by
      simpa only [WR, P1, W0, W1, iteratedCovGrad_succ,
        iteratedCovGrad_zero] using hWR1raw
    calc
      _ ≤ K * (P1 * W0 + W1) := hraw
      _ ≤ K * (W1 * W0 + W1) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hK0
        exact mul_le_mul_of_nonneg_right hP1W1 hW00
      _ ≤ K * (W1 * d ^ 2 + W1) := by
        refine mul_le_mul_of_nonneg_left ?_ hK0
        exact add_le_add
          (mul_le_mul_of_nonneg_left hW0coarse hW10) le_rfl
      _ = D0 * W1 := by simp only [D0]; ring
  have hPhi0 : riemannianFiberNormSq (I := I) (M := M) g 2 4 x
      (Phi.toSection x) = d ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (WR.toSection x) := by
    simpa only [Phi, d] using
      riemannianFiberNormSq_slotExtendIter_eq (I := I) (M := M) g 0 2 2 WR x
  have hPhi1 : riemannianFiberNormSq (I := I) (M := M) g 2 5 x
      ((covGrad (I := I) (M := M) g 2 4 Phi).toSection x) =
        d ^ 2 * riemannianFiberNormSq (I := I) (M := M) g 0 3 x
          ((covGrad (I := I) (M := M) g 0 2 WR).toSection x) := by
    simpa only [Phi, d] using
      ric_extend2_one (I := I) (M := M) g WR x
  have hQ0 : riemannianFiberNormSq (I := I) (M := M) g 0 4 x
      (Q.toSection x) ≤ d ^ 4 * F * delta ^ 2 * W0 := by
    have happ := ric_app_le (I := I) (M := M) g 2 4 Phi W x
    have hraw : riemannianFiberNormSq (I := I) (M := M) g 0 4 x
        (Q.toSection x) ≤
          riemannianFiberNormSq (I := I) (M := M) g 2 4 x
              (Phi.toSection x) * W0 := by
      simpa only [Q, fourTensorProductCoefficient, Phi, W0] using happ
    calc
      _ ≤ riemannianFiberNormSq (I := I) (M := M) g 2 4 x
            (Phi.toSection x) * W0 := hraw
      _ = (d ^ 2 * riemannianFiberNormSq (I := I) (M := M) g 0 2 x
            (WR.toSection x)) * W0 := by rw [hPhi0]
      _ ≤ (d ^ 2 * (F * W0)) * W0 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hWR0 (sq_nonneg d)) hW00
      _ ≤ (d ^ 2 * (F * (d ^ 2 * delta ^ 2))) * W0 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hW0 hF0) (sq_nonneg d)) hW00
      _ = d ^ 4 * F * delta ^ 2 * W0 := by ring
  have hprod : covGrad (I := I) (M := M) g 0 4 Q = U + V := by
    change covGrad (I := I) (M := M) g 0 4
        (operatorFieldApply (I := I) (M := M) g 2 4 Phi W) =
      operatorFieldApply (I := I) (M := M) g 2 5
          (covGrad (I := I) (M := M) g 2 4 Phi) W +
        operatorFieldApply (I := I) (M := M) g 3 5
          (slotExtend (I := I) (M := M) g 2 4 Phi)
          (covGrad (I := I) (M := M) g 0 2 W)
    exact covGrad_operatorFieldComposition_eq (I := I) (M := M) g 0 2 4 Phi W
  have hU : riemannianFiberNormSq (I := I) (M := M) g 0 5 x
      (U.toSection x) ≤ d ^ 4 * D0 * delta ^ 2 * W1 := by
    refine (ric_app_le (I := I) (M := M) g 2 5
      (covGrad (I := I) (M := M) g 2 4 Phi) W x).trans ?_
    rw [hPhi1]
    calc
      d ^ 2 * riemannianFiberNormSq (I := I) (M := M) g 0 3 x
            ((covGrad (I := I) (M := M) g 0 2 WR).toSection x) * W0 ≤
          d ^ 2 * (D0 * W1) * W0 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hWR1 (sq_nonneg d)) hW00
      _ ≤ d ^ 2 * (D0 * W1) * (d ^ 2 * delta ^ 2) :=
        mul_le_mul_of_nonneg_left hW0
          (mul_nonneg (sq_nonneg d) (mul_nonneg hD00 hW10))
      _ = d ^ 4 * D0 * delta ^ 2 * W1 := by ring
  have hV : riemannianFiberNormSq (I := I) (M := M) g 0 5 x
      (V.toSection x) ≤ d ^ 4 * F * delta ^ 2 * W1 := by
    refine (riemannianFiberNormSq_comp_slotExtend_le
      (I := I) (M := M) g 2 4 Phi
      (covGrad (I := I) (M := M) g 0 2 W) x).trans ?_
    rw [hPhi0]
    calc
      d ^ 2 * riemannianFiberNormSq (I := I) (M := M) g 0 2 x
            (WR.toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g 0 3 x
            ((covGrad (I := I) (M := M) g 0 2 W).toSection x) ≤
          d ^ 2 * (F * W0) * W1 := by
        simpa only [W1, iteratedCovGrad_succ, iteratedCovGrad_zero] using
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hWR0 (sq_nonneg d)) hW10
      _ ≤ d ^ 2 * (F * (d ^ 2 * delta ^ 2)) * W1 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hW0 hF0) (sq_nonneg d)) hW10
      _ = d ^ 4 * F * delta ^ 2 * W1 := by ring
  have hQ1 : riemannianFiberNormSq (I := I) (M := M) g 0 5 x
      ((covGrad (I := I) (M := M) g 0 4 Q).toSection x) ≤
        2 * d ^ 4 * (D0 + F) * delta ^ 2 * W1 := by
    rw [hprod, SmoothCcTensor.toSection_add]
    have hadd := riemannianFiberNormSq_add_le
      (I := I) (M := M) g 0 5 x (U.toSection x) (V.toSection x)
    calc
      _ ≤ 2 * riemannianFiberNormSq (I := I) (M := M) g 0 5 x
            (U.toSection x) +
          2 * riemannianFiberNormSq (I := I) (M := M) g 0 5 x
            (V.toSection x) := hadd
      _ ≤ 2 * (d ^ 4 * D0 * delta ^ 2 * W1) +
          2 * (d ^ 4 * F * delta ^ 2 * W1) :=
        add_le_add (mul_le_mul_of_nonneg_left hU (by norm_num))
          (mul_le_mul_of_nonneg_left hV (by norm_num))
      _ = 2 * d ^ 4 * (D0 + F) * delta ^ 2 * W1 := by ring
  have hQpair :
      pairProd4 (I := I) (M := M) g W
          (pairSlot2 (I := I) (M := M) g
            (metricComparisonEndomorphismField (I := I) (M := M) g gm) 0 W) = Q := by
    rfl
  have hFlux0 : riemannianFiberNormSq (I := I) (M := M) g 0 4 x
      ((ricciCovariantDerivativeConnectionDifferenceFlux (I := I) (M := M) g gm W).toSection x) ≤
        C0 * delta ^ 2 * W0 := by
    have hsub := ricciFlux_riemannianFiberNormSq (I := I) (M := M) g gm W 0 x
    simp only [iteratedCovGrad_zero] at hsub
    have hq := mul_le_mul_of_nonneg_left hQ0 (by norm_num : (0 : Real) ≤ 4)
    calc
      _ ≤ 4 * riemannianFiberNormSq (I := I) (M := M) g 0 4 x
          (Q.toSection x) := by simpa only [hQpair, Nat.reduceAdd] using hsub
      _ ≤ 4 * (d ^ 4 * F * delta ^ 2 * W0) := hq
      _ = C0 * delta ^ 2 * W0 := by simp only [C0]; ring
  have hFlux1 : riemannianFiberNormSq (I := I) (M := M) g 0 5 x
      ((covGrad (I := I) (M := M) g 0 4
        (ricciCovariantDerivativeConnectionDifferenceFlux (I := I) (M := M) g gm W)).toSection x) ≤
        C1 * delta ^ 2 * W1 := by
    have hsub := ricciFlux_riemannianFiberNormSq (I := I) (M := M) g gm W 1 x
    simp only [iteratedCovGrad_succ, iteratedCovGrad_zero] at hsub
    have hq := mul_le_mul_of_nonneg_left hQ1 (by norm_num : (0 : Real) ≤ 4)
    calc
      _ ≤ 4 * riemannianFiberNormSq (I := I) (M := M) g 0 5 x
          ((covGrad (I := I) (M := M) g 0 4 Q).toSection x) := by
        simpa only [hQpair, Nat.reduceAdd] using hsub
      _ ≤ 4 * (2 * d ^ 4 * (D0 + F) * delta ^ 2 * W1) := hq
      _ = C1 * delta ^ 2 * W1 := by simp only [C1]; ring
  constructor
  · calc
      riemannianFiberNormSq (I := I) (M := M) g 0 4 x
          ((ricciCovariantDerivativeConnectionDifferenceFluxReindex (I := I) (M := M) g gm W).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g 0 4 x
          ((ricciCovariantDerivativeConnectionDifferenceFlux (I := I) (M := M) g gm W).toSection x) := by
            simpa only [iteratedCovGrad_zero] using
              ricciPart_riemannianFiberNormSq (I := I) (M := M) g gm W 0 x
      _ ≤ C0 * delta ^ 2 * W0 := hFlux0
      _ = _ := by rfl
  · calc
      riemannianFiberNormSq (I := I) (M := M) g 0 5 x
          ((covGrad (I := I) (M := M) g 0 4
            (ricciCovariantDerivativeConnectionDifferenceFluxReindex (I := I) (M := M) g gm W)).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g 0 5 x
          ((covGrad (I := I) (M := M) g 0 4
            (ricciCovariantDerivativeConnectionDifferenceFlux (I := I) (M := M) g gm W)).toSection x) := by
            simpa only [iteratedCovGrad_succ, iteratedCovGrad_zero] using
              ricciPart_riemannianFiberNormSq (I := I) (M := M) g gm W 1 x
      _ ≤ C1 * delta ^ 2 * W1 := hFlux1
      _ = _ := by rfl

omit [NeZero (Module.finrank ℝ E)] in
attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
theorem ricciBase_l2 (g : SmoothRiemannianMetric I M) :
    ∃ C : Real, 0 ≤ C ∧
      ∀ (gm : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2)
        (_htie : ∀ (y : M) (u v : TangentSpace I y),
          gm.inner y u v = g.inner y u v +
            ccTensorBilinSymm (I := I) g P y u v)
        {delta : Real}, delta ≤ 1 / 2 → 0 ≤ delta →
        metricCauchySchwarzBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) delta →
        ‖ricciConnectionDifferenceLoweredReindex (I := I) (M := M) g gm‖ ≤
          C * ‖iteratedCovGrad (I := I) g 0 2 1 P‖ := by
  obtain ⟨C, hC0, hconn⟩ :=
    connectionDifferenceSection_riemannianFiberNormSq_le_iteratedCovGrad_of_lt_one
      (I := I) (M := M) g (δ₀ := 1 / 2)
        (show (1 / 2 : Real) < 1 by norm_num)
  refine ⟨C, hC0, ?_⟩
  intro gm P htie delta hdelta hdelta0 hPbound
  apply ric_l2_of_riemannianFiberNormSq (I := I) (M := M) g 0 3 0 3
    (ricciConnectionDifferenceLoweredReindex (I := I) (M := M) g gm)
    (iteratedCovGrad (I := I) g 0 2 1 P) hC0
  intro x
  let instTens : Bundle.RiemannianBundle
      (fun y : M => TensorRSSpace 0 3 I y) :=
    tensorRSRiemannianBundle (I := I) (M := M) g 0 3
  have hraw := hconn gm P hdelta hdelta0 htie hPbound x
  have hbase :
      riemannianFiberNormSq (I := I) (M := M) g 0 3 x
          ((ricciConnectionDifferenceLoweredReindex (I := I) (M := M) g gm).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g 0 3 x
          ((metricLoweredConnectionDifferenceCoefficient (I := I) g gm).toSection x) := by
    simpa only [ricciConnectionDifferenceLoweredReindex, iteratedCovGrad_zero] using
      ric_perm_riemannianFiberNormSq (I := I) (M := M) g
        (metricLoweredConnectionDifferenceCoefficient (I := I) g gm) (finRotate 3) 0 x
  calc
    riemannianFiberNormSq (I := I) (M := M) g 0 3 x
        ((ricciConnectionDifferenceLoweredReindex (I := I) (M := M) g gm).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g 0 3 x
        ((metricLoweredConnectionDifferenceCoefficient (I := I) g gm).toSection x) := hbase
    _ = riemannianFiberNormSq (I := I) (M := M) g 1 2 x
        ((connectionDifferenceSection (I := I) gm g).toSection x) := by
      simpa only [iteratedCovGrad_zero, Nat.add_zero] using
        metricLoweredConnectionDifferenceCoefficient_fiber_norm_sq_eq (I := I) (M := M) g gm 0 x
    _ ≤ C ^ 2 *
        ‖((iteratedCovGrad (I := I) g 0 2 1 P).toSection x :
          TensorRSSpace 0 3 I x)‖ ^ 2 := hraw
    _ = C ^ 2 * riemannianFiberNormSq (I := I) (M := M) g 0 3 x
        ((iteratedCovGrad (I := I) g 0 2 1 P).toSection x) := by
      have hn := riemannianFiberNormSq_eq_bundle_norm_sq
        (I := I) (M := M) g 0 3 x
        ((iteratedCovGrad (I := I) g 0 2 1 P).toSection x)
      exact congrArg (fun z : Real => C ^ 2 * z) hn.symm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] in
private lemma ric_bound_mono
    (g : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2)
    {a b : Real} (hab : a ≤ b)
    (ha : metricCauchySchwarzBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g W) a) :
    metricCauchySchwarzBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g W) b := by
  intro x u v
  exact (ha x u v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _))

private lemma mul_mul_le_sixteenth_sq_add_four_sq (A δ w d : Real) :
    A * δ * w * d ≤
      (1 / 16 : Real) * d ^ 2 + 4 * A ^ 2 * δ ^ 2 * w ^ 2 := by
  nlinarith only [sq_nonneg (d - 8 * (A * δ * w))]

theorem ricciCovariantDerivativeConnectionDifference_path_pairing_le
    (g : SmoothRiemannianMetric I M) :
    ∃ delta0 K : Real,
      0 < delta0 ∧ delta0 < 1 / 2 ∧ 0 ≤ K ∧
      ∀ (W : SmoothCcTensor g 0 2)
        (_hWsymm : ∀ (x : M) (u v : TangentSpace I x),
          smoothCcTensorBilinForm (I := I) g W x u v =
            smoothCcTensorBilinForm (I := I) g W x v u)
        {delta s : Real}, 0 ≤ delta → delta ≤ delta0 →
        (hWbound : metricCauchySchwarzBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g W) delta) →
        s ∈ Set.Icc (0 : Real) 1 →
        (-2 : Real) *
            (⟪W, operatorFieldApply (I := I) (M := M) g 2 2
              (ricciCovariantDerivativeConnectionDifferenceTerm (I := I) (M := M) g
                (metricPerturbationPathFromZero (I := I) (M := M) g W hWbound s)) W⟫_ℝ : Real) ≤
          (1 / 8 : Real) *
              ‖iteratedCovGrad (I := I) g 0 2 1 W‖ ^ 2 +
            K * ‖W‖ ^ 2 := by
  classical
  obtain ⟨C0, C1, hC00, hC10, hpart⟩ :=
    ricciPart_bds (I := I) (M := M) g
  obtain ⟨Cb, hCb0, hbase⟩ := ricciBase_l2 (I := I) (M := M) g
  obtain ⟨Kd, hKd0, hdiv⟩ :=
    exists_iteratedCovGrad_covDivergence_l2_le
      (I := I) (M := M) g 3
  let A0 : Real := Kd 0 * Real.sqrt C0
  let A1 : Real := Kd 0 * Real.sqrt C1
  let G : Real := 2 * Cb * A0
  let Hc : Real := 2 * Cb * A1
  let delta0 : Real := 1 / (16 * (1 + Hc))
  let K : Real := 4 * G ^ 2
  have hA00 : 0 ≤ A0 := mul_nonneg (hKd0 0) (Real.sqrt_nonneg _)
  have hA10 : 0 ≤ A1 := mul_nonneg (hKd0 0) (Real.sqrt_nonneg _)
  have hG0 : 0 ≤ G := by
    dsimp only [G]
    exact mul_nonneg (mul_nonneg (by norm_num) hCb0) hA00
  have hHc0 : 0 ≤ Hc := by
    dsimp only [Hc]
    exact mul_nonneg (mul_nonneg (by norm_num) hCb0) hA10
  have hden : 0 < 16 * (1 + Hc) :=
    mul_pos (by norm_num) (by linarith)
  have hdelta0 : 0 < delta0 := by
    dsimp only [delta0]
    exact one_div_pos.mpr hden
  have hdelta0half : delta0 < 1 / 2 := by
    dsimp only [delta0]
    apply (div_lt_iff₀ hden).2
    nlinarith
  have hK0 : 0 ≤ K := by
    dsimp only [K]
    exact mul_nonneg (by norm_num) (sq_nonneg G)
  refine ⟨delta0, K, hdelta0, hdelta0half, hK0, ?_⟩
  intro W hWsymm delta s hdelta0' hdeltaCap hWbound hs
  let P : SmoothCcTensor g 0 2 := s • W
  let gm : SmoothRiemannianMetric I M :=
    metricPerturbationPathFromZero (I := I) (M := M) g W hWbound s
  let D : SmoothCcTensor g 0 3 :=
    iteratedCovGrad (I := I) g 0 2 1 W
  let R : SmoothCcTensor g 0 4 :=
    ricciCovariantDerivativeConnectionDifferenceFluxReindex (I := I) (M := M) g gm W
  let S : SmoothCcTensor g 0 4 :=
    domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 4) 1) R
  let Base : SmoothCcTensor g 0 3 :=
    ricciConnectionDifferenceLoweredReindex (I := I) (M := M) g gm
  let Adj : SmoothCcTensor g 0 3 :=
    covDivergence (I := I) (M := M) g 3 S
  have hdeltaHalf : delta ≤ 1 / 2 :=
    hdeltaCap.trans hdelta0half.le
  have hdeltaLt : delta < 1 :=
    lt_of_le_of_lt hdeltaHalf (by norm_num)
  have hsSmall : s ∈ metricPerturbationPathDomain (δ := delta) (δ' := 0) :=
    Icc_subset_metricPerturbationPathDomain hdeltaLt (by norm_num) hs
  have htie : ∀ (y : M) (u v : TangentSpace I y),
      gm.inner y u v = g.inner y u v +
        ccTensorBilinSymm (I := I) g P y u v := by
    intro y u v
    have hpath := metricPerturbationPath_inner_of_mem (I := I) (M := M)
      g W 0 hWbound (zero_metricPerturbation_bound (I := I) (M := M) g)
      hsSmall y u v
    simpa only [gm, metricPerturbationPathFromZero, P, convexPerturbation, smul_zero,
      zero_add] using hpath
  have hsabs : |s| ≤ 1 := by
    rw [abs_of_nonneg hs.1]
    exact hs.2
  have hs2 : s ^ 2 ≤ 1 := by
    have hprod : 0 ≤ (1 - s) * (1 + s) :=
      mul_nonneg (sub_nonneg.mpr hs.2) (by linarith [hs.1])
    nlinarith
  have hPraw := gFibreOpBound_ccTensorBilinSymm_smul
    (I := I) (M := M) g s W hWbound
  have hrad : |s| * delta ≤ delta := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hsabs) hdelta0']
  have hPbound : metricCauchySchwarzBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g P) delta :=
    ric_bound_mono (I := I) (M := M) g P hrad
      (by simpa only [P] using hPraw)
  have hgrad : ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 3 y
          ((iteratedCovGrad (I := I) g 0 2 1 P).toSection y) ≤
        riemannianFiberNormSq (I := I) (M := M) g 0 3 y
          ((iteratedCovGrad (I := I) g 0 2 1 W).toSection y) := by
    intro y
    rw [show iteratedCovGrad (I := I) g 0 2 1 P =
        s • iteratedCovGrad (I := I) g 0 2 1 W from by
      simp only [P, iteratedCovGrad_smul]]
    rw [SmoothCcTensor.toSection_smul]
    change riemannianFiberNormSq (I := I) (M := M) g 0 3 y
        (s • (iteratedCovGrad (I := I) g 0 2 1 W).toSection y) ≤ _
    rw [DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul]
    exact mul_le_of_le_one_left
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 3 y _) hs2
  have hPnorm : ‖iteratedCovGrad (I := I) g 0 2 1 P‖ = s * ‖D‖ := by
    simp only [P, iteratedCovGrad_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs.1, D]
  have hpt := hpart gm P W hWsymm htie hdeltaHalf hdelta0'
    hPbound hWbound hgrad
  have hR0 : ‖R‖ ≤ Real.sqrt C0 * delta * ‖W‖ := by
    apply ric_l2_of_riemannianFiberNormSq (I := I) (M := M) g 0 4 0 2 R W
      (mul_nonneg (Real.sqrt_nonneg _) hdelta0')
    intro x
    calc
      riemannianFiberNormSq (I := I) (M := M) g 0 4 x
          (R.toSection x) ≤
        C0 * delta ^ 2 *
          riemannianFiberNormSq (I := I) (M := M) g 0 2 x
            (W.toSection x) := by
        simpa only [R] using (hpt x).1
      _ = (Real.sqrt C0 * delta) ^ 2 *
          riemannianFiberNormSq (I := I) (M := M) g 0 2 x
            (W.toSection x) := by
        rw [mul_pow, Real.sq_sqrt hC00]
  have hR1 : ‖covGrad (I := I) (M := M) g 0 4 R‖ ≤
      Real.sqrt C1 * delta * ‖D‖ := by
    apply ric_l2_of_riemannianFiberNormSq (I := I) (M := M) g 0 5 0 3
      (covGrad (I := I) (M := M) g 0 4 R) D
      (mul_nonneg (Real.sqrt_nonneg _) hdelta0')
    intro x
    calc
      riemannianFiberNormSq (I := I) (M := M) g 0 5 x
          ((covGrad (I := I) (M := M) g 0 4 R).toSection x) ≤
        C1 * delta ^ 2 *
          riemannianFiberNormSq (I := I) (M := M) g 0 3 x
            (D.toSection x) := by
        simpa only [R, D] using (hpt x).2
      _ = (Real.sqrt C1 * delta) ^ 2 *
          riemannianFiberNormSq (I := I) (M := M) g 0 3 x
            (D.toSection x) := by
        rw [mul_pow, Real.sq_sqrt hC10]
  have hS0 : ‖S‖ ≤ ‖R‖ := by
    simpa only [S, iteratedCovGrad_zero] using
      ric_perm_norm_le (I := I) (M := M) g R
        (Equiv.swap (0 : Fin 4) 1) 0
  have hS1 : ‖covGrad (I := I) (M := M) g 0 4 S‖ ≤
      ‖covGrad (I := I) (M := M) g 0 4 R‖ := by
    simpa only [S, iteratedCovGrad_succ, iteratedCovGrad_zero] using
      ric_perm_norm_le (I := I) (M := M) g R
        (Equiv.swap (0 : Fin 4) 1) 1
  have hsum :
      (∑ k ∈ Finset.range (0 + 2),
          ‖iteratedCovGrad (I := I) g 0 4 k S‖) =
        ‖S‖ + ‖covGrad (I := I) (M := M) g 0 4 S‖ := by
    norm_num [Finset.sum_range_succ]
  have hAdj0 : ‖Adj‖ ≤
      Kd 0 * (‖S‖ + ‖covGrad (I := I) (M := M) g 0 4 S‖) := by
    have h := hdiv 0 S
    simp only [iteratedCovGrad_zero] at h
    rw [hsum] at h
    simpa only [Adj] using h
  have hAdj1 : ‖Adj‖ ≤
      A0 * delta * ‖W‖ + A1 * delta * ‖D‖ := by
    calc
      ‖Adj‖ ≤ Kd 0 *
          (‖S‖ + ‖covGrad (I := I) (M := M) g 0 4 S‖) := hAdj0
      _ ≤ Kd 0 * (‖R‖ +
          ‖covGrad (I := I) (M := M) g 0 4 R‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hS0 hS1) (hKd0 0)
      _ ≤ Kd 0 * ((Real.sqrt C0 * delta * ‖W‖) +
          (Real.sqrt C1 * delta * ‖D‖)) :=
        mul_le_mul_of_nonneg_left (add_le_add hR0 hR1) (hKd0 0)
      _ = A0 * delta * ‖W‖ + A1 * delta * ‖D‖ := by
        dsimp only [A0, A1]
        ring
  have hBase0 : ‖Base‖ ≤ Cb * ‖D‖ := by
    have hraw := hbase gm P htie hdeltaHalf hdelta0' hPbound
    calc
      ‖Base‖ ≤ Cb *
          ‖iteratedCovGrad (I := I) g 0 2 1 P‖ := by
        simpa only [Base] using hraw
      _ = Cb * (s * ‖D‖) := by rw [hPnorm]
      _ ≤ Cb * (1 * ‖D‖) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg D)) hCb0
      _ = Cb * ‖D‖ := by ring
  have hgreen :
      (⟪W, operatorFieldApply (I := I) (M := M) g 2 2
          (ricciCovariantDerivativeConnectionDifferenceTerm (I := I) (M := M) g gm) W⟫_ℝ : Real) =
        -⟪Adj, Base⟫_ℝ := by
    change tensorL2Inner (I := I) (M := M) g 0 2 W.toFun
        (operatorFieldApply (I := I) (M := M) g 2 2
          (ricciCovariantDerivativeConnectionDifferenceTerm (I := I) (M := M) g gm) W).toFun =
      -tensorL2Inner (I := I) (M := M) g 0 3 Adj.toFun Base.toFun
    simpa only [Adj, S, R, Base, ricciCovariantDerivativeConnectionDifferenceAdjoint] using
      ricciCovariantDerivativeConnectionDifference_green_identity (I := I) (M := M) g gm W hWsymm
  have hAdjRhs0 : 0 ≤
      A0 * delta * ‖W‖ + A1 * delta * ‖D‖ :=
    add_nonneg
      (mul_nonneg (mul_nonneg hA00 hdelta0') (norm_nonneg W))
      (mul_nonneg (mul_nonneg hA10 hdelta0') (norm_nonneg D))
  have hprod : ‖Adj‖ * ‖Base‖ ≤
      (A0 * delta * ‖W‖ + A1 * delta * ‖D‖) *
        (Cb * ‖D‖) :=
    mul_le_mul hAdj1 hBase0 (norm_nonneg Base) hAdjRhs0
  have hpair :
      (-2 : Real) *
          (⟪W, operatorFieldApply (I := I) (M := M) g 2 2
            (ricciCovariantDerivativeConnectionDifferenceTerm (I := I) (M := M) g gm) W⟫_ℝ : Real) ≤
        G * delta * ‖W‖ * ‖D‖ +
          Hc * delta * ‖D‖ ^ 2 := by
    calc
      (-2 : Real) *
          (⟪W, operatorFieldApply (I := I) (M := M) g 2 2
            (ricciCovariantDerivativeConnectionDifferenceTerm (I := I) (M := M) g gm) W⟫_ℝ : Real) =
        2 * ⟪Adj, Base⟫_ℝ := by rw [hgreen]; ring
      _ ≤ 2 * |⟪Adj, Base⟫_ℝ| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
      _ ≤ 2 * (‖Adj‖ * ‖Base‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm Adj Base)
          (by norm_num)
      _ ≤ 2 * ((A0 * delta * ‖W‖ + A1 * delta * ‖D‖) *
          (Cb * ‖D‖)) := mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ = G * delta * ‖W‖ * ‖D‖ +
          Hc * delta * ‖D‖ ^ 2 := by
        dsimp only [G, Hc]
        ring
  have hHdelta : Hc * delta ≤ 1 / 16 := by
    calc
      Hc * delta ≤ Hc * delta0 :=
        mul_le_mul_of_nonneg_left hdeltaCap hHc0
      _ = Hc / (16 * (1 + Hc)) := by
        dsimp only [delta0]
        ring
      _ ≤ 1 / 16 := by
        apply (div_le_iff₀ hden).2
        calc
          Hc ≤ 1 + Hc := le_add_of_nonneg_left zero_le_one
          _ = (1 / 16 : Real) * (16 * (1 + Hc)) := by ring
  have hdeltaOne : delta ≤ 1 := hdeltaHalf.trans (by norm_num)
  have hdeltaFac : 0 ≤ (1 - delta) * (1 + delta) :=
    mul_nonneg (sub_nonneg.mpr hdeltaOne) (by linarith [hdelta0'])
  have hdeltaSq : delta ^ 2 ≤ 1 := by
    calc
      delta ^ 2 ≤ delta ^ 2 + (1 - delta) * (1 + delta) :=
        le_add_of_nonneg_right hdeltaFac
      _ = 1 := by ring
  have hcross : G * delta * ‖W‖ * ‖D‖ ≤
      (1 / 16 : Real) * ‖D‖ ^ 2 +
        4 * G ^ 2 * delta ^ 2 * ‖W‖ ^ 2 := by
    exact mul_mul_le_sixteenth_sq_add_four_sq G delta ‖W‖ ‖D‖
  have hgradTerm : Hc * delta * ‖D‖ ^ 2 ≤
      (1 / 16 : Real) * ‖D‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hHdelta (sq_nonneg ‖D‖)
  have hzeroTerm : 4 * G ^ 2 * delta ^ 2 * ‖W‖ ^ 2 ≤
      K * ‖W‖ ^ 2 := by
    dsimp only [K]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖W‖)
    calc
      4 * G ^ 2 * delta ^ 2 ≤ 4 * G ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hdeltaSq (by positivity)
      _ = 4 * G ^ 2 := by ring
  dsimp only [gm, D] at hpair hcross hgradTerm ⊢
  calc
    (-2 : Real) *
        (⟪W, operatorFieldApply (I := I) (M := M) g 2 2
          (ricciCovariantDerivativeConnectionDifferenceTerm (I := I) (M := M) g
            (metricPerturbationPathFromZero (I := I) (M := M) g W hWbound s)) W⟫_ℝ : Real) ≤
      G * delta * ‖W‖ *
          ‖iteratedCovGrad (I := I) g 0 2 1 W‖ +
        Hc * delta * ‖iteratedCovGrad (I := I) g 0 2 1 W‖ ^ 2 := hpair
    _ ≤ ((1 / 16 : Real) *
          ‖iteratedCovGrad (I := I) g 0 2 1 W‖ ^ 2 +
        4 * G ^ 2 * delta ^ 2 * ‖W‖ ^ 2) +
          (1 / 16 : Real) *
            ‖iteratedCovGrad (I := I) g 0 2 1 W‖ ^ 2 :=
      add_le_add hcross hgradTerm
    _ ≤ (1 / 8 : Real) *
          ‖iteratedCovGrad (I := I) g 0 2 1 W‖ ^ 2 +
        K * ‖W‖ ^ 2 := by linarith

end Spectral
end Analysis
end DifferentialGeometry

end

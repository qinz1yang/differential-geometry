import DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormBounds
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.CovariantOrderFibreNormBounds
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.RaisedKoszul.JetTower
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Iterated.Linear

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Integral.L2

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private lemma norm_eq_of_sq_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 = b ^ 2) : a = b := by
  have hsqrt := congrArg Real.sqrt h
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb] at hsqrt

omit [NeZero (Module.finrank ℝ E)] in
private lemma norm_iteratedCovGrad_domDomCongrSection_eq
    (g : SmoothRiemannianMetric I M) (s : ℕ) (σ : Equiv.Perm (Fin s))
    (S : SmoothCcTensor g 0 s) (n : ℕ) :
    ‖iteratedCovGrad (I := I) g 0 s n (domDomCongrSection (I := I) g σ S)‖ =
      ‖iteratedCovGrad (I := I) g 0 s n S‖ := by
  refine norm_eq_of_sq_eq (norm_nonneg _) (norm_nonneg _) ?_
  rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
    tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq,
    tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq]
  have hpt : (fun x => riemannianFiberNormSq (I := I) (M := M) g 0 (s + n) x
        ((iteratedCovGrad (I := I) g 0 s n
          (domDomCongrSection (I := I) g σ S)).toSection x)) =
      (fun x => riemannianFiberNormSq (I := I) (M := M) g 0 (s + n) x
        ((iteratedCovGrad (I := I) g 0 s n S).toSection x)) :=
    funext fun x =>
      riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) g σ S n x
  rw [hpt]

omit [NeZero (Module.finrank ℝ E)] in
private lemma norm_iteratedCovGrad_ccTensor02Symm_le
    (g : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2) (m : ℕ) :
    ‖iteratedCovGrad (I := I) g 0 2 m (ccTensor02Symm (I := I) g P)‖ ≤
      ‖iteratedCovGrad (I := I) g 0 2 m P‖ := by
  rw [iteratedCovGrad_ccTensor02Symm_eq (I := I) g P m]
  refine le_trans (norm_add_le _ _) ?_
  simp only [norm_smul, Real.norm_eq_abs]
  rw [norm_iteratedCovGrad_domDomCongrSection_eq (I := I) g 2 (Equiv.swap 0 1) P m,
    show |(1 / 2 : ℝ)| = 1 / 2 from by norm_num]
  linarith

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem norm_iteratedCovGrad_koszulCovec_le
    (g : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2) (n : ℕ) :
    ‖iteratedCovGrad (I := I) g 0 3 n (koszulCovecCc (I := I) g P)‖ ≤
      (3 / 2) * ‖iteratedCovGrad (I := I) g 0 2 (n + 1) P‖ := by
  set W : SmoothCcTensor g 0 3 := ccTensor02SymmCovGrad3 (I := I) g P with hW
  set DA : SmoothCcTensor g 0 3 :=
    domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 3) 2) W with hDA
  set DB : SmoothCcTensor g 0 3 := domDomCongrSection (I := I) g (finRotate 3) W with hDB
  set DC : SmoothCcTensor g 0 3 :=
    domDomCongrSection (I := I) g (Equiv.swap (1 : Fin 3) 2) W with hDC
  have hkos : koszulCovecCc (I := I) g P = (1 / 2 : ℝ) • (DA + DB - DC) := by
    rw [koszulCovecCc, hDA, hDB, hDC, hW]
  have hWeq : ‖iteratedCovGrad (I := I) g 0 3 n W‖ =
      ‖iteratedCovGrad (I := I) g 0 2 (n + 1) (ccTensor02Symm (I := I) g P)‖ := by
    refine norm_eq_of_sq_eq (norm_nonneg _) (norm_nonneg _) ?_
    rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
      tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq,
      tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq, hW, ccTensor02SymmCovGrad3_def]
    have hpt : (fun x => riemannianFiberNormSq (I := I) (M := M) g 0 (3 + n) x
          ((iteratedCovGrad (I := I) g 0 3 n
            (covGrad (I := I) (M := M) g 0 2 (ccTensor02Symm (I := I) g P))).toSection x)) =
        (fun x => riemannianFiberNormSq (I := I) (M := M) g 0 (2 + (n + 1)) x
          ((iteratedCovGrad (I := I) g 0 2 (n + 1) (ccTensor02Symm (I := I) g P)).toSection x)) :=
      funext fun x =>
        riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_rs (I := I) g 0 2 n
          (ccTensor02Symm (I := I) g P) x
    rw [hpt]
  have hDAeq : ‖iteratedCovGrad (I := I) g 0 3 n DA‖ =
      ‖iteratedCovGrad (I := I) g 0 3 n W‖ := by
    rw [hDA]; exact norm_iteratedCovGrad_domDomCongrSection_eq (I := I) g 3 _ W n
  have hDBeq : ‖iteratedCovGrad (I := I) g 0 3 n DB‖ =
      ‖iteratedCovGrad (I := I) g 0 3 n W‖ := by
    rw [hDB]; exact norm_iteratedCovGrad_domDomCongrSection_eq (I := I) g 3 _ W n
  have hDCeq : ‖iteratedCovGrad (I := I) g 0 3 n DC‖ =
      ‖iteratedCovGrad (I := I) g 0 3 n W‖ := by
    rw [hDC]; exact norm_iteratedCovGrad_domDomCongrSection_eq (I := I) g 3 _ W n
  have hsymm_le := norm_iteratedCovGrad_ccTensor02Symm_le (I := I) g P (n + 1)
  have hWbound : ‖iteratedCovGrad (I := I) g 0 3 n W‖ ≤
      ‖iteratedCovGrad (I := I) g 0 2 (n + 1) P‖ := le_trans (le_of_eq hWeq) hsymm_le
  have htri : ‖iteratedCovGrad (I := I) g 0 3 n (DA + DB - DC)‖ ≤
      ‖iteratedCovGrad (I := I) g 0 3 n DA‖ + ‖iteratedCovGrad (I := I) g 0 3 n DB‖ +
        ‖iteratedCovGrad (I := I) g 0 3 n DC‖ := by
    rw [show DA + DB - DC = DA + DB + (-DC) from by abel, iteratedCovGrad_add,
      iteratedCovGrad_add, iteratedCovGrad_neg]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_neg]
    exact add_le_add (norm_add_le _ _) le_rfl
  rw [hDAeq, hDBeq, hDCeq] at htri
  rw [hkos, iteratedCovGrad_smul, norm_smul, Real.norm_eq_abs,
    show |(1 / 2 : ℝ)| = 1 / 2 from by norm_num]
  linarith [htri, hWbound]

end DifferentialGeometry.Geometry.Connection

end

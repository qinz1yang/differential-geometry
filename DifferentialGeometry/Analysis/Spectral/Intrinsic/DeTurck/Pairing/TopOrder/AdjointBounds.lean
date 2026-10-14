import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.Decomposition
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.Polarization
import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.OperatorField.LpProduct
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Kernel.L2JetBound

open DifferentialGeometry.TensorMetric (
  riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_nonneg
  riemannianFiberNormSq_sub_le)

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold DifferentialGeometry.Tensor0SBundle
open scoped BigOperators Manifold ContDiff RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.PDE.DeTurck.RicciLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete Real E

private local instance edgePartnerTensorRSModelNormedAddCommGroup (r s : ℕ) :
    NormedAddCommGroup (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedAddCommGroup r s

private local instance edgePartnerTensorRSModelNormedSpace (r s : ℕ) :
    NormedSpace ℝ (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedSpace r s

private local instance edgePartnerTensorRSTotalSpaceTopology (r s : ℕ) :
    TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x)) :=
  Tensor0SBundle.tensorRSBundleTopology r s

private local instance edgePartnerTensorRSFiberBundle (r s : ℕ) :
    FiberBundle (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x) :=
  Tensor0SBundle.tensorRSBundleFiber r s

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma edge_symm_eq (g : SmoothRiemannianMetric I M)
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

omit [NeZero (Module.finrank Real E)] [CompactSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem edge_full_split
    (g gm : SmoothRiemannianMetric I M) :
    metricComparisonEndomorphismField (I := I) (M := M) g gm =
      metricComparisonDifferenceEndomorphismField (I := I) g gm +
        metricComparisonEndomorphismField (I := I) (M := M) g g := by
  apply ContMDiffSection.ext
  intro x
  rw [show ((metricComparisonDifferenceEndomorphismField (I := I) g gm +
      metricComparisonEndomorphismField (I := I) (M := M) g g) x) =
      metricComparisonDifferenceEndomorphismField (I := I) g gm x +
        metricComparisonEndomorphismField (I := I) (M := M) g g x from by
          rw [ContMDiffSection.coe_add]
          rfl]
  apply ContinuousLinearMap.ext
  intro v
  rw [metricComparisonEndomorphismField_apply, add_apply]
  rw [show metricComparisonDifferenceEndomorphismField (I := I) g gm x =
      metricComparisonDifferenceEndomorphism (I := I) g gm x from rfl]
  rw [metricComparisonEndomorphismField_apply,
    metricComparisonEndomorphism_eq_diff_add_id (I := I) g gm x v]
  rw [show metricComparisonEndomorphism (I := I) g g x v = v from by
    rw [metricComparisonEndomorphism_apply, inverseMetricSharpFib_g0FlatCLM]]

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [BoundarylessManifold I M] [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
private theorem edge_insert_add
    (g : SmoothRiemannianMetric I M) (s : Nat)
    (A B : ContMDiffSection I (E →L[Real] E) ∞
      (fun x : M => TangentSpace I x →L[Real] TangentSpace I x)) :
    endoSlotZeroCcTensor (I := I) (M := M) g s (A + B) =
      endoSlotZeroCcTensor (I := I) (M := M) g s A +
        endoSlotZeroCcTensor (I := I) (M := M) g s B := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  rw [show ((endoSlotZeroCcTensor (I := I) (M := M) g s A +
      endoSlotZeroCcTensor (I := I) (M := M) g s B).toSection x) =
      (endoSlotZeroCcTensor (I := I) (M := M) g s A).toSection x +
        (endoSlotZeroCcTensor (I := I) (M := M) g s B).toSection x from by
          rw [SmoothCcTensor.toSection_add]
          rfl]
  rw [add_apply]
  simp only [slotInsertEndoCc_toSection]
  rw [show ((A + B) x) = A x + B x from by
    rw [ContMDiffSection.coe_add]
    rfl]
  rw [slotInsertEndoFib_add_left, add_apply]

omit [NeZero (Module.finrank Real E)] [CompactSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma edge_endo_id_zero (g : SmoothRiemannianMetric I M)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M)
    (v : TangentSpace I x) :
    ((endoCovariantDerivative (I := I) (M := M) g)
        (metricComparisonEndomorphismField (I := I) (M := M) g g) x v) (Y x) = 0 := by
  have hLeib := endoCovariantDerivative_apply (I := I) (M := M) g
    (metricComparisonEndomorphismField (I := I) (M := M) g g) Y x v
  have hLambda : (fun y : M =>
      (metricComparisonEndomorphismField (I := I) (M := M) g g y) (Y y)) =
      (fun y : M => Y y) := by
    funext y
    rw [metricComparisonEndomorphismField_apply, metricComparisonEndomorphism_apply,
      inverseMetricSharpFib_g0FlatCLM]
  rw [hLeib, hLambda]
  rw [metricComparisonEndomorphismField_apply, metricComparisonEndomorphism_apply,
    inverseMetricSharpFib_g0FlatCLM, sub_self]

omit [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank Real E)] in
set_option backward.isDefEq.respectTransparency false in
private lemma edge_cov_insert_id (g : SmoothRiemannianMetric I M) (s : Nat) :
    covGrad (I := I) (M := M) g (s + 1) (s + 1)
        (endoSlotZeroCcTensor (I := I) (M := M) g s
          (metricComparisonEndomorphismField (I := I) (M := M) g g)) = 0 := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  rw [covGrad_toSection_apply_eval (I := I) (M := M) g (s + 1) (s + 1)
    (endoSlotZeroCcTensor (I := I) (M := M) g s
      (metricComparisonEndomorphismField (I := I) (M := M) g g)) x D m]
  rw [tensorCovDerivAt_slotInsertEndoCc_eq (I := I) (M := M) g s
    (metricComparisonEndomorphismField (I := I) (M := M) g g) x (m 0)]
  rw [show ((endoCovariantDerivative (I := I) (M := M) g)
        (metricComparisonEndomorphismField (I := I) (M := M) g g) x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))) =
      (0 : TangentSpace I x →L[Real] TangentSpace I x) from by
    apply ContinuousLinearMap.ext
    intro w
    rw [zero_apply]
    obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := I)
      (F := E) (V := fun y : M => TangentSpace I y) (n := (⊤ : ℕ∞)) x w
    rw [← hY]
    exact edge_endo_id_zero (I := I) (M := M) g Y x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))]
  rw [show slotInsertEndoFib (I := I) (M := M) (s + 1) 0 x
        (0 : TangentSpace I x →L[Real] TangentSpace I x) = 0 from by
    rw [show (0 : TangentSpace I x →L[Real] TangentSpace I x) =
        (0 : Real) • (0 : TangentSpace I x →L[Real] TangentSpace I x) from
      (zero_smul Real _).symm,
      slotInsertEndoFib_smul_left, zero_smul]]
  simp [SmoothCcTensor.toSection_zero]

omit [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank Real E)] in
set_option backward.isDefEq.respectTransparency false in
private theorem edge_cov_full_eq
    (g gm : SmoothRiemannianMetric I M) (s : Nat) :
    covGrad (I := I) (M := M) g (s + 1) (s + 1)
        (endoSlotZeroCcTensor (I := I) (M := M) g s
          (metricComparisonEndomorphismField (I := I) (M := M) g gm)) =
      covGrad (I := I) (M := M) g (s + 1) (s + 1)
        (endoSlotZeroCcTensor (I := I) (M := M) g s
          (metricComparisonDifferenceEndomorphismField (I := I) g gm)) := by
  rw [edge_full_split (I := I) (M := M) g gm,
    edge_insert_add (I := I) (M := M) g s, covGrad_add,
    edge_cov_insert_id (I := I) (M := M) g s, add_zero]

omit [SigmaCompactSpace M] in
theorem fullMetricComparisonCoefficient_covariantDerivative_bound (g : SmoothRiemannianMetric I M) :
    ∃ A : Real, 0 ≤ A ∧
      ∀ (gm : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          gm.inner y v w = g.inner y v w +
            ccTensorBilinSymm (I := I) g T y v w)
        {delta : Real}, delta ≤ 1 / 2 → 0 ≤ delta →
        metricCauchySchwarzBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) delta →
        ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 2 3 x
              ((covGrad (I := I) (M := M) g 2 2
                (endoSlotZeroCcTensor (I := I) (M := M) g 1
                  (metricComparisonEndomorphismField (I := I) (M := M) g gm))).toSection x) ≤
            A * riemannianFiberNormSq (I := I) (M := M) g 0 3 x
              ((iteratedCovGrad (I := I) g 0 2 1 T).toSection x) := by
  classical
  obtain ⟨C, hC, hgrid⟩ :=
    exists_metricComparisonDifferenceEndomorphismField_slot_covariant_jet_bound
      (I := I) (M := M) g (show (1 / 2 : Real) < 1 by norm_num)
  refine ⟨C 1, hC 1, ?_⟩
  intro gm T htie delta hdelta hdelta0 hbound x
  rw [edge_cov_full_eq (I := I) (M := M) g gm 1]
  have h := hgrid gm T htie hdelta hdelta0 hbound 1 x
  have hcongr {a b : ℕ} (hab : a = b) {Y : SmoothCcTensor g 0 a}
      {Z : SmoothCcTensor g 0 b} (hYZ : HEq Y Z) :
      riemannianFiberNormSq (I := I) (M := M) g 0 a x (Y.toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g 0 b x (Z.toSection x) := by
    subst hab
    rw [eq_of_heq hYZ]
  have hone : (![1] : Fin 1 → ℕ) 0 = 1 := by rfl
  have hindex {i j : ℕ} (hij : i = j) :
      HEq (iteratedCovGrad (I := I) g 0 2 i T)
        (iteratedCovGrad (I := I) g 0 2 j T) := by
    subst hij
    exact HEq.rfl
  have hiter :
      HEq (iteratedCovGrad (I := I) g 0 2 ((![1] : Fin 1 → ℕ) 0) T)
        (covGrad (I := I) (M := M) g 0 2 T) := by
    refine HEq.trans (hindex hone) (heq_of_eq ?_)
    rw [iteratedCovGrad_succ, iteratedCovGrad_zero]
  have hnorm :
      riemannianFiberNormSq (I := I) (M := M) g 0
          (2 + (![1] : Fin 1 → ℕ) 0) x
          ((iteratedCovGrad (I := I) g 0 2 ((![1] : Fin 1 → ℕ) 0) T).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g 0 3 x
          ((covGrad (I := I) (M := M) g 0 2 T).toSection x) := by
    exact hcongr (by omega) hiter
  have hgridOne :
      riemannianFiberNormSq (I := I) (M := M) g 0 3 x
          ((covGrad (I := I) (M := M) g 0 2 T).toSection x) =
        ∑ n ∈ Finset.range 2,
          ∑ e ∈ Finset.Nat.antidiagonalTuple n 1,
            ∏ m : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g 0 (2 + e m) x
                ((iteratedCovGrad (I := I) g 0 2 (e m) T).toSection x) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    rw [show Finset.Nat.antidiagonalTuple 0 1 = ∅ from
      Finset.Nat.antidiagonalTuple_zero_succ 0]
    rw [show Finset.Nat.antidiagonalTuple 1 1 = {![1]} from
      Finset.Nat.antidiagonalTuple_one 1]
    simp only [Finset.sum_empty, Finset.sum_singleton, zero_add]
    rw [Fin.prod_univ_one, hnorm]
  convert h using 1
  · simp only [Nat.reduceAdd]
    rw [iteratedCovGrad_succ, iteratedCovGrad_zero]
  · simp only [Nat.reduceAdd, mul_eq_mul_left_iff]
    exact Or.inl hgridOne

omit [NeZero (Module.finrank Real E)] [BoundarylessManifold I M]
  [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem fullMetricComparisonCoefficient_norm_bound
    (g gm : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      gm.inner y v w = g.inner y v w +
        ccTensorBilinSymm (I := I) g T y v w)
    {delta : Real} (hdelta : delta ≤ 1 / 2) (hdelta0 : 0 ≤ delta)
    (hbound : metricCauchySchwarzBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 2 2 x
        ((endoSlotZeroCcTensor (I := I) (M := M) g 1
          (metricComparisonEndomorphismField (I := I) (M := M) g gm)).toSection x) ≤
      (2 * (Module.finrank Real E : Real)) ^ 2 := by
  have hdelta_lt : delta < 1 := lt_of_le_of_lt hdelta (by norm_num)
  have hraw := riemannianFiberNormSq_gInvSlotEndo_le
    (I := I) (M := M) g gm
    (ccTensorBilinSymm (I := I) g T) htie hdelta_lt hdelta0 hbound x
  have hden : 0 < 1 - delta := by linarith
  have hfrac : 1 / (1 - delta) ≤ (2 : Real) := by
    rw [div_le_iff₀ hden]
    linarith
  have hfrac0 : 0 ≤ 1 / (1 - delta) := by positivity
  have hd : 0 ≤ (Module.finrank Real E : Real) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hfrac hd
  change riemannianFiberNormSq (I := I) (M := M) g 2 2 x
      (show TensorRSSpace 2 2 I x from
        TensorRSSpace.ofCLM (gInvSlotEndo (I := I) g gm x)) ≤ _
  refine hraw.trans ?_
  simpa [mul_comm] using pow_le_pow_left₀ (mul_nonneg hd hfrac0) hmul 2

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma edge_app_le (g : SmoothRiemannianMetric I M)
    (r s : Nat) (Phi : SmoothCcTensor g r s)
    (W : SmoothCcTensor g 0 r) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 0 s x
        ((operatorFieldApply (I := I) (M := M) g r s Phi W).toSection x) ≤
      riemannianFiberNormSq (I := I) (M := M) g r s x (Phi.toSection x) *
        riemannianFiberNormSq (I := I) (M := M) g 0 r x (W.toSection x) := by
  rw [operatorFieldApplication_toSection]
  exact riemannianFiberNormSq_compRS_le_mul
    (I := I) (M := M) g 0 r s x (Phi.toSection x) (W.toSection x)

omit [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank Real E)] in
theorem slotInsertionCoefficient_norm_bound
    (g gm : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      gm.inner y v w = g.inner y v w +
        ccTensorBilinSymm (I := I) g T y v w)
    {delta : Real} (hdelta : delta ≤ 1 / 2) (hdelta0 : 0 ≤ delta)
    (hbound : metricCauchySchwarzBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (j : Fin 2) (S : SmoothCcTensor g 0 2) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 0 2 x
        ((secondSlotInsertionCoefficient (I := I) (M := M) g
          (metricComparisonEndomorphismField (I := I) (M := M) g gm) j S).toSection x) ≤
      (2 * (Module.finrank Real E : Real)) ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g 0 2 x (S.toSection x) := by
  let P : SmoothCcTensor g 0 2 :=
    domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) j) S
  let Phi : SmoothCcTensor g 2 2 :=
    endoSlotZeroCcTensor (I := I) (M := M) g 1
      (metricComparisonEndomorphismField (I := I) (M := M) g gm)
  have hout := riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection
    (I := I) (M := M) g (Equiv.swap (0 : Fin 2) j)
    (operatorFieldApply (I := I) (M := M) g 2 2 Phi P) 0 x
  have hout' :
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          ((secondSlotInsertionCoefficient (I := I) (M := M) g
            (metricComparisonEndomorphismField (I := I) (M := M) g gm) j S).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          ((operatorFieldApply (I := I) (M := M) g 2 2 Phi P).toSection x) := by
    simpa only [secondSlotInsertionCoefficient, Phi, P, iteratedCovGrad_zero] using hout
  rw [hout']
  have happ := edge_app_le (I := I) (M := M) g 2 2 Phi P x
  have hphi := fullMetricComparisonCoefficient_norm_bound (I := I) (M := M) g gm T htie hdelta hdelta0 hbound x
  have hp := riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection
    (I := I) (M := M) g (Equiv.swap (0 : Fin 2) j) S 0 x
  have hp' : riemannianFiberNormSq (I := I) (M := M) g 0 2 x (P.toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x (S.toSection x) := by
    simpa only [P, iteratedCovGrad_zero] using hp
  calc
    _ ≤ riemannianFiberNormSq (I := I) (M := M) g 2 2 x (Phi.toSection x) *
        riemannianFiberNormSq (I := I) (M := M) g 0 2 x (P.toSection x) := happ
    _ ≤ (2 * (Module.finrank Real E : Real)) ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g 0 2 x (P.toSection x) :=
      mul_le_mul_of_nonneg_right hphi
        (riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 2 x _)
    _ = _ := by rw [hp']

omit [SigmaCompactSpace M] in
theorem slotInsertionCoefficient_covariantDerivative_bound (g : SmoothRiemannianMetric I M) :
    ∃ K : Real, 0 ≤ K ∧
      ∀ (gm : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          gm.inner y v w = g.inner y v w +
            ccTensorBilinSymm (I := I) g T y v w)
        {delta : Real}, delta ≤ 1 / 2 → 0 ≤ delta →
        metricCauchySchwarzBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) delta →
        ∀ (j : Fin 2) (S : SmoothCcTensor g 0 2) (x : M),
          riemannianFiberNormSq (I := I) (M := M) g 0 3 x
              ((covGrad (I := I) (M := M) g 0 2
                (secondSlotInsertionCoefficient (I := I) (M := M) g
                  (metricComparisonEndomorphismField (I := I) (M := M) g gm) j S)).toSection x) ≤
            K *
              (riemannianFiberNormSq (I := I) (M := M) g 0 3 x
                    ((iteratedCovGrad (I := I) g 0 2 1 T).toSection x) *
                  riemannianFiberNormSq (I := I) (M := M) g 0 2 x
                    (S.toSection x) +
                riemannianFiberNormSq (I := I) (M := M) g 0 3 x
                  ((covGrad (I := I) (M := M) g 0 2 S).toSection x)) := by
  classical
  obtain ⟨A, hA0, hA⟩ := fullMetricComparisonCoefficient_covariantDerivative_bound (I := I) (M := M) g
  let F : Real := (2 * (Module.finrank Real E : Real)) ^ 2
  let K : Real := 2 * (A + F)
  have hF0 : 0 ≤ F := sq_nonneg _
  have hK0 : 0 ≤ K := mul_nonneg (by norm_num) (add_nonneg hA0 hF0)
  refine ⟨K, hK0, ?_⟩
  intro gm T htie delta hdelta hdelta0 hbound j S x
  let P : SmoothCcTensor g 0 2 :=
    domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) j) S
  let Phi : SmoothCcTensor g 2 2 :=
    endoSlotZeroCcTensor (I := I) (M := M) g 1
      (metricComparisonEndomorphismField (I := I) (M := M) g gm)
  let U : SmoothCcTensor g 0 3 :=
    operatorFieldApply (I := I) (M := M) g 2 3
      (covGrad (I := I) (M := M) g 2 2 Phi) P
  let V : SmoothCcTensor g 0 3 :=
    operatorFieldApply (I := I) (M := M) g 3 3
      (slotExtend (I := I) (M := M) g 2 2 Phi)
      (covGrad (I := I) (M := M) g 0 2 P)
  have hout := riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection
    (I := I) (M := M) g (Equiv.swap (0 : Fin 2) j)
    (operatorFieldApply (I := I) (M := M) g 2 2 Phi P) 1 x
  have hout' :
      riemannianFiberNormSq (I := I) (M := M) g 0 3 x
          ((covGrad (I := I) (M := M) g 0 2
            (secondSlotInsertionCoefficient (I := I) (M := M) g
              (metricComparisonEndomorphismField (I := I) (M := M) g gm) j S)).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g 0 3 x
          ((covGrad (I := I) (M := M) g 0 2
            (operatorFieldApply (I := I) (M := M) g 2 2 Phi P)).toSection x) := by
    simpa only [secondSlotInsertionCoefficient, Phi, P, iteratedCovGrad_succ,
      iteratedCovGrad_zero] using hout
  rw [hout']
  have hprod : covGrad (I := I) (M := M) g 0 2
      (operatorFieldApply (I := I) (M := M) g 2 2 Phi P) = U + V := by
    simpa only [U, V] using
      covGrad_operatorFieldApply_eq (I := I) (M := M) g 2 2 Phi P
  rw [hprod]
  have hadd := riemannianFiberNormSq_add_le
    (I := I) (M := M) g 0 3 x (U.toSection x) (V.toSection x)
  have hpa := riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection
    (I := I) (M := M) g (Equiv.swap (0 : Fin 2) j) S 0 x
  have hp0 : riemannianFiberNormSq (I := I) (M := M) g 0 2 x (P.toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x (S.toSection x) := by
    simpa only [P, iteratedCovGrad_zero] using hpa
  have hpb := riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection
    (I := I) (M := M) g (Equiv.swap (0 : Fin 2) j) S 1 x
  have hp1 : riemannianFiberNormSq (I := I) (M := M) g 0 3 x
      ((covGrad (I := I) (M := M) g 0 2 P).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g 0 3 x
        ((covGrad (I := I) (M := M) g 0 2 S).toSection x) := by
    simpa only [P, iteratedCovGrad_succ, iteratedCovGrad_zero] using hpb
  have hphi0 : riemannianFiberNormSq (I := I) (M := M) g 2 2 x
      (Phi.toSection x) ≤ F := by
    simpa only [Phi, F] using
      fullMetricComparisonCoefficient_norm_bound (I := I) (M := M) g gm T htie hdelta hdelta0 hbound x
  have hphi1 : riemannianFiberNormSq (I := I) (M := M) g 2 3 x
      ((covGrad (I := I) (M := M) g 2 2 Phi).toSection x) ≤
      A * riemannianFiberNormSq (I := I) (M := M) g 0 3 x
        ((iteratedCovGrad (I := I) g 0 2 1 T).toSection x) := by
    simpa only [Phi] using hA gm T htie hdelta hdelta0 hbound x
  have hU : riemannianFiberNormSq (I := I) (M := M) g 0 3 x (U.toSection x) ≤
      A * riemannianFiberNormSq (I := I) (M := M) g 0 3 x
          ((iteratedCovGrad (I := I) g 0 2 1 T).toSection x) *
        riemannianFiberNormSq (I := I) (M := M) g 0 2 x (S.toSection x) := by
    refine (edge_app_le (I := I) (M := M) g 2 3
      (covGrad (I := I) (M := M) g 2 2 Phi) P x).trans ?_
    rw [hp0]
    exact mul_le_mul_of_nonneg_right hphi1
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 2 x _)
  have hV : riemannianFiberNormSq (I := I) (M := M) g 0 3 x (V.toSection x) ≤
      F * riemannianFiberNormSq (I := I) (M := M) g 0 3 x
        ((covGrad (I := I) (M := M) g 0 2 S).toSection x) := by
    refine (riemannianFiberNormSq_comp_slotExtend_le
      (I := I) (M := M) g 2 2 Phi
      (covGrad (I := I) (M := M) g 0 2 P) x).trans ?_
    rw [hp1]
    exact mul_le_mul_of_nonneg_right hphi0
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 3 x _)
  let X : Real := riemannianFiberNormSq (I := I) (M := M) g 0 3 x
      ((iteratedCovGrad (I := I) g 0 2 1 T).toSection x) *
    riemannianFiberNormSq (I := I) (M := M) g 0 2 x (S.toSection x)
  let Y : Real := riemannianFiberNormSq (I := I) (M := M) g 0 3 x
      ((covGrad (I := I) (M := M) g 0 2 S).toSection x)
  have hX0 : 0 ≤ X := mul_nonneg
    (riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 3 x _)
    (riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 2 x _)
  have hY0 : 0 ≤ Y := riemannianFiberNormSq_nonneg
    (I := I) (M := M) g 0 3 x _
  calc
    _ ≤ 2 * riemannianFiberNormSq (I := I) (M := M) g 0 3 x (U.toSection x) +
        2 * riemannianFiberNormSq (I := I) (M := M) g 0 3 x (V.toSection x) := hadd
    _ ≤ 2 * (A * X) + 2 * (F * Y) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (by simpa only [X, mul_assoc] using hU) (by norm_num))
        (mul_le_mul_of_nonneg_left (by simpa only [Y] using hV) (by norm_num))
    _ ≤ K * (X + Y) := by
      dsimp only [K]
      calc
        2 * (A * X) + 2 * (F * Y) = 2 * (A * X + F * Y) := by ring
        _ ≤ 2 * ((A + F) * (X + Y)) := mul_le_mul_of_nonneg_left (by
          calc
            A * X + F * Y ≤ A * X + F * Y + (A * Y + F * X) :=
              le_add_of_nonneg_right (add_nonneg (mul_nonneg hA0 hY0) (mul_nonneg hF0 hX0))
            _ = (A + F) * (X + Y) := by ring) (by norm_num)
        _ = 2 * (A + F) * (X + Y) := by ring
    _ = _ := by rfl

omit [SigmaCompactSpace M] in
theorem metricComparisonRaiseCoefficient_iteratedCovGrad_bound (g : SmoothRiemannianMetric I M) :
    ∃ Z D : Real, 0 ≤ Z ∧ 0 ≤ D ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (P T : SmoothCcTensor g 0 2)
        (_hTsymm : ∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm (I := I) g T x v w =
            smoothCcTensorBilinForm (I := I) g T x w v)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          gm.inner y v w = g.inner y v w +
            ccTensorBilinSymm (I := I) g P y v w)
        {delta : Real}, delta ≤ 1 / 2 → 0 ≤ delta →
        metricCauchySchwarzBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) delta →
        metricCauchySchwarzBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) delta →
        (∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 0 3 x
              ((iteratedCovGrad (I := I) g 0 2 1 P).toSection x) ≤
            riemannianFiberNormSq (I := I) (M := M) g 0 3 x
              ((iteratedCovGrad (I := I) g 0 2 1 T).toSection x)) →
        ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 0 2 x
              ((secondSlotMetricComparisonCoefficient (I := I) (M := M) g gm T).toSection x) ≤
              Z * delta ^ 2 ∧
            riemannianFiberNormSq (I := I) (M := M) g 0 3 x
              ((covGrad (I := I) (M := M) g 0 2
                (secondSlotMetricComparisonCoefficient (I := I) (M := M) g gm T)).toSection x) ≤
              D * riemannianFiberNormSq (I := I) (M := M) g 0 3 x
                ((iteratedCovGrad (I := I) g 0 2 1 T).toSection x) := by
  classical
  obtain ⟨K, hK0, hK⟩ := slotInsertionCoefficient_covariantDerivative_bound (I := I) (M := M) g
  let d : Real := Module.finrank Real E
  let F : Real := (2 * d) ^ 2
  let D0 : Real := K * (d ^ 2 + 1)
  let Z : Real := F ^ 2 * d ^ 2
  let D : Real := K * (F * d ^ 2 + D0)
  have hd0 : 0 ≤ d := by dsimp only [d]; positivity
  have hF0 : 0 ≤ F := sq_nonneg _
  have hD00 : 0 ≤ D0 := mul_nonneg hK0 (by positivity)
  have hZ0 : 0 ≤ Z := mul_nonneg (sq_nonneg F) (sq_nonneg d)
  have hD0 : 0 ≤ D := mul_nonneg hK0
    (add_nonneg (mul_nonneg hF0 (sq_nonneg d)) hD00)
  refine ⟨Z, D, hZ0, hD0, ?_⟩
  intro gm P T hTsymm htie delta hdelta hdelta0 hPbound hTbound hgrad x
  let T0 : Real := riemannianFiberNormSq (I := I) (M := M) g 0 2 x
    (T.toSection x)
  let T1 : Real := riemannianFiberNormSq (I := I) (M := M) g 0 3 x
    ((iteratedCovGrad (I := I) g 0 2 1 T).toSection x)
  let P1 : Real := riemannianFiberNormSq (I := I) (M := M) g 0 3 x
    ((iteratedCovGrad (I := I) g 0 2 1 P).toSection x)
  let S0 : SmoothCcTensor g 0 2 :=
    secondSlotInsertionCoefficient (I := I) (M := M) g
      (metricComparisonEndomorphismField (I := I) (M := M) g gm) 0 T
  have hsymm : ccTensor02Symm (I := I) (M := M) g T = T :=
    edge_symm_eq (I := I) (M := M) g T hTsymm
  have hT0 := symmC0_riemannianFiberNormSq_le (I := I) (M := M) g T hdelta0 hTbound x
  rw [hsymm] at hT0
  have hT0' : T0 ≤ d ^ 2 * delta ^ 2 := by
    simpa only [T0, d] using hT0
  have hdsq : delta ^ 2 ≤ 1 := by
    have hdelta1 : delta ≤ 1 := hdelta.trans (by norm_num)
    simpa using pow_le_pow_left₀ hdelta0 hdelta1 2
  have hT0coarse : T0 ≤ d ^ 2 := by
    calc
      T0 ≤ d ^ 2 * delta ^ 2 := hT0'
      _ ≤ d ^ 2 * 1 := mul_le_mul_of_nonneg_left hdsq (sq_nonneg d)
      _ = d ^ 2 := mul_one _
  have hT00 : 0 ≤ T0 := riemannianFiberNormSq_nonneg
    (I := I) (M := M) g 0 2 x _
  have hT10 : 0 ≤ T1 := riemannianFiberNormSq_nonneg
    (I := I) (M := M) g 0 3 x _
  have hP1T1 : P1 ≤ T1 := by simpa only [P1, T1] using hgrad x
  have hS00 : riemannianFiberNormSq (I := I) (M := M) g 0 2 x
      (S0.toSection x) ≤ F * T0 := by
    simpa only [S0, F, d, T0] using
      slotInsertionCoefficient_norm_bound (I := I) (M := M) g gm P htie hdelta hdelta0 hPbound 0 T x
  have hS01raw := hK gm P htie hdelta hdelta0 hPbound 0 T x
  have hS01 : riemannianFiberNormSq (I := I) (M := M) g 0 3 x
      ((covGrad (I := I) (M := M) g 0 2 S0).toSection x) ≤ D0 * T1 := by
    have hraw : riemannianFiberNormSq (I := I) (M := M) g 0 3 x
        ((covGrad (I := I) (M := M) g 0 2 S0).toSection x) ≤
        K * (P1 * T0 + T1) := by
      simpa only [S0, P1, T0, T1, iteratedCovGrad_succ,
        iteratedCovGrad_zero] using hS01raw
    calc
      _ ≤ K * (P1 * T0 + T1) := hraw
      _ ≤ K * (T1 * T0 + T1) := by
        refine mul_le_mul_of_nonneg_left ?_ hK0
        exact add_le_add (mul_le_mul_of_nonneg_right hP1T1 hT00) le_rfl
      _ ≤ K * (T1 * d ^ 2 + T1) := by
        refine mul_le_mul_of_nonneg_left ?_ hK0
        exact add_le_add (mul_le_mul_of_nonneg_left hT0coarse hT10) le_rfl
      _ = D0 * T1 := by simp only [D0]; ring
  have hR0 := slotInsertionCoefficient_norm_bound (I := I) (M := M) g gm P htie
    hdelta hdelta0 hPbound 1 S0 x
  have hR1 := hK gm P htie hdelta hdelta0 hPbound 1 S0 x
  have hR0' : riemannianFiberNormSq (I := I) (M := M) g 0 2 x
      ((secondSlotMetricComparisonCoefficient (I := I) (M := M) g gm T).toSection x) ≤ Z * delta ^ 2 := by
    have hraw : riemannianFiberNormSq (I := I) (M := M) g 0 2 x
        ((secondSlotMetricComparisonCoefficient (I := I) (M := M) g gm T).toSection x) ≤
        F * riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (S0.toSection x) := by
      simpa only [secondSlotMetricComparisonCoefficient, S0, F, d] using hR0
    calc
      _ ≤ F * riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (S0.toSection x) := hraw
      _ ≤ F * (F * T0) := mul_le_mul_of_nonneg_left hS00 hF0
      _ ≤ F * (F * (d ^ 2 * delta ^ 2)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hT0' hF0) hF0
      _ = Z * delta ^ 2 := by simp only [Z]; ring
  have hR1' : riemannianFiberNormSq (I := I) (M := M) g 0 3 x
      ((covGrad (I := I) (M := M) g 0 2
        (secondSlotMetricComparisonCoefficient (I := I) (M := M) g gm T)).toSection x) ≤ D * T1 := by
    have hraw : riemannianFiberNormSq (I := I) (M := M) g 0 3 x
        ((covGrad (I := I) (M := M) g 0 2
          (secondSlotMetricComparisonCoefficient (I := I) (M := M) g gm T)).toSection x) ≤
        K * (P1 * riemannianFiberNormSq (I := I) (M := M) g 0 2 x
            (S0.toSection x) +
          riemannianFiberNormSq (I := I) (M := M) g 0 3 x
            ((covGrad (I := I) (M := M) g 0 2 S0).toSection x)) := by
      simpa only [secondSlotMetricComparisonCoefficient, S0, P1, T1, iteratedCovGrad_succ,
        iteratedCovGrad_zero] using hR1
    calc
      _ ≤ K * (P1 * riemannianFiberNormSq (I := I) (M := M) g 0 2 x
            (S0.toSection x) +
          riemannianFiberNormSq (I := I) (M := M) g 0 3 x
            ((covGrad (I := I) (M := M) g 0 2 S0).toSection x)) := hraw
      _ ≤ K * (T1 * riemannianFiberNormSq (I := I) (M := M) g 0 2 x
            (S0.toSection x) +
          riemannianFiberNormSq (I := I) (M := M) g 0 3 x
            ((covGrad (I := I) (M := M) g 0 2 S0).toSection x)) := by
        refine mul_le_mul_of_nonneg_left ?_ hK0
        exact add_le_add
          (mul_le_mul_of_nonneg_right hP1T1
            (riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 2 x _))
          le_rfl
      _ ≤ K * (T1 * (F * T0) + D0 * T1) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ hS01) hK0
        exact mul_le_mul_of_nonneg_left hS00 hT10
      _ ≤ K * (T1 * (F * d ^ 2) + D0 * T1) := by
        refine mul_le_mul_of_nonneg_left ?_ hK0
        exact add_le_add
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hT0coarse hF0) hT10)
          le_rfl
      _ = D * T1 := by simp only [D]; ring
  exact ⟨hR0', by simpa only [T1] using hR1'⟩

omit [SigmaCompactSpace M] in
theorem metricComparisonRaiseCoefficient_bounds (g : SmoothRiemannianMetric I M) :
    ∃ Z D : Real, 0 ≤ Z ∧ 0 ≤ D ∧
      ∀ (gm : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
        (_hTsymm : ∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm (I := I) g T x v w =
            smoothCcTensorBilinForm (I := I) g T x w v)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          gm.inner y v w = g.inner y v w +
            ccTensorBilinSymm (I := I) g T y v w)
        {delta : Real}, delta ≤ 1 / 2 → 0 ≤ delta →
        metricCauchySchwarzBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) delta →
        ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 0 2 x
              ((secondSlotMetricComparisonCoefficient (I := I) (M := M) g gm T).toSection x) ≤
              Z * delta ^ 2 ∧
            riemannianFiberNormSq (I := I) (M := M) g 0 3 x
              ((covGrad (I := I) (M := M) g 0 2
                (secondSlotMetricComparisonCoefficient (I := I) (M := M) g gm T)).toSection x) ≤
              D * riemannianFiberNormSq (I := I) (M := M) g 0 3 x
                ((iteratedCovGrad (I := I) g 0 2 1 T).toSection x) := by
  obtain ⟨Z, D, hZ, hD, h⟩ := metricComparisonRaiseCoefficient_iteratedCovGrad_bound (I := I) (M := M) g
  refine ⟨Z, D, hZ, hD, ?_⟩
  intro gm T hTsymm htie delta hdelta hdelta0 hbound x
  exact h gm T T hTsymm htie hdelta hdelta0 hbound hbound
    (fun _ => le_rfl) x

omit [SigmaCompactSpace M] in
private lemma edge_extend2_one (g : SmoothRiemannianMetric I M)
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

omit [SigmaCompactSpace M] in
theorem topOrderPairingAdjoint_iteratedCovGrad_bound (g : SmoothRiemannianMetric I M) :
    ∃ C : Real, 0 ≤ C ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (P T : SmoothCcTensor g 0 2)
        (_hTsymm : ∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm (I := I) g T x v w =
            smoothCcTensorBilinForm (I := I) g T x w v)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          gm.inner y v w = g.inner y v w +
            ccTensorBilinSymm (I := I) g P y v w)
        {delta : Real}, delta ≤ 1 / 2 → 0 ≤ delta →
        metricCauchySchwarzBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) delta →
        metricCauchySchwarzBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) delta →
        (∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 0 3 x
              ((iteratedCovGrad (I := I) g 0 2 1 P).toSection x) ≤
            riemannianFiberNormSq (I := I) (M := M) g 0 3 x
              ((iteratedCovGrad (I := I) g 0 2 1 T).toSection x)) →
        ∀ (sigma : Equiv.Perm (Fin 4)) (x : M),
          riemannianFiberNormSq (I := I) (M := M) g 0 5 x
              ((covGrad (I := I) (M := M) g 0 4
                (topOrderPairingAdjointCoefficient (I := I) (M := M) g gm T sigma)).toSection x) ≤
            C * delta ^ 2 *
              riemannianFiberNormSq (I := I) (M := M) g 0 3 x
                ((iteratedCovGrad (I := I) g 0 2 1 T).toSection x) := by
  classical
  obtain ⟨Z, D, hZ0, hD0, hraise⟩ := metricComparisonRaiseCoefficient_iteratedCovGrad_bound (I := I) (M := M) g
  let d : Real := Module.finrank Real E
  let C : Real := 2 * (d ^ 2 * Z + d ^ 4 * D)
  have hd0 : 0 ≤ d := by dsimp only [d]; positivity
  have hC0 : 0 ≤ C := mul_nonneg (by norm_num)
    (add_nonneg (mul_nonneg (sq_nonneg d) hZ0)
      (mul_nonneg (by positivity) hD0))
  refine ⟨C, hC0, ?_⟩
  intro gm P T hTsymm htie delta hdelta hdelta0 hPbound hTbound hgrad sigma x
  let A : SmoothCcTensor g 0 2 :=
    secondSlotMetricComparisonCoefficient (I := I) (M := M) g gm T
  let Phi : SmoothCcTensor g 2 4 :=
    slotExtendIter (I := I) (M := M) g 0 2 2 T
  let U : SmoothCcTensor g 0 5 :=
    operatorFieldApply (I := I) (M := M) g 2 5
      (covGrad (I := I) (M := M) g 2 4 Phi) A
  let V : SmoothCcTensor g 0 5 :=
    operatorFieldApply (I := I) (M := M) g 3 5
      (slotExtend (I := I) (M := M) g 2 4 Phi)
      (covGrad (I := I) (M := M) g 0 2 A)
  let T0 : Real := riemannianFiberNormSq (I := I) (M := M) g 0 2 x
    (T.toSection x)
  let T1 : Real := riemannianFiberNormSq (I := I) (M := M) g 0 3 x
    ((iteratedCovGrad (I := I) g 0 2 1 T).toSection x)
  have hsymm : ccTensor02Symm (I := I) (M := M) g T = T :=
    edge_symm_eq (I := I) (M := M) g T hTsymm
  have hT0raw := symmC0_riemannianFiberNormSq_le (I := I) (M := M) g T hdelta0 hTbound x
  rw [hsymm] at hT0raw
  have hT0 : T0 ≤ d ^ 2 * delta ^ 2 := by
    simpa only [T0, d] using hT0raw
  have hT10 : 0 ≤ T1 := riemannianFiberNormSq_nonneg
    (I := I) (M := M) g 0 3 x _
  obtain ⟨hA0, hA1⟩ := hraise gm P T hTsymm htie hdelta hdelta0
    hPbound hTbound hgrad x
  have hA0' : riemannianFiberNormSq (I := I) (M := M) g 0 2 x
      (A.toSection x) ≤ Z * delta ^ 2 := by simpa only [A] using hA0
  have hA1' : riemannianFiberNormSq (I := I) (M := M) g 0 3 x
      ((covGrad (I := I) (M := M) g 0 2 A).toSection x) ≤ D * T1 := by
    simpa only [A, T1] using hA1
  have hPhi0 : riemannianFiberNormSq (I := I) (M := M) g 2 4 x
      (Phi.toSection x) = d ^ 2 * T0 := by
    simpa only [Phi, d] using
      riemannianFiberNormSq_slotExtendIter_eq (I := I) (M := M) g 0 2 2 T x
  have hPhi1 : riemannianFiberNormSq (I := I) (M := M) g 2 5 x
      ((covGrad (I := I) (M := M) g 2 4 Phi).toSection x) = d ^ 2 * T1 := by
    simpa only [Phi, d, T1, iteratedCovGrad_succ, iteratedCovGrad_zero] using
      edge_extend2_one (I := I) (M := M) g T x
  have hprod : covGrad (I := I) (M := M) g 0 4
      (fourTensorProductCoefficient (I := I) (M := M) g A T) = U + V := by
    simpa only [fourTensorProductCoefficient, Phi, U, V] using
      covGrad_operatorFieldApply_eq (I := I) (M := M) g 2 4 Phi A
  have hout := riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection
    (I := I) (M := M) g sigma.symm
    (fourTensorProductCoefficient (I := I) (M := M) g A T) 1 x
  have hout' :
      riemannianFiberNormSq (I := I) (M := M) g 0 5 x
          ((covGrad (I := I) (M := M) g 0 4
            (topOrderPairingAdjointCoefficient (I := I) (M := M) g gm T sigma)).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g 0 5 x
          ((covGrad (I := I) (M := M) g 0 4
            (fourTensorProductCoefficient (I := I) (M := M) g A T)).toSection x) := by
    simpa only [topOrderPairingAdjointCoefficient, A, iteratedCovGrad_succ,
      iteratedCovGrad_zero] using hout
  rw [hout', hprod]
  have hadd := riemannianFiberNormSq_add_le
    (I := I) (M := M) g 0 5 x (U.toSection x) (V.toSection x)
  have hU : riemannianFiberNormSq (I := I) (M := M) g 0 5 x (U.toSection x) ≤
      d ^ 2 * Z * delta ^ 2 * T1 := by
    refine (edge_app_le (I := I) (M := M) g 2 5
      (covGrad (I := I) (M := M) g 2 4 Phi) A x).trans ?_
    rw [hPhi1]
    calc
      d ^ 2 * T1 * riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (A.toSection x) ≤ d ^ 2 * T1 * (Z * delta ^ 2) :=
        mul_le_mul_of_nonneg_left hA0' (mul_nonneg (sq_nonneg d) hT10)
      _ = d ^ 2 * Z * delta ^ 2 * T1 := by ring
  have hV : riemannianFiberNormSq (I := I) (M := M) g 0 5 x (V.toSection x) ≤
      d ^ 4 * D * delta ^ 2 * T1 := by
    refine (riemannianFiberNormSq_comp_slotExtend_le
      (I := I) (M := M) g 2 4 Phi
      (covGrad (I := I) (M := M) g 0 2 A) x).trans ?_
    rw [hPhi0]
    calc
      d ^ 2 * T0 * riemannianFiberNormSq (I := I) (M := M) g 0 3 x
          ((covGrad (I := I) (M := M) g 0 2 A).toSection x) ≤
          d ^ 2 * T0 * (D * T1) :=
        mul_le_mul_of_nonneg_left hA1'
          (mul_nonneg (sq_nonneg d)
            (riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 2 x _))
      _ ≤ d ^ 2 * (d ^ 2 * delta ^ 2) * (D * T1) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hT0 (sq_nonneg d))
          (mul_nonneg hD0 hT10)
      _ = d ^ 4 * D * delta ^ 2 * T1 := by ring
  calc
    _ ≤ 2 * riemannianFiberNormSq (I := I) (M := M) g 0 5 x (U.toSection x) +
        2 * riemannianFiberNormSq (I := I) (M := M) g 0 5 x (V.toSection x) := hadd
    _ ≤ 2 * (d ^ 2 * Z * delta ^ 2 * T1) +
        2 * (d ^ 4 * D * delta ^ 2 * T1) :=
      add_le_add (mul_le_mul_of_nonneg_left hU (by norm_num))
        (mul_le_mul_of_nonneg_left hV (by norm_num))
    _ = C * delta ^ 2 * T1 := by simp only [C]; ring
    _ = _ := by rfl

omit [SigmaCompactSpace M] in
theorem topOrderPairingAdjoint_norm_bound (g : SmoothRiemannianMetric I M) :
    ∃ C : Real, 0 ≤ C ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (P T : SmoothCcTensor g 0 2)
        (_hTsymm : ∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm (I := I) g T x v w =
            smoothCcTensorBilinForm (I := I) g T x w v)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          gm.inner y v w = g.inner y v w +
            ccTensorBilinSymm (I := I) g P y v w)
        {delta : Real}, delta ≤ 1 / 2 → 0 ≤ delta →
        metricCauchySchwarzBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) delta →
        metricCauchySchwarzBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) delta →
        (∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 0 3 x
              ((iteratedCovGrad (I := I) g 0 2 1 P).toSection x) ≤
            riemannianFiberNormSq (I := I) (M := M) g 0 3 x
              ((iteratedCovGrad (I := I) g 0 2 1 T).toSection x)) →
        ∀ (sigma : Equiv.Perm (Fin 4)) (x : M),
          riemannianFiberNormSq (I := I) (M := M) g 0 4 x
              ((topOrderPairingAdjointCoefficient (I := I) (M := M) g gm T sigma).toSection x) ≤
            C * delta ^ 2 *
              riemannianFiberNormSq (I := I) (M := M) g 0 2 x
                (T.toSection x) := by
  classical
  obtain ⟨Z, D, hZ0, hD0, hraise⟩ := metricComparisonRaiseCoefficient_iteratedCovGrad_bound (I := I) (M := M) g
  let d : Real := Module.finrank Real E
  let C : Real := d ^ 2 * Z
  have hC0 : 0 ≤ C := mul_nonneg (sq_nonneg d) hZ0
  refine ⟨C, hC0, ?_⟩
  intro gm P T hTsymm htie delta hdelta hdelta0 hPbound hTbound hgrad sigma x
  let A : SmoothCcTensor g 0 2 :=
    secondSlotMetricComparisonCoefficient (I := I) (M := M) g gm T
  let Phi : SmoothCcTensor g 2 4 :=
    slotExtendIter (I := I) (M := M) g 0 2 2 T
  obtain ⟨hA0, _hA1⟩ := hraise gm P T hTsymm htie hdelta hdelta0
    hPbound hTbound hgrad x
  have hA0' : riemannianFiberNormSq (I := I) (M := M) g 0 2 x
      (A.toSection x) ≤ Z * delta ^ 2 := by
    simpa only [A] using hA0
  have hPhi0 : riemannianFiberNormSq (I := I) (M := M) g 2 4 x
      (Phi.toSection x) = d ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (T.toSection x) := by
    simpa only [Phi, d] using
      riemannianFiberNormSq_slotExtendIter_eq (I := I) (M := M) g 0 2 2 T x
  have hout := riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection
    (I := I) (M := M) g sigma.symm
    (fourTensorProductCoefficient (I := I) (M := M) g A T) 0 x
  have hout' :
      riemannianFiberNormSq (I := I) (M := M) g 0 4 x
          ((topOrderPairingAdjointCoefficient (I := I) (M := M) g gm T sigma).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g 0 4 x
          ((fourTensorProductCoefficient (I := I) (M := M) g A T).toSection x) := by
    simpa only [topOrderPairingAdjointCoefficient, A, iteratedCovGrad_zero] using hout
  rw [hout']
  refine (edge_app_le (I := I) (M := M) g 2 4 Phi A x).trans ?_
  rw [hPhi0]
  calc
    d ^ 2 * riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (T.toSection x) *
        riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (A.toSection x) ≤
        d ^ 2 * riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (T.toSection x) * (Z * delta ^ 2) :=
      mul_le_mul_of_nonneg_left hA0'
        (mul_nonneg (sq_nonneg d)
          (riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 2 x _))
    _ = C * delta ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (T.toSection x) := by simp only [C]; ring

omit [SigmaCompactSpace M] in
theorem topOrderPairingAdjoint_covariantDerivative_bound (g : SmoothRiemannianMetric I M) :
    ∃ C : Real, 0 ≤ C ∧
      ∀ (gm : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
        (_hTsymm : ∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm (I := I) g T x v w =
            smoothCcTensorBilinForm (I := I) g T x w v)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          gm.inner y v w = g.inner y v w +
            ccTensorBilinSymm (I := I) g T y v w)
        {delta : Real}, delta ≤ 1 / 2 → 0 ≤ delta →
        metricCauchySchwarzBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) delta →
        ∀ (sigma : Equiv.Perm (Fin 4)) (x : M),
          riemannianFiberNormSq (I := I) (M := M) g 0 5 x
              ((covGrad (I := I) (M := M) g 0 4
                (topOrderPairingAdjointCoefficient (I := I) (M := M) g gm T sigma)).toSection x) ≤
            C * delta ^ 2 *
              riemannianFiberNormSq (I := I) (M := M) g 0 3 x
                ((iteratedCovGrad (I := I) g 0 2 1 T).toSection x) := by
  obtain ⟨C, hC, h⟩ := topOrderPairingAdjoint_iteratedCovGrad_bound (I := I) (M := M) g
  refine ⟨C, hC, ?_⟩
  intro gm T hTsymm htie delta hdelta hdelta0 hbound sigma x
  exact h gm T T hTsymm htie hdelta hdelta0 hbound hbound
    (fun _ => le_rfl) sigma x

omit [NeZero (Module.finrank Real E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma edge_bound_mono (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) {a b : Real} (hab : a ≤ b)
    (ha : metricCauchySchwarzBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) a) :
    metricCauchySchwarzBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) b := by
  intro x v w
  exact (ha x v w).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _))

omit [SigmaCompactSpace M] in
theorem ricciDeTurckTopOrderPairingAdjoint_norm_bound (g : SmoothRiemannianMetric I M) :
    ∃ C : Real, 0 ≤ C ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (_hTsymm : ∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm (I := I) g T x v w =
            smoothCcTensorBilinForm (I := I) g T x w v)
        {delta : Real}, 0 ≤ delta → delta ≤ 1 / 2 →
        (hdelta : metricCauchySchwarzBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) delta) →
        (hdeltaZ : metricCauchySchwarzBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta) →
        ∀ (qA qB : Fin 4 → Equiv.Perm (Fin 4))
          (q : Fin 3 → Equiv.Perm (Fin 4)) (epsilon : Fin 3 → Real),
          (∀ i, |epsilon i| ≤ 1) →
          ∀ s ∈ Set.Icc (0 : Real) 1, ∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g 0 4 x
                ((ricciDeTurckTopOrderPairingAdjoint (I := I) (M := M) g T hdelta hdeltaZ
                  qA qB q epsilon s).toSection x) ≤
              C * delta ^ 2 *
                riemannianFiberNormSq (I := I) (M := M) g 0 2 x
                  (T.toSection x) := by
  classical
  obtain ⟨Cp, hCp0, hp⟩ := topOrderPairingAdjoint_norm_bound (I := I) (M := M) g
  let C : Real := 52 * Cp
  have hC0 : 0 ≤ C := mul_nonneg (by norm_num) hCp0
  refine ⟨C, hC0, ?_⟩
  intro T hTsymm delta hdelta0 hdelta_half hdelta hdeltaZ
    qA qB q epsilon hepsilon s hs x
  have hdelta_lt : delta < 1 := lt_of_le_of_lt hdelta_half (by norm_num)
  have hsSmall : s ∈ metricPerturbationPathDomain (δ := delta) (δ' := delta) :=
    Icc_subset_metricPerturbationPathDomain hdelta_lt hdelta_lt hs
  let gm : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s
  have hgm : metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s = gm := rfl
  let P : SmoothCcTensor g 0 2 := s • T
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      gm.inner y v w = g.inner y v w +
        ccTensorBilinSymm (I := I) g P y v w := by
    intro y v w
    have hpath := metricPerturbationPath_inner_of_mem (I := I) (M := M)
      g T 0 hdelta hdeltaZ hsSmall y v w
    simpa only [gm, P, convexPerturbation, smul_zero, zero_add] using hpath
  have hsabs : |s| ≤ 1 := by
    rw [abs_of_nonneg hs.1]
    exact hs.2
  have hs2 : s ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hs.1 hs.2 2
  have hPraw := gFibreOpBound_ccTensorBilinSymm_smul
    (I := I) (M := M) g s T hdelta
  have hrad : |s| * delta ≤ delta := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hsabs hdelta0
  have hPbound : metricCauchySchwarzBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g P) delta := by
    exact edge_bound_mono (I := I) (M := M) g P hrad
      (by simpa only [P] using hPraw)
  have hgrad : ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 3 y
          ((iteratedCovGrad (I := I) g 0 2 1 P).toSection y) ≤
        riemannianFiberNormSq (I := I) (M := M) g 0 3 y
          ((iteratedCovGrad (I := I) g 0 2 1 T).toSection y) := by
    intro y
    rw [show iteratedCovGrad (I := I) g 0 2 1 P =
        s • iteratedCovGrad (I := I) g 0 2 1 T from by
      simp only [P, iteratedCovGrad_smul]]
    rw [smoothCcTensor_toSection_smul_apply, DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul]
    exact mul_le_of_le_one_left
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 3 y _) hs2
  let T0 : Real := riemannianFiberNormSq (I := I) (M := M) g 0 2 x
    (T.toSection x)
  let B : Real := Cp * delta ^ 2 * T0
  have hT00 : 0 ≤ T0 := riemannianFiberNormSq_nonneg
    (I := I) (M := M) g 0 2 x _
  have hB0 : 0 ≤ B := mul_nonneg
    (mul_nonneg hCp0 (sq_nonneg delta)) hT00
  let N : SmoothCcTensor g 0 4 → Real := fun Q =>
    riemannianFiberNormSq (I := I) (M := M) g 0 4 x (Q.toSection x)
  have hpair : ∀ sigma : Equiv.Perm (Fin 4),
      N (topOrderPairingAdjointCoefficient (I := I) (M := M) g gm T sigma) ≤ B := by
    intro sigma
    simpa only [N, B, T0, gm] using hp gm P T hTsymm htie
      hdelta_half hdelta0 hPbound hdelta hgrad sigma x
  have hNadd : ∀ Q R : SmoothCcTensor g 0 4,
      N (Q + R) ≤ 2 * N Q + 2 * N R := by
    intro Q R
    dsimp only [N]
    rw [SmoothCcTensor.toSection_add]
    exact riemannianFiberNormSq_add_le
      (I := I) (M := M) g 0 4 x _ _
  have hNsub : ∀ Q R : SmoothCcTensor g 0 4,
      N (Q - R) ≤ 2 * N Q + 2 * N R := by
    intro Q R
    dsimp only [N]
    rw [SmoothCcTensor.toSection_sub]
    exact riemannianFiberNormSq_sub_le
      (I := I) (M := M) g 0 4 x _ _
  have hNsmul : ∀ (a : Real) (Q : SmoothCcTensor g 0 4),
      N (a • Q) = a ^ 2 * N Q := by
    intro a Q
    dsimp only [N]
    rw [smoothCcTensor_toSection_smul_apply, DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul]
  have hkernel : ∀ qq : Fin 4 → Equiv.Perm (Fin 4),
      N (riemannTopOrderPairingAdjoint (I := I) (M := M) g gm T qq) ≤ 4 * B := by
    intro qq
    let Q0 := topOrderPairingAdjointCoefficient (I := I) (M := M) g gm T (qq 0)
    let Q1 := topOrderPairingAdjointCoefficient (I := I) (M := M) g gm T (qq 1)
    let Q2 := topOrderPairingAdjointCoefficient (I := I) (M := M) g gm T (qq 2)
    let Q3 := topOrderPairingAdjointCoefficient (I := I) (M := M) g gm T (qq 3)
    have hQ0 : topOrderPairingAdjointCoefficient (I := I) (M := M) g gm T (qq 0) = Q0 := rfl
    have hQ1 : topOrderPairingAdjointCoefficient (I := I) (M := M) g gm T (qq 1) = Q1 := rfl
    have hQ2 : topOrderPairingAdjointCoefficient (I := I) (M := M) g gm T (qq 2) = Q2 := rfl
    have hQ3 : topOrderPairingAdjointCoefficient (I := I) (M := M) g gm T (qq 3) = Q3 := rfl
    have h01 : N (Q0 + Q1) ≤ 4 * B := by
      calc
        N (Q0 + Q1) ≤ 2 * N Q0 + 2 * N Q1 := hNadd Q0 Q1
        _ ≤ 2 * B + 2 * B := add_le_add
          (mul_le_mul_of_nonneg_left (hpair (qq 0)) (by norm_num))
          (mul_le_mul_of_nonneg_left (hpair (qq 1)) (by norm_num))
        _ = 4 * B := by ring
    have h23 : N (Q2 + Q3) ≤ 4 * B := by
      calc
        N (Q2 + Q3) ≤ 2 * N Q2 + 2 * N Q3 := hNadd Q2 Q3
        _ ≤ 2 * B + 2 * B := add_le_add
          (mul_le_mul_of_nonneg_left (hpair (qq 2)) (by norm_num))
          (mul_le_mul_of_nonneg_left (hpair (qq 3)) (by norm_num))
        _ = 4 * B := by ring
    have hdiff : N ((Q0 + Q1) - (Q2 + Q3)) ≤ 16 * B := by
      calc
        N ((Q0 + Q1) - (Q2 + Q3)) ≤
            2 * N (Q0 + Q1) + 2 * N (Q2 + Q3) := hNsub _ _
        _ ≤ 2 * (4 * B) + 2 * (4 * B) := add_le_add
          (mul_le_mul_of_nonneg_left h01 (by norm_num))
          (mul_le_mul_of_nonneg_left h23 (by norm_num))
        _ = 16 * B := by ring
    have heq : Q0 + Q1 - Q2 - Q3 = (Q0 + Q1) - (Q2 + Q3) := by abel
    rw [riemannTopOrderPairingAdjoint]
    rw [hQ0, hQ1, hQ2, hQ3, hNsmul, heq]
    norm_num
    linarith only [hdiff]
  have hriem : N (riemannTopOrderPairingFamilyAdjoint (I := I) (M := M) g T hdelta hdeltaZ
      qA qB s) ≤ 4 * B := by
    let KA := riemannTopOrderPairingAdjoint (I := I) (M := M) g gm T qA
    let KB := riemannTopOrderPairingAdjoint (I := I) (M := M) g gm T qB
    have hKA : riemannTopOrderPairingAdjoint (I := I) (M := M) g gm T qA = KA := rfl
    have hKB : riemannTopOrderPairingAdjoint (I := I) (M := M) g gm T qB = KB := rfl
    have hab : N (KA + KB) ≤ 16 * B := by
      calc
        N (KA + KB) ≤ 2 * N KA + 2 * N KB := hNadd KA KB
        _ ≤ 2 * (4 * B) + 2 * (4 * B) := add_le_add
          (mul_le_mul_of_nonneg_left (hkernel qA) (by norm_num))
          (mul_le_mul_of_nonneg_left (hkernel qB) (by norm_num))
        _ = 16 * B := by ring
    rw [riemannTopOrderPairingFamilyAdjoint, hgm, hKA, hKB, hNsmul, hNsmul]
    calc
      _ ≤ s ^ 2 * ((1 / 2 : Real) ^ 2 * (16 * B)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hab (sq_nonneg _)) (sq_nonneg s)
      _ = s ^ 2 * (4 * B) := by ring
      _ ≤ 4 * B := mul_le_of_le_one_left (mul_nonneg (by norm_num) hB0) hs2
  have hlieTerm : ∀ i : Fin 3,
      N (epsilon i • ((1 / 2 : Real) •
        (topOrderPairingAdjointCoefficient (I := I) (M := M) g gm T (q i) +
          topOrderPairingAdjointCoefficient (I := I) (M := M) g gm T
            ((q i).trans (Equiv.swap (0 : Fin 4) 1))))) ≤ B := by
    intro i
    let QA := topOrderPairingAdjointCoefficient (I := I) (M := M) g gm T (q i)
    let QB := topOrderPairingAdjointCoefficient (I := I) (M := M) g gm T
      ((q i).trans (Equiv.swap (0 : Fin 4) 1))
    have hab : N (QA + QB) ≤ 4 * B := by
      calc
        N (QA + QB) ≤ 2 * N QA + 2 * N QB := hNadd QA QB
        _ ≤ 2 * B + 2 * B := add_le_add
          (mul_le_mul_of_nonneg_left (hpair (q i)) (by norm_num))
          (mul_le_mul_of_nonneg_left
            (hpair ((q i).trans (Equiv.swap (0 : Fin 4) 1))) (by norm_num))
        _ = 4 * B := by ring
    have heps2 : (epsilon i) ^ 2 ≤ 1 := by
      have hi := (abs_le.mp (hepsilon i))
      have hprod : 0 ≤ (1 - epsilon i) * (1 + epsilon i) :=
        mul_nonneg (sub_nonneg.mpr hi.2) (by linarith only [hi.1])
      nlinarith only [hprod]
    change N (epsilon i • ((1 / 2 : Real) • (QA + QB))) ≤ B
    rw [hNsmul, hNsmul]
    calc
      _ ≤ (epsilon i) ^ 2 * ((1 / 2 : Real) ^ 2 * (4 * B)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hab (sq_nonneg _)) (sq_nonneg _)
      _ = (epsilon i) ^ 2 * B := by ring
      _ ≤ B := mul_le_of_le_one_left hB0 heps2
  have hlie : N (deTurckLieTopOrderPairingAdjoint (I := I) (M := M) g T hdelta hdeltaZ
      q epsilon s) ≤ 10 * B := by
    have hlieTermPath := hlieTerm
    rw [← hgm] at hlieTermPath
    let L0 : SmoothCcTensor g 0 4 := epsilon 0 • ((1 / 2 : Real) •
      (topOrderPairingAdjointCoefficient (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T (q 0) +
        topOrderPairingAdjointCoefficient (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T
          ((q 0).trans (Equiv.swap (0 : Fin 4) 1))))
    let L1 : SmoothCcTensor g 0 4 := epsilon 1 • ((1 / 2 : Real) •
      (topOrderPairingAdjointCoefficient (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T (q 1) +
        topOrderPairingAdjointCoefficient (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T
          ((q 1).trans (Equiv.swap (0 : Fin 4) 1))))
    let L2 : SmoothCcTensor g 0 4 := epsilon 2 • ((1 / 2 : Real) •
      (topOrderPairingAdjointCoefficient (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T (q 2) +
        topOrderPairingAdjointCoefficient (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T
          ((q 2).trans (Equiv.swap (0 : Fin 4) 1))))
    have hL0 : epsilon 0 • ((1 / 2 : Real) •
        (topOrderPairingAdjointCoefficient (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T (q 0) +
          topOrderPairingAdjointCoefficient (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T
              ((q 0).trans (Equiv.swap (0 : Fin 4) 1)))) = L0 := by
      rfl
    have hL1 : epsilon 1 • ((1 / 2 : Real) •
        (topOrderPairingAdjointCoefficient (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T (q 1) +
          topOrderPairingAdjointCoefficient (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T
              ((q 1).trans (Equiv.swap (0 : Fin 4) 1)))) = L1 := by
      rfl
    have hL2 : epsilon 2 • ((1 / 2 : Real) •
        (topOrderPairingAdjointCoefficient (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T (q 2) +
          topOrderPairingAdjointCoefficient (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T
              ((q 2).trans (Equiv.swap (0 : Fin 4) 1)))) = L2 := by
      rfl
    have h01 : N (L0 + L1) ≤ 4 * B := by
      calc
        N (L0 + L1) ≤ 2 * N L0 + 2 * N L1 := hNadd L0 L1
        _ ≤ 2 * B + 2 * B := add_le_add
          (mul_le_mul_of_nonneg_left (by simpa only [L0] using hlieTermPath 0) (by norm_num))
          (mul_le_mul_of_nonneg_left (by simpa only [L1] using hlieTermPath 1) (by norm_num))
        _ = 4 * B := by ring
    have h012 : N (L0 + L1 + L2) ≤ 10 * B := by
      calc
        N (L0 + L1 + L2) ≤ 2 * N (L0 + L1) + 2 * N L2 := hNadd _ _
        _ ≤ 2 * (4 * B) + 2 * B := add_le_add
          (mul_le_mul_of_nonneg_left h01 (by norm_num))
          (mul_le_mul_of_nonneg_left (by simpa only [L2] using hlieTermPath 2) (by norm_num))
        _ = 10 * B := by ring
    rw [deTurckLieTopOrderPairingAdjoint, Fin.sum_univ_three]
    rw [hL0, hL1, hL2, hNsmul]
    exact (mul_le_mul_of_nonneg_left h012 (sq_nonneg s)).trans
      (mul_le_of_le_one_left (mul_nonneg (by norm_num) hB0) hs2)
  have htop : N (ricciDeTurckTopOrderPairingAdjoint (I := I) (M := M) g T hdelta hdeltaZ
      qA qB q epsilon s) ≤ 52 * B := by
    rw [ricciDeTurckTopOrderPairingAdjoint]
    have hadd := hNadd
      ((2 : Real) • riemannTopOrderPairingFamilyAdjoint (I := I) (M := M) g T hdelta hdeltaZ qA qB s)
      (deTurckLieTopOrderPairingAdjoint (I := I) (M := M) g T hdelta hdeltaZ q epsilon s)
    rw [hNsmul] at hadd
    norm_num at hadd
    calc
      _ ≤ 2 * (4 * N (riemannTopOrderPairingFamilyAdjoint (I := I) (M := M) g T hdelta hdeltaZ
            qA qB s)) +
          2 * N (deTurckLieTopOrderPairingAdjoint (I := I) (M := M) g T hdelta hdeltaZ
            q epsilon s) := hadd
      _ ≤ 2 * (4 * (4 * B)) + 2 * (10 * B) := add_le_add
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hriem (by norm_num)) (by norm_num))
        (mul_le_mul_of_nonneg_left hlie (by norm_num))
      _ = 52 * B := by ring
  simpa only [N, B, C, T0, mul_assoc] using htop

omit [SigmaCompactSpace M] in
theorem ricciDeTurckTopOrderPairingAdjoint_covariantDerivative_bound (g : SmoothRiemannianMetric I M) :
    ∃ C : Real, 0 ≤ C ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (_hTsymm : ∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm (I := I) g T x v w =
            smoothCcTensorBilinForm (I := I) g T x w v)
        {delta : Real}, 0 ≤ delta → delta ≤ 1 / 2 →
        (hdelta : metricCauchySchwarzBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) delta) →
        (hdeltaZ : metricCauchySchwarzBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta) →
        ∀ (qA qB : Fin 4 → Equiv.Perm (Fin 4))
          (q : Fin 3 → Equiv.Perm (Fin 4)) (epsilon : Fin 3 → Real),
          (∀ i, |epsilon i| ≤ 1) →
          ∀ s ∈ Set.Icc (0 : Real) 1, ∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g 0 5 x
                ((covGrad (I := I) (M := M) g 0 4
                  (ricciDeTurckTopOrderPairingAdjoint (I := I) (M := M) g T hdelta hdeltaZ
                    qA qB q epsilon s)).toSection x) ≤
              C * delta ^ 2 *
                riemannianFiberNormSq (I := I) (M := M) g 0 3 x
                  ((iteratedCovGrad (I := I) g 0 2 1 T).toSection x) := by
  classical
  obtain ⟨Cp, hCp0, hp⟩ := topOrderPairingAdjoint_iteratedCovGrad_bound (I := I) (M := M) g
  let C : Real := 52 * Cp
  have hC0 : 0 ≤ C := mul_nonneg (by norm_num) hCp0
  refine ⟨C, hC0, ?_⟩
  intro T hTsymm delta hdelta0 hdelta_half hdelta hdeltaZ
    qA qB q epsilon hepsilon s hs x
  have hdelta_lt : delta < 1 := lt_of_le_of_lt hdelta_half (by norm_num)
  have hsSmall : s ∈ metricPerturbationPathDomain (δ := delta) (δ' := delta) :=
    Icc_subset_metricPerturbationPathDomain hdelta_lt hdelta_lt hs
  let gm : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s
  have hgm : metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s = gm := rfl
  let P : SmoothCcTensor g 0 2 := s • T
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      gm.inner y v w = g.inner y v w +
        ccTensorBilinSymm (I := I) g P y v w := by
    intro y v w
    have hpath := metricPerturbationPath_inner_of_mem (I := I) (M := M)
      g T 0 hdelta hdeltaZ hsSmall y v w
    simpa only [gm, P, convexPerturbation, smul_zero, zero_add] using hpath
  have hsabs : |s| ≤ 1 := by
    rw [abs_of_nonneg hs.1]
    exact hs.2
  have hs2 : s ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hs.1 hs.2 2
  have hPraw := gFibreOpBound_ccTensorBilinSymm_smul
    (I := I) (M := M) g s T hdelta
  have hrad : |s| * delta ≤ delta := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hsabs hdelta0
  have hPbound : metricCauchySchwarzBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g P) delta := by
    exact edge_bound_mono (I := I) (M := M) g P hrad
      (by simpa only [P] using hPraw)
  have hgrad : ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 3 y
          ((iteratedCovGrad (I := I) g 0 2 1 P).toSection y) ≤
        riemannianFiberNormSq (I := I) (M := M) g 0 3 y
          ((iteratedCovGrad (I := I) g 0 2 1 T).toSection y) := by
    intro y
    rw [show iteratedCovGrad (I := I) g 0 2 1 P =
        s • iteratedCovGrad (I := I) g 0 2 1 T from by
      simp only [P, iteratedCovGrad_smul]]
    rw [smoothCcTensor_toSection_smul_apply, DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul]
    exact mul_le_of_le_one_left
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 3 y _) hs2
  let T1 : Real := riemannianFiberNormSq (I := I) (M := M) g 0 3 x
    ((iteratedCovGrad (I := I) g 0 2 1 T).toSection x)
  let B : Real := Cp * delta ^ 2 * T1
  have hT10 : 0 ≤ T1 := riemannianFiberNormSq_nonneg
    (I := I) (M := M) g 0 3 x _
  have hB0 : 0 ≤ B := mul_nonneg
    (mul_nonneg hCp0 (sq_nonneg delta)) hT10
  let N : SmoothCcTensor g 0 4 → Real := fun Q =>
    riemannianFiberNormSq (I := I) (M := M) g 0 5 x
      ((covGrad (I := I) (M := M) g 0 4 Q).toSection x)
  have hpair : ∀ sigma : Equiv.Perm (Fin 4),
      N (topOrderPairingAdjointCoefficient (I := I) (M := M) g gm T sigma) ≤ B := by
    intro sigma
    simpa only [N, B, T1, gm] using hp gm P T hTsymm htie
      hdelta_half hdelta0 hPbound hdelta hgrad sigma x
  have hNadd : ∀ Q R : SmoothCcTensor g 0 4,
      N (Q + R) ≤ 2 * N Q + 2 * N R := by
    intro Q R
    dsimp only [N]
    rw [covGrad_add, SmoothCcTensor.toSection_add]
    exact riemannianFiberNormSq_add_le
      (I := I) (M := M) g 0 5 x _ _
  have hNsub : ∀ Q R : SmoothCcTensor g 0 4,
      N (Q - R) ≤ 2 * N Q + 2 * N R := by
    intro Q R
    dsimp only [N]
    rw [covGrad_sub, SmoothCcTensor.toSection_sub]
    exact riemannianFiberNormSq_sub_le
      (I := I) (M := M) g 0 5 x _ _
  have hNsmul : ∀ (a : Real) (Q : SmoothCcTensor g 0 4),
      N (a • Q) = a ^ 2 * N Q := by
    intro a Q
    dsimp only [N]
    rw [covGrad_smul, smoothCcTensor_toSection_smul_apply,
      DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul]
  have hkernel : ∀ qq : Fin 4 → Equiv.Perm (Fin 4),
      N (riemannTopOrderPairingAdjoint (I := I) (M := M) g gm T qq) ≤ 4 * B := by
    intro qq
    let Q0 := topOrderPairingAdjointCoefficient (I := I) (M := M) g gm T (qq 0)
    let Q1 := topOrderPairingAdjointCoefficient (I := I) (M := M) g gm T (qq 1)
    let Q2 := topOrderPairingAdjointCoefficient (I := I) (M := M) g gm T (qq 2)
    let Q3 := topOrderPairingAdjointCoefficient (I := I) (M := M) g gm T (qq 3)
    have hQ0 : topOrderPairingAdjointCoefficient (I := I) (M := M) g gm T (qq 0) = Q0 := rfl
    have hQ1 : topOrderPairingAdjointCoefficient (I := I) (M := M) g gm T (qq 1) = Q1 := rfl
    have hQ2 : topOrderPairingAdjointCoefficient (I := I) (M := M) g gm T (qq 2) = Q2 := rfl
    have hQ3 : topOrderPairingAdjointCoefficient (I := I) (M := M) g gm T (qq 3) = Q3 := rfl
    have h01 : N (Q0 + Q1) ≤ 4 * B := by
      calc
        N (Q0 + Q1) ≤ 2 * N Q0 + 2 * N Q1 := hNadd Q0 Q1
        _ ≤ 2 * B + 2 * B := add_le_add
          (mul_le_mul_of_nonneg_left (hpair (qq 0)) (by norm_num))
          (mul_le_mul_of_nonneg_left (hpair (qq 1)) (by norm_num))
        _ = 4 * B := by ring
    have h23 : N (Q2 + Q3) ≤ 4 * B := by
      calc
        N (Q2 + Q3) ≤ 2 * N Q2 + 2 * N Q3 := hNadd Q2 Q3
        _ ≤ 2 * B + 2 * B := add_le_add
          (mul_le_mul_of_nonneg_left (hpair (qq 2)) (by norm_num))
          (mul_le_mul_of_nonneg_left (hpair (qq 3)) (by norm_num))
        _ = 4 * B := by ring
    have hdiff : N ((Q0 + Q1) - (Q2 + Q3)) ≤ 16 * B := by
      calc
        N ((Q0 + Q1) - (Q2 + Q3)) ≤
            2 * N (Q0 + Q1) + 2 * N (Q2 + Q3) := hNsub _ _
        _ ≤ 2 * (4 * B) + 2 * (4 * B) := add_le_add
          (mul_le_mul_of_nonneg_left h01 (by norm_num))
          (mul_le_mul_of_nonneg_left h23 (by norm_num))
        _ = 16 * B := by ring
    have heq : Q0 + Q1 - Q2 - Q3 = (Q0 + Q1) - (Q2 + Q3) := by abel
    rw [riemannTopOrderPairingAdjoint]
    rw [hQ0, hQ1, hQ2, hQ3, hNsmul, heq]
    norm_num
    linarith only [hdiff]
  have hriem : N (riemannTopOrderPairingFamilyAdjoint (I := I) (M := M) g T hdelta hdeltaZ
      qA qB s) ≤ 4 * B := by
    let KA := riemannTopOrderPairingAdjoint (I := I) (M := M) g gm T qA
    let KB := riemannTopOrderPairingAdjoint (I := I) (M := M) g gm T qB
    have hKA : riemannTopOrderPairingAdjoint (I := I) (M := M) g gm T qA = KA := rfl
    have hKB : riemannTopOrderPairingAdjoint (I := I) (M := M) g gm T qB = KB := rfl
    have hab : N (KA + KB) ≤ 16 * B := by
      calc
        N (KA + KB) ≤ 2 * N KA + 2 * N KB := hNadd KA KB
        _ ≤ 2 * (4 * B) + 2 * (4 * B) := add_le_add
          (mul_le_mul_of_nonneg_left (hkernel qA) (by norm_num))
          (mul_le_mul_of_nonneg_left (hkernel qB) (by norm_num))
        _ = 16 * B := by ring
    rw [riemannTopOrderPairingFamilyAdjoint, hgm, hKA, hKB, hNsmul, hNsmul]
    calc
      _ ≤ s ^ 2 * ((1 / 2 : Real) ^ 2 * (16 * B)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hab (sq_nonneg _)) (sq_nonneg s)
      _ = s ^ 2 * (4 * B) := by ring
      _ ≤ 4 * B := mul_le_of_le_one_left (mul_nonneg (by norm_num) hB0) hs2
  have hlieTerm : ∀ i : Fin 3,
      N (epsilon i • ((1 / 2 : Real) •
        (topOrderPairingAdjointCoefficient (I := I) (M := M) g gm T (q i) +
          topOrderPairingAdjointCoefficient (I := I) (M := M) g gm T
            ((q i).trans (Equiv.swap (0 : Fin 4) 1))))) ≤ B := by
    intro i
    let QA := topOrderPairingAdjointCoefficient (I := I) (M := M) g gm T (q i)
    let QB := topOrderPairingAdjointCoefficient (I := I) (M := M) g gm T
      ((q i).trans (Equiv.swap (0 : Fin 4) 1))
    have hab : N (QA + QB) ≤ 4 * B := by
      calc
        N (QA + QB) ≤ 2 * N QA + 2 * N QB := hNadd QA QB
        _ ≤ 2 * B + 2 * B := add_le_add
          (mul_le_mul_of_nonneg_left (hpair (q i)) (by norm_num))
          (mul_le_mul_of_nonneg_left
            (hpair ((q i).trans (Equiv.swap (0 : Fin 4) 1))) (by norm_num))
        _ = 4 * B := by ring
    have heps2 : (epsilon i) ^ 2 ≤ 1 := by
      have hi := (abs_le.mp (hepsilon i))
      have hprod : 0 ≤ (1 - epsilon i) * (1 + epsilon i) :=
        mul_nonneg (sub_nonneg.mpr hi.2) (by linarith only [hi.1])
      nlinarith only [hprod]
    change N (epsilon i • ((1 / 2 : Real) • (QA + QB))) ≤ B
    rw [hNsmul, hNsmul]
    calc
      _ ≤ (epsilon i) ^ 2 * ((1 / 2 : Real) ^ 2 * (4 * B)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hab (sq_nonneg _)) (sq_nonneg _)
      _ = (epsilon i) ^ 2 * B := by ring
      _ ≤ B := mul_le_of_le_one_left hB0 heps2
  have hlie : N (deTurckLieTopOrderPairingAdjoint (I := I) (M := M) g T hdelta hdeltaZ
      q epsilon s) ≤ 10 * B := by
    have hlieTermPath := hlieTerm
    rw [← hgm] at hlieTermPath
    let L0 : SmoothCcTensor g 0 4 := epsilon 0 • ((1 / 2 : Real) •
      (topOrderPairingAdjointCoefficient (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T (q 0) +
        topOrderPairingAdjointCoefficient (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T
          ((q 0).trans (Equiv.swap (0 : Fin 4) 1))))
    let L1 : SmoothCcTensor g 0 4 := epsilon 1 • ((1 / 2 : Real) •
      (topOrderPairingAdjointCoefficient (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T (q 1) +
        topOrderPairingAdjointCoefficient (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T
          ((q 1).trans (Equiv.swap (0 : Fin 4) 1))))
    let L2 : SmoothCcTensor g 0 4 := epsilon 2 • ((1 / 2 : Real) •
      (topOrderPairingAdjointCoefficient (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T (q 2) +
        topOrderPairingAdjointCoefficient (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T
          ((q 2).trans (Equiv.swap (0 : Fin 4) 1))))
    have hL0 : epsilon 0 • ((1 / 2 : Real) •
        (topOrderPairingAdjointCoefficient (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T (q 0) +
          topOrderPairingAdjointCoefficient (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T
              ((q 0).trans (Equiv.swap (0 : Fin 4) 1)))) = L0 := by
      rfl
    have hL1 : epsilon 1 • ((1 / 2 : Real) •
        (topOrderPairingAdjointCoefficient (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T (q 1) +
          topOrderPairingAdjointCoefficient (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T
              ((q 1).trans (Equiv.swap (0 : Fin 4) 1)))) = L1 := by
      rfl
    have hL2 : epsilon 2 • ((1 / 2 : Real) •
        (topOrderPairingAdjointCoefficient (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T (q 2) +
          topOrderPairingAdjointCoefficient (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T
              ((q 2).trans (Equiv.swap (0 : Fin 4) 1)))) = L2 := by
      rfl
    have h01 : N (L0 + L1) ≤ 4 * B := by
      calc
        N (L0 + L1) ≤ 2 * N L0 + 2 * N L1 := hNadd L0 L1
        _ ≤ 2 * B + 2 * B := add_le_add
          (mul_le_mul_of_nonneg_left (by simpa only [L0] using hlieTermPath 0) (by norm_num))
          (mul_le_mul_of_nonneg_left (by simpa only [L1] using hlieTermPath 1) (by norm_num))
        _ = 4 * B := by ring
    have h012 : N (L0 + L1 + L2) ≤ 10 * B := by
      calc
        N (L0 + L1 + L2) ≤ 2 * N (L0 + L1) + 2 * N L2 := hNadd _ _
        _ ≤ 2 * (4 * B) + 2 * B := add_le_add
          (mul_le_mul_of_nonneg_left h01 (by norm_num))
          (mul_le_mul_of_nonneg_left (by simpa only [L2] using hlieTermPath 2) (by norm_num))
        _ = 10 * B := by ring
    rw [deTurckLieTopOrderPairingAdjoint, Fin.sum_univ_three]
    rw [hL0, hL1, hL2, hNsmul]
    exact (mul_le_mul_of_nonneg_left h012 (sq_nonneg s)).trans
      (mul_le_of_le_one_left (mul_nonneg (by norm_num) hB0) hs2)
  have htop : N (ricciDeTurckTopOrderPairingAdjoint (I := I) (M := M) g T hdelta hdeltaZ
      qA qB q epsilon s) ≤ 52 * B := by
    rw [ricciDeTurckTopOrderPairingAdjoint]
    have hadd := hNadd
      ((2 : Real) • riemannTopOrderPairingFamilyAdjoint (I := I) (M := M) g T hdelta hdeltaZ qA qB s)
      (deTurckLieTopOrderPairingAdjoint (I := I) (M := M) g T hdelta hdeltaZ q epsilon s)
    rw [hNsmul] at hadd
    norm_num at hadd
    calc
      _ ≤ 2 * (4 * N (riemannTopOrderPairingFamilyAdjoint (I := I) (M := M) g T hdelta hdeltaZ
            qA qB s)) +
          2 * N (deTurckLieTopOrderPairingAdjoint (I := I) (M := M) g T hdelta hdeltaZ
            q epsilon s) := hadd
      _ ≤ 2 * (4 * (4 * B)) + 2 * (10 * B) := add_le_add
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hriem (by norm_num)) (by norm_num))
        (mul_le_mul_of_nonneg_left hlie (by norm_num))
      _ = 52 * B := by ring
  simpa only [N, B, C, T1, mul_assoc] using htop

end Spectral
end Analysis
end DifferentialGeometry

end

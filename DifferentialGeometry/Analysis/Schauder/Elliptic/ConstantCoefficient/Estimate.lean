module

public import DifferentialGeometry.Analysis.Parabolic.Euclidean.Duhamel.FrozenPositiveDefinite
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatSemigroup.Schauder
public import DifferentialGeometry.Analysis.Schauder.Holder.Operator
public import DifferentialGeometry.Analysis.Schauder.Holder.Scaling
import all DifferentialGeometry.Analysis.Schauder.Holder.Scaling

@[expose] public section
section

noncomputable section

open scoped NNReal RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Schauder

variable {V F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace Real V]
  [FiniteDimensional Real V]
  [NormedAddCommGroup F] [NormedSpace Real F]

def laplacianEval : (V [×2]→L[Real] F) →L[Real] F :=
  DifferentialGeometry.Analysis.Parabolic.Euclidean.lapEval.comp
    (hessianCurryEquiv V F).toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem laplacianEval_apply (A : V [×2]→L[Real] F) :
    laplacianEval A =
      DifferentialGeometry.Analysis.Parabolic.Euclidean.lapEval
        (hessianCurryEquiv V F A) :=
  rfl

theorem norm_laplacianEval_le :
    ‖laplacianEval (V := V) (F := F)‖ ≤ Module.finrank Real V := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg _)
  intro A
  have h := DifferentialGeometry.Analysis.Parabolic.Euclidean.lapEval_dist_le
    (V := V) (F := F) (hessianCurryEquiv V F A) 0
  simpa only [laplacianEval_apply, map_zero, dist_zero_right,
    LinearIsometryEquiv.norm_map] using h

def contDiffHolderSpaceLaplacian (alpha : NNReal) :
    ContDiffHolderSpace (V := V) (F := F) 2 alpha →L[Real]
      BoundedHolderSpace (X := V) (F := F) alpha :=
  (boundedHolderSpaceMap alpha (laplacianEval (V := V) (F := F))).comp
    (contDiffHolderSpaceTopJet 2 alpha)

@[simp]
theorem contDiffHolderSpaceLaplacian_apply
    (alpha : NNReal)
    (f : ContDiffHolderSpace (V := V) (F := F) 2 alpha) (x : V) :
    contDiffHolderSpaceLaplacian alpha f x =
      laplacianEval
        (iteratedFDeriv Real 2 (contDiffHolderSpaceFun f) x) :=
  rfl

theorem norm_contDiffHolderSpaceLaplacian_le (alpha : NNReal) :
    ‖contDiffHolderSpaceLaplacian (V := V) (F := F) alpha‖ ≤
      Module.finrank Real V := by
  calc
    ‖contDiffHolderSpaceLaplacian (V := V) (F := F) alpha‖ ≤
        ‖boundedHolderSpaceMap alpha
          (laplacianEval (V := V) (F := F))‖ *
        ‖contDiffHolderSpaceTopJet (V := V) (F := F) 2 alpha‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖laplacianEval (V := V) (F := F)‖ * 1 := by
      gcongr
      · exact norm_boundedHolderSpaceMap_le alpha
          (laplacianEval (V := V) (F := F))
      · exact norm_contDiffHolderSpaceTopJet_le
          (V := V) (F := F) 2 alpha
    _ ≤ Module.finrank Real V := by
      simpa only [mul_one] using norm_laplacianEval_le (V := V) (F := F)

section Matrix

variable {n : Type*} [Fintype n]

def hessianComponentEval (i j : n) :
    (EuclideanSpace Real n [×2]→L[Real] F) →L[Real] F :=
  (ContinuousLinearMap.apply Real F
    (EuclideanSpace.basisFun n Real j)).comp
    ((ContinuousLinearMap.apply Real
      (EuclideanSpace Real n →L[Real] F)
      (EuclideanSpace.basisFun n Real i)).comp
      (hessianCurryEquiv (EuclideanSpace Real n) F).toContinuousLinearEquiv.toContinuousLinearMap)

@[simp]
theorem hessianComponentEval_apply (i j : n)
    (H : EuclideanSpace Real n [×2]→L[Real] F) :
    hessianComponentEval i j H =
      hessianCurryEquiv (EuclideanSpace Real n) F H
        (EuclideanSpace.basisFun n Real i)
        (EuclideanSpace.basisFun n Real j) := by
  simp only [hessianComponentEval, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]

theorem norm_hessianComponentEval_le_one (i j : n) :
    ‖hessianComponentEval (F := F) i j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro H
  rw [hessianComponentEval_apply, one_mul]
  calc
    ‖hessianCurryEquiv (EuclideanSpace Real n) F H
        (EuclideanSpace.basisFun n Real i)
        (EuclideanSpace.basisFun n Real j)‖ ≤
      ‖hessianCurryEquiv (EuclideanSpace Real n) F H
          (EuclideanSpace.basisFun n Real i)‖ *
        ‖EuclideanSpace.basisFun n Real j‖ :=
      (hessianCurryEquiv (EuclideanSpace Real n) F H
        (EuclideanSpace.basisFun n Real i)).le_opNorm _
    _ ≤ (‖hessianCurryEquiv (EuclideanSpace Real n) F H‖ *
          ‖EuclideanSpace.basisFun n Real i‖) *
        ‖EuclideanSpace.basisFun n Real j‖ := by
      gcongr
      exact (hessianCurryEquiv (EuclideanSpace Real n) F H).le_opNorm _
    _ = ‖H‖ := by
      rw [(EuclideanSpace.basisFun n Real).orthonormal.norm_eq_one i,
        (EuclideanSpace.basisFun n Real).orthonormal.norm_eq_one j,
        LinearIsometryEquiv.norm_map, mul_one, mul_one]

def matrixLaplacianEval (A : Matrix n n Real) :
    (EuclideanSpace Real n [×2]→L[Real] F) →L[Real] F :=
  ∑ i, ∑ j, (A i j) • hessianComponentEval (F := F) i j

@[simp]
theorem matrixLaplacianEval_apply (A : Matrix n n Real)
    (H : EuclideanSpace Real n [×2]→L[Real] F) :
    matrixLaplacianEval A H =
      DifferentialGeometry.Analysis.Parabolic.Euclidean.matrixLap A
        (hessianCurryEquiv (EuclideanSpace Real n) F H) := by
  simp only [matrixLaplacianEval,
    DifferentialGeometry.Analysis.Parabolic.Euclidean.matrixLap,
    sum_apply, smul_apply,
    hessianComponentEval_apply]

def contDiffHolderSpaceMatrixLaplacian
    (A : Matrix n n Real) (alpha : NNReal) :
    ContDiffHolderSpace (V := EuclideanSpace Real n) (F := F) 2 alpha →L[Real]
      BoundedHolderSpace (X := EuclideanSpace Real n) (F := F) alpha :=
  (boundedHolderSpaceMap alpha (matrixLaplacianEval (F := F) A)).comp
    (contDiffHolderSpaceTopJet 2 alpha)

@[simp]
theorem contDiffHolderSpaceMatrixLaplacian_apply
    (A : Matrix n n Real) (alpha : NNReal)
    (u : ContDiffHolderSpace
      (V := EuclideanSpace Real n) (F := F) 2 alpha)
    (x : EuclideanSpace Real n) :
    contDiffHolderSpaceMatrixLaplacian A alpha u x =
      matrixLaplacianEval A
        (iteratedFDeriv Real 2 (contDiffHolderSpaceFun u) x) :=
  rfl

end Matrix

def parabolicC2HolderSpaceLaplacian (alpha : NNReal) :
    ParabolicC2HolderSpace (V := V) (F := F) alpha →L[Real]
      ParabolicHolderSpace (V := V) (F := F) alpha :=
  (boundedHolderSpaceMap alpha (laplacianEval (V := V) (F := F))).comp
    (parabolicC2HolderSpaceSpatialHessian alpha)

@[simp]
theorem parabolicC2HolderSpaceLaplacian_apply
    (alpha : NNReal)
    (u : ParabolicC2HolderSpace (V := V) (F := F) alpha)
    (p : ParabolicPoint V) :
    parabolicC2HolderSpaceLaplacian alpha u p =
      laplacianEval
        (parabolicSpatialJet 2 (parabolicC2HolderSpaceFun u) p) :=
  rfl

theorem norm_parabolicC2HolderSpaceLaplacian_le (alpha : NNReal) :
    ‖parabolicC2HolderSpaceLaplacian (V := V) (F := F) alpha‖ ≤
      Module.finrank Real V := by
  calc
    ‖parabolicC2HolderSpaceLaplacian (V := V) (F := F) alpha‖ ≤
        ‖boundedHolderSpaceMap alpha
          (laplacianEval (V := V) (F := F))‖ *
        ‖parabolicC2HolderSpaceSpatialHessian
          (V := V) (F := F) alpha‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖laplacianEval (V := V) (F := F)‖ * 1 := by
      gcongr
      · exact norm_boundedHolderSpaceMap_le alpha
          (laplacianEval (V := V) (F := F))
      · exact norm_parabolicC2HolderSpaceSpatialHessian_le
          (V := V) (F := F) alpha
    _ ≤ Module.finrank Real V := by
      simpa only [mul_one] using norm_laplacianEval_le (V := V) (F := F)

def parabolicHeatOperator (alpha : NNReal) :
    ParabolicC2HolderSpace (V := V) (F := F) alpha →L[Real]
      ParabolicHolderSpace (V := V) (F := F) alpha :=
  parabolicC2HolderSpaceTimeDerivative alpha -
    parabolicC2HolderSpaceLaplacian alpha

@[simp]
theorem parabolicHeatOperator_apply
    (alpha : NNReal)
    (u : ParabolicC2HolderSpace (V := V) (F := F) alpha)
    (p : ParabolicPoint V) :
    parabolicHeatOperator alpha u p =
      parabolicTimeDerivative (parabolicC2HolderSpaceFun u) p -
        laplacianEval
          (parabolicSpatialJet 2 (parabolicC2HolderSpaceFun u) p) :=
  rfl

theorem norm_parabolicHeatOperator_le (alpha : NNReal) :
    ‖parabolicHeatOperator (V := V) (F := F) alpha‖ ≤
      1 + Module.finrank Real V := by
  calc
    ‖parabolicHeatOperator (V := V) (F := F) alpha‖ ≤
        ‖parabolicC2HolderSpaceTimeDerivative
          (V := V) (F := F) alpha‖ +
        ‖parabolicC2HolderSpaceLaplacian
          (V := V) (F := F) alpha‖ := norm_sub_le _ _
    _ ≤ 1 + Module.finrank Real V :=
      add_le_add
        (norm_parabolicC2HolderSpaceTimeDerivative_le
          (V := V) (F := F) alpha)
        (norm_parabolicC2HolderSpaceLaplacian_le
          (V := V) (F := F) alpha)

end DifferentialGeometry.Analysis.Schauder
end
end

noncomputable section

open Matrix MeasureTheory Real Set
open scoped NNReal RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Schauder

open DifferentialGeometry.Analysis.Parabolic.Euclidean

variable {V F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace Real V] [FiniteDimensional Real V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
  [NormedAddCommGroup F] [NormedSpace Real F] [CompleteSpace F]

def laplacianSchauderConst
    (alpha K B : NNReal) (u : BoundedContinuousFunction V F) : NNReal :=
  heatSupSchauderConst (V := V) 1 u +
    heatDuhamelConstSchauderConst (V := V) alpha K B 1

theorem laplacian_schauder_estimate
    {alpha K B : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (u : BoundedContinuousFunction V F)
    (du : BoundedContinuousFunction V (V →L[Real] F))
    (d2u : BoundedContinuousFunction V (V →L[Real] V →L[Real] F))
    (hu : ∀ x : V, HasFDerivAt (u : V → F) (du x) x)
    (hdu : ∀ x : V, HasFDerivAt (du : V → V →L[Real] F) (d2u x) x)
    (hbound : ‖coreLap d2u‖ ≤ B)
    (hholder : HolderWith K alpha (coreLap d2u)) :
    eContDiffHolderGaugeOn 2 alpha Set.univ (u : V → F) ≤
      laplacianSchauderConst (V := V) alpha K B u := by
  have hulip : LipschitzWith ‖du‖₊ (u : V → F) := by
    apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := Real)
    · exact fun x ↦ (hu x).differentiableAt
    · intro x
      rw [(hu x).fderiv]
      exact_mod_cast du.norm_coe_le_norm x
  have huzero : HolderWith (2 * ‖u‖₊) 0 (u : V → F) := by
    apply holderWith_zero_of_norm_le
    exact u.norm_coe_le_norm
  have huhalf : HolderWith (max (2 * ‖u‖₊) ‖du‖₊) (1 / 2 : NNReal)
      (u : V → F) :=
    huzero.of_le_of_le hulip.holderWith (by positivity) (by norm_num)
  have hrep : (u : V → F) =
      (fun x ↦ heatSup 1 u x) - heatDuhamel 1 (fun _ ↦ coreLap d2u) := by
    funext x
    rw [Pi.sub_apply, heatDuhamel_const_eq_integral_heatSup]
    have hprim := heatSup_primitive (t := 1) one_pos u du d2u hu hdu huhalf x
    rw [hprim]
    abel
  have huC2 : ContDiff Real 2 (u : V → F) :=
    contDiff_two_of_hasFDerivAt u du d2u hu hdu
  have hheatC2 : ContDiff Real 2 (fun x : V ↦ heatSup 1 u x) :=
    heatSup_contDiff_two one_pos u
  have hduhEq : heatDuhamel 1 (fun _ ↦ coreLap d2u) =
      (fun x ↦ heatSup 1 u x) - (u : V → F) := by
    rw [hrep]
    abel
  have hduhC2 : ContDiff Real 2 (heatDuhamel 1 (fun _ ↦ coreLap d2u)) := by
    rw [hduhEq]
    exact hheatC2.sub huC2
  rw [hrep]
  refine (eContDiffHolderGaugeOn_sub_le 2 alpha Set.univ _ _
    (fun _ _ ↦ hheatC2.contDiffAt)
    (fun _ _ ↦ hduhC2.contDiffAt)).trans ?_
  have hheat := heatSup_schauder_estimate halpha1.le one_pos u
  have hduh := heatDuhamel_const_schauder_estimate
    halpha0 halpha1 (T := 1) (S := 2) one_pos (by norm_num)
    (coreLap d2u) hbound hholder
  exact (add_le_add hheat hduh).trans_eq (by
    simp only [laplacianSchauderConst, ENNReal.coe_add])

def laplacianSchauderNormConst
    (alpha : NNReal)
    (u : ContDiffHolderSpace (V := V) (F := F) 2 alpha) : NNReal :=
  let f := contDiffHolderSpaceLaplacian alpha u
  laplacianSchauderConst alpha ‖f‖₊ ‖f‖₊
    (contDiffHolderSpaceToBoundedContinuousFunction 2 alpha u)

theorem laplacian_schauder_norm_estimate
    {alpha : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (u : ContDiffHolderSpace (V := V) (F := F) 2 alpha) :
    ‖u‖ ≤ laplacianSchauderNormConst alpha u := by
  let u0 := contDiffHolderSpaceToBoundedContinuousFunction 2 alpha u
  let du := contDiffHolderSpaceFDeriv 2 alpha (by omega) u
  let d2u := contDiffHolderSpaceHessian 2 alpha (by omega) u
  let f := contDiffHolderSpaceLaplacian alpha u
  let f0 := boundedHolderSpaceToBoundedContinuousFunction alpha halpha0 f
  have hu : ∀ x : V, HasFDerivAt (u0 : V → F) (du x) x := by
    intro x
    let h : HasFDerivAt (u0 : V → F) (du x) x :=
      contDiffHolderSpace_hasFDerivAt 2 alpha (by omega) u x
    exact h
  have hdu : ∀ x : V,
      HasFDerivAt (du : V → V →L[Real] F) (d2u x) x := by
    intro x
    simpa only [du, d2u] using
      contDiffHolderSpaceFDeriv_hasFDerivAt 2 alpha (by omega) u x
  have hcore : coreLap d2u = f0 := by
    apply BoundedContinuousFunction.ext
    intro x
    change lapEval (d2u x) = laplacianEval
      (iteratedFDeriv Real 2 (contDiffHolderSpaceFun u) x)
    rw [contDiffHolderSpaceHessian_apply, laplacianEval_apply,
      hessianCurryEquiv_iteratedFDeriv_two_eq_fderiv]
  have hbound : ‖coreLap d2u‖ ≤ ‖f‖₊ := by
    rw [hcore, BoundedContinuousFunction.norm_le (by positivity)]
    intro x
    change ‖f x‖ ≤ (‖f‖₊ : Real)
    simpa using norm_boundedHolderSpace_apply_le f x
  have hholder : HolderWith ‖f‖₊ alpha (coreLap d2u) := by
    rw [hcore]
    let h : HolderWith ‖f‖₊ alpha (f0 : V → F) :=
      boundedHolderSpace_holderWith f
    exact h
  have hgauge := laplacian_schauder_estimate halpha0 halpha1
    u0 du d2u hu hdu hbound hholder
  rw [norm_contDiffHolderSpace_eq]
  have hreal := ENNReal.toReal_mono ENNReal.coe_ne_top hgauge
  let h : ‖u‖ ≤ laplacianSchauderNormConst alpha u := hreal
  exact h

section PositiveDefinite

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

def spdMatrixLap (A : Matrix n n Real) (hA : A.PosDef)
    (d2u : BoundedContinuousFunction (EuclideanSpace ℝ n)
      (EuclideanSpace ℝ n →L[Real] EuclideanSpace ℝ n →L[Real] F)) :
    BoundedContinuousFunction (EuclideanSpace ℝ n) F :=
  linPullBoundedContinuousFunction (spdSqrtEquiv A hA).symm
    (coreLap (pullJet2 (spdSqrtEquiv A hA) d2u))

omit [Nonempty n] [CompleteSpace F] in
@[simp]
theorem spdMatrixLap_apply (A : Matrix n n Real) (hA : A.PosDef)
    (d2u : BoundedContinuousFunction (EuclideanSpace ℝ n)
      (EuclideanSpace ℝ n →L[Real] EuclideanSpace ℝ n →L[Real] F)) (x : EuclideanSpace ℝ n) :
    spdMatrixLap A hA d2u x = matrixLap A (d2u x) := by
  let L := spdSqrtEquiv A hA
  change coreLap (pullJet2 L d2u) (L.symm x) = matrixLap A (d2u x)
  calc
    coreLap (pullJet2 L d2u) (L.symm x) =
        lapEval (pullJet2 L d2u (L.symm x)) := rfl
    _ = ∑ i : n, (pullJet2 L d2u (L.symm x))
        (EuclideanSpace.basisFun n Real i)
        (EuclideanSpace.basisFun n Real i) :=
      lapEval_basis (EuclideanSpace.basisFun n Real) _
    _ = factorLap L (d2u x) := by
      unfold factorLap
      simp only [pullJet2_apply, ContinuousLinearEquiv.apply_symm_apply]
    _ = matrixLap A (d2u x) := spd_factorLap A hA (d2u x)

def spdLaplacianSchauderConst
    (A : Matrix n n Real) (hA : A.PosDef)
    (alpha K B : NNReal) (u : BoundedContinuousFunction (EuclideanSpace ℝ n) F) : NNReal :=
  let L := spdSqrtEquiv A hA
  let K' := K * ‖(L : EuclideanSpace ℝ n →L[Real] EuclideanSpace ℝ n)‖₊ ^ (alpha : Real)
  contDiffHolderLinearEquivConst L alpha
    (laplacianSchauderConst alpha K' B (linPullBoundedContinuousFunction L u))

def spdLaplacianSchauderDefectConst
    (A : Matrix n n Real) (hA : A.PosDef)
    (alpha K B : NNReal) : NNReal :=
  let L := spdSqrtEquiv A hA
  let K' := K * ‖(L : EuclideanSpace ℝ n →L[Real] EuclideanSpace ℝ n)‖₊ ^ (alpha : Real)
  contDiffHolderLinearEquivConst L alpha
    (heatDuhamelConstSchauderConst (V := EuclideanSpace ℝ n) alpha K' B 1)

omit [Nonempty n] [NormedSpace Real F] [CompleteSpace F] in
theorem spdLaplacianSchauderConst_add_source
    {alpha : NNReal} (halpha1 : alpha < 1)
    (A : Matrix n n Real) (hA : A.PosDef)
    (K₁ K₂ B₁ B₂ : NNReal)
    (u : BoundedContinuousFunction (EuclideanSpace ℝ n) F) :
    spdLaplacianSchauderConst A hA alpha
        (K₁ + K₂) (B₁ + B₂) u =
      spdLaplacianSchauderConst A hA alpha K₁ B₁ u +
        spdLaplacianSchauderDefectConst A hA alpha K₂ B₂ := by
  let L := spdSqrtEquiv A hA
  let q := ‖(L : EuclideanSpace ℝ n →L[Real] EuclideanSpace ℝ n)‖₊ ^ (alpha : Real)
  have hK : (K₁ + K₂) * q = K₁ * q + K₂ * q := by ring
  rw [spdLaplacianSchauderConst, spdLaplacianSchauderConst,
    spdLaplacianSchauderDefectConst]
  change contDiffHolderLinearEquivConst L alpha
      (laplacianSchauderConst alpha ((K₁ + K₂) * q)
        (B₁ + B₂) (linPullBoundedContinuousFunction L u)) =
    contDiffHolderLinearEquivConst L alpha
        (laplacianSchauderConst alpha (K₁ * q) B₁ (linPullBoundedContinuousFunction L u)) +
      contDiffHolderLinearEquivConst L alpha
        (heatDuhamelConstSchauderConst (V := EuclideanSpace ℝ n) alpha (K₂ * q) B₂ 1)
  rw [hK]
  unfold laplacianSchauderConst
  rw [heatDuhamelConstSchauderConst_add halpha1
    (K₁ * q) (K₂ * q) B₁ B₂ (by norm_num)]
  unfold contDiffHolderLinearEquivConst
  ring

omit [Nonempty n] [CompleteSpace F] in
theorem spdLaplacianSchauderDefectConst_nnreal_mul
    (A : Matrix n n Real) (hA : A.PosDef)
    (alpha c K B : NNReal) :
    spdLaplacianSchauderDefectConst A hA alpha (c * K) (c * B) =
      c * spdLaplacianSchauderDefectConst A hA alpha K B := by
  let L := spdSqrtEquiv A hA
  let q := ‖(L : EuclideanSpace ℝ n →L[Real] EuclideanSpace ℝ n)‖₊ ^ (alpha : Real)
  rw [spdLaplacianSchauderDefectConst,
    spdLaplacianSchauderDefectConst]
  change contDiffHolderLinearEquivConst L alpha
      (heatDuhamelConstSchauderConst (V := EuclideanSpace ℝ n) alpha
        ((c * K) * q) (c * B) 1) =
    c * contDiffHolderLinearEquivConst L alpha
      (heatDuhamelConstSchauderConst (V := EuclideanSpace ℝ n) alpha (K * q) B 1)
  rw [show (c * K) * q = c * (K * q) by ring,
    heatDuhamelConstSchauderConst_nnreal_mul]
  unfold contDiffHolderLinearEquivConst
  ring

theorem spd_laplacian_schauder_estimate
    {alpha K B : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (A : Matrix n n Real) (hA : A.PosDef)
    (u : BoundedContinuousFunction (EuclideanSpace ℝ n) F)
    (du : BoundedContinuousFunction (EuclideanSpace ℝ n) (EuclideanSpace ℝ n →L[Real] F))
    (d2u : BoundedContinuousFunction (EuclideanSpace ℝ n)
      (EuclideanSpace ℝ n →L[Real] EuclideanSpace ℝ n →L[Real] F))
    (hu : ∀ x : EuclideanSpace ℝ n, HasFDerivAt (u : EuclideanSpace ℝ n → F) (du x) x)
    (hdu : ∀ x : EuclideanSpace ℝ n,
      HasFDerivAt (du : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] F) (d2u x) x)
    (hbound : ‖spdMatrixLap A hA d2u‖ ≤ B)
    (hholder : HolderWith K alpha (spdMatrixLap A hA d2u)) :
    eContDiffHolderGaugeOn 2 alpha Set.univ (u : EuclideanSpace ℝ n → F) ≤
      spdLaplacianSchauderConst A hA alpha K B u := by
  let L := spdSqrtEquiv A hA
  let up := linPullBoundedContinuousFunction L u
  let dup := pullJet1 L du
  let d2up := pullJet2 L d2u
  let fp := coreLap d2up
  let K' := K * ‖(L : EuclideanSpace ℝ n →L[Real] EuclideanSpace ℝ n)‖₊ ^ (alpha : Real)
  have hfp : fp = linPullBoundedContinuousFunction L (spdMatrixLap A hA d2u) := by
    apply BoundedContinuousFunction.ext
    intro x
    simp only [fp, d2up, linPullBoundedContinuousFunction_apply]
    change coreLap (pullJet2 L d2u) x =
      coreLap (pullJet2 L d2u) (L.symm (L x))
    rw [L.symm_apply_apply]
  have hbound' : ‖fp‖ ≤ B := by
    rw [hfp, norm_linPullBoundedContinuousFunction]
    exact hbound
  have hholder' : HolderWith K' alpha fp := by
    rw [hfp]
    have hraw := hholder.comp L.lipschitzWith.holderWith
    have hraw' : HolderWith K' alpha
        ((spdMatrixLap A hA d2u : EuclideanSpace ℝ n → F) ∘ L) := by
      simpa only [K', NNReal.coe_one, NNReal.rpow_one, one_mul, mul_one] using hraw
    let h : HolderWith K' alpha (linPullBoundedContinuousFunction L (spdMatrixLap A hA d2u)) := hraw'
    exact h
  have hup : ∀ x : EuclideanSpace ℝ n,
      HasFDerivAt (up : EuclideanSpace ℝ n → F) (dup x) x :=
    fun x ↦ linPull_fderiv L u du hu x
  have hdup : ∀ x : EuclideanSpace ℝ n,
      HasFDerivAt (dup : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] F) (d2up x) x :=
    fun x ↦ pullJet1_fderiv L du d2u hdu x
  have hpull := laplacian_schauder_estimate halpha0 halpha1
    up dup d2up hup hdup hbound' hholder'
  apply eContDiffHolderGaugeOn_linearEquiv_le L alpha
    (laplacianSchauderConst alpha K' B up) (u : EuclideanSpace ℝ n → F)
  let h : eContDiffHolderGaugeOn 2 alpha Set.univ (fun x => u (L x)) ≤
      laplacianSchauderConst alpha K' B up := hpull
  exact h

def spdLaplacianSchauderNormConst
    (A : Matrix n n Real) (hA : A.PosDef) (alpha : NNReal)
    (u : ContDiffHolderSpace (V := EuclideanSpace ℝ n) (F := F) 2 alpha) : NNReal :=
  let f := contDiffHolderSpaceMatrixLaplacian A alpha u
  spdLaplacianSchauderConst A hA alpha ‖f‖₊ ‖f‖₊
    (contDiffHolderSpaceToBoundedContinuousFunction 2 alpha u)

theorem spd_laplacian_schauder_norm_estimate
    {alpha : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (A : Matrix n n Real) (hA : A.PosDef)
    (u : ContDiffHolderSpace (V := EuclideanSpace ℝ n) (F := F) 2 alpha) :
    ‖u‖ ≤ spdLaplacianSchauderNormConst A hA alpha u := by
  let u0 := contDiffHolderSpaceToBoundedContinuousFunction 2 alpha u
  let du := contDiffHolderSpaceFDeriv 2 alpha (by omega) u
  let d2u := contDiffHolderSpaceHessian 2 alpha (by omega) u
  let f := contDiffHolderSpaceMatrixLaplacian A alpha u
  let f0 := boundedHolderSpaceToBoundedContinuousFunction alpha halpha0 f
  have hu : ∀ x : EuclideanSpace ℝ n, HasFDerivAt (u0 : EuclideanSpace ℝ n → F) (du x) x := by
    intro x
    let h : HasFDerivAt (u0 : EuclideanSpace ℝ n → F) (du x) x :=
      contDiffHolderSpace_hasFDerivAt 2 alpha (by omega) u x
    exact h
  have hdu : ∀ x : EuclideanSpace ℝ n,
      HasFDerivAt (du : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] F) (d2u x) x := by
    intro x
    simpa only [du, d2u] using
      contDiffHolderSpaceFDeriv_hasFDerivAt 2 alpha (by omega) u x
  have hcore : spdMatrixLap A hA d2u = f0 := by
    apply BoundedContinuousFunction.ext
    intro x
    simp only [spdMatrixLap_apply, f0, f,
      boundedHolderSpaceToBoundedContinuousFunction_apply,
      contDiffHolderSpaceMatrixLaplacian_apply]
    rw [contDiffHolderSpaceHessian_apply, matrixLaplacianEval_apply,
      hessianCurryEquiv_iteratedFDeriv_two_eq_fderiv]
  have hbound : ‖spdMatrixLap A hA d2u‖ ≤ ‖f‖₊ := by
    rw [hcore, BoundedContinuousFunction.norm_le (by positivity)]
    intro x
    change ‖f x‖ ≤ (‖f‖₊ : Real)
    simpa using norm_boundedHolderSpace_apply_le f x
  have hholder : HolderWith ‖f‖₊ alpha (spdMatrixLap A hA d2u) := by
    rw [hcore]
    let h : HolderWith ‖f‖₊ alpha (f0 : EuclideanSpace ℝ n → F) :=
      boundedHolderSpace_holderWith f
    exact h
  have hgauge := spd_laplacian_schauder_estimate halpha0 halpha1
    A hA u0 du d2u hu hdu hbound hholder
  rw [norm_contDiffHolderSpace_eq]
  have hreal := ENNReal.toReal_mono ENNReal.coe_ne_top hgauge
  let h : ‖u‖ ≤ spdLaplacianSchauderNormConst A hA alpha u := hreal
  exact h

end PositiveDefinite

end DifferentialGeometry.Analysis.Schauder

end

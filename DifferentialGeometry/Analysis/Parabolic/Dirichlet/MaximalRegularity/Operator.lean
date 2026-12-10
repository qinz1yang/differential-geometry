module

public import DifferentialGeometry.Analysis.Sobolev.DirichletHs.Defs
public import DifferentialGeometry.Analysis.Parabolic.Dirichlet.MaximalRegularity.Plancherel
public import DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.Operator.Spectral

@[expose] public section

section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis



variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

abbrev Parabolic.Dirichlet.MaximalRegularity.Operator.FiniteSupport.halfSpaceModel (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

open DifferentialGeometry.Analysis.Elliptic.WithBoundary

namespace Sobolev.DirichletHs

variable {g : SmoothRiemannianMetric (Parabolic.Dirichlet.MaximalRegularity.Operator.FiniteSupport.halfSpaceModel n) M} {σ : ℝ}

def ofFiniteSupport (g : SmoothRiemannianMetric (Parabolic.Dirichlet.MaximalRegularity.Operator.FiniteSupport.halfSpaceModel n) M) (σ : ℝ)
    (f : DirichletLaplacianEigenIndex g → ℝ)
    (hf : (Function.support f).Finite) :
    DirichletHs g σ where
  coeff := f
  weighted_summable := by
    apply summable_of_hasFiniteSupport
    apply Set.Finite.subset hf
    intro i hi
    simp only [Function.mem_support] at hi ⊢
    intro hfi
    apply hi
    rw [hfi]
    ring

@[simp] lemma ofFiniteSupport_coeff (g : SmoothRiemannianMetric (Parabolic.Dirichlet.MaximalRegularity.Operator.FiniteSupport.halfSpaceModel n) M)
    (σ : ℝ) (f : DirichletLaplacianEigenIndex g → ℝ)
    (hf : (Function.support f).Finite) :
    (ofFiniteSupport g σ f hf).coeff = f := rfl

open scoped Classical in
def basisVec (g : SmoothRiemannianMetric (Parabolic.Dirichlet.MaximalRegularity.Operator.FiniteSupport.halfSpaceModel n) M) (σ : ℝ)
    (i : DirichletLaplacianEigenIndex g) :
    DirichletHs g σ :=
  ofFiniteSupport g σ
    (fun j => if j = i then (1 : ℝ) else 0)
    (by
      apply Set.Finite.subset (Set.finite_singleton i)
      intro j hj
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff,
        one_ne_zero, imp_false, not_not] at hj
      simpa using hj)

open scoped Classical in
@[simp] lemma basisVec_coeff (g : SmoothRiemannianMetric (Parabolic.Dirichlet.MaximalRegularity.Operator.FiniteSupport.halfSpaceModel n) M) (σ : ℝ)
    (i j : DirichletLaplacianEigenIndex g) :
    (basisVec g σ i).coeff j =
      (if j = i then (1 : ℝ) else 0) := rfl

def finiteSupportSubmodule (g : SmoothRiemannianMetric (Parabolic.Dirichlet.MaximalRegularity.Operator.FiniteSupport.halfSpaceModel n) M) (σ : ℝ) :
    Submodule ℝ (DirichletHs g σ) where
  carrier := {T | (Function.support T.coeff).Finite}
  add_mem' := by
    intro S T hS hT
    refine Set.Finite.subset (hS.union hT) ?_
    intro i hi
    simp only [Function.mem_support, add_coeff, ne_eq] at hi
    by_contra hcon
    simp only [Set.mem_union, Function.mem_support, ne_eq, not_or,
      not_not] at hcon
    exact hi (by rw [hcon.1, hcon.2, add_zero])
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, zero_coeff]
    refine Set.finite_empty.subset ?_
    intro i hi
    simp only [Function.mem_support, ne_eq, not_true_eq_false] at hi
  smul_mem' := by
    intro c T hT
    refine Set.Finite.subset hT ?_
    intro i hi
    simp only [Function.mem_support, smul_coeff, ne_eq] at hi
    simp only [Function.mem_support, ne_eq]
    intro hcon
    exact hi (by rw [hcon, mul_zero])

@[simp] lemma mem_finiteSupportSubmodule
    (T : DirichletHs g σ) :
    T ∈ finiteSupportSubmodule g σ ↔
      (Function.support T.coeff).Finite := Iff.rfl

theorem hasSum_smul_basisVec_of_finite
    (T : DirichletHs g σ)
    (hT : T ∈ finiteSupportSubmodule g σ) :
    T = ∑ i ∈ ((mem_finiteSupportSubmodule T).mp hT).toFinset,
      T.coeff i • basisVec g σ i := by
  classical
  set hT' := (mem_finiteSupportSubmodule T).mp hT
  refine DirichletHs.ext ?_
  funext j
  have h_sum : (∑ i ∈ hT'.toFinset,
        T.coeff i • basisVec g σ i).coeff j =
      ∑ i ∈ hT'.toFinset,
        (if j = i then T.coeff i else 0) := by
    induction hT'.toFinset using Finset.induction with
    | empty => simp
    | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih,
          DirichletHs.add_coeff]
        simp only [DirichletHs.smul_coeff, basisVec_coeff,
          mul_ite, mul_one, mul_zero]
  rw [h_sum]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Ne.symm hij]
  · intro hj
    have hzero : T.coeff j = 0 := by
      by_contra hne
      exact hj (hT'.mem_toFinset.mpr (Function.mem_support.mpr hne))
    simp [hzero]

open scoped Classical in
lemma rescaleEquivL2_smul_basisVec
    (T : DirichletHs g σ)
    (i : DirichletLaplacianEigenIndex g) :
    rescaleEquivL2 (g := g) (σ := σ)
        (T.coeff i • basisVec g σ i) =
      lp.single 2 i
        (Real.sqrt (dirichletSobolevWeight i σ) *
          T.coeff i) := by
  classical
  apply lp.ext
  funext j
  rw [rescaleEquivL2_apply, lp.single_apply]
  simp only [smul_coeff, basisVec_coeff]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem hasSum_smul_basisVec
    (T : DirichletHs g σ) :
    HasSum (fun i : DirichletLaplacianEigenIndex g =>
      T.coeff i • basisVec g σ i) T := by
  classical
  rw [← ContinuousLinearEquiv.hasSum'
    (e := (rescaleEquivL2
      (g := g) (σ := σ)).toContinuousLinearEquiv)]
  have h_l2 : HasSum
      (fun i : DirichletLaplacianEigenIndex g =>
        lp.single 2 i
          (Real.sqrt (dirichletSobolevWeight i σ) *
            T.coeff i))
      (rescaleEquivL2
        (g := g) (σ := σ) T) := by
    have h := lp.hasSum_single (α := DirichletLaplacianEigenIndex g)
      (E := fun _ => ℝ) (p := 2) (by norm_num)
      (rescaleEquivL2
        (g := g) (σ := σ) T)
    refine h.congr_fun (fun i => ?_)
    rw [rescaleEquivL2_apply]
  refine h_l2.congr_fun (fun i => ?_)
  rw [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    rescaleEquivL2_smul_basisVec]

theorem mem_closure_finiteSupportSubmodule
    (T : DirichletHs g σ) :
    T ∈ closure
      (finiteSupportSubmodule g σ :
        Set (DirichletHs g σ)) := by
  classical
  refine mem_closure_of_tendsto
    (hasSum_smul_basisVec T) ?_
  refine Filter.Eventually.of_forall (fun u => ?_)
  refine Submodule.sum_mem _ (fun i _ => ?_)
  refine Submodule.smul_mem _ _ ?_
  rw [mem_finiteSupportSubmodule]
  refine Set.Finite.subset (Set.finite_singleton i) ?_
  intro j hj
  simp only [Function.mem_support, basisVec_coeff, ne_eq,
    ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hj
  simpa using hj

end Sobolev.DirichletHs

theorem Sobolev.DirichletHs.finiteSupportSubmodule_topologicalClosure_eq_top
    {g : SmoothRiemannianMetric (Parabolic.Dirichlet.MaximalRegularity.Operator.FiniteSupport.halfSpaceModel n) M} {σ : ℝ} :
    (DirichletHs.finiteSupportSubmodule g σ).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro T _
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact DirichletHs.mem_closure_finiteSupportSubmodule T

theorem Sobolev.DirichletHs.finiteSupportSubmodule_dense
    {g : SmoothRiemannianMetric (Parabolic.Dirichlet.MaximalRegularity.Operator.FiniteSupport.halfSpaceModel n) M} {σ : ℝ} :
    Dense (DirichletHs.finiteSupportSubmodule g σ :
      Set (DirichletHs g σ)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  exact DirichletHs.finiteSupportSubmodule_topologicalClosure_eq_top



end Analysis
end DifferentialGeometry

end
end

section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Dirichlet
namespace MaximalRegularity

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

abbrev Operator.Synthesis.halfSpaceModel (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

open DifferentialGeometry.Analysis.Elliptic.WithBoundary
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Sobolev

variable {g : SmoothRiemannianMetric (Operator.Synthesis.halfSpaceModel n) M}

private theorem norm_dirichletHsBasisVec {σ : ℝ}
    (i : DirichletLaplacianEigenIndex g) :
    ‖DirichletHs.basisVec g σ i‖ =
      Real.sqrt (dirichletSobolevWeight i σ) := by
  classical
  rw [DirichletHs.norm_eq_sqrt_tsum]
  congr 1
  have hfun : (fun j => dirichletSobolevWeight j σ *
        ((DirichletHs.basisVec g σ i).coeff j) ^ 2)
      = fun j => if j = i then dirichletSobolevWeight j σ else 0 := by
    funext j
    rw [DirichletHs.basisVec_coeff]
    by_cases hj : j = i
    · rw [ite_eq_left hj, ite_eq_left hj, one_pow, mul_one]
    · rw [ite_eq_right hj, ite_eq_right hj, zero_pow (by norm_num), mul_zero]
  rw [hfun, tsum_ite_eq i (fun j => dirichletSobolevWeight j σ)]

def singleModeCLM {σ : ℝ}
    (i : DirichletLaplacianEigenIndex g) :
    ℝ →L[ℝ] DirichletHs g σ :=
  LinearMap.mkContinuous
    { toFun := fun c => c • DirichletHs.basisVec g σ i
      map_add' := fun c d => by rw [add_smul]
      map_smul' := fun a c => by rw [smul_smul]; rfl }
    (Real.sqrt (dirichletSobolevWeight i σ))
    (fun c => by
      change ‖c • DirichletHs.basisVec g σ i‖ ≤ _
      rw [norm_smul, norm_dirichletHsBasisVec i, Real.norm_eq_abs]
      exact le_of_eq (mul_comm _ _))

@[simp] private theorem singleModeCLM_apply {σ : ℝ}
    (i : DirichletLaplacianEigenIndex g) (c : ℝ) :
    singleModeCLM (g := g) (σ := σ) i c =
      c • DirichletHs.basisVec g σ i := rfl

open scoped Classical in
private theorem singleModeCLM_coeff {σ : ℝ}
    (i j : DirichletLaplacianEigenIndex g) (c : ℝ) :
    (singleModeCLM (g := g) (σ := σ) i c).coeff j =
      (if j = i then c else 0) := by
  classical
  rw [singleModeCLM_apply]
  simp only [DirichletHs.smul_coeff, DirichletHs.basisVec_coeff]
  by_cases hj : j = i
  · rw [ite_eq_left hj, ite_eq_left hj, mul_one]
  · rw [ite_eq_right hj, ite_eq_right hj, mul_zero]

variable {σ : ℝ} {T : ℝ}

def singleModeTimeL2 {σ : ℝ}
    {T : ℝ} (i : DirichletLaplacianEigenIndex g) :
    timeL2 ℝ T →L[ℝ] timeL2 (DirichletHs g σ) T :=
  (singleModeCLM (g := g) (σ := σ) i).compLpL 2 (timeMeasure T)

private theorem singleModeTimeL2_coeFn (i : DirichletLaplacianEigenIndex g)
    (gf : timeL2 ℝ T) :
    singleModeTimeL2 (g := g) (σ := σ) i gf =ᵐ[timeMeasure T]
      fun t => (gf t) • DirichletHs.basisVec g σ i := by
  have h := (singleModeCLM (g := g) (σ := σ) i).coeFn_compLpL
    (p := 2) (μ := timeMeasure T) gf
  exact h.trans (Eventually.of_forall fun t => singleModeCLM_apply i (gf t))

open scoped Classical in
private theorem timeModeCoeff_singleModeTimeL2
    (i j : DirichletLaplacianEigenIndex g) (gf : timeL2 ℝ T) :
    timeModeCoeff
        (singleModeTimeL2 (σ := σ) i gf) j =
      (if j = i then gf else 0) := by
  classical
  refine Lp.ext ?_
  have hlhs := timeModeCoeff_coeFn
    (singleModeTimeL2 (σ := σ) i gf) j
  have hsm := singleModeTimeL2_coeFn
    (σ := σ) i gf
  have hcoord : ∀ t,
      (((gf t) • DirichletHs.basisVec g σ i).coeff j)
        = (if j = i then gf t else 0) := by
    intro t
    simp only [DirichletHs.smul_coeff, DirichletHs.basisVec_coeff]
    by_cases hj : j = i
    · rw [ite_eq_left hj, ite_eq_left hj, mul_one]
    · rw [ite_eq_right hj, ite_eq_right hj, mul_zero]
  by_cases hj : j = i
  · filter_upwards [hlhs, hsm] with t ht hsmt
    rw [ht, hsmt, hcoord t, ite_eq_left hj, ite_eq_left hj]
  · have hzero := Lp.coeFn_zero (E := ℝ) (p := 2) (μ := timeMeasure T)
    filter_upwards [hlhs, hsm, hzero] with t ht hsmt hzt
    rw [ht, hsmt, hcoord t, ite_eq_right hj, ite_eq_right hj, hzt]
    rfl

private theorem norm_singleModeTimeL2_sq (i : DirichletLaplacianEigenIndex g)
    (gf : timeL2 ℝ T) :
    ‖singleModeTimeL2 (σ := σ) i gf‖ ^ 2 =
      dirichletSobolevWeight i σ * ‖gf‖ ^ 2 := by
  rw [TimeSobolev.norm_sq_eq_integral, TimeSobolev.norm_sq_eq_integral,
    ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [singleModeTimeL2_coeFn
    (σ := σ) i gf] with t ht
  rw [ht, norm_smul, mul_pow, norm_dirichletHsBasisVec i,
    Real.sq_sqrt (dirichletSobolevWeight_nonneg i σ),
    Real.norm_eq_abs, sq_abs, mul_comm]

private theorem norm_singleModeTimeL2 (i : DirichletLaplacianEigenIndex g)
    (gf : timeL2 ℝ T) :
    ‖singleModeTimeL2 (σ := σ) i gf‖ =
      Real.sqrt (dirichletSobolevWeight i σ) * ‖gf‖ := by
  have hsq := norm_singleModeTimeL2_sq
    (σ := σ) i gf
  have hrhs_nonneg : 0 ≤ Real.sqrt (dirichletSobolevWeight i σ) * ‖gf‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have h := Real.sqrt_le_sqrt (le_of_eq hsq)
  have h' := Real.sqrt_le_sqrt (le_of_eq hsq.symm)
  have hsqrt : ‖singleModeTimeL2 (σ := σ) i gf‖ =
      Real.sqrt (dirichletSobolevWeight i σ * ‖gf‖ ^ 2) := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [hsqrt, Real.sqrt_mul (dirichletSobolevWeight_nonneg i σ),
    Real.sqrt_sq (norm_nonneg _)]

private theorem inner_dirichletHsBasisVec_eq_zero
    {i j : DirichletLaplacianEigenIndex g}
    (hij : i ≠ j) :
    (inner ℝ (DirichletHs.basisVec g σ i)
      (DirichletHs.basisVec g σ j) : ℝ) = 0 := by
  classical
  rw [DirichletHs.inner_def]
  have hterm : (fun k => dirichletSobolevWeight k σ *
        ((DirichletHs.basisVec g σ i).coeff k *
          (DirichletHs.basisVec g σ j).coeff k))
      = fun _ => (0 : ℝ) := by
    funext k
    rw [DirichletHs.basisVec_coeff, DirichletHs.basisVec_coeff]
    by_cases hki : k = i
    · rw [ite_eq_left hki, ite_eq_right (by rw [hki]; exact hij), mul_zero, mul_zero]
    · rw [ite_eq_right hki, zero_mul, mul_zero]
  rw [hterm, tsum_zero]

private theorem inner_singleModeTimeL2_eq_zero
    {i j : DirichletLaplacianEigenIndex g} (hij : i ≠ j)
    (gf hf : timeL2 ℝ T) :
    (inner ℝ (singleModeTimeL2 (σ := σ) i gf)
      (singleModeTimeL2 (σ := σ) j hf) : ℝ) = 0 := by
  rw [MeasureTheory.L2.inner_def]
  change (∫ t in Set.Icc (0 : ℝ) T,
    inner ℝ (singleModeTimeL2 (σ := σ) i gf t)
      (singleModeTimeL2 (σ := σ) j hf t)) = 0
  rw [show (∫ t in Set.Icc (0 : ℝ) T,
        inner ℝ (singleModeTimeL2 (σ := σ) i gf t)
          (singleModeTimeL2 (σ := σ) j hf t))
      = ∫ t in Set.Icc (0 : ℝ) T, (0 : ℝ) from ?_, integral_zero]
  refine integral_congr_ae ?_
  filter_upwards [singleModeTimeL2_coeFn
      (σ := σ) i gf,
    singleModeTimeL2_coeFn
      (σ := σ) j hf] with t hit hjt
  rw [hit, hjt, inner_smul_left, inner_smul_right,
    inner_dirichletHsBasisVec_eq_zero hij, mul_zero, mul_zero]

def singleModeScaledCLM {σ : ℝ}
    {T : ℝ} (i : DirichletLaplacianEigenIndex g) :
    timeL2 ℝ T →L[ℝ]
      timeL2 (DirichletHs g σ) T :=
  (Real.sqrt (dirichletSobolevWeight i σ))⁻¹ •
    singleModeTimeL2 (σ := σ) (T := T) i

@[simp] private theorem singleModeScaledCLM_apply
    (i : DirichletLaplacianEigenIndex g) (gf : timeL2 ℝ T) :
    singleModeScaledCLM (g := g) (σ := σ) i gf =
      (Real.sqrt (dirichletSobolevWeight i σ))⁻¹ •
        singleModeTimeL2 (σ := σ) i gf := by
  rw [singleModeScaledCLM, smul_apply]

private def singleModeIsometry {σ : ℝ}
    {T : ℝ} (i : DirichletLaplacianEigenIndex g) :
    timeL2 ℝ T →ₗᵢ[ℝ]
      timeL2 (DirichletHs g σ) T :=
  { (singleModeScaledCLM (g := g) (σ := σ) i).toLinearMap with
    norm_map' := fun gf => by
      have hsqrt_pos : 0 < Real.sqrt (dirichletSobolevWeight i σ) :=
        Real.sqrt_pos.mpr (dirichletSobolevWeight_pos i σ)
      have hval : ((singleModeScaledCLM (g := g)
            (σ := σ) i).toLinearMap gf) =
            (Real.sqrt (dirichletSobolevWeight i σ))⁻¹ •
              singleModeTimeL2 (σ := σ) i gf :=
        singleModeScaledCLM_apply i gf
      rw [hval, norm_smul, norm_singleModeTimeL2 i, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hsqrt_pos), ← mul_assoc,
        inv_mul_cancel₀ (ne_of_gt hsqrt_pos), one_mul] }

@[simp] private theorem singleModeIsometry_apply
    (i : DirichletLaplacianEigenIndex g) (gf : timeL2 ℝ T) :
    singleModeIsometry (g := g) (σ := σ) i gf =
      (Real.sqrt (dirichletSobolevWeight i σ))⁻¹ •
        singleModeTimeL2 (σ := σ) i gf :=
  singleModeScaledCLM_apply i gf

private theorem orthogonalFamily_singleModeIsometry {σ : ℝ} {T : ℝ} :
    OrthogonalFamily ℝ (fun _ : DirichletLaplacianEigenIndex g => timeL2 ℝ T)
      (fun i => singleModeIsometry (g := g)
        (σ := σ) (T := T) i) := by
  intro i j hij gf hf
  rw [singleModeIsometry_apply, singleModeIsometry_apply, inner_smul_left,
    inner_smul_right, inner_singleModeTimeL2_eq_zero hij,
    mul_zero, mul_zero]

private theorem singleModeTimeL2_eq_isometry
    (i : DirichletLaplacianEigenIndex g)
    (gf : timeL2 ℝ T) :
    singleModeTimeL2 (σ := σ) i gf =
      singleModeIsometry (g := g) (σ := σ) i
        ((Real.sqrt (dirichletSobolevWeight i σ)) • gf) := by
  have hsqrt_pos : 0 < Real.sqrt (dirichletSobolevWeight i σ) :=
    Real.sqrt_pos.mpr (dirichletSobolevWeight_pos i σ)
  rw [singleModeIsometry_apply, map_smul, smul_smul,
    inv_mul_cancel₀ (ne_of_gt hsqrt_pos), one_smul]

private theorem summable_singleModeTimeL2
    (gFam : DirichletLaplacianEigenIndex g → timeL2 ℝ T)
    (hsum : Summable (fun i => dirichletSobolevWeight i σ *
      ‖gFam i‖ ^ 2)) :
    Summable (fun i => singleModeTimeL2 (σ := σ) i
      (gFam i)) := by
  have hrw : (fun i => singleModeTimeL2 (σ := σ) i
        (gFam i))
      = fun i => singleModeIsometry (g := g)
          (σ := σ) i
          ((Real.sqrt (dirichletSobolevWeight i σ)) • gFam i) := by
    funext i
    exact singleModeTimeL2_eq_isometry i (gFam i)
  rw [hrw]
  rw [(orthogonalFamily_singleModeIsometry
    (g := g) (σ := σ) (T := T)).summable_iff_norm_sq_summable]
  refine hsum.congr (fun i => ?_)
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (dirichletSobolevWeight_nonneg i σ)]

def timeL2OfModes
    (gFam : DirichletLaplacianEigenIndex g → timeL2 ℝ T) :
    timeL2 (DirichletHs g σ) T :=
  ∑' i, singleModeTimeL2 (σ := σ) i (gFam i)

theorem timeL2OfModes_timeModeCoeff
    (gFam : DirichletLaplacianEigenIndex g → timeL2 ℝ T)
    (hsum : Summable (fun i => dirichletSobolevWeight i σ *
      ‖gFam i‖ ^ 2))
    (j : DirichletLaplacianEigenIndex g) :
    timeModeCoeff
        (timeL2OfModes (σ := σ) gFam) j =
      gFam j := by
  classical
  have hsumm := summable_singleModeTimeL2 gFam hsum
  have hcomm : timeModeCoeff
        (timeL2OfModes (σ := σ) gFam) j =
      ∑' i, timeModeCoeff
        (singleModeTimeL2 (σ := σ) i (gFam i)) j := by
    rw [timeL2OfModes]
    exact ContinuousLinearMap.map_tsum
      ((dirichletHsCoeffL j).compLpL 2 (timeMeasure T))
      hsumm
  rw [hcomm]
  have hterm : (fun i => timeModeCoeff
        (singleModeTimeL2 (σ := σ) i (gFam i)) j)
      = fun i => if i = j then gFam i else 0 := by
    funext i
    rw [timeModeCoeff_singleModeTimeL2 i j (gFam i)]
    by_cases hij : i = j
    · rw [ite_eq_left hij, ite_eq_left (by rw [hij])]
    · rw [ite_eq_right hij, ite_eq_right (fun h => hij h.symm)]
  rw [hterm, tsum_ite_eq j gFam]

end MaximalRegularity
end Dirichlet
end Parabolic
end Analysis
end DifferentialGeometry
end
end

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Dirichlet
namespace MaximalRegularity

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

abbrev Operator.halfSpaceModel (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

open DifferentialGeometry.Analysis.Elliptic.WithBoundary
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
  (perModeConvolutionL2 perModeConvolutionDerivL2 perModeConvolutionL2_apply
    norm_perModeConvolutionL2Fun_le perModeConvolutionL2_sq_le perModeConvolutionDerivL2_sq_le
    SpectralModes spectralWeight spectralWeight_add_one spectralWeight_add_two
    spectralSolMode spectralDerivMode
    norm_spectralSolMode_le lambda_mul_norm_spectralSolMode_le
    one_add_lambda_mul_norm_spectralSolMode_le
    sqrt_lambda_mul_norm_spectralSolMode_le
    one_add_lambda_sqrt_mul_norm_spectralSolMode_le
    norm_spectralDerivMode_le weighted_spectralSolMode_le
    weighted_spectralSolMode_Ha1_le weighted_spectralDerivMode_le
    summable_spectralSolMode summable_spectralSolMode_Ha1
    summable_spectralDerivMode maximalRegularitySolutionFieldOfSpectral
    maximalRegularityDerivFieldOfSpectral
    maximalRegularitySolutionFieldHa1OfSpectral
    maximalRegularityOp_norm_Ha2_le_of_spectral
    maximalRegularityOp_norm_deriv_le_of_spectral
    maximalRegularitySolFieldHa1_norm_le_of_spectral
    maximalRegularityOp_norm_le_of_spectral SpectralH1 maximalRegularityOpOfSpectral
    maximalRegularityOpOfSpectral_initial maximalRegularityOpOfSpectral_deriv)
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Sobolev

variable {g : SmoothRiemannianMetric (Operator.halfSpaceModel n) M}
variable {a : ℝ} {T : ℝ}

def solModeCoeff (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) : timeL2 ℝ T :=
  perModeConvolutionL2 (dirichletLaplacianEigenvalue i)
    (dirichletLaplacianEigenvalue_nonneg i) hT
    (timeModeCoeff f i)

def derivModeCoeff (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) : timeL2 ℝ T :=
  perModeConvolutionDerivL2 (dirichletLaplacianEigenvalue i)
    (dirichletLaplacianEigenvalue_nonneg i) hT
    (timeModeCoeff f i)


private def timeModeSpectralModes
    (f : timeL2 (DirichletHs g a) T) :
    SpectralModes (dirichletLaplacianEigenvalue (g := g)) a T where
  coeff := fun i => timeModeCoeff f i
  weighted_summable := by
    simpa only [spectralWeight, dirichletSobolevWeight] using
      (summable_weight_mul_norm_timeModeCoeff_sq (a := a) (f := f))

@[simp] private lemma timeModeSpectralModes_coeff
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    (timeModeSpectralModes (a := a) f).coeff i = timeModeCoeff f i := rfl

private theorem norm_solModeCoeff_le (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    ‖solModeCoeff (a := a) hT f i‖ ≤
      T * ‖timeModeCoeff f i‖ := by
  simpa only [solModeCoeff, spectralSolMode] using
    norm_spectralSolMode_le (dirichletLaplacianEigenvalue (g := g))
      (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
      (fun i => timeModeCoeff f i) i

private theorem lambda_mul_norm_solModeCoeff_le (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    dirichletLaplacianEigenvalue i *
        ‖solModeCoeff (a := a) hT f i‖ ≤
      ‖timeModeCoeff f i‖ := by
  simpa only [solModeCoeff, spectralSolMode] using
    lambda_mul_norm_spectralSolMode_le (dirichletLaplacianEigenvalue (g := g))
      (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
      (fun i => timeModeCoeff f i) i

private theorem one_add_lambda_mul_norm_solModeCoeff_le (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    (1 + dirichletLaplacianEigenvalue i) *
        ‖solModeCoeff (a := a) hT f i‖ ≤
      (1 + T) * ‖timeModeCoeff f i‖ := by
  simpa only [solModeCoeff, spectralSolMode] using
    one_add_lambda_mul_norm_spectralSolMode_le
      (dirichletLaplacianEigenvalue (g := g))
      (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
      (fun i => timeModeCoeff f i) i

private theorem sqrt_lambda_mul_norm_solModeCoeff_le (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    Real.sqrt (dirichletLaplacianEigenvalue i) *
        ‖solModeCoeff (a := a) hT f i‖ ≤
      Real.sqrt T * ‖timeModeCoeff f i‖ := by
  simpa only [solModeCoeff, spectralSolMode] using
    sqrt_lambda_mul_norm_spectralSolMode_le
      (dirichletLaplacianEigenvalue (g := g))
      (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
      (fun i => timeModeCoeff f i) i

private theorem one_add_lambda_sqrt_mul_norm_solModeCoeff_le
    (hT : 0 < T) (hT1 : T ≤ 1)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    (1 + dirichletLaplacianEigenvalue i) ^ (1 / 2 : ℝ) *
        ‖solModeCoeff (a := a) hT.le f i‖ ≤
      2 * Real.sqrt T * ‖timeModeCoeff f i‖ := by
  simpa only [solModeCoeff, spectralSolMode] using
    one_add_lambda_sqrt_mul_norm_spectralSolMode_le
      (dirichletLaplacianEigenvalue (g := g))
      (dirichletLaplacianEigenvalue_nonneg (g := g)) hT hT1
      (fun i => timeModeCoeff f i) i

private theorem norm_derivModeCoeff_le (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    ‖derivModeCoeff (a := a) hT f i‖ ≤
      2 * ‖timeModeCoeff f i‖ := by
  simpa only [derivModeCoeff, spectralDerivMode] using
    norm_spectralDerivMode_le (dirichletLaplacianEigenvalue (g := g))
      (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
      (fun i => timeModeCoeff f i) i

private theorem dirichletSobolevWeight_add_two
    (i : DirichletLaplacianEigenIndex g) (σ : ℝ) :
    dirichletSobolevWeight i (σ + 2) =
      dirichletSobolevWeight i σ *
        (1 + dirichletLaplacianEigenvalue i) ^ 2 := by
  simpa only [dirichletSobolevWeight, spectralWeight] using
    spectralWeight_add_two (dirichletLaplacianEigenvalue_nonneg (g := g)) i σ

private theorem weighted_solModeCoeff_le (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    dirichletSobolevWeight i (a + 2) *
        ‖solModeCoeff (a := a) hT f i‖ ^ 2 ≤
      (1 + T) ^ 2 * (dirichletSobolevWeight i a *
        ‖timeModeCoeff f i‖ ^ 2) := by
  simpa only [solModeCoeff, spectralSolMode, spectralWeight,
    dirichletSobolevWeight] using
    weighted_spectralSolMode_le (dirichletLaplacianEigenvalue (g := g))
      (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
      (fun i => timeModeCoeff f i) i

private theorem dirichletSobolevWeight_add_one
    (i : DirichletLaplacianEigenIndex g) (σ : ℝ) :
    dirichletSobolevWeight i (σ + 1) =
      dirichletSobolevWeight i σ *
        (1 + dirichletLaplacianEigenvalue i) := by
  simpa only [dirichletSobolevWeight, spectralWeight] using
    spectralWeight_add_one (dirichletLaplacianEigenvalue_nonneg (g := g)) i σ

private theorem weighted_solModeCoeff_Ha1_le
    (hT : 0 < T) (hT1 : T ≤ 1)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    dirichletSobolevWeight i (a + 1) *
        ‖solModeCoeff (a := a) hT.le f i‖ ^ 2 ≤
      (2 * Real.sqrt T) ^ 2 * (dirichletSobolevWeight i a *
        ‖timeModeCoeff f i‖ ^ 2) := by
  simpa only [solModeCoeff, spectralSolMode, spectralWeight,
    dirichletSobolevWeight] using
    weighted_spectralSolMode_Ha1_le (dirichletLaplacianEigenvalue (g := g))
      (dirichletLaplacianEigenvalue_nonneg (g := g)) hT hT1
      (fun i => timeModeCoeff f i) i

private theorem summable_solModeCoeff_Ha1 (hT : 0 < T) (hT1 : T ≤ 1)
    (f : timeL2 (DirichletHs g a) T) :
    Summable (fun i => dirichletSobolevWeight i (a + 1) *
      ‖solModeCoeff (a := a) hT.le f i‖ ^ 2) := by
  have hc : Summable (fun i =>
      spectralWeight (dirichletLaplacianEigenvalue (g := g)) a i *
        ‖timeModeCoeff f i‖ ^ 2) := by
    simpa only [spectralWeight, dirichletSobolevWeight] using
      (summable_weight_mul_norm_timeModeCoeff_sq (a := a) (f := f))
  simpa only [solModeCoeff, spectralSolMode, spectralWeight,
    dirichletSobolevWeight] using
    summable_spectralSolMode_Ha1 (dirichletLaplacianEigenvalue (g := g))
      (dirichletLaplacianEigenvalue_nonneg (g := g)) hT hT1
      (c := fun i => timeModeCoeff f i) hc

private theorem summable_solModeCoeff (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T) :
    Summable (fun i => dirichletSobolevWeight i (a + 2) *
      ‖solModeCoeff (a := a) hT f i‖ ^ 2) := by
  have hc : Summable (fun i =>
      spectralWeight (dirichletLaplacianEigenvalue (g := g)) a i *
        ‖timeModeCoeff f i‖ ^ 2) := by
    simpa only [spectralWeight, dirichletSobolevWeight] using
      (summable_weight_mul_norm_timeModeCoeff_sq (a := a) (f := f))
  simpa only [solModeCoeff, spectralSolMode, spectralWeight,
    dirichletSobolevWeight] using
    summable_spectralSolMode (dirichletLaplacianEigenvalue (g := g))
      (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
      (c := fun i => timeModeCoeff f i) hc

private theorem weighted_derivModeCoeff_le (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    dirichletSobolevWeight i a *
        ‖derivModeCoeff (a := a) hT f i‖ ^ 2 ≤
      2 ^ 2 * (dirichletSobolevWeight i a *
        ‖timeModeCoeff f i‖ ^ 2) := by
  simpa only [derivModeCoeff, spectralDerivMode, spectralWeight,
    dirichletSobolevWeight] using
    weighted_spectralDerivMode_le (dirichletLaplacianEigenvalue (g := g))
      (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
      (fun i => timeModeCoeff f i) i

private theorem summable_derivModeCoeff (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T) :
    Summable (fun i => dirichletSobolevWeight i a *
      ‖derivModeCoeff (a := a) hT f i‖ ^ 2) := by
  have hc : Summable (fun i =>
      spectralWeight (dirichletLaplacianEigenvalue (g := g)) a i *
        ‖timeModeCoeff f i‖ ^ 2) := by
    simpa only [spectralWeight, dirichletSobolevWeight] using
      (summable_weight_mul_norm_timeModeCoeff_sq (a := a) (f := f))
  simpa only [derivModeCoeff, spectralDerivMode, spectralWeight,
    dirichletSobolevWeight] using
    summable_spectralDerivMode (dirichletLaplacianEigenvalue (g := g))
      (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
      (c := fun i => timeModeCoeff f i) hc

def maximalRegularityDerivField (a : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T) :
    timeL2 (DirichletHs g a) T :=
  timeL2OfModes
    (fun i => derivModeCoeff (a := a) hT f i)

theorem maximalRegularityDerivField_timeModeCoeff (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    timeModeCoeff
        (maximalRegularityDerivField a hT f) i =
      derivModeCoeff (a := a) hT f i :=
  timeL2OfModes_timeModeCoeff _
    (summable_derivModeCoeff (a := a) hT f) i

def maximalRegularitySolField (a : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T) :
    timeL2 (DirichletHs g (a + 2)) T :=
  timeL2OfModes
    (fun i => solModeCoeff (a := a) hT f i)

theorem maximalRegularitySolField_timeModeCoeff (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    timeModeCoeff
        (maximalRegularitySolField a hT f) i =
      solModeCoeff (a := a) hT f i :=
  timeL2OfModes_timeModeCoeff _
    (summable_solModeCoeff (a := a) hT f) i

def maximalRegularitySolFieldHa1 (a : ℝ) {T : ℝ} (hT : 0 < T)
    (f : timeL2 (DirichletHs g a) T) :
    timeL2 (DirichletHs g (a + 1)) T :=
  timeL2OfModes (σ := a + 1)
    (fun i => solModeCoeff (a := a) hT.le f i)

theorem maximalRegularitySolFieldHa1_timeModeCoeff (hT : 0 < T)
    (hT1 : T ≤ 1)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    timeModeCoeff
        (maximalRegularitySolFieldHa1 a hT f) i =
      solModeCoeff (a := a) hT.le f i :=
  timeL2OfModes_timeModeCoeff (σ := a + 1) _
    (summable_solModeCoeff_Ha1 (a := a) hT hT1
      f) i

private lemma norm_timeModeSpectralModes
    (f : timeL2 (DirichletHs g a) T) :
    (timeModeSpectralModes (a := a) f).norm = ‖f‖ := by
  rw [SpectralModes.norm, ← Real.sqrt_sq (norm_nonneg f),
    norm_sq_eq_tsum_timeModeCoeff]
  apply congrArg Real.sqrt
  apply tsum_congr
  intro i
  simp only [timeModeSpectralModes_coeff, spectralWeight, dirichletSobolevWeight]

private lemma norm_maximalRegularitySolField_eq_spectral (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T) :
    ‖maximalRegularitySolField (a := a) hT f‖ =
      (maximalRegularitySolutionFieldOfSpectral
        (dirichletLaplacianEigenvalue (g := g))
        (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
        (timeModeSpectralModes (a := a) f)).norm := by
  rw [SpectralModes.norm, ← Real.sqrt_sq (norm_nonneg _),
    norm_sq_eq_tsum_timeModeCoeff]
  apply congrArg Real.sqrt
  apply tsum_congr
  intro i
  rw [maximalRegularitySolField_timeModeCoeff]
  rfl

private lemma norm_maximalRegularitySolFieldHa1_eq_spectral
    (hT : 0 < T) (hT1 : T ≤ 1)
    (f : timeL2 (DirichletHs g a) T) :
    ‖maximalRegularitySolFieldHa1 (a := a) hT f‖ =
      (maximalRegularitySolutionFieldHa1OfSpectral
        (dirichletLaplacianEigenvalue (g := g))
        (dirichletLaplacianEigenvalue_nonneg (g := g)) hT hT1
        (timeModeSpectralModes (a := a) f)).norm := by
  rw [SpectralModes.norm, ← Real.sqrt_sq (norm_nonneg _),
    norm_sq_eq_tsum_timeModeCoeff]
  apply congrArg Real.sqrt
  apply tsum_congr
  intro i
  rw [maximalRegularitySolFieldHa1_timeModeCoeff (a := a) hT hT1 f i]
  rfl

private lemma norm_maximalRegularityDerivField_eq_spectral (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T) :
    ‖maximalRegularityDerivField (a := a) hT f‖ =
      (maximalRegularityDerivFieldOfSpectral
        (dirichletLaplacianEigenvalue (g := g))
        (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
        (timeModeSpectralModes (a := a) f)).norm := by
  rw [SpectralModes.norm, ← Real.sqrt_sq (norm_nonneg _),
    norm_sq_eq_tsum_timeModeCoeff]
  apply congrArg Real.sqrt
  apply tsum_congr
  intro i
  rw [maximalRegularityDerivField_timeModeCoeff]
  rfl

theorem maximalRegularitySolFieldHa1_norm_le
    (hT : 0 < T) (hT1 : T ≤ 1)
    (f : timeL2 (DirichletHs g a) T) :
    ‖maximalRegularitySolFieldHa1 a hT f‖ ≤
      2 * Real.sqrt T * ‖f‖ := by
  have h := maximalRegularitySolFieldHa1_norm_le_of_spectral
    (dirichletLaplacianEigenvalue (g := g))
    (dirichletLaplacianEigenvalue_nonneg (g := g)) hT hT1
    (timeModeSpectralModes (a := a) f)
  rwa [← norm_maximalRegularitySolFieldHa1_eq_spectral (a := a) hT hT1 f,
    norm_timeModeSpectralModes (a := a) f] at h

theorem maximalRegularitySolFieldHa1_add (hT : 0 < T) (hT1 : T ≤ 1)
    (f f' : timeL2 (DirichletHs g a) T) :
    maximalRegularitySolFieldHa1 a hT (f + f') =
      maximalRegularitySolFieldHa1 a hT f +
        maximalRegularitySolFieldHa1 a hT f' := by
  refine timeModeCoeff_injective
    (fun i => ?_)
  rw [maximalRegularitySolFieldHa1_timeModeCoeff
      (a := a) hT hT1 (f + f') i,
    timeModeCoeff_add ,
    maximalRegularitySolFieldHa1_timeModeCoeff
      (a := a) hT hT1 f i,
    maximalRegularitySolFieldHa1_timeModeCoeff
      (a := a) hT hT1 f' i]
  rw [solModeCoeff, solModeCoeff, solModeCoeff,
    timeModeCoeff_add , map_add]

theorem maximalRegularitySolFieldHa1_sub (hT : 0 < T) (hT1 : T ≤ 1)
    (f f' : timeL2 (DirichletHs g a) T) :
    maximalRegularitySolFieldHa1 a hT (f - f') =
      maximalRegularitySolFieldHa1 a hT f -
        maximalRegularitySolFieldHa1 a hT f' := by
  have hadd := maximalRegularitySolFieldHa1_add
    (a := a) hT hT1 (f - f') f'
  rw [sub_add_cancel] at hadd
  rw [hadd, add_sub_cancel_right]

def maximalRegularityOp (a : ℝ) {T : ℝ} (hT : 0 < T)
    (f : timeL2 (DirichletHs g a) T) :
    timeH1 (DirichletHs g a) T :=
  TimeSobolev.timeH1.mk (0 : DirichletHs g a)
    (maximalRegularityDerivField a hT.le f)

theorem maximalRegularityOp_timeDeriv
    (hT : 0 < T)
    (f : timeL2 (DirichletHs g a) T) :
    TimeSobolev.timeH1.timeDeriv _ T
        (maximalRegularityOp a hT f) =
      maximalRegularityDerivField a hT.le f :=
  rfl

theorem maximalRegularityOp_trace0 (hT : 0 < T)
    (f : timeL2 (DirichletHs g a) T) :
    TimeSobolev.timeH1.trace0 _ T
        (maximalRegularityOp a hT f) = 0 :=
  rfl

theorem maximalRegularityOp_norm_Ha2_le
    (hT : 0 < T)
    (f : timeL2 (DirichletHs g a) T) :
    ‖maximalRegularitySolField a hT.le f‖ ≤
      (1 + T) * ‖f‖ := by
  have h := maximalRegularityOp_norm_Ha2_le_of_spectral
    (dirichletLaplacianEigenvalue (g := g))
    (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
    (timeModeSpectralModes (a := a) f)
  rwa [← norm_maximalRegularitySolField_eq_spectral (a := a) hT.le f,
    norm_timeModeSpectralModes (a := a) f] at h

theorem maximalRegularityOp_norm_deriv_le
    (hT : 0 < T)
    (f : timeL2 (DirichletHs g a) T) :
    ‖maximalRegularityDerivField a hT.le f‖ ≤
      2 * ‖f‖ := by
  have h := maximalRegularityOp_norm_deriv_le_of_spectral
    (dirichletLaplacianEigenvalue (g := g))
    (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
    (timeModeSpectralModes (a := a) f)
  rwa [← norm_maximalRegularityDerivField_eq_spectral (a := a) hT.le f,
    norm_timeModeSpectralModes (a := a) f] at h

private lemma norm_maximalRegularityOp_eq_spectral (hT : 0 < T)
    (f : timeL2 (DirichletHs g a) T) :
    ‖maximalRegularityOp a hT f‖ =
      (maximalRegularityOpOfSpectral
        (dirichletLaplacianEigenvalue (g := g))
        (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
        (timeModeSpectralModes (a := a) f)).norm := by
  have hsq : ‖maximalRegularityOp a hT f‖ ^ 2 =
      (maximalRegularityOpOfSpectral
        (dirichletLaplacianEigenvalue (g := g))
        (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
        (timeModeSpectralModes (a := a) f)).norm ^ 2 := by
    rw [TimeSobolev.timeH1.norm_sq_eq,
      SpectralH1.norm_sq (dirichletLaplacianEigenvalue_nonneg (g := g))]
    have hinit : (maximalRegularityOp a hT f).initial = 0 := rfl
    have hderiv : (maximalRegularityOp a hT f).deriv =
        maximalRegularityDerivField a hT.le f := rfl
    rw [hinit, hderiv, norm_zero]
    have hinitS : (maximalRegularityOpOfSpectral
        (dirichletLaplacianEigenvalue (g := g))
        (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
        (timeModeSpectralModes (a := a) f)).initial = fun _ => 0 := rfl
    rw [hinitS]
    have hz : (∑' i, spectralWeight (dirichletLaplacianEigenvalue (g := g)) a i *
        (0 : ℝ) ^ 2) = 0 := by
      simp only [sq, mul_zero, tsum_zero]
    rw [hz]
    norm_num
    rw [norm_maximalRegularityDerivField_eq_spectral]
    rw [SpectralModes.norm_sq (dirichletLaplacianEigenvalue_nonneg (g := g))]
    rfl
  have hleft_nn := norm_nonneg (maximalRegularityOp a hT f)
  have hright_nn := (maximalRegularityOpOfSpectral
    (dirichletLaplacianEigenvalue (g := g))
    (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
    (timeModeSpectralModes (a := a) f)).norm_nonneg
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq hleft_nn, Real.sqrt_sq hright_nn] at h

theorem maximalRegularityOp_norm_le
    (hT : 0 < T)
    (f : timeL2 (DirichletHs g a) T) :
    ‖maximalRegularityOp a hT f‖ ≤ 2 * ‖f‖ := by
  have h := maximalRegularityOp_norm_le_of_spectral
    (dirichletLaplacianEigenvalue (g := g))
    (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
    (timeModeSpectralModes (a := a) f)
  simpa only [← norm_maximalRegularityOp_eq_spectral (a := a) hT f,
    norm_timeModeSpectralModes (a := a) f] using h

end MaximalRegularity
end Dirichlet
end Parabolic
end Analysis
end DifferentialGeometry

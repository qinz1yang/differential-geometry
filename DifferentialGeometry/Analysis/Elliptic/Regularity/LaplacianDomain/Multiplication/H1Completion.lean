module

public import Mathlib.Analysis.Normed.Operator.Extend
public import DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Variational.ArbitraryTest
public import DifferentialGeometry.Analysis.Sobolev.H1.Multiplication

@[expose] public section

open DifferentialGeometry.SmoothRiemannianMetric (abs_metric_inner_le_sqrt_metric_quadratic)
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold MeasureTheory Filter Topology
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace LaplacianDomainSmoothMul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainVariationalLimit
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainVariationalLimitGeneral

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
@[simp] lemma smoothScalarMulFun_toFun
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    (DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ v).toFun =
      fun x : M => (φ : M → ℝ) x * v.toFun x := rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
lemma smoothScalarMulFun_add
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v w : SmoothScalar g) :
    DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ (v + w) =
      DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ v +
        DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ w := by
  apply SmoothScalar.ext
  funext x
  change (φ : M → ℝ) x * (v + w).toFun x =
    (DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ v +
      DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ w).toFun x
  rw [SmoothScalar.toFun_add_apply,
    SmoothScalar.toFun_add_apply,
    smoothScalarMulFun_toFun, smoothScalarMulFun_toFun]
  ring

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
lemma smoothScalarMulFun_smul
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (c : ℝ) (v : SmoothScalar g) :
    DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ (c • v) =
      c • DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ v := by
  apply SmoothScalar.ext
  funext x
  change (φ : M → ℝ) x * (c • v).toFun x =
    (c • DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ v).toFun x
  rw [SmoothScalar.toFun_smul_apply, SmoothScalar.toFun_smul_apply,
    smoothScalarMulFun_toFun]
  ring

noncomputable def smoothScalarMulLin
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) :
    SmoothScalar g →ₗ[ℝ] SmoothScalar g where
  toFun v := DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ v
  map_add' v w := smoothScalarMulFun_add (I := I) (M := M) g φ v w
  map_smul' c v := smoothScalarMulFun_smul (I := I) (M := M) g φ c v

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
omit [FiniteDimensional ℝ E] in
@[simp] lemma smoothScalarMulLin_apply
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    smoothScalarMulLin (I := I) (M := M) g φ v =
      DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ v := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
lemma gradFun_smoothScalarMulFun
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (x : M) :
    gradFun (I := I) g (DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ v).toFun x =
      (φ : M → ℝ) x • gradFun (I := I) g v.toFun x +
        v.toFun x • gradFun (I := I) g (φ : M → ℝ) x := by
  change gradFun (I := I) g (fun y : M => (φ : M → ℝ) y * v.toFun y) x =
    (φ : M → ℝ) x • gradFun (I := I) g v.toFun x +
      v.toFun x • gradFun (I := I) g (φ : M → ℝ) x
  exact LaplacianDomainVariationalLimitGeneral.gradFun_smul_smooth_eq_pointwise
    (I := I) (M := M) g φ.contMDiff v.smooth x

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M] in
lemma smoothMulH1Fun_eq_smoothScalarMulFun
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun
        (I := I) (M := M) g φ v =
      DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ v := rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] in
private lemma phi_sq_le_phiSupBound_sq
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (x : M) :
    ((φ : M → ℝ) x) ^ 2 ≤ phiSupBound (I := I) (M := M) g φ ^ 2 := by
  have h_abs := abs_phi_le_phiSupBound (I := I) (M := M) g φ x
  have h_abs_nn : 0 ≤ |((φ : M → ℝ) x)| := abs_nonneg _
  have h_sq : ((φ : M → ℝ) x) ^ 2 = |((φ : M → ℝ) x)| ^ 2 := (sq_abs _).symm
  rw [h_sq]
  exact pow_le_pow_left₀ h_abs_nn h_abs 2

omit [NeZero (Module.finrank ℝ E)] [T2Space M] in
private lemma grad_inner_le_gradSupBound_sq
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (x : M) :
    g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
      (gradFun (I := I) g (φ : M → ℝ) x) ≤
      gradSupBound (I := I) (M := M) g φ ^ 2 := by
  have h_inner_nn : 0 ≤ g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
      (gradFun (I := I) g (φ : M → ℝ) x) :=
    metric_inner_self_nonneg g x _
  have h_sqrt_le := sqrt_inner_grad_self_le_gradSupBound (I := I) (M := M) g φ x
  have h_sqrt_nn : 0 ≤ Real.sqrt (g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
      (gradFun (I := I) g (φ : M → ℝ) x)) := Real.sqrt_nonneg _
  calc g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
        (gradFun (I := I) g (φ : M → ℝ) x) =
      (Real.sqrt (g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
        (gradFun (I := I) g (φ : M → ℝ) x))) ^ 2 := (Real.sq_sqrt h_inner_nn).symm
    _ ≤ gradSupBound (I := I) (M := M) g φ ^ 2 :=
      pow_le_pow_left₀ h_sqrt_nn h_sqrt_le 2

noncomputable def smoothMulH1ComplConst
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) : ℝ :=
  Real.sqrt (2 * (phiSupBound (I := I) (M := M) g φ ^ 2 +
    gradSupBound (I := I) (M := M) g φ ^ 2))

omit [NeZero (Module.finrank ℝ E)] [T2Space M] in
lemma smoothMulH1ComplConst_nonneg
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) :
    0 ≤ smoothMulH1ComplConst (I := I) (M := M) g φ :=
  Real.sqrt_nonneg _

omit [NeZero (Module.finrank ℝ E)] [T2Space M] in
lemma smoothMulH1ComplConst_sq
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) :
    smoothMulH1ComplConst (I := I) (M := M) g φ ^ 2 =
      2 * (phiSupBound (I := I) (M := M) g φ ^ 2 +
        gradSupBound (I := I) (M := M) g φ ^ 2) := by
  unfold smoothMulH1ComplConst
  rw [Real.sq_sqrt]
  have h_phi_nn := sq_nonneg (phiSupBound (I := I) (M := M) g φ)
  have h_grad_nn := sq_nonneg (gradSupBound (I := I) (M := M) g φ)
  linarith

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_smoothScalarMulFun_sq_le
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    ‖DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ v‖ ^ 2 ≤
      smoothMulH1ComplConst (I := I) (M := M) g φ ^ 2 * ‖v‖ ^ 2 := by
  rw [← smoothMulH1Fun_eq_smoothScalarMulFun]
  have h := DifferentialGeometry.Analysis.Sobolev.H1.norm_smoothMulH1Fun_sq_le
    (I := I) (M := M) g φ (C₀ := phiSupBound (I := I) (M := M) g φ ^ 2)
    (C₁ := gradSupBound (I := I) (M := M) g φ ^ 2)
    (sq_nonneg _) (sq_nonneg _)
    (phi_sq_le_phiSupBound_sq (I := I) (M := M) g φ)
    (grad_inner_le_gradSupBound_sq (I := I) (M := M) g φ) v
  simpa only [smoothMulH1ComplConst_sq] using h

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_smoothScalarMulFun_le
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    ‖DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ v‖ ≤
      smoothMulH1ComplConst (I := I) (M := M) g φ * ‖v‖ := by
  rw [← smoothMulH1Fun_eq_smoothScalarMulFun]
  have h := DifferentialGeometry.Analysis.Sobolev.H1.norm_smoothMulH1Fun_le
    (I := I) (M := M) g φ (C₀ := phiSupBound (I := I) (M := M) g φ ^ 2)
    (C₁ := gradSupBound (I := I) (M := M) g φ ^ 2)
    (sq_nonneg _) (sq_nonneg _)
    (phi_sq_le_phiSupBound_sq (I := I) (M := M) g φ)
    (grad_inner_le_gradSupBound_sq (I := I) (M := M) g φ) v
  simpa only [smoothMulH1ComplConst] using h

omit [NeZero (Module.finrank ℝ E)] in
lemma norm_smoothScalarMulLin_le
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    ‖smoothScalarMulLin (I := I) (M := M) g φ v‖ ≤
      smoothMulH1ComplConst (I := I) (M := M) g φ * ‖v‖ :=
  norm_smoothScalarMulFun_le (I := I) (M := M) g φ v

noncomputable def smoothScalarMul
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) :
    SmoothScalar g →L[ℝ] SmoothScalar g :=
  (smoothScalarMulLin (I := I) (M := M) g φ).mkContinuous
    (smoothMulH1ComplConst (I := I) (M := M) g φ)
    (fun v => norm_smoothScalarMulLin_le (I := I) (M := M) g φ v)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma smoothScalarMul_apply
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    smoothScalarMul (I := I) (M := M) g φ v =
      DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ v := rfl

noncomputable def smoothMulH1ComplOnSmooth
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) :
    SmoothScalar g →L[ℝ] H1Compl g :=
  (smoothToH1Compl (I := I) (M := M) g).comp
    (smoothScalarMul (I := I) (M := M) g φ)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] private lemma smoothMulH1ComplOnSmooth_apply
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    smoothMulH1ComplOnSmooth (I := I) (M := M) g φ v =
      smoothToH1Compl (I := I) (M := M) g
        (DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ v) := rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma denseRange_toComplL_smoothScalar
    (g : SmoothRiemannianMetric I M) :
    DenseRange (UniformSpace.Completion.toComplL :
      SmoothScalar g →L[ℝ] H1Compl g) := by
  rw [show (UniformSpace.Completion.toComplL : SmoothScalar g → H1Compl g) =
      ((↑) : SmoothScalar g → UniformSpace.Completion (SmoothScalar g)) from
      UniformSpace.Completion.coe_toComplL]
  exact UniformSpace.Completion.denseRange_coe

omit [NeZero (Module.finrank ℝ E)] in
private lemma isUniformInducing_toComplL_smoothScalar
    (g : SmoothRiemannianMetric I M) :
    IsUniformInducing
      (UniformSpace.Completion.toComplL :
        SmoothScalar g →L[ℝ] H1Compl g) := by
  rw [show (UniformSpace.Completion.toComplL : SmoothScalar g → H1Compl g) =
      ((↑) : SmoothScalar g → UniformSpace.Completion (SmoothScalar g)) from
      UniformSpace.Completion.coe_toComplL]
  exact UniformSpace.Completion.isUniformInducing_coe (SmoothScalar g)

noncomputable def smoothMulH1Compl
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) :
    H1Compl g →L[ℝ] H1Compl g :=
  ContinuousLinearMap.extend (smoothMulH1ComplOnSmooth (I := I) (M := M) g φ)
    (UniformSpace.Completion.toComplL :
      SmoothScalar g →L[ℝ] H1Compl g)

omit [NeZero (Module.finrank ℝ E)] in
theorem smoothMulH1Compl_smoothToH1Compl
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    smoothMulH1Compl (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) =
      smoothToH1Compl (I := I) (M := M) g
        (DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ v) := by
  unfold smoothMulH1Compl
  exact ContinuousLinearMap.extend_eq
    (smoothMulH1ComplOnSmooth (I := I) (M := M) g φ)
    (e := UniformSpace.Completion.toComplL)
    (denseRange_toComplL_smoothScalar (I := I) (M := M) g)
    (isUniformInducing_toComplL_smoothScalar (I := I) (M := M) g) v

omit [NeZero (Module.finrank ℝ E)] in
private lemma H1ComplToLp_smoothMulH1Compl_eq_smoothMulLp_H1ComplToLp_on_smooth
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    H1ComplToLp (I := I) (M := M) g
        (smoothMulH1Compl (I := I) (M := M) g φ
          (smoothToH1Compl (I := I) (M := M) g v)) =
      smoothMulLp (I := I) (M := M) g φ
        (H1ComplToLp (I := I) (M := M) g
          (smoothToH1Compl (I := I) (M := M) g v)) := by
  rw [smoothMulH1Compl_smoothToH1Compl, H1ComplToLp_smoothToH1Compl,
    H1ComplToLp_smoothToH1Compl]
  apply MeasureTheory.Lp.ext
  have h_lhs_aeEq : (smoothToLp (I := I) (M := M) g
          (DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ v) :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      fun x : M => (φ : M → ℝ) x * v.toFun x := by
    have h := MemLp.coeFn_toLp
      (DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ v).memLp_two
    refine h.trans ?_
    refine Filter.Eventually.of_forall ?_
    intro x; rfl
  have h_smoothToLp_v_aeEq : (smoothToLp (I := I) (M := M) g v :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g] v.toFun :=
    MemLp.coeFn_toLp v.memLp_two
  have h_rhs_aeEq := smoothMulLp_apply_coeFn (I := I) (M := M) g φ
    (smoothToLp (I := I) (M := M) g v)
  refine h_lhs_aeEq.trans ?_
  refine EventuallyEq.symm ?_
  filter_upwards [h_rhs_aeEq, h_smoothToLp_v_aeEq] with x h_rhs h_v
  rw [h_rhs, h_v]

omit [NeZero (Module.finrank ℝ E)] in
theorem H1ComplToLp_smoothMulH1Compl_eq_smoothMulLp
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) :
    (H1ComplToLp (I := I) (M := M) g).comp
        (smoothMulH1Compl (I := I) (M := M) g φ) =
      (smoothMulLp (I := I) (M := M) g φ).comp
        (H1ComplToLp (I := I) (M := M) g) := by
  have h_dense := denseRange_toComplL_smoothScalar (I := I) (M := M) g
  apply ContinuousLinearMap.ext
  intro u
  refine h_dense.induction_on (p := fun u => _ = _) u ?_ ?_
  · refine isClosed_eq ?_ ?_
    · exact ((H1ComplToLp (I := I) (M := M) g).comp
        (smoothMulH1Compl (I := I) (M := M) g φ)).continuous
    · exact ((smoothMulLp (I := I) (M := M) g φ).comp
        (H1ComplToLp (I := I) (M := M) g)).continuous
  · intro v
    show ((H1ComplToLp (I := I) (M := M) g).comp
        (smoothMulH1Compl (I := I) (M := M) g φ))
          (UniformSpace.Completion.toComplL v) =
      ((smoothMulLp (I := I) (M := M) g φ).comp
        (H1ComplToLp (I := I) (M := M) g))
          (UniformSpace.Completion.toComplL v)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    exact H1ComplToLp_smoothMulH1Compl_eq_smoothMulLp_H1ComplToLp_on_smooth
      (I := I) (M := M) g φ v

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem H1ComplToLp_smoothMulH1Compl
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (u : H1Compl g) :
    H1ComplToLp (I := I) (M := M) g (smoothMulH1Compl (I := I) (M := M) g φ u) =
      smoothMulLp (I := I) (M := M) g φ
        (H1ComplToLp (I := I) (M := M) g u) := by
  have h := H1ComplToLp_smoothMulH1Compl_eq_smoothMulLp
    (I := I) (M := M) g φ
  exact congrArg (fun f => f u) h

noncomputable def smoothLaplacianBundle
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) :
    C^∞⟮I, M; ℝ⟯ :=
  ⟨ΔG (I := I) g φ,
    Δ_g_contMDiff (I := I) g φ⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
@[simp] lemma smoothLaplacianBundle_apply
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (x : M) :
    (smoothLaplacianBundle (I := I) (M := M) g φ : M → ℝ) x =
      ΔG (I := I) g φ x := rfl

noncomputable def leibnizCompensatedSourceResidualCLMOfSmoothFactor
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) :
    H1Compl (I := I) (M := M) g →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  -((2 : ℝ) • gradInnerCLM (I := I) (M := M) g φ) -
    (smoothMulLp (I := I) (M := M) g
      (smoothLaplacianBundle (I := I) (M := M) g φ)).comp
      (H1ComplToLp (I := I) (M := M) g)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma leibnizCompensatedSourceResidualCLMOfSmoothFactor_apply
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (u_h : H1Compl g) :
    leibnizCompensatedSourceResidualCLMOfSmoothFactor (I := I) (M := M) g φ u_h =
      -((2 : ℝ) • gradInnerCLM (I := I) (M := M) g φ u_h) -
        smoothMulLp (I := I) (M := M) g
          (smoothLaplacianBundle (I := I) (M := M) g φ)
          (H1ComplToLp (I := I) (M := M) g u_h) := by
  unfold leibnizCompensatedSourceResidualCLMOfSmoothFactor
  rfl

noncomputable def leibnizCompensatedSourceOfSmoothFactor
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (u_h : H1Compl g) (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  smoothMulLp (I := I) (M := M) g φ
      (H1ComplToLp (I := I) (M := M) g u_h -
        laplacianOp (I := I) (M := M) g ⟨u_h, hu_h⟩) +
    leibnizCompensatedSourceResidualCLMOfSmoothFactor (I := I) (M := M) g φ u_h

private noncomputable def smoothMulH1ComplInnerCLM
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (vT : SmoothScalar g) :
    H1Compl g →L[ℝ] ℝ :=
  ((innerSL ℝ : H1Compl g →L[ℝ] H1Compl g →L[ℝ] ℝ).flip
    (smoothToH1Compl (I := I) (M := M) g vT)).comp
    (smoothMulH1Compl (I := I) (M := M) g φ)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] private lemma smoothMulH1ComplInnerCLM_apply
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (vT : SmoothScalar g)
    (u_h : H1Compl g) :
    smoothMulH1ComplInnerCLM (I := I) (M := M) g φ vT u_h =
      ⟪smoothMulH1Compl (I := I) (M := M) g φ u_h,
        smoothToH1Compl (I := I) (M := M) g vT⟫_ℝ := by
  unfold smoothMulH1ComplInnerCLM
  rfl

private noncomputable def innerSmoothMulH1ComplCLM
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (vT : SmoothScalar g) :
    H1Compl g →L[ℝ] ℝ :=
  (innerSL ℝ : H1Compl g →L[ℝ] H1Compl g →L[ℝ] ℝ).flip
    (smoothMulH1Compl (I := I) (M := M) g φ
      (smoothToH1Compl (I := I) (M := M) g vT))

omit [NeZero (Module.finrank ℝ E)] in
@[simp] private lemma innerSmoothMulH1ComplCLM_apply
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (vT : SmoothScalar g)
    (u_h : H1Compl g) :
    innerSmoothMulH1ComplCLM (I := I) (M := M) g φ vT u_h =
      ⟪u_h, smoothMulH1Compl (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g vT)⟫_ℝ := rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma smoothMulH1ComplInner_smoothToH1Compl_smooth
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (uT vT : SmoothScalar g) :
    ⟪smoothMulH1Compl (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g uT),
      smoothToH1Compl (I := I) (M := M) g vT⟫_ℝ =
    @inner ℝ (SmoothScalar g) _
      (DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ uT) vT := by
  rw [smoothMulH1Compl_smoothToH1Compl]
  rw [smoothToH1Compl_apply, smoothToH1Compl_apply]
  exact UniformSpace.Completion.inner_coe _ _

omit [NeZero (Module.finrank ℝ E)] in
private lemma smoothMulH1ComplInner_smoothToH1Compl_smooth_eq_integral
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (uT vT : SmoothScalar g) :
    ⟪smoothMulH1Compl (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g uT),
      smoothToH1Compl (I := I) (M := M) g vT⟫_ℝ =
    ∫ x, ((DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ uT).toFun x -
        ΔG (I := I) g ⟨(DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ uT).toFun,
          (DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ uT).smooth⟩ x) *
        vT.toFun x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  rw [smoothMulH1ComplInner_smoothToH1Compl_smooth]
  change smoothScalarH1Inner (I := I) (M := M)
    (DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ uT) vT = _
  exact smoothScalarH1Inner_eq_integral_oneSubLap_mul
    (DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ uT) vT

omit [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] in
private lemma smoothScalarMulFun_oneSubLapClassical_pointwise_leibniz
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (uT : SmoothScalar g)
    (x : M) :
    (DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ uT).oneSubLapClassical.toFun x =
      (φ : M → ℝ) x * uT.oneSubLapClassical.toFun x -
        2 * g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
          (gradFun (I := I) g uT.toFun x) -
        uT.toFun x * ΔG (I := I) g φ x := by
  rw [SmoothScalar.oneSubLapClassical_toFun]
  have h_leibniz : ΔG (I := I) g ⟨(DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ uT).toFun,
    (DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ uT).smooth⟩ x =
    (φ : M → ℝ) x * ΔG (I := I) g ⟨uT.toFun, uT.smooth⟩ x +
      2 * g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
        (gradFun (I := I) g uT.toFun x) +
      uT.toFun x * ΔG (I := I) g φ x := by
    change ΔG (I := I) g ⟨_, φ.contMDiff.mul uT.smooth⟩ x = _
    exact Δ_g_smul_eq (I := I) (M := M) g φ.contMDiff uT.smooth x
  change (DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ uT).toFun x -
      ΔG (I := I) g ⟨(DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ uT).toFun,
        (DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ uT).smooth⟩ x =
    (φ : M → ℝ) x * uT.oneSubLapClassical.toFun x -
      2 * g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
        (gradFun (I := I) g uT.toFun x) -
      uT.toFun x * ΔG (I := I) g φ x
  rw [h_leibniz, smoothScalarMulFun_toFun,
    SmoothScalar.oneSubLapClassical_toFun]
  change ((fun y : M => (φ : M → ℝ) y * uT.toFun y) x) -
      ((φ : M → ℝ) x * ΔG (I := I) g ⟨uT.toFun, uT.smooth⟩ x +
        2 * g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
          (gradFun (I := I) g uT.toFun x) +
        uT.toFun x * ΔG (I := I) g φ x) =
    (φ : M → ℝ) x * (uT.toFun x - ΔG (I := I) g ⟨uT.toFun, uT.smooth⟩ x) -
      2 * g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
        (gradFun (I := I) g uT.toFun x) -
      uT.toFun x * ΔG (I := I) g φ x
  ring

omit [NeZero (Module.finrank ℝ E)] in
private theorem leibnizCompensatedSourceOfSmoothFactor_smoothToH1Compl
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (uT : SmoothScalar g) :
    leibnizCompensatedSourceOfSmoothFactor (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g uT)
        (smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) uT) =
      smoothToLp (I := I) (M := M) g
        (DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ uT).oneSubLapClassical := by
  unfold leibnizCompensatedSourceOfSmoothFactor
  apply MeasureTheory.Lp.ext
  have h_oneSubLap_arg :
      H1ComplToLp (I := I) (M := M) g
          (smoothToH1Compl (I := I) (M := M) g uT) -
        laplacianOp (I := I) (M := M) g
          ⟨smoothToH1Compl (I := I) (M := M) g uT,
            smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) uT⟩ =
        smoothToLp (I := I) (M := M) g uT.oneSubLapClassical := by
    rw [H1ComplToLp_smoothToH1Compl, laplacianOp_smoothToH1Compl]
    abel
  rw [h_oneSubLap_arg]
  rw [leibnizCompensatedSourceResidualCLMOfSmoothFactor_apply, H1ComplToLp_smoothToH1Compl,
    gradInnerCLM_smoothToH1Compl]
  have h_lhs_aeEq : ((smoothMulLp (I := I) (M := M) g φ
        (smoothToLp (I := I) (M := M) g uT.oneSubLapClassical) +
      (-((2 : ℝ) • gradInnerSmooth (I := I) (M := M) g φ uT) -
        smoothMulLp (I := I) (M := M) g
          (smoothLaplacianBundle (I := I) (M := M) g φ)
          (smoothToLp (I := I) (M := M) g uT))) :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      fun x : M => (φ : M → ℝ) x * uT.oneSubLapClassical.toFun x -
        2 * g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
          (gradFun (I := I) g uT.toFun x) -
        uT.toFun x * ΔG (I := I) g φ x := by
    have h_smul_neg := MeasureTheory.Lp.coeFn_add
      (smoothMulLp (I := I) (M := M) g φ
        (smoothToLp (I := I) (M := M) g uT.oneSubLapClassical))
      (-((2 : ℝ) • gradInnerSmooth (I := I) (M := M) g φ uT) -
        smoothMulLp (I := I) (M := M) g
          (smoothLaplacianBundle (I := I) (M := M) g φ)
          (smoothToLp (I := I) (M := M) g uT))
    have h_sub := MeasureTheory.Lp.coeFn_sub
      (-((2 : ℝ) • gradInnerSmooth (I := I) (M := M) g φ uT))
      (smoothMulLp (I := I) (M := M) g
        (smoothLaplacianBundle (I := I) (M := M) g φ)
        (smoothToLp (I := I) (M := M) g uT))
    have h_neg := MeasureTheory.Lp.coeFn_neg
      ((2 : ℝ) • gradInnerSmooth (I := I) (M := M) g φ uT)
    have h_smul_two := MeasureTheory.Lp.coeFn_smul (2 : ℝ)
      (gradInnerSmooth (I := I) (M := M) g φ uT)
    have h_phi_uT_oneSubLap := smoothMulLp_apply_coeFn (I := I) (M := M) g φ
      (smoothToLp (I := I) (M := M) g uT.oneSubLapClassical)
    have h_uT_oneSubLap_coe : (smoothToLp (I := I) (M := M) g
          uT.oneSubLapClassical :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =ᵐ[
          riemannianVolumeMeasure (I := I) (M := M) g]
        uT.oneSubLapClassical.toFun :=
      MemLp.coeFn_toLp uT.oneSubLapClassical.memLp_two
    have h_gradInnerSmooth := gradInnerSmooth_coeFn (I := I) (M := M) g φ uT
    have h_Δφ_uT := smoothMulLp_apply_coeFn (I := I) (M := M) g
      (smoothLaplacianBundle (I := I) (M := M) g φ)
      (smoothToLp (I := I) (M := M) g uT)
    have h_uT_coe : (smoothToLp (I := I) (M := M) g uT :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =ᵐ[
          riemannianVolumeMeasure (I := I) (M := M) g] uT.toFun :=
      MemLp.coeFn_toLp uT.memLp_two
    filter_upwards [h_smul_neg, h_sub, h_neg, h_smul_two,
      h_phi_uT_oneSubLap, h_uT_oneSubLap_coe, h_gradInnerSmooth,
      h_Δφ_uT, h_uT_coe] with x h_smul_neg h_sub h_neg h_smul_two
      h_phi_uT_oneSubLap h_uT_oneSubLap_coe h_gradInnerSmooth h_Δφ_uT h_uT_coe
    rw [h_smul_neg, Pi.add_apply, h_sub, Pi.sub_apply, h_neg,
      Pi.neg_apply, h_smul_two, Pi.smul_apply, smul_eq_mul]
    rw [h_phi_uT_oneSubLap, h_uT_oneSubLap_coe,
      h_gradInnerSmooth, h_Δφ_uT, h_uT_coe]
    change (φ : M → ℝ) x * uT.oneSubLapClassical.toFun x +
        (-(2 * g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
              (gradFun (I := I) g uT.toFun x)) -
          (smoothLaplacianBundle (I := I) (M := M) g φ : M → ℝ) x *
            uT.toFun x) =
      (φ : M → ℝ) x * uT.oneSubLapClassical.toFun x -
        2 * g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
          (gradFun (I := I) g uT.toFun x) -
        uT.toFun x * ΔG (I := I) g φ x
    rw [smoothLaplacianBundle_apply]
    ring
  have h_rhs_aeEq : (smoothToLp (I := I) (M := M) g
          (DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ uT).oneSubLapClassical :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =ᵐ[
          riemannianVolumeMeasure (I := I) (M := M) g]
        (DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ uT).oneSubLapClassical.toFun :=
    MemLp.coeFn_toLp
      (DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ uT).oneSubLapClassical.memLp_two
  refine h_lhs_aeEq.trans ?_
  refine EventuallyEq.symm ?_
  refine h_rhs_aeEq.trans ?_
  refine Filter.Eventually.of_forall ?_
  intro x
  exact smoothScalarMulFun_oneSubLapClassical_pointwise_leibniz
    (I := I) (M := M) g φ uT x

omit [NeZero (Module.finrank ℝ E)] in
private theorem smoothMulH1Compl_smoothToH1Compl_eq_resolvent_leibnizCompensatedSourceOfSmoothFactor
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (uT : SmoothScalar g) :
    smoothMulH1Compl (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g uT) =
      Laplacian.resolvent (I := I) (M := M) g
        (leibnizCompensatedSourceOfSmoothFactor (I := I) (M := M) g φ
          (smoothToH1Compl (I := I) (M := M) g uT)
          (smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) uT)) := by
  rw [smoothMulH1Compl_smoothToH1Compl, leibnizCompensatedSourceOfSmoothFactor_smoothToH1Compl]
  exact (smoothToH1Compl_eq_resolvent_oneSubLap (I := I) (M := M)
    (DifferentialGeometry.Analysis.Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g φ uT))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma smoothMulLp_inner_left_eq_inner_right
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (f h : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    ⟪smoothMulLp (I := I) (M := M) g φ f, h⟫_ℝ =
      ⟪f, smoothMulLp (I := I) (M := M) g φ h⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def (𝕜 := ℝ),
      MeasureTheory.L2.inner_def (𝕜 := ℝ)]
  refine MeasureTheory.integral_congr_ae ?_
  have h_lhs := smoothMulLp_apply_coeFn (I := I) (M := M) g φ f
  have h_rhs := smoothMulLp_apply_coeFn (I := I) (M := M) g φ h
  filter_upwards [h_lhs, h_rhs] with y h_l h_r
  rw [show @inner ℝ _ _
      (((smoothMulLp (I := I) (M := M) g φ f :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) y)
      ((h : M → ℝ) y) =
      ((h : M → ℝ) y) *
      (((smoothMulLp (I := I) (M := M) g φ f :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) y) from rfl]
  rw [show @inner ℝ _ _ ((f : M → ℝ) y)
      (((smoothMulLp (I := I) (M := M) g φ h :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) y) =
      (((smoothMulLp (I := I) (M := M) g φ h :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) y) *
      ((f : M → ℝ) y) from rfl]
  rw [h_l, h_r]; ring

private noncomputable def rewrittenRHSCLM
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (vT : SmoothScalar g) :
    H1Compl g →L[ℝ] ℝ :=
  innerSmoothMulH1ComplCLM (I := I) (M := M) g φ vT +
    ((innerSL ℝ : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) →L[ℝ]
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) →L[ℝ] ℝ)
      (smoothToLp (I := I) (M := M) g vT)).comp
      (leibnizCompensatedSourceResidualCLMOfSmoothFactor (I := I) (M := M) g φ)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] private lemma rewrittenRHSCLM_apply
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (vT : SmoothScalar g)
    (u_h : H1Compl g) :
    rewrittenRHSCLM (I := I) (M := M) g φ vT u_h =
      ⟪u_h, smoothMulH1Compl (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g vT)⟫_ℝ +
      ⟪smoothToLp (I := I) (M := M) g vT,
        leibnizCompensatedSourceResidualCLMOfSmoothFactor (I := I) (M := M) g φ u_h⟫_ℝ := by
  unfold rewrittenRHSCLM
  rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma smoothMulH1ComplInner_eq_rewrittenRHS_smoothToH1Compl
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (uT vT : SmoothScalar g) :
    ⟪smoothMulH1Compl (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g uT),
      smoothToH1Compl (I := I) (M := M) g vT⟫_ℝ =
    rewrittenRHSCLM (I := I) (M := M) g φ vT
      (smoothToH1Compl (I := I) (M := M) g uT) := by
  rw [rewrittenRHSCLM_apply]
  rw [smoothMulH1Compl_smoothToH1Compl_eq_resolvent_leibnizCompensatedSourceOfSmoothFactor
    (I := I) (M := M) g φ uT]
  rw [resolvent_inner_eq_lpFunctional]
  rw [H1ComplToLp_smoothToH1Compl]
  unfold leibnizCompensatedSourceOfSmoothFactor
  rw [inner_add_right]
  have h_oneSubLap_arg :
      H1ComplToLp (I := I) (M := M) g
          (smoothToH1Compl (I := I) (M := M) g uT) -
        laplacianOp (I := I) (M := M) g
          ⟨smoothToH1Compl (I := I) (M := M) g uT,
            smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) uT⟩ =
        smoothToLp (I := I) (M := M) g uT.oneSubLapClassical := by
    rw [H1ComplToLp_smoothToH1Compl, laplacianOp_smoothToH1Compl]
    abel
  rw [h_oneSubLap_arg]
  rw [← smoothMulLp_inner_left_eq_inner_right
    (I := I) (M := M) g φ (smoothToLp (I := I) (M := M) g vT)
    (smoothToLp (I := I) (M := M) g uT.oneSubLapClassical)]
  have h_lpCompat : smoothMulLp (I := I) (M := M) g φ
      (smoothToLp (I := I) (M := M) g vT) =
    H1ComplToLp (I := I) (M := M) g
      (smoothMulH1Compl (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g vT)) := by
    rw [H1ComplToLp_smoothMulH1Compl, H1ComplToLp_smoothToH1Compl]
  have h_oneSubLap_smooth :
      smoothToLp (I := I) (M := M) g uT.oneSubLapClassical =
        laplacianDomain.preimage (I := I) (M := M) g
          ⟨smoothToH1Compl (I := I) (M := M) g uT,
            smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) uT⟩ := by
    apply (resolvent_injective (I := I) (M := M) g)
    rw [resolvent_laplacianDomain_preimage_eq]
    exact (smoothToH1Compl_eq_resolvent_oneSubLap (I := I) (M := M) uT).symm
  have h_var_id :
    ⟪H1ComplToLp (I := I) (M := M) g
      (smoothMulH1Compl (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g vT)),
      laplacianDomain.preimage (I := I) (M := M) g
        ⟨smoothToH1Compl (I := I) (M := M) g uT,
          smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) uT⟩⟫_ℝ =
    ⟪smoothToH1Compl (I := I) (M := M) g uT,
      smoothMulH1Compl (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g vT)⟫_ℝ := by
    have h_resolvent :
        Laplacian.resolvent (I := I) (M := M) g
          (laplacianDomain.preimage (I := I) (M := M) g
            ⟨smoothToH1Compl (I := I) (M := M) g uT,
              smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) uT⟩) =
        smoothToH1Compl (I := I) (M := M) g uT :=
      resolvent_laplacianDomain_preimage_eq (I := I) (M := M) g _
    rw [show ⟪H1ComplToLp (I := I) (M := M) g
          (smoothMulH1Compl (I := I) (M := M) g φ
            (smoothToH1Compl (I := I) (M := M) g vT)),
          laplacianDomain.preimage (I := I) (M := M) g
            ⟨smoothToH1Compl (I := I) (M := M) g uT,
              smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) uT⟩⟫_ℝ =
        ⟪Laplacian.resolvent (I := I) (M := M) g
          (laplacianDomain.preimage (I := I) (M := M) g
            ⟨smoothToH1Compl (I := I) (M := M) g uT,
              smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) uT⟩),
          smoothMulH1Compl (I := I) (M := M) g φ
            (smoothToH1Compl (I := I) (M := M) g vT)⟫_ℝ from
      (resolvent_inner_eq_lpFunctional (I := I) (M := M) g _ _).symm]
    rw [h_resolvent]
  congr 1
  rw [h_lpCompat, h_oneSubLap_smooth]
  exact h_var_id

omit [NeZero (Module.finrank ℝ E)] in
private theorem smoothMulH1ComplInner_eq_rewrittenRHS
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (vT : SmoothScalar g)
    (u_h : H1Compl g) :
    ⟪smoothMulH1Compl (I := I) (M := M) g φ u_h,
      smoothToH1Compl (I := I) (M := M) g vT⟫_ℝ =
    rewrittenRHSCLM (I := I) (M := M) g φ vT u_h := by
  have h_dense := denseRange_toComplL_smoothScalar (I := I) (M := M) g
  have h_lhs_eq : ⟪smoothMulH1Compl (I := I) (M := M) g φ u_h,
      smoothToH1Compl (I := I) (M := M) g vT⟫_ℝ =
    smoothMulH1ComplInnerCLM (I := I) (M := M) g φ vT u_h :=
    (smoothMulH1ComplInnerCLM_apply (I := I) (M := M) g φ vT u_h).symm
  rw [h_lhs_eq]
  refine h_dense.induction_on (p := fun u =>
      smoothMulH1ComplInnerCLM (I := I) (M := M) g φ vT u =
        rewrittenRHSCLM (I := I) (M := M) g φ vT u) u_h ?_ ?_
  · refine isClosed_eq ?_ ?_
    · exact (smoothMulH1ComplInnerCLM (I := I) (M := M) g φ vT).continuous
    · exact (rewrittenRHSCLM (I := I) (M := M) g φ vT).continuous
  · intro uT
    show smoothMulH1ComplInnerCLM (I := I) (M := M) g φ vT
        (UniformSpace.Completion.toComplL uT) =
      rewrittenRHSCLM (I := I) (M := M) g φ vT
        (UniformSpace.Completion.toComplL uT)
    rw [smoothMulH1ComplInnerCLM_apply]
    exact smoothMulH1ComplInner_eq_rewrittenRHS_smoothToH1Compl
      (I := I) (M := M) g φ uT vT

omit [NeZero (Module.finrank ℝ E)] in
private lemma rewrittenRHS_eq_original_RHS_on_laplacianDomain
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (vT : SmoothScalar g)
    {u_h : H1Compl g} (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    rewrittenRHSCLM (I := I) (M := M) g φ vT u_h =
    ⟪H1ComplToLp (I := I) (M := M) g
        (smoothToH1Compl (I := I) (M := M) g vT),
      leibnizCompensatedSourceOfSmoothFactor (I := I) (M := M) g φ u_h hu_h⟫_ℝ := by
  rw [rewrittenRHSCLM_apply]
  rw [H1ComplToLp_smoothToH1Compl]
  unfold leibnizCompensatedSourceOfSmoothFactor
  rw [inner_add_right]
  congr 1
  have h_preimage_eq :
      H1ComplToLp (I := I) (M := M) g u_h -
        laplacianOp (I := I) (M := M) g ⟨u_h, hu_h⟩ =
        laplacianDomain.preimage (I := I) (M := M) g ⟨u_h, hu_h⟩ := by
    rw [laplacianOp_apply]; abel
  rw [h_preimage_eq]
  rw [← smoothMulLp_inner_left_eq_inner_right
    (I := I) (M := M) g φ (smoothToLp (I := I) (M := M) g vT)
    (laplacianDomain.preimage (I := I) (M := M) g ⟨u_h, hu_h⟩)]
  have h_lpCompat : smoothMulLp (I := I) (M := M) g φ
      (smoothToLp (I := I) (M := M) g vT) =
    H1ComplToLp (I := I) (M := M) g
      (smoothMulH1Compl (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g vT)) := by
    rw [H1ComplToLp_smoothMulH1Compl, H1ComplToLp_smoothToH1Compl]
  rw [h_lpCompat]
  have h_resolvent_eq :
      Laplacian.resolvent (I := I) (M := M) g
        (laplacianDomain.preimage (I := I) (M := M) g ⟨u_h, hu_h⟩) = u_h :=
    resolvent_laplacianDomain_preimage_eq (I := I) (M := M) g ⟨u_h, hu_h⟩
  rw [show
    ⟪H1ComplToLp (I := I) (M := M) g
      (smoothMulH1Compl (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g vT)),
      laplacianDomain.preimage (I := I) (M := M) g ⟨u_h, hu_h⟩⟫_ℝ =
    ⟪Laplacian.resolvent (I := I) (M := M) g
      (laplacianDomain.preimage (I := I) (M := M) g ⟨u_h, hu_h⟩),
      smoothMulH1Compl (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g vT)⟫_ℝ from
    (resolvent_inner_eq_lpFunctional (I := I) (M := M) g _ _).symm]
  rw [h_resolvent_eq]

omit [NeZero (Module.finrank ℝ E)] in
private theorem smoothMulH1ComplInner_eq_lpFunctional_smoothToH1Compl
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (vT : SmoothScalar g)
    {u_h : H1Compl g} (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    ⟪smoothMulH1Compl (I := I) (M := M) g φ u_h,
      smoothToH1Compl (I := I) (M := M) g vT⟫_ℝ =
    ⟪H1ComplToLp (I := I) (M := M) g
        (smoothToH1Compl (I := I) (M := M) g vT),
      leibnizCompensatedSourceOfSmoothFactor (I := I) (M := M) g φ u_h hu_h⟫_ℝ := by
  rw [smoothMulH1ComplInner_eq_rewrittenRHS (I := I) (M := M) g φ vT u_h]
  exact rewrittenRHS_eq_original_RHS_on_laplacianDomain
    (I := I) (M := M) g φ vT hu_h

omit [NeZero (Module.finrank ℝ E)] in
private lemma continuous_innerSL_right
    (_g : SmoothRiemannianMetric I M) (x : H1Compl _g) :
    Continuous (fun w : H1Compl _g => ⟪w, x⟫_ℝ) := by
  exact ((innerSL ℝ : H1Compl _g →L[ℝ] H1Compl _g →L[ℝ] ℝ).flip x).continuous

omit [NeZero (Module.finrank ℝ E)] in
theorem smoothMulH1Compl_eq_resolvent_leibnizCompensatedSourceOfSmoothFactor
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl g} (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    smoothMulH1Compl (I := I) (M := M) g φ u_h =
      Laplacian.resolvent (I := I) (M := M) g
        (leibnizCompensatedSourceOfSmoothFactor (I := I) (M := M) g φ u_h hu_h) := by
  have h_dense := denseRange_smoothToH1Compl (I := I) (M := M) g
  refine ext_inner_left ℝ ?_
  intro w
  refine h_dense.induction_on (p := fun w =>
      ⟪w, smoothMulH1Compl (I := I) (M := M) g φ u_h⟫_ℝ =
        ⟪w, Laplacian.resolvent (I := I) (M := M) g
          (leibnizCompensatedSourceOfSmoothFactor (I := I) (M := M) g φ u_h hu_h)⟫_ℝ) w ?_ ?_
  · refine isClosed_eq ?_ ?_
    · exact (continuous_innerSL_right (I := I) (M := M) g
        (smoothMulH1Compl (I := I) (M := M) g φ u_h))
    · exact (continuous_innerSL_right (I := I) (M := M) g
        (Laplacian.resolvent (I := I) (M := M) g
          (leibnizCompensatedSourceOfSmoothFactor (I := I) (M := M) g φ u_h hu_h)))
  · intro vT
    rw [real_inner_comm (smoothMulH1Compl (I := I) (M := M) g φ u_h)
      (smoothToH1Compl (I := I) (M := M) g vT)]
    rw [real_inner_comm
      (Laplacian.resolvent (I := I) (M := M) g
        (leibnizCompensatedSourceOfSmoothFactor (I := I) (M := M) g φ u_h hu_h))
      (smoothToH1Compl (I := I) (M := M) g vT)]
    rw [smoothMulH1ComplInner_eq_lpFunctional_smoothToH1Compl
      (I := I) (M := M) g φ vT hu_h]
    rw [resolvent_inner_eq_lpFunctional]

omit [NeZero (Module.finrank ℝ E)] in
theorem smoothMulH1Compl_mem_laplacianDomain
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl g} (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    smoothMulH1Compl (I := I) (M := M) g φ u_h ∈
      laplacianDomain (I := I) (M := M) g := by
  rw [laplacianDomain_mem_iff]
  exact ⟨leibnizCompensatedSourceOfSmoothFactor (I := I) (M := M) g φ u_h hu_h,
    smoothMulH1Compl_eq_resolvent_leibnizCompensatedSourceOfSmoothFactor (I := I) (M := M) g φ hu_h⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem laplacianDomain_preimage_smoothMulH1Compl
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl g} (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    laplacianDomain.preimage (I := I) (M := M) g
        ⟨smoothMulH1Compl (I := I) (M := M) g φ u_h,
          smoothMulH1Compl_mem_laplacianDomain (I := I) (M := M) g φ hu_h⟩ =
      leibnizCompensatedSourceOfSmoothFactor (I := I) (M := M) g φ u_h hu_h := by
  apply resolvent_injective (I := I) (M := M) g
  rw [resolvent_laplacianDomain_preimage_eq]
  exact smoothMulH1Compl_eq_resolvent_leibnizCompensatedSourceOfSmoothFactor
    (I := I) (M := M) g φ hu_h

end LaplacianDomainSmoothMul
end Laplacian
end Analysis
end DifferentialGeometry

end

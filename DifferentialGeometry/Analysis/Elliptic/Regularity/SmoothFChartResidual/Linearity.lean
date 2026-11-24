module

public import DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.BilinearH1ComplResidual
public import DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Chart.VariationalData
public import DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Multiplication.H1Completion
public import DifferentialGeometry.Analysis.Sobolev.Intrinsic.WeakGradientUnique
public import DifferentialGeometry.Analysis.Sobolev.Intrinsic.WeakProduct

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

section
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainSmoothMul
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainChartData
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Sobolev.Chart

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

namespace GradInnerCLMLeibniz

noncomputable def gradRhoSqSmooth
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯) :
    C^∞⟮I, M; ℝ⟯ :=
  ⟨normGradSqFun (I := I) g (ρα : M → ℝ),
    normGradSqFun_contMDiff (I := I) g ρα.contMDiff⟩

omit [T2Space M] [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma gradRhoSqSmooth_apply
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯) (x : M) :
    (gradRhoSqSmooth (I := I) (M := M) g ρα : M → ℝ) x =
      g.inner x (gradFun (I := I) g ρα x) (gradFun (I := I) g ρα x) := rfl

omit [T2Space M] [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma gradInner_leibniz_pointwise
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯)
    (v : SmoothScalar g) (x : M) :
    (ρα : M → ℝ) x *
        g.inner x (gradFun (I := I) g ρα x)
          (gradFun (I := I) g v.toFun x) =
      g.inner x (gradFun (I := I) g ρα x)
          (gradFun (I := I) g
            (Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g ρα v).toFun x) -
        (gradRhoSqSmooth (I := I) (M := M) g ρα : M → ℝ) x * v.toFun x := by
  classical
  have h_grad := DifferentialGeometry.Analysis.Sobolev.H1.gradFun_smoothMulH1Fun (I := I) (M := M) g ρα v x
  rw [h_grad]
  rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
    ContinuousLinearMap.map_smul]
  simp only [smul_eq_mul, gradRhoSqSmooth_apply]
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem gradInner_leibniz_smooth_Lp
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    smoothMulLp (I := I) (M := M) g ρα
        (gradInnerSmooth (I := I) (M := M) g ρα v) =
      gradInnerSmooth (I := I) (M := M) g ρα
          (Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g ρα v) -
        smoothMulLp (I := I) (M := M) g
          (gradRhoSqSmooth (I := I) (M := M) g ρα)
          (smoothToLp (I := I) (M := M) g v) := by
  classical
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  let Sφ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := gradG (I := I) g ρα
  let Sv : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    gradG (I := I) g ⟨v.toFun, v.smooth⟩
  let S1 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    Geometry.Connection.sectionSmul (I := I) (ρα : M → ℝ) ρα.contMDiff Sv +
      Geometry.Connection.sectionSmul (I := I) v.toFun v.smooth Sφ
  have hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρα : M → ℝ) := ρα.contMDiff
  have hφv : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M => (ρα : M → ℝ) x * v.toFun x) :=
    hφ.mul v.smooth
  let S2 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    gradG (I := I) g ⟨(fun x : M => (ρα : M → ℝ) x * v.toFun x), hφv⟩
  have hmem : ∀ S : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      MemLp (fun x : M => Real.sqrt (g.inner x (S x) (S x))) 1
        (riemannianVolumeMeasure (I := I) (M := M) g) := by
    intro S
    have hcont : Continuous (fun x : M => Real.sqrt (g.inner x (S x) (S x))) :=
      Real.continuous_sqrt.comp
        (TangentBundle.continuous_g_inner_of_smooth_sections (I := I) (M := M) g S S)
    exact hcont.memLp_of_hasCompactSupport (p := 1)
      (HasCompactSupport.of_compactSpace _)
  have hv_int : Integrable v.toFun (riemannianVolumeMeasure (I := I) (M := M) g) := by
    have hcont : Continuous v.toFun := v.smooth.continuous
    exact memLp_one_iff_integrable.mp
      (hcont.memLp_of_hasCompactSupport (p := 1)
        (HasCompactSupport.of_compactSpace _))
  have hgn_int : Integrable (fun x : M => Real.sqrt
      (g.inner x (gradFun (I := I) g v.toFun x) (gradFun (I := I) g v.toFun x)))
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    have hcont : Continuous (fun x : M => Real.sqrt
        (g.inner x (gradFun (I := I) g v.toFun x) (gradFun (I := I) g v.toFun x))) := by
      have h := TangentBundle.continuous_g_inner_of_smooth_sections (I := I) (M := M) g Sv Sv
      refine Real.continuous_sqrt.comp ?_
      convert h using 1
      ext x
      rfl
    exact memLp_one_iff_integrable.mp
      (hcont.memLp_of_hasCompactSupport (p := 1)
        (HasCompactSupport.of_compactSpace _))
  have hG1 : DifferentialGeometry.Analysis.Sobolev.IntrinsicLp.HasWeakRiemannianGradLp
      (I := I) (M := M) g (fun x : M => (ρα : M → ℝ) x * v.toFun x)
      (fun x : M => S1 x) :=
    (DifferentialGeometry.Analysis.Sobolev.Equivalence.hasWeakRiemannianGradLp_gradFun
      (I := I) (M := M) g v.smooth).smooth_mul hv_int hgn_int hφ
  have hG2 : DifferentialGeometry.Analysis.Sobolev.IntrinsicLp.HasWeakRiemannianGradLp
      (I := I) (M := M) g (fun x : M => (ρα : M → ℝ) x * v.toFun x)
      (fun x : M => S2 x) :=
    DifferentialGeometry.Analysis.Sobolev.Equivalence.hasWeakRiemannianGradLp_gradFun
      (I := I) (M := M) g hφv
  have hae : (fun x : M => S1 x) =ᵐ[riemannianVolumeMeasure (I := I) (M := M) g]
      (fun x : M => S2 x) :=
    hG1.ae_eq hG2 (hmem S1) (hmem S2)
  apply MeasureTheory.Lp.ext
  have h_lhs_aeEq : (smoothMulLp (I := I) (M := M) g ρα
        (gradInnerSmooth (I := I) (M := M) g ρα v) :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      fun x : M => (ρα : M → ℝ) x *
        g.inner x (gradFun (I := I) g ρα x)
          (gradFun (I := I) g v.toFun x) := by
    have h1 := smoothMulLp_apply_coeFn (I := I) (M := M) g ρα
      (gradInnerSmooth (I := I) (M := M) g ρα v)
    have h2 := gradInnerSmooth_coeFn (I := I) (M := M) g ρα v
    refine h1.trans ?_
    filter_upwards [h2] with x hx
    rw [hx]
  have h_rhs1_aeEq : (gradInnerSmooth (I := I) (M := M) g ρα
        (Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g ρα v) :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      fun x : M =>
        g.inner x (gradFun (I := I) g ρα x)
          (gradFun (I := I) g
            (Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g ρα v).toFun x) :=
    gradInnerSmooth_coeFn (I := I) (M := M) g ρα
      (Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g ρα v)
  have h_rhs2_aeEq : (smoothMulLp (I := I) (M := M) g
        (gradRhoSqSmooth (I := I) (M := M) g ρα)
        (smoothToLp (I := I) (M := M) g v) :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      fun x : M =>
        (gradRhoSqSmooth (I := I) (M := M) g ρα : M → ℝ) x * v.toFun x := by
    have h1 := smoothMulLp_apply_coeFn (I := I) (M := M) g
      (gradRhoSqSmooth (I := I) (M := M) g ρα)
      (smoothToLp (I := I) (M := M) g v)
    have h2 : ((smoothToLp (I := I) (M := M) g v :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) =ᵐ[
          riemannianVolumeMeasure (I := I) (M := M) g] v.toFun :=
      MeasureTheory.MemLp.coeFn_toLp v.memLp_two
    refine h1.trans ?_
    filter_upwards [h2] with x hx
    rw [hx]
  have h_diff_coe := MeasureTheory.Lp.coeFn_sub
    (gradInnerSmooth (I := I) (M := M) g ρα
      (Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g ρα v))
    (smoothMulLp (I := I) (M := M) g
      (gradRhoSqSmooth (I := I) (M := M) g ρα)
      (smoothToLp (I := I) (M := M) g v))
  refine h_lhs_aeEq.trans ?_
  refine EventuallyEq.symm ?_
  filter_upwards [h_diff_coe, h_rhs1_aeEq, h_rhs2_aeEq, hae]
    with x hx_diff hx_rhs1 hx_rhs2 hxGrad
  rw [hx_diff, Pi.sub_apply, hx_rhs1, hx_rhs2]
  have hx' : g.inner x (Sφ x) (S1 x) = g.inner x (Sφ x) (S2 x) := by
    rw [g.symm x (Sφ x) (S1 x), g.symm x (Sφ x) (S2 x)]
    rw [hxGrad]
  have hS1 : g.inner x (Sφ x) (S1 x) =
      (ρα : M → ℝ) x * g.inner x (gradFun (I := I) g ρα x)
        (gradFun (I := I) g v.toFun x) +
      v.toFun x * g.inner x (gradFun (I := I) g ρα x)
        (gradFun (I := I) g ρα x) := by
    change g.inner x (gradFun (I := I) g ρα x)
      ((ρα : M → ℝ) x • gradFun (I := I) g v.toFun x +
        v.toFun x • gradFun (I := I) g ρα x) = _
    rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
      ContinuousLinearMap.map_smul]
    simp only [smul_eq_mul]
  rw [hS1] at hx'
  change g.inner x (Sφ x) (S2 x) -
      g.inner x (Sφ x) (Sφ x) * v.toFun x =
    (ρα : M → ℝ) x * g.inner x (Sφ x) (gradFun (I := I) g v.toFun x)
  have hx'' : (ρα : M → ℝ) x * g.inner x (Sφ x)
        (gradFun (I := I) g v.toFun x) +
      v.toFun x * g.inner x (Sφ x) (Sφ x) = g.inner x (Sφ x) (S2 x) := hx'
  linarith

noncomputable def leibnizLhsCLM
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯) :
    H1Compl g →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  (smoothMulLp (I := I) (M := M) g ρα).comp
    (gradInnerCLM (I := I) (M := M) g ρα)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma leibnizLhsCLM_apply
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯) (u_h : H1Compl g) :
    leibnizLhsCLM (I := I) (M := M) g ρα u_h =
      smoothMulLp (I := I) (M := M) g ρα
        (gradInnerCLM (I := I) (M := M) g ρα u_h) := rfl

noncomputable def leibnizRhsCLM
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯) :
    H1Compl g →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  (gradInnerCLM (I := I) (M := M) g ρα).comp
    (smoothMulH1Compl (I := I) (M := M) g ρα) -
  (smoothMulLp (I := I) (M := M) g
    (gradRhoSqSmooth (I := I) (M := M) g ρα)).comp
    (H1ComplToLp (I := I) (M := M) g)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma leibnizRhsCLM_apply
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯) (u_h : H1Compl g) :
    leibnizRhsCLM (I := I) (M := M) g ρα u_h =
      gradInnerCLM (I := I) (M := M) g ρα
          (smoothMulH1Compl (I := I) (M := M) g ρα u_h) -
        smoothMulLp (I := I) (M := M) g
          (gradRhoSqSmooth (I := I) (M := M) g ρα)
          (H1ComplToLp (I := I) (M := M) g u_h) := by
  unfold leibnizRhsCLM
  rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma leibnizCLM_agree_on_smooth
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    leibnizLhsCLM (I := I) (M := M) g ρα
        (smoothToH1Compl (I := I) (M := M) g v) =
      leibnizRhsCLM (I := I) (M := M) g ρα
          (smoothToH1Compl (I := I) (M := M) g v) := by
  classical
  rw [leibnizLhsCLM_apply, leibnizRhsCLM_apply]
  rw [gradInnerCLM_smoothToH1Compl]
  rw [smoothMulH1Compl_smoothToH1Compl, gradInnerCLM_smoothToH1Compl,
    H1ComplToLp_smoothToH1Compl]
  exact gradInner_leibniz_smooth_Lp (I := I) (M := M) g ρα v

omit [NeZero (Module.finrank ℝ E)] in
theorem leibnizLhsCLM_eq_leibnizRhsCLM
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯) :
    leibnizLhsCLM (I := I) (M := M) g ρα =
      leibnizRhsCLM (I := I) (M := M) g ρα := by
  classical
  apply ContinuousLinearMap.ext
  intro u_h
  have h_eq_on_range :
      ∀ v : SmoothScalar g,
        (leibnizLhsCLM (I := I) (M := M) g ρα :
            H1Compl g → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
          (smoothToH1Compl (I := I) (M := M) g v) =
        (leibnizRhsCLM (I := I) (M := M) g ρα :
            H1Compl g → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
          (smoothToH1Compl (I := I) (M := M) g v) :=
    leibnizCLM_agree_on_smooth (I := I) (M := M) g ρα
  have h_eq_funs : (leibnizLhsCLM (I := I) (M := M) g ρα :
        H1Compl g → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =
      (leibnizRhsCLM (I := I) (M := M) g ρα :
        H1Compl g → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) := by
    apply DenseRange.equalizer (Sobolev.H1.denseRange_smoothToH1Compl
      (I := I) (M := M) g) (leibnizLhsCLM (I := I) (M := M) g ρα).continuous
      (leibnizRhsCLM (I := I) (M := M) g ρα).continuous
    funext v
    exact h_eq_on_range v
  exact congr_fun h_eq_funs u_h

omit [NeZero (Module.finrank ℝ E)] in
theorem gradInner_leibniz
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯) (u_h : H1Compl g) :
    smoothMulLp (I := I) (M := M) g ρα
        (gradInnerCLM (I := I) (M := M) g ρα u_h) =
      gradInnerCLM (I := I) (M := M) g ρα
          (smoothMulH1Compl (I := I) (M := M) g ρα u_h) -
        smoothMulLp (I := I) (M := M) g
          (gradRhoSqSmooth (I := I) (M := M) g ρα)
          (H1ComplToLp (I := I) (M := M) g u_h) := by
  have h := congr_fun (congrArg DFunLike.coe
    (leibnizLhsCLM_eq_leibnizRhsCLM (I := I) (M := M) g ρα)) u_h
  rw [leibnizLhsCLM_apply, leibnizRhsCLM_apply] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] in
lemma chartPushedRawLpFromLp_coeFn_sub
    (g : SmoothRiemannianMetric I M) (α : M)
    (F G : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    ((chartPushedRawLpFromLp (I := I) (M := M) g α (F - G) :
        Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) =ᵐ[
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      (fun y => ((chartPushedRawLpFromLp (I := I) (M := M) g α F :
        Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y -
        ((chartPushedRawLpFromLp (I := I) (M := M) g α G :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y) := by
  classical
  have h_FG_coeFn := chartPushedRawLpFromLp_coeFn (I := I) (M := M) g α (F - G)
  have h_F_coeFn := chartPushedRawLpFromLp_coeFn (I := I) (M := M) g α F
  have h_G_coeFn := chartPushedRawLpFromLp_coeFn (I := I) (M := M) g α G
  set diffFun : M → ℝ := fun x =>
    ((F : Lp ℝ 2 _) : M → ℝ) x - ((G : Lp ℝ 2 _) : M → ℝ) x with hdiffFun_def
  have h_sub_coe : ((F - G : Lp ℝ 2 _) : M → ℝ) =ᵐ[
      riemannianVolumeMeasure (I := I) (M := M) g] diffFun :=
    MeasureTheory.Lp.coeFn_sub F G
  have h_FG_meas : Measurable ((F - G : Lp ℝ 2 _) : M → ℝ) :=
    (Lp.stronglyMeasurable (F - G)).measurable
  have hF_meas : Measurable ((F : Lp ℝ 2 _) : M → ℝ) :=
    (Lp.stronglyMeasurable F).measurable
  have hG_meas : Measurable ((G : Lp ℝ 2 _) : M → ℝ) :=
    (Lp.stronglyMeasurable G).measurable
  have hdiff_meas : Measurable diffFun := hF_meas.sub hG_meas
  have h_chartPushedRaw_FG :
      chartPushedRaw (I := I) α ((F - G : Lp ℝ 2 _) : M → ℝ) =ᵐ[
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      chartPushedRaw (I := I) α diffFun :=
    chartPushedRaw_aeEq_of_aeEq (I := I) (M := M) g α
      h_FG_meas hdiff_meas h_sub_coe
  have h_chartPushedRaw_diff_pointwise :
      ∀ y : EuclN,
        chartPushedRaw (I := I) α diffFun y =
          chartPushedRaw (I := I) α ((F : Lp ℝ 2 _) : M → ℝ) y -
            chartPushedRaw (I := I) α ((G : Lp ℝ 2 _) : M → ℝ) y := by
    intro y
    by_cases hy : y ∈ chartTargetEuclid (I := I) (M := M) α
    · rw [chartPushedRaw_apply_of_mem (I := I) (M := M) (α := α) diffFun hy,
        chartPushedRaw_apply_of_mem (I := I) (M := M) (α := α)
          ((F : Lp ℝ 2 _) : M → ℝ) hy,
        chartPushedRaw_apply_of_mem (I := I) (M := M) (α := α)
          ((G : Lp ℝ 2 _) : M → ℝ) hy]
    · rw [chartPushedRaw_apply_of_notMem (I := I) (M := M) (α := α) diffFun hy,
        chartPushedRaw_apply_of_notMem (I := I) (M := M) (α := α)
          ((F : Lp ℝ 2 _) : M → ℝ) hy,
        chartPushedRaw_apply_of_notMem (I := I) (M := M) (α := α)
          ((G : Lp ℝ 2 _) : M → ℝ) hy]
      ring
  filter_upwards [h_FG_coeFn, h_F_coeFn, h_G_coeFn, h_chartPushedRaw_FG]
    with y hy_FG hy_F hy_G hy_chart
  rw [hy_FG, hy_chart, h_chartPushedRaw_diff_pointwise y]
  rw [← hy_F, ← hy_G]

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartPushedRawLpFromLp_smoothMulLp_coeFn
    (g : SmoothRiemannianMetric I M) (_h : NeZero (Module.finrank ℝ E))
    (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    (F : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    ((chartPushedRawLpFromLp (I := I) (M := M) g α
        (smoothMulLp (I := I) (M := M) g φ F) :
        Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) =ᵐ[
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      (fun y =>
        chartPushedRaw (I := I) α (fun x : M => (φ : M → ℝ) x) y *
        ((chartPushedRawLpFromLp (I := I) (M := M) g α F :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y) := by
  let := _h
  classical
  have h_smoothMulLp_coeFn := chartPushedRawLpFromLp_coeFn (I := I) (M := M) g α
    (smoothMulLp (I := I) (M := M) g φ F)
  have h_F_coeFn := chartPushedRawLpFromLp_coeFn (I := I) (M := M) g α F
  have h_M_aeEq : ((smoothMulLp (I := I) (M := M) g φ F :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      (fun x : M => (φ : M → ℝ) x * ((F : Lp ℝ 2 _) : M → ℝ) x) :=
    smoothMulLp_apply_coeFn (I := I) (M := M) g φ F
  have hF_meas : Measurable ((F : Lp ℝ 2 _) : M → ℝ) :=
    (Lp.stronglyMeasurable F).measurable
  have h_smoothMulLp_meas :
      Measurable ((smoothMulLp (I := I) (M := M) g φ F :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) :=
    (Lp.stronglyMeasurable _).measurable
  have h_prod_meas :
      Measurable (fun x : M => (φ : M → ℝ) x * ((F : Lp ℝ 2 _) : M → ℝ) x) :=
    φ.contMDiff.continuous.measurable.mul hF_meas
  have h_chartPushedRaw_aeEq :
      chartPushedRaw (I := I) α
        ((smoothMulLp (I := I) (M := M) g φ F :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) =ᵐ[
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      chartPushedRaw (I := I) α
        (fun x : M => (φ : M → ℝ) x * ((F : Lp ℝ 2 _) : M → ℝ) x) :=
    chartPushedRaw_aeEq_of_aeEq (I := I) (M := M) g α
      h_smoothMulLp_meas h_prod_meas h_M_aeEq
  have h_pointwise : ∀ y : EuclN,
      chartPushedRaw (I := I) α
          (fun x : M => (φ : M → ℝ) x * ((F : Lp ℝ 2 _) : M → ℝ) x) y =
        chartPushedRaw (I := I) α (fun x : M => (φ : M → ℝ) x) y *
          chartPushedRaw (I := I) α ((F : Lp ℝ 2 _) : M → ℝ) y := by
    intro y
    by_cases hy : y ∈ chartTargetEuclid (I := I) (M := M) α
    · rw [chartPushedRaw_apply_of_mem (I := I) (M := M) (α := α) _ hy,
        chartPushedRaw_apply_of_mem (I := I) (M := M) (α := α)
          (fun x : M => (φ : M → ℝ) x) hy,
        chartPushedRaw_apply_of_mem (I := I) (M := M) (α := α)
          ((F : Lp ℝ 2 _) : M → ℝ) hy]
    · rw [chartPushedRaw_apply_of_notMem (I := I) (M := M) (α := α) _ hy,
        chartPushedRaw_apply_of_notMem (I := I) (M := M) (α := α)
          (fun x : M => (φ : M → ℝ) x) hy,
        chartPushedRaw_apply_of_notMem (I := I) (M := M) (α := α)
          ((F : Lp ℝ 2 _) : M → ℝ) hy]
      ring
  filter_upwards [h_smoothMulLp_coeFn, h_F_coeFn, h_chartPushedRaw_aeEq]
    with y hy_smoothMul hy_F hy_chart
  rw [hy_smoothMul, hy_chart, h_pointwise y]
  rw [← hy_F]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushedRawLpFromLp_gradInner_leibniz
    (g : SmoothRiemannianMetric I M) (_h : NeZero (Module.finrank ℝ E))
    (α : M) (ρα : C^∞⟮I, M; ℝ⟯)
    (u_h : H1Compl g) :
    ((chartPushedRawLpFromLp (I := I) (M := M) g α
        (smoothMulLp (I := I) (M := M) g ρα
          (gradInnerCLM (I := I) (M := M) g ρα u_h)) :
        Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) =ᵐ[
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      (fun y =>
        ((chartPushedRawLpFromLp (I := I) (M := M) g α
          (gradInnerCLM (I := I) (M := M) g ρα
            (smoothMulH1Compl (I := I) (M := M) g ρα u_h)) :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y -
        chartPushedRaw (I := I) α
          (fun x : M => (gradRhoSqSmooth (I := I) (M := M) g ρα : M → ℝ) x) y *
        ((chartPushedRawLpFromLp (I := I) (M := M) g α
          (H1ComplToLp (I := I) (M := M) g u_h) :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y) := by
  let := _h
  classical
  have h_M_eq := gradInner_leibniz (I := I) (M := M) g ρα u_h
  rw [h_M_eq]
  have h_sub_chartPushed := chartPushedRawLpFromLp_coeFn_sub
    (I := I) (M := M) g α
    (gradInnerCLM (I := I) (M := M) g ρα
      (smoothMulH1Compl (I := I) (M := M) g ρα u_h))
    (smoothMulLp (I := I) (M := M) g
      (gradRhoSqSmooth (I := I) (M := M) g ρα)
      (H1ComplToLp (I := I) (M := M) g u_h))
  have h_smoothMul_chartPushed := chartPushedRawLpFromLp_smoothMulLp_coeFn
    (I := I) (M := M) g inferInstance α (gradRhoSqSmooth (I := I) (M := M) g ρα)
    (H1ComplToLp (I := I) (M := M) g u_h)
  filter_upwards [h_sub_chartPushed, h_smoothMul_chartPushed]
    with y hy_sub hy_smooth
  rw [hy_sub, hy_smooth]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushedRawLpFromLp_gradInner_leibniz_smoothToH1Compl
    (g : SmoothRiemannianMetric I M) (_h : NeZero (Module.finrank ℝ E))
    (α : M) (ρα : C^∞⟮I, M; ℝ⟯)
    (v : SmoothScalar g) :
    ((chartPushedRawLpFromLp (I := I) (M := M) g α
        (smoothMulLp (I := I) (M := M) g ρα
          (gradInnerSmooth (I := I) (M := M) g ρα v)) :
        Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) =ᵐ[
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      (fun y =>
        ((chartPushedRawLpFromLp (I := I) (M := M) g α
          (gradInnerSmooth (I := I) (M := M) g ρα
            (Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g ρα v)) :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y -
        chartPushedRaw (I := I) α
          (fun x : M => (gradRhoSqSmooth (I := I) (M := M) g ρα : M → ℝ) x) y *
        ((chartPushedRawLpFromLp (I := I) (M := M) g α
          (smoothToLp (I := I) (M := M) g v) :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y) := by
  let := _h
  classical
  have h_gen := chartPushedRawLpFromLp_gradInner_leibniz
    (I := I) (M := M) g inferInstance α ρα
      (smoothToH1Compl (I := I) (M := M) g v)
  have h_grad_smooth : gradInnerCLM (I := I) (M := M) g ρα
        (smoothToH1Compl (I := I) (M := M) g v) =
      gradInnerSmooth (I := I) (M := M) g ρα v :=
    gradInnerCLM_smoothToH1Compl (I := I) (M := M) g ρα v
  rw [h_grad_smooth] at h_gen
  have h_smoothMul_smooth : smoothMulH1Compl (I := I) (M := M) g ρα
        (smoothToH1Compl (I := I) (M := M) g v) =
      smoothToH1Compl (I := I) (M := M) g
        (Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g ρα v) :=
    smoothMulH1Compl_smoothToH1Compl (I := I) (M := M) g ρα v
  rw [h_smoothMul_smooth] at h_gen
  have h_grad_smooth_2 : gradInnerCLM (I := I) (M := M) g ρα
        (smoothToH1Compl (I := I) (M := M) g
          (Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g ρα v)) =
      gradInnerSmooth (I := I) (M := M) g ρα
        (Sobolev.H1.smoothMulH1Fun (I := I) (M := M) g ρα v) :=
    gradInnerCLM_smoothToH1Compl (I := I) (M := M) g ρα _
  rw [h_grad_smooth_2] at h_gen
  have h_H1ComplToLp_smooth : H1ComplToLp (I := I) (M := M) g
        (smoothToH1Compl (I := I) (M := M) g v) =
      smoothToLp (I := I) (M := M) g v :=
    H1ComplToLp_smoothToH1Compl (I := I) (M := M) g v
  rw [h_H1ComplToLp_smooth] at h_gen
  exact h_gen

end GradInnerCLMLeibniz
end

section
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainChartData
open DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1ComplResidual
open DifferentialGeometry.Analysis.Laplacian.GradInnerCLMLeibniz
open DifferentialGeometry.Analysis.Sobolev.Chart

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

namespace SmoothFChartResidualLinearity

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma smoothScalar_eq_sub_of_toFun_eq
    {g : SmoothRiemannianMetric I M}
    (v₁ v₂ v_diff : SmoothScalar g)
    (h_diff : v_diff.toFun = fun x => v₁.toFun x - v₂.toFun x) :
    v_diff = v₁ - v₂ := by
  apply SmoothScalar.ext
  rw [h_diff]
  rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma smoothToH1Compl_eq_sub
    (g : SmoothRiemannianMetric I M)
    (v₁ v₂ v_diff : SmoothScalar g)
    (h_diff : v_diff.toFun = fun x => v₁.toFun x - v₂.toFun x) :
    smoothToH1Compl (I := I) (M := M) g v_diff =
      smoothToH1Compl (I := I) (M := M) g v₁ -
        smoothToH1Compl (I := I) (M := M) g v₂ := by
  rw [smoothScalar_eq_sub_of_toFun_eq v₁ v₂ v_diff h_diff]
  exact map_sub (smoothToH1Compl (I := I) (M := M) g) v₁ v₂

omit [NeZero (Module.finrank ℝ E)] in
private lemma fHLeibnizResidualLp_sub
    (g : SmoothRiemannianMetric I M) (α : M)
    (u₁ u₂ : H1Compl (I := I) (M := M) g) :
    DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl.fHLeibnizResidualLp
        (I := I) (M := M) g α (u₁ - u₂) =
      DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl.fHLeibnizResidualLp
          (I := I) (M := M) g α u₁ -
        DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl.fHLeibnizResidualLp
          (I := I) (M := M) g α u₂ := by
  classical
  unfold DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl.fHLeibnizResidualLp
  set ρα : C^∞⟮I, M; ℝ⟯ := chartAtlasPOU I M α with hρα_def
  set Δρα : C^∞⟮I, M; ℝ⟯ :=
    laplacianOfChartPOU (I := I) (M := M) g α with hΔρα_def
  have h_grad_sub :
      gradInnerCLM (I := I) (M := M) g ρα (u₁ - u₂) =
        gradInnerCLM (I := I) (M := M) g ρα u₁ -
          gradInnerCLM (I := I) (M := M) g ρα u₂ :=
    map_sub (gradInnerCLM (I := I) (M := M) g ρα) u₁ u₂
  have h_H1Compl_sub :
      H1ComplToLp (I := I) (M := M) g (u₁ - u₂) =
        H1ComplToLp (I := I) (M := M) g u₁ -
          H1ComplToLp (I := I) (M := M) g u₂ :=
    map_sub (H1ComplToLp (I := I) (M := M) g) u₁ u₂
  have h_lap_sub :
      smoothMulLp (I := I) (M := M) g Δρα
          (H1ComplToLp (I := I) (M := M) g (u₁ - u₂)) =
        smoothMulLp (I := I) (M := M) g Δρα
            (H1ComplToLp (I := I) (M := M) g u₁) -
          smoothMulLp (I := I) (M := M) g Δρα
            (H1ComplToLp (I := I) (M := M) g u₂) := by
    rw [h_H1Compl_sub]
    exact map_sub (smoothMulLp (I := I) (M := M) g Δρα) _ _
  rw [h_grad_sub, h_lap_sub]
  rw [smul_sub, neg_sub]
  abel

omit [NeZero (Module.finrank ℝ E)] in
theorem smoothFChartResidual_ae_sub
    (g : SmoothRiemannianMetric I M) (α : M)
    (v₁ v₂ v_diff : SmoothScalar g)
    (h_diff : v_diff.toFun = fun x => v₁.toFun x - v₂.toFun x) :
    DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1ComplResidual.smoothFChartResidual
        (I := I) (M := M) g α v_diff
      =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)]
    fun y =>
      DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1ComplResidual.smoothFChartResidual
          (I := I) (M := M) g α v₁ y -
        smoothFChartResidual
          (I := I) (M := M) g α v₂ y := by
  classical
  have h_smoothToH1Compl_sub :=
    smoothToH1Compl_eq_sub (I := I) (M := M) g v₁ v₂ v_diff h_diff
  have h_residual_sub_at :
      DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl.fHLeibnizResidualLp
          (I := I) (M := M) g α
          (smoothToH1Compl (I := I) (M := M) g v_diff) =
        DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl.fHLeibnizResidualLp
            (I := I) (M := M) g α
            (smoothToH1Compl (I := I) (M := M) g v₁) -
          DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl.fHLeibnizResidualLp
            (I := I) (M := M) g α
            (smoothToH1Compl (I := I) (M := M) g v₂) := by
    rw [h_smoothToH1Compl_sub]
    exact fHLeibnizResidualLp_sub (I := I) (M := M) g α _ _
  have h_chartPushed_eq :
      chartPushedRawLpFromLp (I := I) (M := M) g α
          (DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl.fHLeibnizResidualLp
            (I := I) (M := M) g α
            (smoothToH1Compl (I := I) (M := M) g v_diff)) =
        chartPushedRawLpFromLp (I := I) (M := M) g α
          (DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl.fHLeibnizResidualLp
              (I := I) (M := M) g α
              (smoothToH1Compl (I := I) (M := M) g v₁) -
            DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl.fHLeibnizResidualLp
              (I := I) (M := M) g α
              (smoothToH1Compl (I := I) (M := M) g v₂)) := by
    rw [h_residual_sub_at]
  have h_coeFn_sub :=
    chartPushedRawLpFromLp_coeFn_sub (I := I) (M := M) g α
      (DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl.fHLeibnizResidualLp
        (I := I) (M := M) g α
        (smoothToH1Compl (I := I) (M := M) g v₁))
      (DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl.fHLeibnizResidualLp
        (I := I) (M := M) g α
        (smoothToH1Compl (I := I) (M := M) g v₂))
  have h_residual_ae_weighted :
      ((chartPushedRawLpFromLp (I := I) (M := M) g α
          (DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl.fHLeibnizResidualLp
            (I := I) (M := M) g α
            (smoothToH1Compl (I := I) (M := M) g v_diff)) :
        Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) =ᵐ[
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      fun y =>
        ((chartPushedRawLpFromLp (I := I) (M := M) g α
            (DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl.fHLeibnizResidualLp
              (I := I) (M := M) g α
              (smoothToH1Compl (I := I) (M := M) g v₁)) :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y -
        ((chartPushedRawLpFromLp (I := I) (M := M) g α
            (DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl.fHLeibnizResidualLp
              (I := I) (M := M) g α
              (smoothToH1Compl (I := I) (M := M) g v₂)) :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y := by
    rw [h_chartPushed_eq]
    exact h_coeFn_sub
  have h_vol_abs :=
    volume_restrict_absolutelyContinuous_chartPulledWeightedMeasure
      (I := I) (M := M) g α
  unfold
    DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1ComplResidual.smoothFChartResidual
    DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl.fChartResidual
  exact h_vol_abs.ae_le h_residual_ae_weighted

end SmoothFChartResidualLinearity
end

end Laplacian
end Analysis
end DifferentialGeometry

end

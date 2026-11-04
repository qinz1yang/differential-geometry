module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Algebra.Order.Chebyshev
public import DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.L2
public import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
public import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

@[expose] public section

open DifferentialGeometry.SmoothRiemannianMetric (abs_metric_inner_le_sqrt_metric_quadratic)
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Laplacian

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] in
private lemma pair_continuous
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (v : SmoothScalar g) :
    Continuous (fun x : M =>
      g.inner x (X x) (gradFun (I := I) g v.toFun x)) := by
  have h := TangentBundle.continuous_g_inner_of_smooth_sections (I := I) (M := M) g
    X (gradG (I := I) g ⟨v.toFun, v.smooth⟩)
  refine h.congr ?_
  intro x
  rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma pair_memLp_two
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (v : SmoothScalar g) :
    MemLp (fun x : M => g.inner x (X x) (gradFun (I := I) g v.toFun x)) 2
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  exact (pair_continuous (I := I) (M := M) g X v).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private noncomputable def pairSmooth
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (v : SmoothScalar g) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  (pair_memLp_two (I := I) (M := M) g X v).toLp _

omit [NeZero (Module.finrank ℝ E)] in
private lemma pairSmooth_coeFn
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (v : SmoothScalar g) :
    (pairSmooth (I := I) (M := M) g X v :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      (fun x : M => g.inner x (X x) (gradFun (I := I) g v.toFun x)) :=
  MemLp.coeFn_toLp _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M] in
private lemma pairSmooth_pt_add
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (v w : SmoothScalar g) (x : M) :
    g.inner x (X x) (gradFun (I := I) g (v + w).toFun x) =
      g.inner x (X x) (gradFun (I := I) g v.toFun x) +
        g.inner x (X x) (gradFun (I := I) g w.toFun x) := by
  have hgrad_add : gradFun (I := I) g (v + w).toFun x =
      gradFun (I := I) g v.toFun x + gradFun (I := I) g w.toFun x := by
    have hfun : (v + w).toFun = v.toFun + w.toFun := rfl
    rw [hfun]
    exact gradFun_add (I := I) g (v.smooth.mdifferentiable (by simp) x)
      (w.smooth.mdifferentiable (by simp) x)
  rw [hgrad_add, ContinuousLinearMap.map_add]

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] in
private lemma pairSmooth_pt_smul
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (c : ℝ) (v : SmoothScalar g) (x : M) :
    g.inner x (X x) (gradFun (I := I) g (c • v).toFun x) =
      c * g.inner x (X x) (gradFun (I := I) g v.toFun x) := by
  have hgrad_smul : gradFun (I := I) g (c • v).toFun x =
      c • gradFun (I := I) g v.toFun x := by
    have h := SmoothScalar.grad_g_smul_apply (I := I) (g := g) c v x
    change gradFun (I := I) g (c • v).toFun x =
      c • gradFun (I := I) g v.toFun x at h
    exact h
  rw [hgrad_smul]
  rw [ContinuousLinearMap.map_smul, smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] in
private lemma pairSmooth_add
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (v w : SmoothScalar g) :
    pairSmooth (I := I) (M := M) g X (v + w) =
      pairSmooth (I := I) (M := M) g X v +
        pairSmooth (I := I) (M := M) g X w := by
  apply MeasureTheory.Lp.ext
  have h_sum_coe := MeasureTheory.Lp.coeFn_add
    (pairSmooth (I := I) (M := M) g X v)
    (pairSmooth (I := I) (M := M) g X w)
  have h_lhs := pairSmooth_coeFn (I := I) (M := M) g X (v + w)
  have h_v := pairSmooth_coeFn (I := I) (M := M) g X v
  have h_w := pairSmooth_coeFn (I := I) (M := M) g X w
  refine h_lhs.trans ?_
  refine EventuallyEq.symm ?_
  filter_upwards [h_sum_coe, h_v, h_w] with x h_sum h_v_eq h_w_eq
  rw [h_sum, Pi.add_apply, h_v_eq, h_w_eq]
  exact (pairSmooth_pt_add (I := I) (M := M) g X v w x).symm

omit [NeZero (Module.finrank ℝ E)] in
private lemma pairSmooth_smul
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (c : ℝ) (v : SmoothScalar g) :
    pairSmooth (I := I) (M := M) g X (c • v) =
      c • pairSmooth (I := I) (M := M) g X v := by
  apply MeasureTheory.Lp.ext
  have h_smul_coe := MeasureTheory.Lp.coeFn_smul c
    (pairSmooth (I := I) (M := M) g X v)
  have h_lhs := pairSmooth_coeFn (I := I) (M := M) g X (c • v)
  have h_v := pairSmooth_coeFn (I := I) (M := M) g X v
  refine h_lhs.trans ?_
  refine EventuallyEq.symm ?_
  filter_upwards [h_smul_coe, h_v] with x h_smul h_v_eq
  rw [h_smul, Pi.smul_apply, h_v_eq, smul_eq_mul]
  exact (pairSmooth_pt_smul (I := I) (M := M) g X c v x).symm

private noncomputable def pairSmoothLin
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    SmoothScalar g →ₗ[ℝ] Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) where
  toFun v := pairSmooth (I := I) (M := M) g X v
  map_add' v w := pairSmooth_add (I := I) (M := M) g X v w
  map_smul' c v := pairSmooth_smul (I := I) (M := M) g X c v

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] in
private lemma exists_pairSupBound
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : M,
        Real.sqrt (g.inner x (X x) (X x)) ≤ C := by
  classical
  have hcont : Continuous (fun x : M => Real.sqrt (g.inner x (X x) (X x))) :=
    Real.continuous_sqrt.comp
      (TangentBundle.continuous_g_inner_of_smooth_sections (I := I) (M := M) g X X)
  have hCpt := (isCompact_univ (X := M)).image hcont
  obtain ⟨C₀, hC₀⟩ := hCpt.bddAbove
  refine ⟨max C₀ 0, le_max_right _ _, fun x => ?_⟩
  have hxC : Real.sqrt (g.inner x (X x) (X x)) ≤ C₀ :=
    hC₀ ⟨x, Set.mem_univ _, rfl⟩
  exact hxC.trans (le_max_left _ _)

private noncomputable def pairSupBound
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : ℝ :=
  Classical.choose (exists_pairSupBound (I := I) (M := M) g X)

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] in
private lemma pairSupBound_nonneg
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    0 ≤ pairSupBound (I := I) (M := M) g X :=
  (Classical.choose_spec (exists_pairSupBound (I := I) (M := M) g X)).1

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] in
private lemma sqrt_pair_self_le_pairSupBound
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    Real.sqrt (g.inner x (X x) (X x)) ≤ pairSupBound (I := I) (M := M) g X :=
  (Classical.choose_spec (exists_pairSupBound (I := I) (M := M) g X)).2 x

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M] in
private lemma abs_pair_le_sqrt_mul_sqrt
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (v : SmoothScalar g) (x : M) :
    |g.inner x (X x) (gradFun (I := I) g v.toFun x)| ≤
      Real.sqrt (g.inner x (X x) (X x)) *
      Real.sqrt (g.inner x (gradFun (I := I) g v.toFun x)
        (gradFun (I := I) g v.toFun x)) :=
  abs_metric_inner_le_sqrt_metric_quadratic (I := I) (M := M) g x _ _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] in
private lemma abs_pair_le_pairSupBound_mul_sqrt
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (v : SmoothScalar g) (x : M) :
    |g.inner x (X x) (gradFun (I := I) g v.toFun x)| ≤
      pairSupBound (I := I) (M := M) g X *
        Real.sqrt (g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x)) := by
  have h1 := abs_pair_le_sqrt_mul_sqrt (I := I) (M := M) g X v x
  have h2 := sqrt_pair_self_le_pairSupBound (I := I) (M := M) g X x
  have h_sqrt_v_nn : 0 ≤ Real.sqrt (g.inner x (gradFun (I := I) g v.toFun x)
      (gradFun (I := I) g v.toFun x)) := Real.sqrt_nonneg _
  exact h1.trans (mul_le_mul_of_nonneg_right h2 h_sqrt_v_nn)

omit [NeZero (Module.finrank ℝ E)] in
private lemma norm_pairSmooth_sq
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (v : SmoothScalar g) :
    ‖pairSmooth (I := I) (M := M) g X v‖ ^ 2 =
      ∫ x, (g.inner x (X x) (gradFun (I := I) g v.toFun x)) ^ 2
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  have h := real_inner_self_eq_norm_sq (pairSmooth (I := I) (M := M) g X v)
  rw [L2.inner_def (𝕜 := ℝ)] at h
  have hae_coe := pairSmooth_coeFn (I := I) (M := M) g X v
  have hae : (fun a : M =>
        @inner ℝ _ _
          ((pairSmooth (I := I) (M := M) g X v :
              Lp ℝ 2 _) a)
          ((pairSmooth (I := I) (M := M) g X v :
              Lp ℝ 2 _) a)) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      (fun a : M =>
        (g.inner a (X a) (gradFun (I := I) g v.toFun a)) ^ 2) := by
    filter_upwards [hae_coe] with a hae_a
    rw [hae_a]
    rw [show (g.inner a (X a) (gradFun (I := I) g v.toFun a)) ^ 2 =
        g.inner a (X a) (gradFun (I := I) g v.toFun a) *
        g.inner a (X a) (gradFun (I := I) g v.toFun a) from sq _]
    rfl
  rw [integral_congr_ae hae] at h
  exact h.symm

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] in
private lemma sq_pair_le_pairSupBound_sq_mul
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (v : SmoothScalar g) (x : M) :
    (g.inner x (X x) (gradFun (I := I) g v.toFun x)) ^ 2 ≤
      pairSupBound (I := I) (M := M) g X ^ 2 *
        g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x) := by
  have h_abs := abs_pair_le_pairSupBound_mul_sqrt (I := I) (M := M) g X v x
  have h_abs_nn : 0 ≤ |g.inner x (X x) (gradFun (I := I) g v.toFun x)| := abs_nonneg _
  have h_rhs_nn : 0 ≤ pairSupBound (I := I) (M := M) g X *
      Real.sqrt (g.inner x (gradFun (I := I) g v.toFun x)
        (gradFun (I := I) g v.toFun x)) :=
    mul_nonneg (pairSupBound_nonneg (I := I) (M := M) g X) (Real.sqrt_nonneg _)
  have h_sq := mul_self_le_mul_self h_abs_nn h_abs
  have h_lhs_sq : |g.inner x (X x) (gradFun (I := I) g v.toFun x)| *
      |g.inner x (X x) (gradFun (I := I) g v.toFun x)| =
      (g.inner x (X x) (gradFun (I := I) g v.toFun x)) ^ 2 := by
    rw [← sq, sq_abs]
  have h_v_self_nn : 0 ≤ g.inner x (gradFun (I := I) g v.toFun x)
      (gradFun (I := I) g v.toFun x) :=
    metric_inner_self_nonneg (I := I) (M := M) g x _
  have h_rhs_sq : (pairSupBound (I := I) (M := M) g X *
        Real.sqrt (g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x))) *
      (pairSupBound (I := I) (M := M) g X *
        Real.sqrt (g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x))) =
      pairSupBound (I := I) (M := M) g X ^ 2 *
        g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x) := by
    rw [show (pairSupBound (I := I) (M := M) g X *
            Real.sqrt _) *
          (pairSupBound (I := I) (M := M) g X *
            Real.sqrt _) =
        pairSupBound (I := I) (M := M) g X ^ 2 *
          (Real.sqrt _ * Real.sqrt _) from by ring]
    rw [Real.mul_self_sqrt h_v_self_nn]
  rw [h_lhs_sq] at h_sq
  rw [h_rhs_sq] at h_sq
  exact h_sq

omit [NeZero (Module.finrank ℝ E)] in
private lemma norm_pairSmooth_sq_le_pairSupBound_sq_mul_integral
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (v : SmoothScalar g) :
    ‖pairSmooth (I := I) (M := M) g X v‖ ^ 2 ≤
      pairSupBound (I := I) (M := M) g X ^ 2 *
        (∫ x, g.inner x (gradFun (I := I) g v.toFun x)
            (gradFun (I := I) g v.toFun x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) := by
  rw [norm_pairSmooth_sq]
  have hpt : ∀ x : M,
      (g.inner x (X x) (gradFun (I := I) g v.toFun x)) ^ 2 ≤
      pairSupBound (I := I) (M := M) g X ^ 2 *
        g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x) :=
    sq_pair_le_pairSupBound_sq_mul (I := I) (M := M) g X v
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have hLHS_int : Integrable (fun x : M =>
      (g.inner x (X x) (gradFun (I := I) g v.toFun x)) ^ 2)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    have hcont : Continuous (fun x : M =>
        (g.inner x (X x) (gradFun (I := I) g v.toFun x)) ^ 2) :=
      (pair_continuous (I := I) (M := M) g X v).pow 2
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRHS_int : Integrable (fun x : M =>
      g.inner x (gradFun (I := I) g v.toFun x)
        (gradFun (I := I) g v.toFun x))
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    have hcont : Continuous (fun x : M =>
        g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x)) :=
      pair_continuous (I := I) (M := M) g
        (gradG (I := I) g ⟨v.toFun, v.smooth⟩) v
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRHS_const_int : Integrable (fun x : M =>
      pairSupBound (I := I) (M := M) g X ^ 2 *
        g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x))
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    hRHS_int.const_mul _
  have h_int_le := integral_mono_ae hLHS_int hRHS_const_int
    (Filter.Eventually.of_forall hpt)
  rw [integral_const_mul] at h_int_le
  exact h_int_le

omit [NeZero (Module.finrank ℝ E)] in
private lemma integral_inner_grad_self_le_h1_norm_sq
    {g : SmoothRiemannianMetric I M} (v : SmoothScalar g) :
    (∫ x, g.inner x (gradFun (I := I) g v.toFun x)
        (gradFun (I := I) g v.toFun x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
    ‖v‖ ^ 2 := by
  rw [SmoothScalar.norm_sq_eq_inner_self]
  unfold smoothScalarH1Inner
  have h_l2_nonneg :=
    SmoothScalar.integral_mul_self_nonneg (I := I) (M := M) (g := g) v
  have h_grad_eq :
      (∫ x, g.inner x ((gradG (I := I) g ⟨v.toFun, v.smooth⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
          ((gradG (I := I) g ⟨v.toFun, v.smooth⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      (∫ x, g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro x
    rfl
  linarith [h_grad_eq]

omit [NeZero (Module.finrank ℝ E)] in
private theorem norm_pairSmooth_le
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (v : SmoothScalar g) :
    ‖pairSmooth (I := I) (M := M) g X v‖ ≤
      pairSupBound (I := I) (M := M) g X * ‖v‖ := by
  have h_sq : ‖pairSmooth (I := I) (M := M) g X v‖ ^ 2 ≤
      (pairSupBound (I := I) (M := M) g X * ‖v‖) ^ 2 := by
    calc ‖pairSmooth (I := I) (M := M) g X v‖ ^ 2
        ≤ pairSupBound (I := I) (M := M) g X ^ 2 *
            (∫ x, g.inner x (gradFun (I := I) g v.toFun x)
                (gradFun (I := I) g v.toFun x)
              ∂(riemannianVolumeMeasure (I := I) (M := M) g)) :=
          norm_pairSmooth_sq_le_pairSupBound_sq_mul_integral
            (I := I) (M := M) g X v
      _ ≤ pairSupBound (I := I) (M := M) g X ^ 2 * ‖v‖ ^ 2 := by
          have h_int_le := integral_inner_grad_self_le_h1_norm_sq (g := g) v
          have h_C_sq_nn : 0 ≤ pairSupBound (I := I) (M := M) g X ^ 2 := sq_nonneg _
          exact mul_le_mul_of_nonneg_left h_int_le h_C_sq_nn
      _ = (pairSupBound (I := I) (M := M) g X * ‖v‖) ^ 2 := by ring
  have h_lhs_nn : 0 ≤ ‖pairSmooth (I := I) (M := M) g X v‖ := norm_nonneg _
  have h_rhs_nn : 0 ≤ pairSupBound (I := I) (M := M) g X * ‖v‖ :=
    mul_nonneg (pairSupBound_nonneg (I := I) (M := M) g X) (norm_nonneg _)
  exact abs_le_of_sq_le_sq' h_sq h_rhs_nn |>.2

private noncomputable def pairSmoothCLMOnSmooth
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    SmoothScalar g →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  (pairSmoothLin (I := I) (M := M) g X).mkContinuous
    (pairSupBound (I := I) (M := M) g X)
    (fun v => norm_pairSmooth_le (I := I) (M := M) g X v)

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

private noncomputable def pairCLM
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    H1Compl g →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  ContinuousLinearMap.extend (pairSmoothCLMOnSmooth (I := I) (M := M) g X)
    (UniformSpace.Completion.toComplL :
      SmoothScalar g →L[ℝ] H1Compl g)

omit [NeZero (Module.finrank ℝ E)] in
private lemma pairCLM_smoothToH1Compl
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (v : SmoothScalar g) :
    pairCLM (I := I) (M := M) g X (smoothToH1Compl (I := I) (M := M) g v) =
      pairSmooth (I := I) (M := M) g X v := by
  unfold pairCLM
  have h := ContinuousLinearMap.extend_eq
    (pairSmoothCLMOnSmooth (I := I) (M := M) g X)
    (e := UniformSpace.Completion.toComplL)
    (denseRange_toComplL_smoothScalar (I := I) (M := M) g)
    (isUniformInducing_toComplL_smoothScalar (I := I) (M := M) g) v
  exact h

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] in
private lemma pair_contMDiff
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (v : SmoothScalar g) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M =>
      g.inner x (X x) (gradFun (I := I) g v.toFun x)) :=
  DifferentialGeometry.Geometry.Operator.contMDiff_g_inner_of_smooth_sections
    (I := I) (M := M) g X
    (gradG (I := I) g ⟨v.toFun, v.smooth⟩)

omit [NeZero (Module.finrank ℝ E)] in
private lemma pairSmooth_eq_smoothToLp
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (v : SmoothScalar g) :
    pairSmooth (I := I) (M := M) g X v =
      smoothToLp (I := I) (M := M) g
        ⟨(fun x : M => g.inner x (X x) (gradFun (I := I) g v.toFun x)),
          pair_contMDiff (I := I) (M := M) g X v⟩ := by
  apply MeasureTheory.Lp.ext
  have h_lhs := pairSmooth_coeFn (I := I) (M := M) g X v
  have h_rhs : ((smoothToLp (I := I) (M := M) g
        ⟨(fun x : M => g.inner x (X x) (gradFun (I := I) g v.toFun x)),
          pair_contMDiff (I := I) (M := M) g X v⟩ : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
        M → ℝ) =ᵐ[riemannianVolumeMeasure (I := I) (M := M) g]
      (fun x : M => g.inner x (X x) (gradFun (I := I) g v.toFun x)) := by
    rw [smoothToLp_apply]
    exact MemLp.coeFn_toLp
      ((⟨(fun x : M => g.inner x (X x) (gradFun (I := I) g v.toFun x)),
        pair_contMDiff (I := I) (M := M) g X v⟩ : SmoothScalar g).memLp_two)
  exact h_lhs.trans h_rhs.symm

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_gradInnerCLM
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ∃ T : H1Compl g →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g),
      (∀ u : SmoothScalar g,
        T (smoothToH1Compl (I := I) (M := M) g u) =
          smoothToLp (I := I) (M := M) g
            ⟨(fun x : M => g.inner x (X x) (gradFun (I := I) g u.toFun x)),
              by
                exact DifferentialGeometry.Geometry.Operator.contMDiff_g_inner_of_smooth_sections
                  (I := I) (M := M) g X
                  (gradG (I := I) g ⟨u.toFun, u.smooth⟩)⟩) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H1Compl g, ‖T u‖ ≤ C * ‖u‖ := by
  refine ⟨pairCLM (I := I) (M := M) g X, ?_, ?_⟩
  · intro u
    rw [pairCLM_smoothToH1Compl]
    exact pairSmooth_eq_smoothToLp (I := I) (M := M) g X u
  · exact ⟨‖pairCLM (I := I) (M := M) g X‖, norm_nonneg _,
      fun u => ContinuousLinearMap.le_opNorm _ _⟩

end Sobolev
end Analysis
end DifferentialGeometry

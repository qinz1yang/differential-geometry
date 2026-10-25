import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.PartitionOfUnity
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Support
import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lipschitz.Basic
import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceTent
import DifferentialGeometry.Geometry.Metric.Completeness
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import DifferentialGeometry.Geometry.Operator.Gradient.ChartPairing
import DifferentialGeometry.Geometry.Operator.Gradient.Coordinates
import Mathlib.Geometry.Manifold.PartitionOfUnity
import DifferentialGeometry.Geometry.Operator.Gradient.Basic
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

open DifferentialGeometry

open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.SmoothRiemannianMetric
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def radialCutoff (rho : M → ℝ) (phi : ℝ → ℝ) (a w : ℝ) : M → ℝ :=
  fun x => phi (1 + (a - rho x) / w)

def dyadicCutoff (rho : M → ℝ) (phi : ℝ → ℝ)
    (level width : ℕ → ℝ) (k : ℕ) : M → ℝ :=
  radialCutoff rho phi (level (k + 1)) (width k)

theorem gradient_radialCutoff
    (g : SmoothRiemannianMetric I M) (rho : M → ℝ) (phi : ℝ → ℝ)
    {a w : ℝ} (hphi : Differentiable ℝ phi)
    (hrho : ContMDiff I 𝓘(ℝ, ℝ) ∞ rho) (x : M) :
    gradFun (I := I) g (radialCutoff rho phi a w) x =
      (deriv phi (1 + (a - rho x) / w) * (-1 / w)) •
        gradFun (I := I) g rho x := by
  let affine : ℝ → ℝ := fun s => 1 + (a - s) / w
  let argument := affine (rho x)
  have haffine : HasDerivAt affine (-1 / w) (rho x) := by
    have h := (hasDerivAt_const (rho x) (1 : ℝ)).add
      (((hasDerivAt_const (rho x) a).sub (hasDerivAt_id (rho x))).div_const w)
    exact (h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
  have hvalue : HasDerivAt phi (deriv phi argument) argument :=
    (hphi.differentiableAt).hasDerivAt
  have hprofile : HasDerivAt (fun s => phi (affine s))
      (deriv phi argument * (-1 / w)) (rho x) :=
    (hvalue.comp (rho x) haffine).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have h := gradientFun_comp (I := I) g hprofile.differentiableAt
    (hrho.mdifferentiable (by simp) x)
  change gradientFun (I := I) g (fun y => phi (1 + (a - rho y) / w)) x =
    (deriv phi (1 + (a - rho x) / w) * (-1 / w)) • gradientFun (I := I) g rho x
  simpa only [hprofile.deriv] using h

theorem gradient_sq_radialCutoff_le
    (g : SmoothRiemannianMetric I M) (rho : M → ℝ) (phi : ℝ → ℝ)
    {a w D B : ℝ} (hphi : Differentiable ℝ phi)
    (hD : ∀ s : ℝ, |deriv phi s| ≤ D)
    (hrho : ContMDiff I 𝓘(ℝ, ℝ) ∞ rho)
    (hB : ∀ x : M,
      g.inner x (gradFun (I := I) g rho x) (gradFun (I := I) g rho x) ≤ B)
    (_hw : w ≠ 0) (x : M) :
    g.inner x
        (gradFun (I := I) g (radialCutoff rho phi a w) x)
        (gradFun (I := I) g (radialCutoff rho phi a w) x) ≤
      D ^ 2 * B / w ^ 2 := by
  let argument := 1 + (a - rho x) / w
  have hD0 : 0 ≤ D := (abs_nonneg (deriv phi argument)).trans (hD argument)
  have hB0 : 0 ≤ B :=
    (metric_inner_self_nonneg (I := I) (M := M) g x
      (gradFun (I := I) g rho x)).trans (hB x)
  have hderiv_sq : (deriv phi argument) ^ 2 ≤ D ^ 2 := by
    have habs : |deriv phi argument| ^ 2 ≤ D ^ 2 :=
      (sq_le_sq₀ (abs_nonneg _) hD0).2 (hD argument)
    simpa only [sq_abs] using habs
  have hcoefeq : (deriv phi argument * (-1 / w)) ^ 2 = (deriv phi argument) ^ 2 / w ^ 2 := by
    rw [mul_pow, div_pow]
    norm_num only [neg_sq, one_pow]
    ring
  have hcoefficient : (deriv phi argument * (-1 / w)) ^ 2 ≤ D ^ 2 / w ^ 2 := by
    rw [hcoefeq]
    exact div_le_div_of_nonneg_right hderiv_sq (sq_nonneg w)
  change g.inner x
      (gradFun (I := I) g (radialCutoff rho phi a w) x)
      (gradFun (I := I) g (radialCutoff rho phi a w) x) ≤ D ^ 2 * B / w ^ 2
  rw [gradient_radialCutoff (I := I) g rho phi hphi hrho x,
    metric_inner_smul_self]
  calc
    (deriv phi argument * (-1 / w)) ^ 2 *
        g.inner x (gradFun (I := I) g rho x) (gradFun (I := I) g rho x) ≤
        (D ^ 2 / w ^ 2) * B :=
      mul_le_mul hcoefficient (hB x)
        (metric_inner_self_nonneg (I := I) (M := M) g x
          (gradFun (I := I) g rho x))
        (div_nonneg (sq_nonneg D) (sq_nonneg w))
    _ = D ^ 2 * B / w ^ 2 := by ring

theorem gradient_sq_dyadicCutoff_le
    (g : SmoothRiemannianMetric I M) (rho : M → ℝ) (phi : ℝ → ℝ)
    (level width : ℕ → ℝ) (D B : ℝ)
    (hphi : Differentiable ℝ phi)
    (hD : ∀ s : ℝ, |deriv phi s| ≤ D)
    (hrho : ContMDiff I 𝓘(ℝ, ℝ) ∞ rho)
    (hB : ∀ x : M,
      g.inner x (gradFun (I := I) g rho x) (gradFun (I := I) g rho x) ≤ B)
    (hwidth : ∀ k : ℕ, 0 < width k)
    (hlevel : ∀ k : ℕ, level (k + 1) + width (k + 1) ≤ level (k + 2))
    (hzero : ∀ s : ℝ, 2 ≤ s → phi s = 0)
    (hderiv_zero : ∀ s : ℝ, 2 ≤ s → deriv phi s = 0)
    (hone : ∀ s : ℝ, s ≤ 1 → phi s = 1)
    (k : ℕ) (x : M) :
    g.inner x
        (gradFun (I := I) g (dyadicCutoff rho phi level width (k + 1)) x)
        (gradFun (I := I) g (dyadicCutoff rho phi level width (k + 1)) x) ≤
      D ^ 2 * B / width (k + 1) ^ 2 *
        (dyadicCutoff rho phi level width k x) ^ 2 := by
  by_cases hx : rho x ≤ level (k + 1)
  · have hwidthpos : 0 < width (k + 1) := hwidth (k + 1)
    have harg : 2 ≤ 1 + (level (k + 2) - rho x) / width (k + 1) := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, add_le_add_iff_left,
        le_div_iff₀ hwidthpos]
      linarith [hlevel k, hx]
    have _hvalue : dyadicCutoff rho phi level width (k + 1) x = 0 :=
      hzero _ harg
    have hgrad : gradFun (I := I) g
        (dyadicCutoff rho phi level width (k + 1)) x = 0 := by
      dsimp only [dyadicCutoff]
      rw [gradient_radialCutoff (I := I) g rho phi hphi hrho x,
        hderiv_zero _ harg, zero_mul, zero_smul]
    rw [hgrad]
    simp only [map_zero]
    exact mul_nonneg
      (div_nonneg (mul_nonneg (sq_nonneg D) (le_trans (metric_inner_self_nonneg
        (I := I) (M := M) g x (gradFun (I := I) g rho x)) (hB x))) (sq_nonneg _))
      (sq_nonneg _)
  · have hxlt : level (k + 1) < rho x := lt_of_not_ge hx
    have harg : 1 + (level (k + 1) - rho x) / width k ≤ 1 := by
      have hnum : level (k + 1) - rho x ≤ 0 := sub_nonpos.mpr hxlt.le
      have hdiv : (level (k + 1) - rho x) / width k ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hnum (hwidth k).le
      linarith
    have hvalue : dyadicCutoff rho phi level width k x = 1 := by
      dsimp only [dyadicCutoff, radialCutoff]
      exact hone _ harg
    rw [hvalue, one_pow, mul_one]
    exact gradient_sq_radialCutoff_le (I := I) g rho phi hphi hD hrho hB
      (hwidth (k + 1)).ne' x

theorem hasWeakRiemannianGradLp_of_lipschitz_of_hasCompactSupport
    [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {L B : ℝ≥0}
    (hu : ∀ x y : M, edist (u x) (u y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (_hB : ∀ x : M, ‖u x‖₊ ≤ B)
    (hcs : HasCompactSupport u) :
    HasWeakRiemannianGradLp (I := I) (M := M) g u
      (fun x : M => (gradFun (I := I) g u x : E)) := by
  let μ := riemannianVolumeMeasure I M g
  refine ⟨?_, ?_⟩
  · intro Y
    obtain ⟨χ, hχsmooth, hχcs, hχone⟩ :=
      DifferentialGeometry.Analysis.exists_bump_nhds (I := I) (M := M) hcs.isCompact
    let Yχ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      smoothSmul (I := I) χ hχsmooth Y
    have hYχsupport : Function.support (fun x : M => (Yχ x : E)) ⊆
        Function.support χ := by
      intro x hx
      by_contra hχx
      have hχzero : χ x = 0 := Function.notMem_support.mp hχx
      exact hx (by
        simp [Yχ, smoothSmul_apply, hχzero]
        rfl)
    have hYχcs : HasCompactSupport (fun x : M => (Yχ x : E)) :=
      HasCompactSupport.of_support_subset_isCompact hχcs.isCompact
        (hYχsupport.trans (subset_tsupport χ))
    have hint := (DifferentialGeometry.Analysis.Sobolev.IntrinsicLp.integrable_tangentSectionAction_and_integral_eq_neg_integral_smul_divergence_of_lipschitz
      (I := I) (M := M) g Yχ hYχcs hu).1
    have hact : (fun x : M => tangentSectionAction (I := I) Yχ u x) =
        fun x : M => tangentSectionAction (I := I) Y u x := by
      funext x
      by_cases hx : x ∈ tsupport u
      · have hχx : χ x = 1 := hχone.self_of_nhdsSet hx
        simp only [tangentSectionAction, Yχ, smoothSmul_apply, hχx, one_smul]
        rfl
      · have hux : u =ᶠ[𝓝 x] (fun _ : M => (0 : ℝ)) :=
          notMem_tsupport_iff_eventuallyEq.mp hx
        have hzero : mfderiv I 𝓘(ℝ, ℝ) u x = 0 := by
          rw [hux.mfderiv_eq, mfderiv_const]
          rfl
        simp only [tangentSectionAction, hzero, zero_apply]
        rfl
    have hint' : Integrable (fun x : M => tangentSectionAction (I := I) Y u x) μ := by
      rw [← hact]
      exact hint
    exact hint'.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun x => by
      simpa only [tangentSectionAction] using
        (inner_gradFun (I := I) g u x (Y x)).symm)
  · intro X hX
    have hibp := (DifferentialGeometry.Analysis.Sobolev.IntrinsicLp.integrable_tangentSectionAction_and_integral_eq_neg_integral_smul_divergence_of_lipschitz
      (I := I) (M := M) g X hX hu).2
    calc
      ∫ x, g.inner x (gradFun (I := I) g u x) (X x) ∂μ =
          ∫ x, tangentSectionAction (I := I) X u x ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          simpa only [tangentSectionAction] using inner_gradFun (I := I) g u x (X x)
      _ = _ := hibp

theorem grad_norm_aesm_of_lipschitz_of_hasCompactSupport
    [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {L : ℝ≥0}
    (hu : ∀ x y : M, edist (u x) (u y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hcs : HasCompactSupport u) :
    AEStronglyMeasurable
      (fun x : M => Real.sqrt
        (g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g u x)))
      (riemannianVolumeMeasure I M g) := by
  classical
  let K : Set M := tsupport u
  let S : Finset M :=
    (DifferentialGeometry.Integral.DivergenceTheorem.pouFinset_for_compactSet
      (I := I) (M := M) hcs.isCompact).toFinset
  let source : M → Set M := fun α => (chartAt H α).source
  let gram : M → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → M → ℝ :=
    fun α i j => (source α).piecewise
      (fun x => chartInvGramMatrix (I := I) g α x i j) (fun _ => 0)
  let part : M → Fin (Module.finrank ℝ E) → M → ℝ := fun α i x =>
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
      (scalarOnE (I := I) α u) (extChartAtExt (I := I) α x)
  let q : M → M → ℝ := fun α x =>
    ∑ i, ∑ j, gram α i j x * part α j x * part α i x
  let ρ : M → M → ℝ := fun α x => (chartAtlasPOU I M α) x
  let qsum : M → ℝ := fun x =>
    K.indicator (fun x => ∑ α ∈ S, ρ α x * q α x) x
  have hsource (α : M) : MeasurableSet (source α) := by
    simpa only [source] using (chartAt H α).open_source.measurableSet
  have hgram (α : M) (i j : Fin (Module.finrank ℝ E)) :
      Measurable (gram α i j) := by
    have hcont : ContinuousOn
        (fun x : M => chartInvGramMatrix (I := I) g α x i j) (source α) := by
      have h :=
        (chartInvGramMatrix_entry_contMDiffOn (I := I) g α i j).continuousOn
      simpa only [source, trivializationAt_baseSet_eq_chartAt_source] using h
    exact ContinuousOn.measurable_piecewise hcont continuous_const.continuousOn
      (hsource α)
  have hpart (α : M) (i : Fin (Module.finrank ℝ E)) :
      Measurable (part α i) := by
    unfold part DifferentialGeometry.Tensor.Coordinates.partialDeriv
    exact (measurable_fderiv_apply_const ℝ
      (scalarOnE (I := I) α u)
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)).comp
        (extChartAtExt_measurable (I := I) (α := α))
  have hq (α : M) : Measurable (q α) := by
    unfold q
    refine Finset.measurable_fun_sum Finset.univ fun i _ => ?_
    refine Finset.measurable_fun_sum Finset.univ fun j _ => ?_
    exact ((hgram α i j).mul (hpart α j)).mul (hpart α i)
  have hρ (α : M) : Measurable (ρ α) := by
    exact ((chartAtlasPOU I M α).contMDiff.continuous).measurable
  have hKmeas : MeasurableSet K := hcs.isCompact.isClosed.measurableSet
  have hqsum : Measurable qsum := by
    refine Measurable.indicator ?_ hKmeas
    refine Finset.measurable_fun_sum S fun α _ => ?_
    exact (hρ α).mul (hq α)
  have hsum_one (x : M) (hxK : x ∈ K) : ∑ α ∈ S, ρ α x = 1 := by
    have hsubset : (chartAtlasPOU I M).finsupport x ⊆ S := by
      intro α hα
      dsimp only [S]
      rw [Set.Finite.mem_toFinset]
      have hsupp : ((chartAtlasPOU I M).toPartitionOfUnity α) x ≠ 0 := by
        have h := hα
        change α ∈ (chartAtlasPOU I M).toPartitionOfUnity.finsupport x at h
        rw [PartitionOfUnity.mem_finsupport] at h
        simpa only [Function.mem_support] using h
      exact ⟨x, subset_tsupport _ hsupp, hxK⟩
    exact (chartAtlasPOU I M).sum_finsupport' x (Set.mem_univ x) hsubset
  have hqsum_eq : qsum =ᵐ[riemannianVolumeMeasure I M g]
      fun x => g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g u x) := by
    filter_upwards [DifferentialGeometry.Analysis.Sobolev.Chart.ae_mdiff_of_lip
      (I := I) (M := M) g hu] with x hxmd
    by_cases hxK : x ∈ K
    · have hterm : ∀ α ∈ S,
          ρ α x * q α x = ρ α x *
            g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g u x) := by
        intro α _
        by_cases hρα : ρ α x = 0
        · simp only [hρα, zero_mul]
        · have hxsupp : x ∈ Function.support (ρ α) := by
            simpa only [Function.mem_support] using hρα
          have hxsrc : x ∈ source α := by
            apply (chartAtlasPOU_isSubordinate I M) α
            exact subset_tsupport _ hxsupp
          have hbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
            rw [trivializationAt_baseSet_eq_chartAt_source]
            simpa only [source] using hxsrc
          have hxint : extChartAt I α x ∈ interior (extChartAt I α).target := by
            have hxext : x ∈ (extChartAt I α).source := by
              simpa only [extChartAt_source_eq_chartAt_source] using hxsrc
            exact extChartAt_target_subset_interior_of_boundaryless (I := I) α
              ((extChartAt I α).map_source hxext)
          congr 1
          dsimp only [q, gram, part]
          simp only [Set.piecewise_eq_of_mem (source α) _ _ hxsrc]
          rw [extChartAtExt_apply_of_mem (I := I) (α := α)]
          · exact (grad_norm_sq_chart (I := I) g α hxmd hxsrc).symm
          · simpa only [source] using hxsrc
      calc
        qsum x = ∑ α ∈ S, ρ α x * q α x := by
          simp only [qsum, Set.indicator_of_mem hxK]
        _ = ∑ α ∈ S, ρ α x *
            g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g u x) :=
          Finset.sum_congr rfl hterm
        _ = (∑ α ∈ S, ρ α x) *
            g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g u x) := by
          rw [Finset.sum_mul]
        _ = _ := by rw [hsum_one x hxK, one_mul]
    · have hux : u =ᶠ[𝓝 x] (fun _ : M => (0 : ℝ)) :=
        notMem_tsupport_iff_eventuallyEq.mp hxK
      have hzero : gradFun (I := I) g u x = 0 := by
        apply gradFun_eq_zero_of_mfderiv_eq_zero
        rw [hux.mfderiv_eq, mfderiv_const]
        rfl
      simp only [qsum, Set.indicator_of_notMem hxK, hzero, map_zero]
  exact (Real.continuous_sqrt.measurable.comp hqsum).aestronglyMeasurable.congr (by
    filter_upwards [hqsum_eq] with x hx
    simpa only [Function.comp_apply] using congrArg Real.sqrt hx)

private theorem gradFun_eq_zero_of_nonneg_of_eq_zero
    [T2Space M] [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} (hu : ∀ y : M, 0 ≤ u y)
    {x : M} (hx : u x = 0) : gradFun (I := I) g u x = 0 := by
  by_cases hd : MDifferentiableAt I 𝓘(ℝ) u x
  · have hmin : IsLocalMin u x := Eventually.of_forall fun y => by
      rw [hx]
      exact hu y
    exact gradFun_eq_zero_of_mfderiv_eq_zero g u
      (mfderiv_eq_zero_at_spatial_min hmin hd)
  · exact gradFun_eq_zero_of_mfderiv_eq_zero g u
      (mfderiv_zero_of_not_mdifferentiableAt hd)

private theorem isCompact_riemannianClosedBallOf_of_complete
    [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (p : M) (R : ℝ) : IsCompact (riemannianClosedBallOf g p R) := by
  by_cases hdim : Module.finrank ℝ E = 0
  · let _ : Subsingleton E := Module.finrank_zero_iff.mp hdim
    let _ : Subsingleton H := I.injective.subsingleton
    let _ : DiscreteTopology M := ChartedSpace.discreteTopology H M
    let _ : TotallyDisconnectedSpace M := inferInstance
    have hsingle : (riemannianClosedBallOf g p R).Subsingleton := by
      intro y hy z hz
      have hy' : riemannianEDistOf g p y ≤ ENNReal.ofReal R := hy
      have hz' : riemannianEDistOf g p z ≤ ENNReal.ofReal R := hz
      have hfiny : riemannianEDistOf g p y < ⊤ :=
        hy'.trans_lt ENNReal.ofReal_lt_top
      have hfinz : riemannianEDistOf g p z < ⊤ :=
        hz'.trans_lt ENNReal.ofReal_lt_top
      obtain ⟨γy, hγy0, hγy1, hγy, _⟩ := exists_lt_of_edistOf_lt (I := I) g hfiny
      obtain ⟨γz, hγz0, hγz1, hγz, _⟩ := exists_lt_of_edistOf_lt (I := I) g hfinz
      have hpy : p = y := by
        have hpre : IsPreconnected (γy '' Set.Icc (0 : ℝ) 1) :=
          isPreconnected_Icc.image γy hγy.continuousOn
        exact hpre.subsingleton ⟨0, by norm_num, hγy0⟩ ⟨1, by norm_num, hγy1⟩
      have hpz : p = z := by
        have hpre : IsPreconnected (γz '' Set.Icc (0 : ℝ) 1) :=
          isPreconnected_Icc.image γz hγz.continuousOn
        exact hpre.subsingleton ⟨0, by norm_num, hγz0⟩ ⟨1, by norm_num, hγz1⟩
      exact hpy.symm.trans hpz
    exact hsingle.isCompact
  · let _ : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
    let _ : IsManifold I 1 M := IsManifold.of_le (I := I) (n := ∞) (by decide)
    let _ : T2Space (TangentBundle I M) := inferInstance
    exact hg.closedEBall_isCompact p R

namespace Metric

theorem exists_lipschitz_cutoff
    [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (x : M) {r : ℝ} (hr : 0 < r) :
    ∃ η : M → ℝ, Continuous η ∧ (∀ y, η y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ y ∈ riemannianBallOf g x (r / 2), η y = 1) ∧
      Function.support η ⊆ riemannianBallOf g x r ∧
      HasWeakRiemannianGradLp (I := I) (M := M) g η
        (fun y => (gradFun (I := I) g η y : E)) ∧
      MemLp (fun y => Real.sqrt
        (g.inner y (gradFun (I := I) g η y) (gradFun (I := I) g η y)))
        2 (riemannianVolumeMeasure I M g) ∧
      (∀ y, Real.sqrt
        (g.inner y (gradFun (I := I) g η y) (gradFun (I := I) g η y)) ≤ 3 / r) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let ρ : ℝ := 4 * r / 3
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  let η : M → ℝ := riemDistTent g x hρ
  let L : ℝ≥0 := ⟨3 / r, by positivity⟩
  have hscale : 4 / ρ = 3 / r := by dsimp only [ρ]; field_simp [hr.ne']
  have hL : (⟨4 / ρ, div_nonneg (by norm_num) hρ.le⟩ : ℝ≥0) = L :=
    NNReal.eq hscale
  have hηlip : ∀ y z : M,
      edist (η y) (η z) ≤ (L : ℝ≥0∞) * riemannianEDistOf g y z := by
    intro y z
    simpa only [hL] using riemTent_lip g x hρ y z
  have hηrange (y : M) : η y ∈ Set.Icc (0 : ℝ) 1 :=
    riemTent_mem_Icc g x hρ y
  have hηbound (y : M) : ‖η y‖₊ ≤ (1 : ℝ≥0) := by
    exact_mod_cast (show ‖η y‖ ≤ (1 : ℝ) by
      rw [Real.norm_eq_abs, abs_of_nonneg (hηrange y).1]
      exact (hηrange y).2)
  have hηcont : Continuous η := intrinsic_lip_cont g hηlip
  have hηsupp : Function.support η ⊆ riemannianBallOf g x r := by
    have hrad : 3 * ρ / 4 = r := by dsimp only [ρ]; ring
    simpa only [hrad, riemannianBallOf] using riemTent_support g x hρ
  have hball : IsCompact (riemannianClosedBallOf g x r) :=
    isCompact_riemannianClosedBallOf_of_complete g hg x r
  have hballsub : riemannianBallOf g x r ⊆ riemannianClosedBallOf g x r := by
    intro y hy
    change riemannianEDistOf g x y < ENNReal.ofReal r at hy
    exact hy.le
  have hηcs : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact hball (hηsupp.trans hballsub)
  have hgrad (y : M) : Real.sqrt
      (g.inner y (gradFun (I := I) g η y) (gradFun (I := I) g η y)) ≤ 3 / r :=
    Geometry.Riemannian.grad_norm_le_lip_all g hηlip
  have hηzero (y : M) (hy : y ∉ riemannianBallOf g x r) :
      gradFun (I := I) g η y = 0 := by
    have hz : η y = 0 := by
      by_contra hz
      exact hy (hηsupp hz)
    exact gradFun_eq_zero_of_nonneg_of_eq_zero g (fun z => (hηrange z).1) hz
  have hgradcs : HasCompactSupport (fun y : M => Real.sqrt
      (g.inner y (gradFun (I := I) g η y) (gradFun (I := I) g η y))) := by
    refine HasCompactSupport.of_support_subset_isCompact hball ?_
    intro y hy
    by_contra hout
    have hyout : y ∉ riemannianBallOf g x r := fun hin => hout (hballsub hin)
    exact hy (by simp only [hηzero y hyout, map_zero, Real.sqrt_zero])
  have hgrad2 : MemLp (fun y : M => Real.sqrt
      (g.inner y (gradFun (I := I) g η y) (gradFun (I := I) g η y)))
      2 (riemannianVolumeMeasure I M g) := by
    let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
      riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
    refine hgradcs.memLp_of_bound ?_ (3 / r) ?_
    · exact grad_norm_aesm_of_lipschitz_of_hasCompactSupport g hηlip hηcs
    · exact Filter.Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact hgrad y
  refine ⟨η, hηcont, hηrange, ?_, hηsupp, ?_, hgrad2, hgrad⟩
  · intro y hy
    apply riemTent_eq_one g x hρ
    exact hy.le.trans (ENNReal.ofReal_le_ofReal (by dsimp only [ρ]; linarith))
  · exact hasWeakRiemannianGradLp_of_lipschitz_of_hasCompactSupport
      g hηlip hηbound hηcs

end Metric

end DifferentialGeometry.Geometry

end

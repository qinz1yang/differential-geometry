module

public import DifferentialGeometry.Geometry.Connection.DifferenceJets
public import DifferentialGeometry.Geometry.Curvature.ConnectionDifferenceBounds
public import DifferentialGeometry.Geometry.Curvature.DerivativeBounds
public import DifferentialGeometry.Geometry.Curvature.Bounds.MetricDerivatives
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Restriction
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormCompatibility
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.SmoothCompatibility
public import DifferentialGeometry.Geometry.Metric.Construction.OpenExtension
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Self
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Invariance
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
public import DifferentialGeometry.Geometry.Metric.BilinearPerturbation
public import DifferentialGeometry.Geometry.Metric.DerivativeScaleENorm
public import DifferentialGeometry.Geometry.Coordinates.TensorRegularity

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Tensor DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.RicciFlow.StandardCap
abbrev ReferenceCurvatureBounds.E3 := EuclideanSpace ℝ (Fin 3)
private local instance (U : Opens ReferenceCurvatureBounds.E3) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 3) U.isOpen)

private theorem actual_reference_jet_restriction (U : Opens ReferenceCurvatureBounds.E3) (j : ℕ) (x : U) :
    Real.sqrt (normSq0S (metric.restrictOpen U) x (4 + j)
      (iterCov (metric.restrictOpen U) 4 (metricRm04 (metric.restrictOpen U)) j x)) =
    Real.sqrt (normSq0S metric (x : ReferenceCurvatureBounds.E3) (4 + j) (iterCov metric 4 (metricRm04 metric) j (x : ReferenceCurvatureBounds.E3))) := by
  have hr : metricRm04 (metric.restrictOpen U) = restrictOpen0S 4 (V := U) (metricRm04 metric) := by
    apply DFunLike.ext
    intro q
    apply tensor0SSpace_ext (I := 𝓡 3) 4 q
    intro w
    have ht := metricRm04StandardAt_restrictOpen metric U q (w 0) (w 1) (w 2) (w 3)
    simp only [mfderiv_subtype_val_apply] at ht
    have hw : vec4 (w 0) (w 1) (w 2) (w 3) = w := by
      funext i
      fin_cases i <;> rfl
    change metricRm04 (metric.restrictOpen U) q (vec4 (w 0) (w 1) (w 2) (w 3)) =
      metricRm04 metric (q : ReferenceCurvatureBounds.E3) (vec4 (w 0) (w 1) (w 2) (w 3)) at ht
    rw [hw] at ht
    exact ht
  rw [hr, iter_cov_restrict_open, normSq0S_restrictOpen_apply]
  rfl

private theorem finite_budget (A : ℕ → ℝ) (hA : ∀ s, 0 ≤ A s) (j : ℕ) :
    ∃ a > 0, ∀ s ≤ j, A s ≤ a := by
  have hn := Finset.sum_nonneg (s := Finset.range (j + 1)) (fun s _ => hA s)
  refine ⟨1 + ∑ s ∈ Finset.range (j + 1), A s, by linarith, ?_⟩
  intro s hs
  have h := Finset.single_le_sum (s := Finset.range (j + 1)) (fun t _ => hA t)
    (Finset.mem_range.mpr (by omega : s < j + 1))
  linarith

private theorem lowered_curvature_bound (j : ℕ) (ell B : ℝ) (hell : 0 < ell) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ (U : Opens ReferenceCurvatureBounds.E3) (g : SmoothRiemannianMetric (𝓡 3) U) (q : U),
      (∀ v : TangentSpace (𝓡 3) q, ell * (metric.restrictOpen U).inner q v v ≤ g.inner q v v) →
      (∀ s ≤ j + 2, metricDerivNorm s g (metric.restrictOpen U) (metric.restrictOpen U) q ≤ B) →
      Real.sqrt (normSq0S (metric.restrictOpen U) q (4 + j)
        (iterCov (metric.restrictOpen U) 4
          (CovariantDerivative.rm04Section (metric.restrictOpen U) (metricCov g) (metricCov_smooth g)) j q)) ≤ C := by
  choose A hA hAb using fun s : ℕ =>
    exists_connection_difference_derivative_bound_on_opens metric s ell B hell hB
  obtain ⟨a, ha, hbudget⟩ := finite_budget A (fun s => (hA s).le) (j + 1)
  obtain ⟨K, hK, hcap⟩ := exists_pos_bound_iterCov_metricRm04 j
  obtain ⟨C, hC, hbound⟩ := exists_iterCov_rm04Section_uniform_bound_on_opens (E := ReferenceCurvatureBounds.E3) j a K ha.le hK.le
  refine ⟨C, hC, ?_⟩
  intro U g q hl hj
  apply hbound U (metric.restrictOpen U) g q
  · rw [actual_reference_jet_restriction]
    exact hcap (q : ReferenceCurvatureBounds.E3)
  · intro s hs
    exact (hAb s U g q hl (fun t ht => hj t (by omega))).trans (hbudget s hs)

private theorem varying_metric_jet_bound (U : Opens ReferenceCurvatureBounds.E3)
    (g : SmoothRiemannianMetric (𝓡 3) U) (q : U) (s : ℕ) (B : ℝ)
    (hj : metricDerivNorm s g (metric.restrictOpen U) (metric.restrictOpen U) q ≤ B) :
    Real.sqrt (normSq0S (metric.restrictOpen U) q (2 + s)
      (iterCov (metric.restrictOpen U) 2 (metricTensorField g) s q)) ≤ Real.sqrt 3 + B := by
  let G := metric.restrictOpen U
  obtain ⟨b, hb⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis G q
  have hi := metricInverseInBasis_identity_of_orthonormal G b hb
  rw [← metricCovDerivNorm_eq_iterCov g G s b hi]
  have h := covNorm_le_add s g G G q
  have hs : metricCovDerivNorm s G G q ≤ Real.sqrt 3 := by
    cases s with
    | zero => simpa using (metricCovDerivNorm_self_zero G q).le
    | succ s => rw [covNorm_self_succ]; positivity
  linarith only [h, hs, hj]

theorem exists_pos_bound_reference_curvature_derivative_of_metric_jets_on_opens
    (j : ℕ) (ell B : ℝ) (hell : 0 < ell) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ (U : Opens ReferenceCurvatureBounds.E3) (g : SmoothRiemannianMetric (𝓡 3) U) (q : U),
      (∀ v : TangentSpace (𝓡 3) q, ell * (metric.restrictOpen U).inner q v v ≤ g.inner q v v) →
      (∀ s ≤ j + 2, metricDerivNorm s g (metric.restrictOpen U) (metric.restrictOpen U) q ≤ B) →
      Real.sqrt (normSq0S (metric.restrictOpen U) q (4 + j)
        (iterCov (metric.restrictOpen U) 4 (metricRm04 g) j q)) ≤ C := by
  choose P hP hPb using fun s : ℕ => lowered_curvature_bound s ell B hell hB
  obtain ⟨K, hK, hbound⟩ := exists_iterCov_metricRm04_relowering_bound_on_opens (E := ReferenceCurvatureBounds.E3) j
  let H := Real.sqrt 3 + B
  have hH : 0 ≤ H := add_nonneg (Real.sqrt_nonneg _) hB
  let S : ℝ := ∑ c ∈ Finset.range (j + 1), (j.choose c : ℝ) * P c * H
  have hS : 0 ≤ S := Finset.sum_nonneg fun c _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hP c).le) hH
  refine ⟨1 + K * S, by positivity, ?_⟩
  intro U g q hl hj
  have h := hbound U (metric.restrictOpen U) g q
  dsimp only at h
  have hs : (∑ c ∈ Finset.range (j + 1), (j.choose c : ℝ) *
      Real.sqrt (normSq0S (metric.restrictOpen U) q (4 + c)
        (iterCov (metric.restrictOpen U) 4
          (CovariantDerivative.rm04Section (metric.restrictOpen U) (metricCov g) (metricCov_smooth g)) c q)) *
      Real.sqrt (normSq0S (metric.restrictOpen U) q (2 + (j - c))
        (iterCov (metric.restrictOpen U) 2 (metricTensorField g) (j - c) q))) ≤ S := by
    apply Finset.sum_le_sum
    intro c hc
    have hcj := Finset.mem_range.mp hc
    have hp := hPb c U g q hl (fun s hs => hj s (by omega))
    have hm := varying_metric_jet_bound U g q (j - c) B (hj (j - c) (by omega))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)) hm
      (Real.sqrt_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hP c).le)
  have hs' := mul_le_mul_of_nonneg_left hs hK.le
  linarith only [h, hs']

private theorem exists_reference_curvature_budget (j : ℕ) :
    ∃ A > 0, ∀ s ≤ j, ∀ x : ReferenceCurvatureBounds.E3,
      Real.sqrt (normSq0S metric x (4 + s)
        (iterCov metric 4 (metricRm04 metric) s x)) ≤ A := by
  choose A hA hAb using fun s : ℕ => exists_pos_bound_iterCov_metricRm04 s
  let Aall : ℝ := 1 + ∑ s ∈ Finset.range (j + 1), A s
  have hAall : 0 < Aall := by
    dsimp only [Aall]
    have hsum : 0 ≤ ∑ s ∈ Finset.range (j + 1), A s :=
      Finset.sum_nonneg fun s _ => (hA s).le
    linarith
  refine ⟨Aall, hAall, ?_⟩
  intro s hs x
  have hmem : s ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hs)
  have hle : A s ≤ ∑ t ∈ Finset.range (j + 1), A t :=
    Finset.single_le_sum (fun t _ => (hA t).le) hmem
  exact (hAb s x).trans (by dsimp only [Aall]; linarith)

private theorem curvDerivNorm_eq_sqrt_normSq0S
    {M : Type*} [TopologicalSpace M] [ChartedSpace ReferenceCurvatureBounds.E3 M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 3) M) (j : ℕ) (x : M) :
    curvDerivNorm j g x =
      Real.sqrt (normSq0S g x (4 + j) (iterCov g 4 (metricRm04 g) j x)) := by
  rw [← curvatureDerivativeNorm_eq_curvDerivNorm, curvatureDerivativeNorm]
  change tensor0SFiberNorm g x (4 + j)
    (iteratedMetricCovariantDerivative g 4 (metricRm04 g) j x) =
    Real.sqrt (normSq0S g x (4 + j) (iterCov g 4 (metricRm04 g) j x))
  rw [iteratedMetricCovariantDerivative_eq_iterCov]
  rfl

private theorem exists_global_extension_intrinsic
    (j : ℕ) (ell B : ℝ) (hell : 0 < ell) (hB : 0 ≤ B) :
    ∃ (D B' : ℝ), 1 ≤ D ∧ 0 ≤ B' ∧
      ∀ (U : Opens ReferenceCurvatureBounds.E3)
        (g : SmoothRiemannianMetric (𝓡 3) U) (q : U),
        (∀ v : TangentSpace (𝓡 3) q,
          ell * (metric.restrictOpen U).inner q v v ≤ g.inner q v v) →
        (∀ s ≤ j + 2, metricDerivNorm s g (metric.restrictOpen U)
          (metric.restrictOpen U) q ≤ B) →
        ∃ (g' : SmoothRiemannianMetric (𝓡 3) ReferenceCurvatureBounds.E3)
          (V : Opens ReferenceCurvatureBounds.E3),
          (q : ReferenceCurvatureBounds.E3) ∈ V ∧
            (V : Set ReferenceCurvatureBounds.E3) ⊆ U ∧
          (∀ v : TangentSpace (𝓡 3) q,
            D⁻¹ * metric.inner q v v ≤ g'.inner q v v ∧
              g'.inner q v v ≤ D * metric.inner q v v) ∧
          (∀ s ≤ j + 2, metricCovDerivNorm s g' metric q ≤ B') ∧
          curvDerivNorm j g' q = curvDerivNorm j g q := by
  refine ⟨max 1 (max ell⁻¹ (1 + B)), B + Real.sqrt 3, le_max_left _ _, by positivity, ?_⟩
  intro U g q hl hj
  let D : ℝ := max 1 (max ell⁻¹ (1 + B))
  have hD : 1 ≤ D := le_max_left _ _
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hinv : D⁻¹ ≤ ell := (inv_le_comm₀ hDpos hell).2
    ((le_max_left _ _).trans (le_max_right _ _))
  have hupper : 1 + B ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨g', V, hKV, hVU, hg'V, _hout⟩ :=
    exists_smooth_metric_agrees_on_neighborhood_of_is_compact
      (I := 𝓡 3) (M := ReferenceCurvatureBounds.E3)
      metric U g (K := ({(q : ReferenceCurvatureBounds.E3)} : Set ReferenceCurvatureBounds.E3))
      isCompact_singleton (by
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact q.2)
  have hqV : (q : ReferenceCurvatureBounds.E3) ∈ V := hKV (by simp)
  have hbil : ∀ v : TangentSpace (𝓡 3) q,
      D⁻¹ * metric.inner q v v ≤ g'.inner q v v ∧
        g'.inner q v v ≤ D * metric.inner q v v := by
    intro v
    have hv : 0 ≤ (metric.restrictOpen U).inner q v v :=
      metric_inner_self_nonneg (metric.restrictOpen U) q v
    have hlow : ell * (metric.restrictOpen U).inner q v v ≤ g.inner q v v := hl v
    have hup : g.inner q v v ≤ (1 + B) * (metric.restrictOpen U).inner q v v :=
      (inner_bounds_of_metricDerivNorm_le (metric.restrictOpen U) g q
        (hj 0 (by omega)) v).2
    have hgq : g'.inner q v v = g.inner q v v := hg'V q hqV v v
    constructor
    · rw [hgq]
      calc D⁻¹ * metric.inner q v v
          = D⁻¹ * (metric.restrictOpen U).inner q v v := by
            rw [SmoothRiemannianMetric.restrictOpen_inner]
        _ ≤ ell * (metric.restrictOpen U).inner q v v :=
            mul_le_mul_of_nonneg_right hinv hv
        _ ≤ g.inner q v v := hlow
    · rw [hgq]
      calc g.inner q v v ≤ (1 + B) * (metric.restrictOpen U).inner q v v := hup
        _ ≤ D * (metric.restrictOpen U).inner q v v :=
            mul_le_mul_of_nonneg_right hupper hv
        _ = D * metric.inner q v v := by
            rw [SmoothRiemannianMetric.restrictOpen_inner]
  have hgV : g'.restrictOpen V = g.restrictOpenOfSubset hVU := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [SmoothRiemannianMetric.restrictOpen_inner]
    change g'.inner (x : ReferenceCurvatureBounds.E3) v w =
      g.inner (Opens.inclusion hVU x) v w
    exact hg'V (x : ReferenceCurvatureBounds.E3) x.2 v w
  have hGV : metric.restrictOpen V = (metric.restrictOpen U).restrictOpenOfSubset hVU :=
    (SmoothRiemannianMetric.restrictOpen_flat metric hVU).symm
  have hjet_open (s : ℕ) : metricDerivNorm s g' metric metric q =
      metricDerivNorm s g (metric.restrictOpen U) (metric.restrictOpen U) q := by
    have h1 := metricDerivNorm_restrictOpen (I := 𝓡 3) g' metric metric V s
      ⟨(q : ReferenceCurvatureBounds.E3), hqV⟩
    have h2 := metricDerivNorm_flat (I := 𝓡 3) (M := ReferenceCurvatureBounds.E3) hVU
      g (metric.restrictOpen U) (metric.restrictOpen U) s ⟨q, hqV⟩
    rw [← h1, hgV, hGV, h2]
    rfl
  have hcov (s : ℕ) : metricCovDerivNorm s g' metric q ≤
      metricDerivNorm s g' metric metric q + metricCovDerivNorm s metric metric q := by
    unfold metricCovDerivNorm metricDerivNorm metricDiffCovDerivAt
    have h := sqrt_normSq0S_add_le (I := 𝓡 3) metric q (s + 2)
      (metricCovDeriv (I := 𝓡 3) g' metric s q -
        metricCovDeriv (I := 𝓡 3) metric metric s q)
      (metricCovDeriv (I := 𝓡 3) metric metric s q)
    simpa only [sub_add_cancel] using h
  have hself (s : ℕ) : metricCovDerivNorm s metric metric q ≤ Real.sqrt 3 := by
    cases s with
    | zero =>
        rw [metricCovDerivNorm_self_zero]
        norm_num [ReferenceCurvatureBounds.E3]
    | succ s =>
        rw [covNorm_self_succ]
        positivity
  have hjet : ∀ s ≤ j + 2, metricCovDerivNorm s g' metric q ≤ B + Real.sqrt 3 := by
    intro s hs
    have h1 := hcov s
    have h2 := hjet_open s
    have h3 := hself s
    have h4 := hj s hs
    linarith
  have hcurv : curvDerivNorm j g' q = curvDerivNorm j g q := by
    have h1 := curvDerivNorm_restrictOpen (I := 𝓡 3) g' V j
      ⟨(q : ReferenceCurvatureBounds.E3), hqV⟩
    have h2 := curvDerivNorm_restrictOpenOfSubset (I := 𝓡 3) (M := ReferenceCurvatureBounds.E3)
      hVU g j ⟨q, hqV⟩
    rw [← h1, hgV, h2]
    rfl
  exact ⟨g', V, hqV, hVU, hbil, hjet, hcurv⟩

theorem exists_pos_bound_intrinsic_curvature_derivative_of_metric_jets_on_opens
    (j : ℕ) (ell B : ℝ) (hell : 0 < ell) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ (U : Opens ReferenceCurvatureBounds.E3) (g : SmoothRiemannianMetric (𝓡 3) U) (q : U),
      (∀ v : TangentSpace (𝓡 3) q, ell * (metric.restrictOpen U).inner q v v ≤ g.inner q v v) →
      (∀ s ≤ j + 2, metricDerivNorm s g (metric.restrictOpen U) (metric.restrictOpen U) q ≤ B) →
      Real.sqrt (normSq0S g q (4 + j) (iterCov g 4 (metricRm04 g) j q)) ≤ C := by
  obtain ⟨D, B', hD, hB', hext⟩ := exists_global_extension_intrinsic j ell B hell hB
  obtain ⟨A, hA, hAbound⟩ := exists_reference_curvature_budget j
  obtain ⟨C, hC, hbound⟩ :=
    exists_pos_bound_intrinsic_curvature_derivative_of_metric_jets
      (I := 𝓡 3) (M := ReferenceCurvatureBounds.E3) j D B' A hD hB' hA.le
  refine ⟨C, hC, ?_⟩
  intro U g q hl hj
  obtain ⟨g', V, hqV, hVU, hbil, hjet, hcurv⟩ := hext U g q hl hj
  have h := hbound metric g' q hbil hjet (fun s hs => hAbound s hs q)
  rw [← curvDerivNorm_eq_sqrt_normSq0S g' j q, hcurv,
    curvDerivNorm_eq_sqrt_normSq0S g j q] at h
  exact h

end DifferentialGeometry.RicciFlow.StandardCap

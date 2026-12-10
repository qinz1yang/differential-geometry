module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricComparison
public import DifferentialGeometry.Geometry.Metric.Family.ClosedIntervalLipschitz
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricCovariantBounds
public import DifferentialGeometry.Geometry.Metric.Convergence.Time.Lipschitz
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

public section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.RicciFlow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem metric_cov_evolution_constant_mono (C B s T A : ℝ) (hsT : s ≤ T) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Bounds.metricCovOrderEvolutionConstant C B s A ≤ DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Bounds.metricCovOrderEvolutionConstant C B T A := by
  unfold DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Bounds.metricCovOrderEvolutionConstant DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Bounds.metricCovOrderEvolutionAlpha DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Bounds.metricCovOrderEvolutionBeta
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_right
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsT (by positivity))
  · positivity

private theorem exists_local_closed_metric_covariant_bounds
    (U : Set M) (hU : IsOpen U) (R : SmoothRiemannianMetric I M)
    (N : ℕ) (T Λ K : ℝ) (hΛ : 1 ≤ Λ) (hK : 0 ≤ K)
    (A : ℕ → ℝ) (hA : ∀ q, 1 ≤ q → q ≤ N → 0 ≤ A q) :
    ∃ C : ℕ → ℝ, (∀ q, 0 ≤ C q) ∧
      ∀ (D : Analysis.TimeInterval.RealTimeInterval) (θ : ℝ), 0 ≤ θ → θ ≤ T → Ioo 0 θ ⊆ D.regular →
      ∀ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M), IsSolutionOn S D →
        (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
            (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
              (S.metric p.1) x₀ p.2 i j)
            (Icc 0 θ ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) →
        (∀ t ∈ Icc 0 θ, MetricUniformEquivalentOn U R (S.metric t) Λ) →
        (∀ q, 1 ≤ q → q ≤ N → ∀ x ∈ U,
          metricCovDerivNorm q (S.metric 0) R x ≤ A q) →
        DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.MovingShiBoundOn U 0 θ (fun _ t => S.metric t) N K →
        ∀ q, 1 ≤ q → q ≤ N → ∀ t ∈ Icc 0 θ, ∀ x ∈ U,
          metricCovDerivNorm q (S.metric t) R x ≤ C q := by
  classical
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let Good := fun (D : Analysis.TimeInterval.RealTimeInterval) (θ : ℝ) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) =>
    IsSolutionOn S D ∧
      (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
            (S.metric p.1) x₀ p.2 i j)
          (Icc 0 θ ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) ∧
      (∀ t ∈ Icc 0 θ, MetricUniformEquivalentOn U R (S.metric t) Λ) ∧
      (∀ q, 1 ≤ q → q ≤ N → ∀ x ∈ U,
        metricCovDerivNorm q (S.metric 0) R x ≤ A q) ∧
      DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.MovingShiBoundOn U 0 θ (fun _ t => S.metric t) N K
  have hb : ∀ q : ℕ, q ≤ N → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (D : Analysis.TimeInterval.RealTimeInterval) (θ : ℝ), 0 ≤ θ → θ ≤ T → Ioo 0 θ ⊆ D.regular →
      ∀ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M), Good D θ S →
        1 ≤ q → ∀ t ∈ Icc 0 θ, ∀ x ∈ U,
          metricCovDerivNorm q (S.metric t) R x ≤ C := by
    intro q
    induction q using Nat.strong_induction_on with
    | ind q ih =>
      intro hqN
      by_cases hq : q = 0
      · subst q
        exact ⟨0, le_rfl, fun _ _ _ _ _ _ _ h => (by omega)⟩
      · let Cg := fun r => if hr : r < q then (ih r hr (by omega)).choose else 0
        have hCg (r : ℕ) (hr : r < q) : 0 ≤ Cg r ∧
            ∀ (D : Analysis.TimeInterval.RealTimeInterval) (θ : ℝ), 0 ≤ θ → θ ≤ T → Ioo 0 θ ⊆ D.regular →
            ∀ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M), Good D θ S →
              1 ≤ r → ∀ t ∈ Icc 0 θ, ∀ x ∈ U,
                metricCovDerivNorm r (S.metric t) R x ≤ Cg r := by
          simpa only [Cg, dite_eq_left hr] using (ih r hr (by omega)).choose_spec
        let cf := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.ricTowerCoeffs (Module.finrank ℝ E) q Λ Cg K
        refine ⟨DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Bounds.metricCovOrderEvolutionConstant cf.slope cf.offset T (A q),
          Real.sqrt_nonneg _, ?_⟩
        intro D θ hθ hθT hreg S hS hqpos t ht x hx
        obtain ⟨hSol, hgram, hequiv, hinit, hShi⟩ := hS
        have hbound := metricCovOrderBound_stage_closed S hSol θ hθ hreg hgram R U hU
          q hqpos Λ hΛ hequiv Cg
          (fun r hr hrq s hs y hy =>
            (hCg r hrq).2 D θ hθ hθT hreg S ⟨hSol, hgram, hequiv, hinit, hShi⟩
              hr s hs y hy)
          K hK (fun r hr => hShi r (hr.trans hqN)) (A q) (hA q hqpos hqN)
          (hinit q hqpos hqN) t ht x hx
        exact hbound.trans (metric_cov_evolution_constant_mono cf.slope cf.offset θ T (A q) hθT)
  let C := fun q => if hq : q ≤ N then (hb q hq).choose else 0
  refine ⟨C, ?_, ?_⟩
  · intro q
    by_cases hq : q ≤ N
    · simpa only [C, dite_eq_left hq] using (hb q hq).choose_spec.1
    · simp only [C, dite_eq_right hq, le_rfl]
  · intro D θ hθ hθT hreg S hS hgram hequiv hinit hShi q hq hqN
    simpa only [C, dite_eq_left hqN] using
      (hb q hqN).choose_spec.2 D θ hθ hθT hreg S ⟨hS, hgram, hequiv, hinit, hShi⟩ hq

theorem exists_metricDerivNormSupOn_time_lipschitz_of_finite_ricci_bounds
    (U : Set M) (hU : IsOpen U) (R : SmoothRiemannianMetric I M)
    (N : ℕ) (T Λ K : ℝ) (hΛ : 1 ≤ Λ) (hK : 0 ≤ K)
    (A : ℕ → ℝ) (hA : ∀ q, 1 ≤ q → q ≤ N → 0 ≤ A q) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ (D : Analysis.TimeInterval.RealTimeInterval) (θ : ℝ), 0 ≤ θ → θ ≤ T → Ioo 0 θ ⊆ D.regular →
      ∀ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M), IsSolutionOn S D →
        (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
            (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
              (S.metric p.1) x₀ p.2 i j)
            (Icc 0 θ ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) →
        (∀ t ∈ Icc 0 θ, MetricUniformEquivalentOn U R (S.metric t) Λ) →
        (∀ q, 1 ≤ q → q ≤ N → ∀ x ∈ U,
          metricCovDerivNorm q (S.metric 0) R x ≤ A q) →
        DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.MovingShiBoundOn U 0 θ (fun _ t => S.metric t) N K →
        ∀ V : Set M, V ⊆ U → ∀ s ∈ Icc 0 θ, ∀ t ∈ Icc 0 θ,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn V N (S.metric s) (S.metric t) R ≤ L * |s - t| := by
  classical
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨C, hC, hCbound⟩ := exists_local_closed_metric_covariant_bounds U hU R N T Λ K hΛ hK A hA
  let cf := fun q => DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.ricTowerCoeffs (Module.finrank ℝ E) q Λ C K
  let Lq := fun q => if q = 0 then 2 * Λ * K else 2 * ((cf q).slope * C q + (cf q).offset)
  have hLq (q : ℕ) : 0 ≤ Lq q := by
    by_cases hq : q = 0
    · simp only [Lq, ite_eq_left hq]
      positivity
    · have hc := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.ricCoeffs_nonneg (Module.finrank ℝ E) q Λ C K hΛ hK
      simp only [Lq, ite_eq_right hq]
      exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hc.1 (hC q)) hc.2)
  refine ⟨∑ q ∈ Finset.range (N + 1), Lq q, Finset.sum_nonneg (fun q _ => hLq q), ?_⟩
  intro D θ hθ hθT hreg S hS hgram hequiv hinit hShi V hVU s hs t ht
  have hnorm := hCbound D θ hθ hθT hreg S hS hgram hequiv hinit hShi
  apply DifferentialGeometry.Geometry.Metric.Convergence.Time.metricDerivNormSupOn_le_of_forall V N _ _ R _
    (mul_nonneg (Finset.sum_nonneg (fun q _ => hLq q)) (abs_nonneg _))
  intro q hq x hx
  let Ev := fun r (y : M) => (-2 : ℝ) • DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.nablaRicReal (fun _ u => S.metric u) R q 0 r y
  have hev : ∀ y ∈ U, ∀ r ∈ Ioo 0 θ, ∀ v : Fin (q + 2) → TangentSpace I y,
      HasDerivAt (fun u => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (S.metric u) R q y v) (Ev r y v) r := by
    intro y _ r hr v
    have hwin : ∀ _i : ℕ, Icc r r ⊆ D.regular := by
      intro _ z hz
      have he : z = r := le_antisymm hz.2 hz.1
      exact he ▸ hreg hr
    exact DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.hevComp_of_solutions (I := I) (N := q) (gRef := R)
      (fun _ => D) (fun _ => S) (fun _ => hS) (fun _ _ => rfl) hwin
      (fun _ => DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Solution.solutionTowerSwap_regularity R S hS q (fun {z} hz => D.regular_isOpen.mem_nhds hz))
      0 y r ⟨le_rfl, le_rfl⟩ v
  have hEv : ∀ y ∈ U, ∀ r ∈ Ioo 0 θ,
      Real.sqrt (normSq0S R y (q + 2) (Ev r y)) ≤ Lq q := by
    intro y hy r hr
    have hrc : r ∈ Icc 0 θ := Ioo_subset_Icc_self hr
    dsimp only [Ev]
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.sqrt_normSq0S_smul, show |(-2 : ℝ)| = 2 by norm_num]
    by_cases hzero : q = 0
    · subst q
      simp only [Lq, ite_eq_left rfl]
      have hcomp := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.sqrt_normSq0S_le_of_metric_equiv (g := S.metric r) (h := R) y 2 hΛ
        (fun v => (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricUniformEquivalentOn_symm (hequiv r hrc)).2 y hy v)
        (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.nablaRicReal (fun _ u => S.metric u) R 0 0 r y)
      rw [Real.sqrt_sq (zero_le_one.trans hΛ)] at hcomp
      have hh := hShi 0 (Nat.zero_le N) 0 r hrc y hy
      have hn : Real.sqrt (normSq0S (S.metric r) y 2
          (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.nablaRicReal (fun _ u => S.metric u) R 0 0 r y)) ≤ K := hh
      nlinarith
    · have hc := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.ricCoeffs_nonneg (Module.finrank ℝ E) q Λ C K hΛ hK
      have hh := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.ric_bound_field_on (I := I) (gSeq := fun _ u => S.metric u)
        (gRef := R) hU q (Nat.one_le_iff_ne_zero.mpr hzero) Λ hΛ
        (fun _ => hequiv) C
        (fun a ha haq _ u hu z hz => hnorm a ha (by omega) u hu z hz)
        K hK (fun a ha => hShi a (ha.trans hq)) 0 r hrc y hy
      have hh' := hh.trans (add_le_add
        (mul_le_mul_of_nonneg_left (hnorm q (by omega) hq r hrc y hy) hc.1) le_rfl)
      simp only [Lq, ite_eq_right hzero]
      exact mul_le_mul_of_nonneg_left hh' (by norm_num)
  have hlip := Geometry.Metric.metricDerivNorm_le_of_closed_evolution S.metric 0 θ hgram R q Ev U
    (Lq q) (hLq q) hev hEv s hs t ht x (hVU hx)
  have hsum : Lq q ≤ ∑ a ∈ Finset.range (N + 1), Lq a :=
    Finset.single_le_sum (fun a _ => hLq a) (Finset.mem_range.mpr (by omega))
  exact hlip.trans (mul_le_mul_of_nonneg_right hsum (abs_nonneg _))

private theorem ricci_quadratic_form_bound_of_movingRicci
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : ℝ) (x : M)
    {K : ℝ} (hK : Real.sqrt (normSq0S (S.metric t) x 2
      (Bounds.ricCovTower (S.metric t) (S.metric t) 0 x)) ≤ K)
    (v : TangentSpace I x) :
    |ricciTensor (S.metric t) x v v| ≤ K * (S.metric t).inner x v v := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (S.metric t) x
  have hh := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.abs_apply_le_sqrt_normSq0S (S.metric t) x 2 basis hON
    (Bounds.ricCovTower (S.metric t) (S.metric t) 0 x) (vec2 v v)
  have he : Bounds.ricCovTower (S.metric t) (S.metric t) 0 x (vec2 v v) =
      ricciTensor (S.metric t) x v v := by
    change DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection
      (leviCivitaConnection (S.metric t))
      (leviCivitaConnection_contMDiffCovariantDerivativeLocally (S.metric t))
      x (vec2 v v) = _
    rw [DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection_apply]
    exact metricRicciAt_apply_eq_ricciTensor (S.metric t) x v v
  rw [he] at hh
  have hn := metric_inner_self_nonneg (S.metric t) x v
  simpa only [vec2, Fin.prod_univ_two, ite_self, Real.mul_self_sqrt hn] using
    hh.trans (mul_le_mul_of_nonneg_right hK (by positivity))

private theorem metricUniformEquivalentOn_of_initial_movingRicci_bound
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (U : Set M) (R : SmoothRiemannianMetric I M) {θ T Λ K : ℝ}
    (hθ : 0 ≤ θ) (hθT : θ ≤ T) (hK : 0 ≤ K)
    (hslab : Icc 0 θ ⊆ D.carrier) (hreg : Ioo 0 θ ⊆ D.regular)
    (hinit : MetricUniformEquivalentOn U R (S.metric 0) Λ)
    (hRic : ∀ t ∈ Icc 0 θ, ∀ x ∈ U,
      Real.sqrt (normSq0S (S.metric t) x 2
        (Bounds.ricCovTower (S.metric t) (S.metric t) 0 x)) ≤ K) :
    ∀ t ∈ Icc 0 θ,
      MetricUniformEquivalentOn U R (S.metric t) (Λ * Real.exp (2*K*T)) := by
  intro t ht
  have hT : 0 ≤ T := hθ.trans hθT
  have hexp : 1 ≤ Real.exp (2*K*T) := Real.one_le_exp (by positivity)
  apply hinit.trans
  refine ⟨hexp, ?_⟩
  intro x hx v
  have hpde := metricPDE_Icc S hS hslab hreg
  have hh := metric_equiv_Icc_on_of_abs_ricciTensor_le S.metric U hpde
    (fun t ht x hx v => ricci_quadratic_form_bound_of_movingRicci S t x (hRic t ht x hx) v)
    t ht x hx v
  have htime : t ≤ T := ht.2.trans hθT
  have hn := metric_inner_self_nonneg (S.metric 0) x v
  constructor
  · have hscale : (Real.exp (2*K*T))⁻¹ ≤ Real.exp (-(2*K*t)) := by
      rw [← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by nlinarith)
    exact (mul_le_mul_of_nonneg_right hscale hn).trans (by simpa only [sub_zero] using hh.1)
  · have hupper : (S.metric t).inner x v v ≤
        Real.exp (2*K*t) * (S.metric 0).inner x v v := by
      simpa only [sub_zero] using hh.2
    exact hupper.trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) hn)

theorem exists_metricDerivNormSupOn_time_lipschitz_of_initial_bounds
    (U : Set M) (hU : IsOpen U) (R : SmoothRiemannianMetric I M)
    (N : ℕ) (T Λ K : ℝ) (hT : 0 ≤ T) (hΛ : 1 ≤ Λ) (hK : 0 ≤ K)
    (A : ℕ → ℝ) (hA : ∀ q, 1 ≤ q → q ≤ N → 0 ≤ A q) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ (D : Analysis.TimeInterval.RealTimeInterval) (θ : ℝ), 0 ≤ θ → θ ≤ T →
      Icc 0 θ ⊆ D.carrier → Ioo 0 θ ⊆ D.regular →
      ∀ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M), IsSolutionOn S D →
        (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
            (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
              (S.metric p.1) x₀ p.2 i j)
            (Icc 0 θ ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) →
        MetricUniformEquivalentOn U R (S.metric 0) Λ →
        (∀ q, 1 ≤ q → q ≤ N → ∀ x ∈ U,
          metricCovDerivNorm q (S.metric 0) R x ≤ A q) →
        DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.MovingShiBoundOn U 0 θ (fun _ t => S.metric t) N K →
        ∀ V : Set M, V ⊆ U → ∀ s ∈ Icc 0 θ, ∀ t ∈ Icc 0 θ,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn V N (S.metric s) (S.metric t) R ≤ L * |s - t| := by
  have hΛ' : 1 ≤ Λ * Real.exp (2 * K * T) := by
    have hh : 1 ≤ Real.exp (2 * K * T) := Real.one_le_exp (by positivity)
    nlinarith
  obtain ⟨L, hL, hbound⟩ := exists_metricDerivNormSupOn_time_lipschitz_of_finite_ricci_bounds
    U hU R N T (Λ * Real.exp (2 * K * T)) K hΛ' hK A hA
  refine ⟨L, hL, ?_⟩
  intro D θ hθ hθT hslab hreg S hS hgram hinit hjet hRic V hVU s hs t ht
  have hequiv := metricUniformEquivalentOn_of_initial_movingRicci_bound S hS U R
    hθ hθT hK hslab hreg hinit (fun r hr x hx => hRic 0 (Nat.zero_le N) 0 r hr x hx)
  exact hbound D θ hθ hθT hreg S hS hgram hequiv hjet hRic V hVU s hs t ht

theorem exists_uniform_initial_metric_derivative_stability
    (U : Set M) (hU : IsOpen U) (R : SmoothRiemannianMetric I M)
    (N : ℕ) (T Λ K ε : ℝ) (hT : 0 < T) (hΛ : 1 ≤ Λ) (hK : 0 ≤ K) (hε : 0 < ε)
    (A : ℕ → ℝ) (hA : ∀ q, 1 ≤ q → q ≤ N → 0 ≤ A q) :
    ∃ η : ℝ, 0 < η ∧ η ≤ T ∧
      ∀ (D : Analysis.TimeInterval.RealTimeInterval) (θ : ℝ), 0 ≤ θ → θ ≤ T →
      Icc 0 θ ⊆ D.carrier → Ioo 0 θ ⊆ D.regular →
      ∀ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M), IsSolutionOn S D →
        (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
            (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
              (S.metric p.1) x₀ p.2 i j)
            (Icc 0 θ ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) →
        MetricUniformEquivalentOn U R (S.metric 0) Λ →
        (∀ q, 1 ≤ q → q ≤ N → ∀ x ∈ U,
          metricCovDerivNorm q (S.metric 0) R x ≤ A q) →
        DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.MovingShiBoundOn U 0 θ (fun _ t => S.metric t) N K →
        ∀ V : Set M, V ⊆ U → ∀ t ∈ Icc 0 (min η θ),
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn V N (S.metric t) (S.metric 0) R < ε := by
  obtain ⟨L, hL, hbound⟩ := exists_metricDerivNormSupOn_time_lipschitz_of_initial_bounds
    U hU R N T Λ K hT.le hΛ hK A hA
  let η := min T (ε / (2*(L+1)))
  have hη : 0 < η := lt_min hT (div_pos hε (by positivity))
  refine ⟨η, hη, min_le_left _ _, ?_⟩
  intro D θ hθ hθT hslab hreg S hS hgram hinit hjet hRic V hVU t ht
  have htc : t ∈ Icc 0 θ := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
  have hh := hbound D θ hθ hθT hslab hreg S hS hgram hinit hjet hRic V hVU
    t htc 0 ⟨le_rfl,hθ⟩
  rw [sub_zero, abs_of_nonneg ht.1] at hh
  have htle : t ≤ ε / (2*(L+1)) := (ht.2.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hprod : t * (2*(L+1)) ≤ ε := (le_div_iff₀ (by positivity)).mp htle
  nlinarith

end DifferentialGeometry.RicciFlow

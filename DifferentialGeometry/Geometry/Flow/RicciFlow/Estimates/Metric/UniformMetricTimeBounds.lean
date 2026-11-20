module

public import DifferentialGeometry.Geometry.Metric.Family.ClosedIntervalLipschitz
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricCovariantBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Trace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricComparison
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Self
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence

public section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators Topology
namespace DifferentialGeometry.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem exists_uniform_closed_initial_metric_bounds {D : RealTimeInterval}
    (T : ℝ) (hT : 0 ≤ T) (hreg : Ioo 0 T ⊆ D.regular)
    (Λ : ℝ) (hΛ : 1 ≤ Λ) (κ : ℕ → ℝ) (hκ : ∀ N, 0 ≤ κ N) :
    ∃ C : ℕ → ℝ, (∀ N, 0 ≤ C N) ∧
      ∀ S : SolutionOn (I := I) (M := M) D, IsSolutionOn S →
        (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
            (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (S.base.metric p.1) x₀ p.2 i j)
            (Icc 0 T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) →
        (∀ t ∈ Icc 0 T,
          MetricUniformEquivalentOn univ (S.base.metric 0) (S.base.metric t) Λ) →
        (∀ N : ℕ, MovingShiBoundOn univ 0 T (fun _ t => S.base.metric t) N (κ N)) →
        ∀ N : ℕ, ∀ t ∈ Icc 0 T, ∀ x : M,
          metricCovDerivNorm N (S.base.metric t) (S.base.metric 0) x ≤ C N := by
  classical
  let Good := fun S : SolutionOn (I := I) (M := M) D =>
    IsSolutionOn S ∧
      (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (S.base.metric p.1) x₀ p.2 i j)
          (Icc 0 T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) ∧
      (∀ t ∈ Icc 0 T,
        MetricUniformEquivalentOn univ (S.base.metric 0) (S.base.metric t) Λ) ∧
      ∀ N : ℕ, MovingShiBoundOn univ 0 T (fun _ t => S.base.metric t) N (κ N)
  have hb : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ S : SolutionOn (I := I) (M := M) D, Good S →
        ∀ t ∈ Icc 0 T, ∀ x : M,
          metricCovDerivNorm N (S.base.metric t) (S.base.metric 0) x ≤ C := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      by_cases hN : N = 0
      · subst N
        exact ⟨Λ * Real.sqrt (Module.finrank ℝ E), by positivity,
          fun S hS t ht x =>
            covNorm0_le (I := I) (S.base.metric t) (S.base.metric 0) x hΛ
              (fun v => (metricUniformEquivalentOn_symm (hS.2.2.1 t ht)).2 x (mem_univ x) v)⟩
      · let Cg := fun r => if hr : r < N then (ih r hr).choose else 0
        have hCg (r : ℕ) (hr : r < N) : 0 ≤ Cg r ∧
            ∀ S : SolutionOn (I := I) (M := M) D, Good S →
              ∀ t ∈ Icc 0 T, ∀ x : M,
                metricCovDerivNorm r (S.base.metric t) (S.base.metric 0) x ≤ Cg r := by
          simpa only [Cg, dite_eq_left hr] using (ih r hr).choose_spec
        let cf := ricTowerCoeffs (Module.finrank ℝ E) N Λ Cg (κ N)
        refine ⟨metricCovOrderEvolutionConstant cf.slope cf.offset T 0, Real.sqrt_nonneg _, ?_⟩
        intro S hS t ht x
        obtain ⟨hSol, hgram, hequiv, hShi⟩ := hS
        apply metricCovOrderBound_stage_closed S hSol T hT hreg hgram (S.base.metric 0)
          univ isOpen_univ N (Nat.one_le_iff_ne_zero.mpr hN) Λ hΛ hequiv Cg
          (fun r _ hr s hs y _ => (hCg r hr).2 S ⟨hSol, hgram, hequiv, hShi⟩ s hs y)
          (κ N) (hκ N) (hShi N) 0 le_rfl ?_ t ht x (mem_univ x)
        intro y _
        obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
        rw [covNorm_self_succ (S.base.metric 0) r y]
  choose C hC hbound using hb
  exact ⟨C, hC, fun S hS hgram hequiv hShi N t ht x =>
    hbound N S ⟨hS, hgram, hequiv, hShi⟩ t ht x⟩

private theorem time_constant_mono (C B s T A : ℝ) (hsT : s ≤ T) :
    metricCovOrderEvolutionConstant C B s A ≤ metricCovOrderEvolutionConstant C B T A := by
  unfold metricCovOrderEvolutionConstant metricCovOrderEvolutionAlpha metricCovOrderEvolutionBeta
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_right
  · apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left hsT (by positivity)
  · positivity

private theorem exists_shorter_spatial_bounds (T Λ : ℝ) (hΛ : 1 ≤ Λ)
    (κ : ℕ → ℝ) (hκ : ∀ N, 0 ≤ κ N) :
    ∃ C : ℕ → ℝ, (∀ N, 0 ≤ C N) ∧
      ∀ (D : RealTimeInterval) (θ : ℝ), 0 ≤ θ → θ ≤ T → Ioo 0 θ ⊆ D.regular →
      ∀ S : SolutionOn (I := I) (M := M) D, IsSolutionOn S →
        (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
            (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (S.base.metric p.1) x₀ p.2 i j)
            (Icc 0 θ ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) →
        (∀ t ∈ Icc 0 θ,
          MetricUniformEquivalentOn univ (S.base.metric 0) (S.base.metric t) Λ) →
        (∀ N : ℕ, MovingShiBoundOn univ 0 θ (fun _ t => S.base.metric t) N (κ N)) →
        ∀ N : ℕ, ∀ t ∈ Icc 0 θ, ∀ x : M,
          metricCovDerivNorm N (S.base.metric t) (S.base.metric 0) x ≤ C N := by
  classical
  let Good := fun (D : RealTimeInterval) (θ : ℝ) (S : SolutionOn (I := I) (M := M) D) =>
    IsSolutionOn S ∧
      (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (S.base.metric p.1) x₀ p.2 i j)
          (Icc 0 θ ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) ∧
      (∀ t ∈ Icc 0 θ,
        MetricUniformEquivalentOn univ (S.base.metric 0) (S.base.metric t) Λ) ∧
      ∀ N : ℕ, MovingShiBoundOn univ 0 θ (fun _ t => S.base.metric t) N (κ N)
  have hb : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (D : RealTimeInterval) (θ : ℝ), 0 ≤ θ → θ ≤ T → Ioo 0 θ ⊆ D.regular →
      ∀ S : SolutionOn (I := I) (M := M) D, Good D θ S →
        ∀ t ∈ Icc 0 θ, ∀ x : M,
          metricCovDerivNorm N (S.base.metric t) (S.base.metric 0) x ≤ C := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      by_cases hN : N = 0
      · subst N
        exact ⟨Λ * Real.sqrt (Module.finrank ℝ E), by positivity,
          fun D θ _ _ _ S hS t ht x =>
            covNorm0_le (I := I) (S.base.metric t) (S.base.metric 0) x hΛ
              (fun v => (metricUniformEquivalentOn_symm (hS.2.2.1 t ht)).2 x (mem_univ x) v)⟩
      · let Cg := fun r => if hr : r < N then (ih r hr).choose else 0
        have hCg (r : ℕ) (hr : r < N) : 0 ≤ Cg r ∧
            ∀ (D : RealTimeInterval) (θ : ℝ), 0 ≤ θ → θ ≤ T → Ioo 0 θ ⊆ D.regular →
            ∀ S : SolutionOn (I := I) (M := M) D, Good D θ S →
              ∀ t ∈ Icc 0 θ, ∀ x : M,
                metricCovDerivNorm r (S.base.metric t) (S.base.metric 0) x ≤ Cg r := by
          simpa only [Cg, dite_eq_left hr] using (ih r hr).choose_spec
        let cf := ricTowerCoeffs (Module.finrank ℝ E) N Λ Cg (κ N)
        refine ⟨metricCovOrderEvolutionConstant cf.slope cf.offset T 0, Real.sqrt_nonneg _, ?_⟩
        intro D θ hθ hθT hreg S hS t ht x
        obtain ⟨hSol, hgram, hequiv, hShi⟩ := hS
        have hh := metricCovOrderBound_stage_closed S hSol θ hθ hreg hgram (S.base.metric 0)
          univ isOpen_univ N (Nat.one_le_iff_ne_zero.mpr hN) Λ hΛ hequiv Cg
          (fun r _ hr s hs y _ => (hCg r hr).2 D θ hθ hθT hreg S ⟨hSol, hgram, hequiv, hShi⟩ s hs y)
          (κ N) (hκ N) (hShi N) 0 le_rfl (by
            intro y _
            obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
            rw [covNorm_self_succ (S.base.metric 0) r y]) t ht x (mem_univ x)
        exact hh.trans (time_constant_mono cf.slope cf.offset θ T 0 hθT)
  choose C hC hbound using hb
  exact ⟨C, hC, fun D θ hθ hθT hreg S hS hgram hequiv hShi N t ht x =>
    hbound N D θ hθ hθT hreg S ⟨hS, hgram, hequiv, hShi⟩ t ht x⟩

omit [CompleteSpace E] [I.Boundaryless] in
theorem sqrt_normSq_nablaRicReal_le_of_metricUniformEquivalentOn {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (gRef : SmoothRiemannianMetric I M)
    (t Λ κ : ℝ) (hΛ : 1 ≤ Λ)
    (he : MetricUniformEquivalentOn univ gRef (S.base.metric t) Λ)
    (x : M)
    (hRic : Real.sqrt (normSq0S (S.base.metric t) x 2
      (ricCovTower (S.base.metric t) (S.base.metric t) 0 x)) ≤ κ) :
    Real.sqrt (normSq0S gRef x 2
      (nablaRicReal (fun _ s => S.base.metric s) gRef 0 0 t x)) ≤ Λ * κ := by
  have hh := sqrt_normSq0S_le_of_metric_equiv (g := S.base.metric t) (h := gRef) x 2 hΛ
    (fun v => (metricUniformEquivalentOn_symm he).2 x (mem_univ x) v)
    (nablaRicReal (fun _ s => S.base.metric s) gRef 0 0 t x)
  rw [Real.sqrt_sq (le_trans (by norm_num : (0 : ℝ) ≤ 1) hΛ)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hRic (le_trans (by norm_num) hΛ))

theorem reference_metric_interior_evolution {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (gRef : SmoothRiemannianMetric I M) (a : ℕ) {s : ℝ} (hs : s ∈ D.regular)
    (x : M) (v : Fin (a + 2) → TangentSpace I x) :
    HasDerivAt (fun r => metricCovDeriv (S.base.metric r) gRef a x v)
      (((-2 : ℝ) • nablaRicReal (fun _ t => S.base.metric t) gRef a 0 s x) v) s := by
  have hwin : ∀ _i : ℕ, Icc s s ⊆ D.regular := by
    intro _ r hr
    have he : r = s := le_antisymm hr.2 hr.1
    exact he ▸ hs
  exact hevComp_of_solutions (I := I) (N := a) (gRef := gRef)
    (fun _ => D) (fun _ => S) (fun _ => hS) (fun _ _ => rfl) hwin
    (fun _ => solutionTowerSwap_regularity gRef S hS a (fun {t} ht => D.regular_isOpen.mem_nhds ht))
    0 x s ⟨le_rfl, le_rfl⟩ v

theorem exists_uniform_shorter_initial_metric_time_bounds
    (T Λ : ℝ) (hΛ : 1 ≤ Λ) (κ : ℕ → ℝ) (hκ : ∀ N, 0 ≤ κ N) :
    ∃ C L : ℕ → ℝ, (∀ N, 0 ≤ C N) ∧ (∀ N, 0 ≤ L N) ∧
      ∀ (D : RealTimeInterval) (θ : ℝ), 0 ≤ θ → θ ≤ T → Ioo 0 θ ⊆ D.regular →
      ∀ S : SolutionOn (I := I) (M := M) D, IsSolutionOn S →
        (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
            (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (S.base.metric p.1) x₀ p.2 i j)
            (Icc 0 θ ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) →
        (∀ t ∈ Icc 0 θ,
          MetricUniformEquivalentOn univ (S.base.metric 0) (S.base.metric t) Λ) →
        (∀ N : ℕ, MovingShiBoundOn univ 0 θ (fun _ t => S.base.metric t) N (κ N)) →
        (∀ N : ℕ, ∀ t ∈ Icc 0 θ, ∀ x : M,
          metricCovDerivNorm N (S.base.metric t) (S.base.metric 0) x ≤ C N) ∧
        ∀ N : ℕ, ∀ s ∈ Icc 0 θ, ∀ t ∈ Icc 0 θ, ∀ x : M,
          metricDerivNorm N (S.base.metric s) (S.base.metric t) (S.base.metric 0) x ≤ L N * |s - t| := by
  obtain ⟨C, hC, hCbound⟩ := exists_shorter_spatial_bounds (I := I) (M := M) T Λ hΛ κ hκ
  let cf := fun N => ricTowerCoeffs (Module.finrank ℝ E) N Λ C (κ N)
  let L := fun N => if N = 0 then 2 * Λ * κ 0 else 2 * ((cf N).slope * C N + (cf N).offset)
  have hL (N : ℕ) : 0 ≤ L N := by
    by_cases hN : N = 0
    · simp only [L, ite_eq_left hN]
      exact mul_nonneg (mul_nonneg (by norm_num) (le_trans (by norm_num) hΛ)) (hκ 0)
    · have hc := ricCoeffs_nonneg (Module.finrank ℝ E) N Λ C (κ N) hΛ (hκ N)
      simp only [L, ite_eq_right hN]
      exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hc.1 (hC N)) hc.2)
  refine ⟨C, L, hC, hL, ?_⟩
  intro D θ hθ hθT hreg S hS hgram hequiv hShi
  have hnorm := hCbound D θ hθ hθT hreg S hS hgram hequiv hShi
  refine ⟨hnorm, ?_⟩
  intro N s hs t ht x
  let Ev := fun r (y : M) => (-2 : ℝ) •
    nablaRicReal (fun _ u => S.base.metric u) (S.base.metric 0) N 0 r y
  have hev : ∀ y ∈ (univ : Set M), ∀ r ∈ Ioo 0 θ, ∀ v : Fin (N + 2) → TangentSpace I y,
      HasDerivAt (fun u => metricCovDeriv (S.base.metric u) (S.base.metric 0) N y v) (Ev r y v) r :=
    fun y _ r hr v => reference_metric_interior_evolution S hS (S.base.metric 0) N (hreg hr) y v
  have hEv : ∀ y ∈ (univ : Set M), ∀ r ∈ Ioo 0 θ,
      Real.sqrt (normSq0S (S.base.metric 0) y (N + 2) (Ev r y)) ≤ L N := by
    intro y _ r hr
    have hrc : r ∈ Icc 0 θ := Ioo_subset_Icc_self hr
    dsimp only [Ev]
    rw [sqrt_normSq0S_smul, show |(-2 : ℝ)| = 2 by norm_num]
    by_cases hN : N = 0
    · subst N
      simp only [L, ite_eq_left rfl]
      have hh := sqrt_normSq_nablaRicReal_le_of_metricUniformEquivalentOn S (S.base.metric 0) r Λ (κ 0) hΛ (hequiv r hrc) y
        (hShi 0 0 le_rfl 0 r hrc y (mem_univ y))
      nlinarith
    · have hc := ricCoeffs_nonneg (Module.finrank ℝ E) N Λ C (κ N) hΛ (hκ N)
      have hh := ric_bound_field_on (I := I) (gSeq := fun _ u => S.base.metric u)
        (gRef := S.base.metric 0) isOpen_univ N (Nat.one_le_iff_ne_zero.mpr hN) Λ hΛ
        (fun _ => hequiv) C (fun a _ _ _ u hu z _ => hnorm a u hu z) (κ N) (hκ N) (hShi N)
        0 r hrc y (mem_univ y)
      have hh' := hh.trans (add_le_add
        (mul_le_mul_of_nonneg_left (hnorm N r hrc y) hc.1) le_rfl)
      simp only [L, ite_eq_right hN]
      exact mul_le_mul_of_nonneg_left hh' (by norm_num)
  exact Geometry.Metric.metricDerivNorm_le_of_closed_evolution S.base.metric 0 θ hgram (S.base.metric 0)
    N Ev univ (L N) (hL N) hev hEv s hs t ht x (mem_univ x)

theorem exists_uniform_closed_initial_metric_time_bounds {D : RealTimeInterval}
    (T : ℝ) (hT : 0 ≤ T) (hreg : Ioo 0 T ⊆ D.regular)
    (Λ : ℝ) (hΛ : 1 ≤ Λ) (κ : ℕ → ℝ) (hκ : ∀ N, 0 ≤ κ N) :
    ∃ C L : ℕ → ℝ, (∀ N, 0 ≤ C N) ∧ (∀ N, 0 ≤ L N) ∧
      ∀ S : SolutionOn (I := I) (M := M) D, IsSolutionOn S →
        (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
            (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (S.base.metric p.1) x₀ p.2 i j)
            (Icc 0 T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) →
        (∀ t ∈ Icc 0 T,
          MetricUniformEquivalentOn univ (S.base.metric 0) (S.base.metric t) Λ) →
        (∀ N : ℕ, MovingShiBoundOn univ 0 T (fun _ t => S.base.metric t) N (κ N)) →
        (∀ N : ℕ, ∀ t ∈ Icc 0 T, ∀ x : M,
          metricCovDerivNorm N (S.base.metric t) (S.base.metric 0) x ≤ C N) ∧
        ∀ N : ℕ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ x : M,
          metricDerivNorm N (S.base.metric s) (S.base.metric t) (S.base.metric 0) x ≤ L N * |s - t| := by
  obtain ⟨C, hC, hCbound⟩ := exists_uniform_closed_initial_metric_bounds
    (I := I) (M := M) T hT hreg Λ hΛ κ hκ
  let cf := fun N => ricTowerCoeffs (Module.finrank ℝ E) N Λ C (κ N)
  let L := fun N => if N = 0 then 2 * Λ * κ 0 else 2 * ((cf N).slope * C N + (cf N).offset)
  have hL (N : ℕ) : 0 ≤ L N := by
    by_cases hN : N = 0
    · simp only [L, ite_eq_left hN]
      exact mul_nonneg (mul_nonneg (by norm_num) (le_trans (by norm_num) hΛ)) (hκ 0)
    · have hc := ricCoeffs_nonneg (Module.finrank ℝ E) N Λ C (κ N) hΛ (hκ N)
      simp only [L, ite_eq_right hN]
      exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hc.1 (hC N)) hc.2)
  refine ⟨C, L, hC, hL, ?_⟩
  intro S hS hgram hequiv hShi
  have hnorm := hCbound S hS hgram hequiv hShi
  refine ⟨hnorm, ?_⟩
  intro N s hs t ht x
  let Ev := fun r (y : M) => (-2 : ℝ) •
    nablaRicReal (fun _ u => S.base.metric u) (S.base.metric 0) N 0 r y
  have hev : ∀ y ∈ (univ : Set M), ∀ r ∈ Ioo 0 T, ∀ v : Fin (N + 2) → TangentSpace I y,
      HasDerivAt (fun u => metricCovDeriv (S.base.metric u) (S.base.metric 0) N y v) (Ev r y v) r :=
    fun y _ r hr v => reference_metric_interior_evolution S hS (S.base.metric 0) N (hreg hr) y v
  have hEv : ∀ y ∈ (univ : Set M), ∀ r ∈ Ioo 0 T,
      Real.sqrt (normSq0S (S.base.metric 0) y (N + 2) (Ev r y)) ≤ L N := by
    intro y _ r hr
    have hrc : r ∈ Icc 0 T := Ioo_subset_Icc_self hr
    dsimp only [Ev]
    rw [sqrt_normSq0S_smul, show |(-2 : ℝ)| = 2 by norm_num]
    by_cases hN : N = 0
    · subst N
      simp only [L, ite_eq_left rfl]
      have hh := sqrt_normSq_nablaRicReal_le_of_metricUniformEquivalentOn S (S.base.metric 0) r Λ (κ 0) hΛ (hequiv r hrc) y
        (hShi 0 0 le_rfl 0 r hrc y (mem_univ y))
      nlinarith
    · have hc := ricCoeffs_nonneg (Module.finrank ℝ E) N Λ C (κ N) hΛ (hκ N)
      have hh := ric_bound_field_on (I := I) (gSeq := fun _ u => S.base.metric u)
        (gRef := S.base.metric 0) isOpen_univ N (Nat.one_le_iff_ne_zero.mpr hN) Λ hΛ
        (fun _ => hequiv) C (fun a _ _ _ u hu z _ => hnorm a u hu z) (κ N) (hκ N) (hShi N)
        0 r hrc y (mem_univ y)
      have hh' := hh.trans (add_le_add
        (mul_le_mul_of_nonneg_left (hnorm N r hrc y) hc.1) le_rfl)
      simp only [L, ite_eq_right hN]
      exact mul_le_mul_of_nonneg_left hh' (by norm_num)
  exact Geometry.Metric.metricDerivNorm_le_of_closed_evolution S.base.metric 0 T hgram (S.base.metric 0)
    N Ev univ (L N) (hL N) hev hEv s hs t ht x (mem_univ x)

private theorem closed_comparison {D : RealTimeInterval}
    (hdim : Module.finrank ℝ E = 3)
    (S : SolutionOn (I := I) (M := M) D)
    (τ K : ℝ) (hτ : 0 ≤ τ) (hK : 0 ≤ K)
    (hpde : ∀ t ∈ Icc 0 τ, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun r => (S.base.metric r).inner x v w)
        (-2 * ricciTensor (S.base.metric t) x v w) (Ici 0) t)
    (hRm : ∀ t ∈ Icc 0 τ, ∀ x : M,
      normSq0S (S.base.metric t) x 4
        (nablaKRm04Field S t 0 x) ≤ K ^ 2) :
    ∀ t ∈ Icc 0 τ,
      MetricUniformEquivalentOn univ (S.base.metric 0) (S.base.metric t)
        (Real.exp (18 * K * τ)) := by
  let Λ := Real.exp (18 * K * τ)
  have hΛ : 1 ≤ Λ := Real.one_le_exp (by positivity)
  have hric (t : ℝ) (ht : t ∈ Icc 0 τ)
      (x : M) (v : TangentSpace I x) :
      |ricciTensor (S.base.metric t) x v v| ≤
        (9 * K) * (S.base.metric t).inner x v v := by
    have hh :=
      ricci_quadratic_form_bound_of_solution_curvature_bound S x v (hRm t ht x)
    simpa only [hdim, Nat.cast_ofNat, Real.sqrt_sq hK,
      show (3 : ℝ) ^ 2 = 9 by norm_num] using hh
  intro t ht
  refine ⟨hΛ, ?_⟩
  intro x _ v
  have hh := metric_equiv_Icc_of_abs_ricciTensor_le S.base.metric
    (fun s hs y u w => (hpde s hs y u w).mono Icc_subset_Ici_self)
    hric t ht x v
  simp only [sub_zero, show (2 : ℝ) * (9 * K) = 18 * K by ring] at hh
  have hscale : 18 * K * t ≤ 18 * K * τ :=
    mul_le_mul_of_nonneg_left ht.2 (by positivity)
  have hn : 0 ≤ (S.base.metric 0).inner x v v := by
    by_cases hv : v = 0
    · simp only [hv, map_zero, le_refl]
    · exact ((S.base.metric 0).pos x v hv).le
  constructor
  · have he : Λ⁻¹ ≤ Real.exp (-(18 * K * t)) := by
      rw [show Λ⁻¹ = Real.exp (-(18 * K * τ)) from (Real.exp_neg _).symm]
      exact Real.exp_le_exp.mpr (neg_le_neg hscale)
    exact (mul_le_mul_of_nonneg_right he hn).trans hh.1
  · exact hh.2.trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hscale) hn)

theorem exists_uniform_metric_time_bounds_of_spatial_curvature_bounds
    (hdim : Module.finrank ℝ E = 3)
    (τ : ℝ) (hτ : 0 < τ) (B : ℕ → ℝ) (hB : ∀ N, 0 ≤ B N) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∃ C L : ℕ → ℝ,
      (∀ N, 0 ≤ C N) ∧ (∀ N, 0 ≤ L N) ∧
      ∀ S : SolutionOn (I := I) (M := M)
        (RealTimeInterval.closed 0 τ hτ.le),
        IsSolutionOn S →
        (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
            (fun p : ℝ × M =>
              DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (S.base.metric p.1) x₀ p.2 i j)
            (Icc 0 τ ×ˢ
              (trivializationAt E (TangentSpace I) x₀).baseSet)) →
        (∀ t ∈ Icc 0 τ, ∀ (x : M) (v w : TangentSpace I x),
          HasDerivWithinAt (fun r => (S.base.metric r).inner x v w)
            (-2 * ricciTensor (S.base.metric t) x v w) (Ici 0) t) →
        (∀ k : ℕ, ∀ t ∈ Icc 0 τ, ∀ x : M,
          Real.sqrt (normSq0S (S.base.metric t) x (4 + k)
            (nablaKRm04Field S t k x)) ≤ B k) →
        (∀ t ∈ Icc 0 τ,
          MetricUniformEquivalentOn univ
            (S.base.metric 0) (S.base.metric t) Λ) ∧
        (∀ N : ℕ, ∀ t ∈ Icc 0 τ, ∀ x : M,
          metricCovDerivNorm N (S.base.metric t) (S.base.metric 0) x ≤ C N) ∧
        ∀ N : ℕ, ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ x : M,
          metricDerivNorm N (S.base.metric s) (S.base.metric t)
            (S.base.metric 0) x ≤ L N * |s - t| := by
  have hB0 := hB 0
  let Λ := Real.exp (18 * B 0 * τ)
  have hΛ : 1 ≤ Λ := Real.one_le_exp (by positivity)
  let κ := fun N =>
    Real.sqrt (∑ k ∈ Finset.range (N + 1), (3 : ℝ) ^ (k + 4) * B k ^ 2)
  obtain ⟨C, L, hC, hL, hCLbound⟩ :=
    exists_uniform_closed_initial_metric_time_bounds
      (I := I) (M := M) (D := RealTimeInterval.closed 0 τ hτ.le)
      τ hτ.le (fun _ hs => hs) Λ hΛ κ (fun _ => Real.sqrt_nonneg _)
  refine ⟨Λ, hΛ, C, L, hC, hL, ?_⟩
  intro S hS hgram hpde hbounds
  have hRm (k : ℕ) (t : ℝ) (ht : t ∈ Icc 0 τ) (x : M) :
      normSq0S (S.base.metric t) x (4 + k)
        (nablaKRm04Field S t k x) ≤ B k ^ 2 :=
    (Real.sqrt_le_iff.mp (hbounds k t ht x)).2
  have hequiv :=
    closed_comparison hdim S τ (B 0) hτ.le hB0 hpde (hRm 0)
  have hShi (N : ℕ) :
      MovingShiBoundOn univ 0 τ (fun _ t => S.base.metric t) N (κ N) := by
    intro k hk _ t ht x _
    have hh := ricTower_normSq_le S t k x
    have hbound :=
      hh.trans (mul_le_mul_of_nonneg_left (hRm k t ht x) (by positivity))
    apply Real.sqrt_le_sqrt (hbound.trans ?_)
    have hs : (3 : ℝ) ^ (k + 4) * B k ^ 2 ≤
        ∑ j ∈ Finset.range (N + 1), (3 : ℝ) ^ (j + 4) * B j ^ 2 :=
      Finset.single_le_sum (s := Finset.range (N + 1)) (a := k)
        (f := fun j : ℕ => (3 : ℝ) ^ (j + 4) * B j ^ 2)
        (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega))
    simpa only [hdim, Nat.cast_ofNat,
      show 2 + k + 2 = k + 4 by omega] using hs
  obtain ⟨hspace, htime⟩ := hCLbound S hS hgram hequiv hShi
  exact ⟨hequiv, hspace, htime⟩
end DifferentialGeometry.RicciFlow

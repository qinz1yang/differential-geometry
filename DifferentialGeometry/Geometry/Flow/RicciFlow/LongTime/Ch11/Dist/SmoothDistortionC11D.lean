import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Dist.DistanceContractsC11D
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Distance.FixedEndpoints
import DifferentialGeometry.Geometry.Metric.Completeness
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabPointPicking
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MasterFlowCompatibility
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6SeedTraceP6B

set_option autoImplicit false

noncomputable section

open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

universe u

theorem edist_le_add_of_endpoint_ricci_solution_C11D {P : OrientedThreeStage.{u}}
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := P.Carrier) D)
    (hS : IsSolutionOn S) {a b ℓ : ℝ} (hab : a ≤ b) (hℓ : 0 < ℓ)
    (hcarrier : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular) (p x : P.Carrier)
    (hRic : ∀ t ∈ Ioo a b, ∀ z : P.Carrier, ∀ ξ : TangentSpace ThreeModel z,
      (riemannianEDistOf (S.base.metric t) p z < ENNReal.ofReal ℓ ∨
        riemannianEDistOf (S.base.metric t) x z < ENNReal.ofReal ℓ) →
      ricciTensor (S.base.metric t) z ξ ξ ≤ (3 / ℓ ^ 2) * (S.base.metric t).inner z ξ ξ) :
    riemannianEDistOf (S.base.metric a) p x ≤
      riemannianEDistOf (S.base.metric b) p x + ENNReal.ofReal ((8 / ℓ) * (b - a)) := by
  by_cases hfin : riemannianEDistOf (S.base.metric b) p x = ⊤
  · rw [hfin, top_add]
    exact le_top
  · exact (DifferentialGeometry.RicciFlow.riemannianEDistOf_le_add_of_endpoint_ricci_on_interval
      S hS (by simp) hab hℓ hcarrier hregular
      (fun t _ => DifferentialGeometry.RiemannianMetricComplete.of_compact _) p x hfin
      hRic).2

theorem smooth_distance_distortion_C11D (H : ObservedHistory.{u})
    (k : Fin (H.eventCount + 1)) {t₁ t₂ ℓ : ℝ} (hℓ : 0 < ℓ) (h12 : t₁ ≤ t₂)
    (hk : H.time k ≤ t₁) (hnext : ∀ e : Fin H.eventCount, k = e.castSucc → t₂ < H.time e.succ)
    (hhor : t₂ ≤ H.horizon) (p q : (H.stage k).Carrier)
    (hRic : ∀ t ∈ Ioo t₁ t₂, ∀ z : (H.stage k).Carrier, ∀ ξ : TangentSpace ThreeModel z,
      (riemannianEDistOf (H.stageMetric k t) p z < ENNReal.ofReal ℓ ∨
        riemannianEDistOf (H.stageMetric k t) q z < ENNReal.ofReal ℓ) →
      ricciTensor (H.stageMetric k t) z ξ ξ ≤ (3 / ℓ ^ 2) * (H.stageMetric k t).inner z ξ ξ) :
    riemannianEDistOf (H.stageMetric k t₁) p q ≤
      riemannianEDistOf (H.stageMetric k t₂) p q + ENNReal.ofReal ((8 / ℓ) * (t₂ - t₁)) := by
  cases k using Fin.lastCases with
  | last =>
    by_cases hlt : H.time (Fin.last H.eventCount) < H.horizon
    · simp only [stageMetric_last_of_lt (h := hlt)] at hRic ⊢
      exact edist_le_add_of_endpoint_ricci_solution_C11D (H.finalSlab hlt).flow
        (H.finalSlab hlt).equation h12 hℓ (fun t ht => ⟨hk.trans ht.1, ht.2.trans hhor⟩)
        (fun t ht => ⟨lt_of_le_of_lt hk ht.1, lt_of_lt_of_le ht.2 hhor⟩) p q hRic
    · have h1 : t₁ = t₂ := by
        have := H.time_le_horizon
        linarith [not_lt.1 hlt]
      subst h1
      simp
  | cast e =>
    simp only [stageMetric_castSucc_apply] at hRic ⊢
    have hlt := hnext e rfl
    exact edist_le_add_of_endpoint_ricci_solution_C11D (H.event e).incoming.flow
      (H.event e).incoming.equation h12 hℓ (fun t ht => ⟨hk.trans ht.1, lt_of_le_of_lt ht.2 hlt⟩)
      (fun t ht => ⟨lt_of_le_of_lt hk ht.1, ht.2.trans hlt⟩) p q hRic

private theorem ricciTensor_abs_le_dim_mul_sqrt_rmNormSq_C11D
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (x : M) (w : TangentSpace I x) :
    |ricciTensor g x w w| ≤
      (Module.finrank ℝ E : ℝ) *
        Real.sqrt (normSq0S g x 4 (metricRm04At g x)) * g.inner x w w := by
  classical
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  have hinv := metricInverseInBasis_of_orthonormal g b hb
  let A := ricciEndo g x w w
  have htrace : ricciTensor g x w w = ∑ i, b.repr (A (b i)) i := by
    rw [ricciTensor_apply, LinearMap.trace_eq_matrix_trace ℝ b]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
    rfl
  rw [htrace]
  calc
    _ ≤ ∑ i, |b.repr (A (b i)) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (TangentSpace I x)),
        Real.sqrt (normSq0S g x 4 (metricRm04At g x)) * g.inner x w w := by
      apply Finset.sum_le_sum
      intro i _
      have hu : g.inner x (b i) (b i) = 1 := by simpa only [ite_true] using hb i i
      have hrepr : b.repr (A (b i)) i = g.inner x (A (b i)) (b i) := by
        rw [basis_repr_eq_sum_inv_inner g x b _ hinv]
        simp [identityInvMetric, diagonalInvMetric]
      have heval : b.repr (A (b i)) i =
          metricRm04At g x (vec4 (b i) w w (b i)) := by
        rw [hrepr]
        change g.inner x (riemannOp (LeviCivita g) x (b i) w w) (b i) = _
        rw [g.symm, ← rm04_eq_inner, metricRm04StandardAt_apply]
      rw [heval]
      have h := abs_apply_le_norm0S g x 4 (metricRm04At g x) (vec4 (b i) w w (b i))
      have hprod : (∏ a : Fin 4,
          Real.sqrt (g.inner x ((vec4 (b i) w w (b i)) a)
            ((vec4 (b i) w w (b i)) a))) = g.inner x w w := by
        simp [vec4, Fin.prod_univ_succ, hu, ← pow_two,
          Real.sq_sqrt (metric_inner_self_nonneg g x w)]
      simpa only [hprod] using h
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl]
      ring

theorem ricciTensor_le_of_sqrt_rmNormSq_le_C11D {P : OrientedThreeStage.{u}} (g : P.Metric)
    (x : P.Carrier) {K : ℝ} (hK : Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤ K)
    (w : TangentSpace ThreeModel x) :
    ricciTensor g x w w ≤ 3 * K * g.inner x w w := by
  have h := ricciTensor_abs_le_dim_mul_sqrt_rmNormSq_C11D g x w
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp
  rw [hdim] at h
  have hg : 0 ≤ g.inner x w w := metric_inner_self_nonneg g x w
  calc ricciTensor g x w w ≤ |ricciTensor g x w w| := le_abs_self _
    _ ≤ ((3 : ℕ) : ℝ) * Real.sqrt (normSq0S g x 4 (metricRm04At g x)) * g.inner x w w := h
    _ ≤ 3 * K * g.inner x w w := by
      push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by norm_num)) hg

theorem sqrt_rmNormSq_stage_le_of_pinched_C11D (H : ObservedHistory.{u}) {phi : ℝ → ℝ} {a : ℝ}
    (hphi : Perelman.AdmissiblePinchingFunction phi)
    (hpinch : ∀ j : Fin H.eventCount, Perelman.PhiAlmostNonnegative
      (H.event j).incoming.flow (Ico (H.time j.castSucc) (H.time j.succ) ∩ Ici a) phi)
    (k : Fin (H.eventCount + 1)) {t : ℝ} (hk : H.time k ≤ t)
    (hnext : ∀ e : Fin H.eventCount, k = e.castSucc → t < H.time e.succ) (hhor : t ≤ H.horizon)
    (hat : a ≤ t)
    (hlast : k = Fin.last H.eventCount →
      ∃ h : H.time (Fin.last H.eventCount) < H.horizon,
        Perelman.PhiAlmostNonnegative (H.finalSlab h).flow
          (Icc (H.time (Fin.last H.eventCount)) H.horizon ∩ Ici a) phi)
    (z : (H.stage k).Carrier) :
    Real.sqrt (normSq0S (H.stageMetric k t) z 4 (metricRm04At (H.stageMetric k t) z)) ≤
      4 * Real.sqrt 3 * (1 + phi 1 + phi 0) * max (metricScalarAt (H.stageMetric k t) z) 1 := by
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp
  cases k using Fin.lastCases with
  | last =>
    obtain ⟨h, hfp⟩ := hlast rfl
    have := IsManifold.of_le (I := ThreeModel) (M := (H.stage (Fin.last H.eventCount)).Carrier)
      (n := ∞) (m := 1) (by decide)
    have hb :=
      Perelman.CanonicalNeighborhood.sqrt_rmNormSq_le_mul_max_scalar_one_of_phiAlmostNonnegative
      hphi hfp hdim ⟨⟨hk, hhor⟩, hat⟩ z
    rw [stageMetric_last_of_lt (h := h)]
    exact hb
  | cast e =>
    have := IsManifold.of_le (I := ThreeModel) (M := (H.stage e.castSucc).Carrier)
      (n := ∞) (m := 1) (by decide)
    have hb :=
      Perelman.CanonicalNeighborhood.sqrt_rmNormSq_le_mul_max_scalar_one_of_phiAlmostNonnegative
      hphi (hpinch e) hdim ⟨⟨hk, hnext e rfl⟩, hat⟩ z
    rw [stageMetric_castSucc_apply]
    exact hb

theorem smooth_distance_distortion_of_rmNorm_le_C11D (H : ObservedHistory.{u})
    (k : Fin (H.eventCount + 1)) {t₁ t₂ ℓ K : ℝ} (hℓ : 0 < ℓ) (hKℓ : K * ℓ ^ 2 ≤ 1)
    (h12 : t₁ ≤ t₂) (hk : H.time k ≤ t₁)
    (hnext : ∀ e : Fin H.eventCount, k = e.castSucc → t₂ < H.time e.succ)
    (hhor : t₂ ≤ H.horizon) (p q : (H.stage k).Carrier)
    (hRm : ∀ t ∈ Ioo t₁ t₂, ∀ z : (H.stage k).Carrier,
      (riemannianEDistOf (H.stageMetric k t) p z < ENNReal.ofReal ℓ ∨
        riemannianEDistOf (H.stageMetric k t) q z < ENNReal.ofReal ℓ) →
      Real.sqrt (normSq0S (H.stageMetric k t) z 4 (metricRm04At (H.stageMetric k t) z)) ≤ K) :
    riemannianEDistOf (H.stageMetric k t₁) p q ≤
      riemannianEDistOf (H.stageMetric k t₂) p q + ENNReal.ofReal ((8 / ℓ) * (t₂ - t₁)) := by
  refine H.smooth_distance_distortion_C11D k hℓ h12 hk hnext hhor p q ?_
  intro t ht z ξ hz
  have hK : K ≤ 1 / ℓ ^ 2 := by
    rw [le_div_iff₀ (pow_pos hℓ 2)]
    exact hKℓ
  have hg : 0 ≤ (H.stageMetric k t).inner z ξ ξ := metric_inner_self_nonneg _ z ξ
  calc ricciTensor (H.stageMetric k t) z ξ ξ ≤ 3 * K * (H.stageMetric k t).inner z ξ ξ :=
        ricciTensor_le_of_sqrt_rmNormSq_le_C11D _ z (hRm t ht z hz) ξ
    _ ≤ (3 / ℓ ^ 2) * (H.stageMetric k t).inner z ξ ξ := by
      apply mul_le_mul_of_nonneg_right _ hg
      calc 3 * K ≤ 3 * (1 / ℓ ^ 2) := by linarith
        _ = 3 / ℓ ^ 2 := by ring

theorem lt_time_succ_of_activeStage_eq_C11D (H : ObservedHistory.{u})
    (s : Icc (0 : ℝ) H.horizon) :
    ∀ e : Fin H.eventCount, H.activeStage s = e.castSucc → (s : ℝ) < H.time e.succ := by
  intro e he
  have hlt : (H.activeStage s : ℕ) < H.eventCount := by
    rw [he]
    exact e.isLt
  have h := H.activeStage_before_next s hlt
  have heq : (⟨(H.activeStage s : ℕ) + 1, by omega⟩ : Fin (H.eventCount + 1)) = e.succ := by
    apply Fin.ext
    simp only [he, Fin.val_castSucc, Fin.val_succ]
  rwa [heq] at h

theorem hsmooth_of_rmNorm_le_C11D (H : ObservedHistory.{u})
    {T aSeed s : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ T) (hsT : s ≤ T) (has : aSeed ≤ s)
    {p : (H.stageAt T).Carrier}
    (seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage T)
      (H.activeStage_mono haT) p)
    (y : (H.stageAt s).Carrier) {Q θ Rad ℓ K : ℝ} (hℓ : 0 < ℓ) (hKℓ : K * ℓ ^ 2 ≤ 1)
    (hRm : ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage s) s) y (Rad / Real.sqrt Q),
      ∀ t : ℝ, (s : ℝ) - θ / Q < t → H.time (H.activeStage s) < t → t < s →
      ∀ z : (H.stageAt s).Carrier,
        (riemannianEDistOf (H.stageMetric (H.activeStage s) t)
            (seedTrace.point (H.activeStage s) (H.activeStage_mono has)
              (H.activeStage_mono hsT)) z < ENNReal.ofReal ℓ ∨
          riemannianEDistOf (H.stageMetric (H.activeStage s) t) x z < ENNReal.ofReal ℓ) →
        Real.sqrt (normSq0S (H.stageMetric (H.activeStage s) t) z 4
          (metricRm04At (H.stageMetric (H.activeStage s) t) z)) ≤ K) :
    ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage s) s) y (Rad / Real.sqrt Q),
      ∀ t : ℝ, (s : ℝ) - θ / Q ≤ t → H.time (H.activeStage s) ≤ t → t ≤ s →
      riemannianEDistOf (H.stageMetric (H.activeStage s) t)
          (seedTrace.point (H.activeStage s) (H.activeStage_mono has) (H.activeStage_mono hsT))
          x ≤
        riemannianEDistOf (H.stageMetric (H.activeStage s) s)
            (seedTrace.point (H.activeStage s) (H.activeStage_mono has) (H.activeStage_mono hsT))
            x +
          ENNReal.ofReal ((8 / ℓ) * ((s : ℝ) - t)) := by
  intro x hx t hθt hjt hts
  exact H.smooth_distance_distortion_of_rmNorm_le_C11D (H.activeStage s) hℓ hKℓ hts hjt
    (fun e he => H.lt_time_succ_of_activeStage_eq_C11D s e he) s.2.2 _ x
    (fun τ hτ z hz => hRm x hx τ (lt_of_le_of_lt hθt hτ.1) (lt_of_le_of_lt hjt hτ.1) hτ.2 z hz)

end DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

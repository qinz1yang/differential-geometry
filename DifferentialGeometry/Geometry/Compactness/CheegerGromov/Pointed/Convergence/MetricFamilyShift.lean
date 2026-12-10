module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Defs
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.BallImage
public import DifferentialGeometry.Geometry.Metric.BilinearPerturbation
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Continuity
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.Comparison
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.ReferenceChange
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.ReferenceChange
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Arity
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.LocalDiffeomorphPullback
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
public import DifferentialGeometry.Geometry.Metric.Convergence.TimeLipschitz
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen
public import DifferentialGeometry.Topology.ThreeManifold.CapCore
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Metric.DirectLimit.Defs

@[expose] public section

noncomputable section

open Set Filter
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

universe v w

theorem eventually_metricDerivNorm_swap_le {M : Type v} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
    {gs : ℕ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {g gRef : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
    (hconv : DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts gs g gRef)
    {K : Set M} (hK : IsCompact K) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x ∈ K, ∀ q : ℕ, q ≤ p →
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm q g (gs i) (gs i) x ≤ ε := by
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace ThreeSpace M
  obtain ⟨u, hu, hKu, hcl⟩ := exists_isOpen_superset_and_isCompact_closure hK
  obtain ⟨δ, hδ, hδ1, hdim, hbudget⟩ :=
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.exists_metric_reference_change_delta (E := ThreeSpace) p hε
  obtain ⟨N, hN⟩ := (hconv.change_reference g) (closure u) hcl p δ hδ
  filter_upwards [eventually_ge_atTop N] with n hn x hx q hq
  apply DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.metric_deriv_norm_reference_change_le hu g (gs n) g p hδ.le
    hδ1.le hdim hbudget
  · intro y _ r _
    rw [DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.metricDerivNorm_self]
    exact hδ.le
  · intro y hy r hr
    exact (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.derivNorm_le_sup hcl hr (gs n) g g (subset_closure hy)).trans
      (hN n hn).le
  · exact hKu hx
  · exact hq

section PointedMetricConvergence

open TopologicalSpace DifferentialGeometry.Geometry.Metric.Convergence

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem metricCInfConvergenceOnCompacts_localPull_of_local_flow_limit
    {X : PointedRiemannianSeq.{w, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {P : PointedRiemannianManifold.{w, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel}
    {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M}
    {h : ∀ k n, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (W k n)} {f : ℕ → ℕ} {V : ℕ → Opens P.M}
    {N : ℕ → ℕ} {φ : ∀ k j, N k ≤ j → V k → W k (f j)}
    {hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (φ k j hj)}
    {G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M} {ψ : ℕ → ℕ}
    (hconv : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
        metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) t) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    (k : ℕ) {s : ℝ} (hs : s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0) :
    MetricCInfConvergenceOnCompacts (fun i => if hi : N k ≤ ψ i then
        localPullMetric (h k (f (ψ i)) s) (φ k (ψ i) hi) (hφ k (ψ i) hi)
      else (G s).restrictOpen (V k))
      ((G s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) := by
  intro K hK p η hη
  obtain ⟨j₀, hj₀⟩ := hconv k K hK p η hη
  refine ⟨j₀, fun i hi => ?_⟩
  obtain ⟨hi', hb⟩ := hj₀ i hi
  simp only [dite_eq_left hi']
  exact hb s hs

end PointedMetricConvergence

end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

section ShiftedConvergenceAtZero

open TopologicalSpace DifferentialGeometry.Geometry.Metric.Convergence

universe w

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

private local instance opensSigmaCompactShiftedAtZero {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ThreeSpace Y] [SigmaCompactSpace Y] (U : Opens Y) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U.isOpen)

theorem tendsto_metricDerivNormSupOn_localPull_shifted_to_zero_of_time_lipschitz
    {X : PointedRiemannianSeq.{w, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {P : PointedRiemannianManifold.{w, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel}
    {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M}
    {h : ∀ k n, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (W k n)} {f : ℕ → ℕ} (hf : StrictMono f)
    (F : PointedRiemannianConvergenceMaps X P f) (Cd : MetricConvergenceData F)
    (hcan : ∀ n, Cd.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    (hPc : MetricComplete P) {V : ℕ → Opens P.M}
    (hV : ∀ k, (V k : Set P.M) = riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2))
    {N : ℕ → ℕ} {φ : ∀ k j, N k ≤ j → V k → W k (f j)}
    {hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (φ k j hj)}
    (hφF : ∀ k j (hj : N k ≤ j) (z : V k),
      ((φ k j hj z : W k (f j)) : (X.obj (f j)).M) = F.map j z)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hconv0 : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i,
        metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) 0) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          (P.metric.restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hLip : ∀ k p : ℕ, ∃ L : ℝ, ∀ᶠ n in atTop, ∀ σ ∈ Icc (-c k) 0, ∀ σ' ∈ Icc (-c k) 0,
        ∀ z : W k n, (z : (X.obj n).M) ∈
            riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint ((k + 2 : ℕ) : ℝ) →
          ∀ a : ℕ, a ≤ p → metricDerivNorm a (h k n σ) (h k n σ') (h k n 0) z ≤ L * |σ - σ'|)
    {σ : ℕ → ℝ} (hσ : Tendsto σ atTop (𝓝 0)) (hσs : ∀ n, σ n ≤ 0)
    (k : ℕ) (K : Set (V k)) (hK : IsCompact K) (p : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i,
      σ (f (ψ i)) ∈ Icc (-c k) 0 ∧
      metricDerivNormSupOn K p
        (localPullMetric (h k (f (ψ i)) (σ (f (ψ i)))) (φ k (ψ i) hi) (hφ k (ψ i) hi))
        (P.metric.restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η := by
  let _ : LocallyCompactSpace (V k) := ChartedSpace.locallyCompactSpace ThreeSpace (V k)
  obtain ⟨u, hu, hKu, hcl⟩ := exists_isOpen_superset_and_isCompact_closure hK
  let U : TopologicalSpace.Opens (V k) := ⟨u, hu⟩
  let _ : SigmaCompactSpace U := opensSigmaCompactShiftedAtZero U
  let g₁ := P.metric.restrictOpen (V k)
  let g₀_U := g₁.restrictOpen U
  let A : (i : ℕ) → (hi : N k ≤ ψ i) → ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (V k) :=
    fun i hi t => localPullMetric (h k (f (ψ i)) t) (φ k (ψ i) hi) (hφ k (ψ i) hi)
  let g_seq : ℕ → ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U :=
    fun i t => if hi : N k ≤ ψ i then (A i hi t).restrictOpen U else g₀_U
  have h0k : (0 : ℝ) ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0 := ⟨neg_nonpos.mpr (Nat.cast_nonneg _), le_rfl⟩
  have hconvC := CheegerGromov.Pointed.Convergence.metricCInfConvergenceOnCompacts_localPull_of_local_flow_limit
    (h := fun k n _ => h k n 0) (G := fun _ => P.metric)
    (fun k K hK p η hη => (hconv0 k K hK p η hη).imp fun _ hj i hi =>
      (hj i hi).imp fun _ hb _ _ => hb) k h0k
  have href : ∀ i, (Cd.domain i).referenceMetric = (Cd.domain i).limitMetric := fun i => by
    rw [hcan i]; rfl
  have himage := F.eventually_image_closed_ball_subset Cd href hPc P.basepoint
    (show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / 2 by positivity) (show (1 : ℝ) < 3 / 2 by norm_num)
  have hmemV : ∀ y : V k,
      (y : P.M) ∈ riemannianClosedBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2) := by
    intro y
    have hy : (y : P.M) ∈ (V k : Set P.M) := y.2
    rw [hV] at hy
    exact (show riemannianEDistOf P.metric P.basepoint y < _ from hy).le
  have hfψ : Tendsto (fun i => f (ψ i)) atTop atTop := (hf.comp hψ).tendsto_atTop
  have hσ_sub : Tendsto (fun i => σ (f (ψ i))) atTop (𝓝 0) := hσ.comp hfψ
  have hσI_ev : ∀ᶠ i in atTop, σ (f (ψ i)) ∈ Icc (-c k) 0 := by
    filter_upwards [hσ_sub.eventually (Ioi_mem_nhds (neg_lt_zero.mpr (hc k)))] with i hi
    exact ⟨hi.le, hσs _⟩
  have hconv_U : ∀ K' : Set U, IsCompact K' → ∀ p' : ℕ, ∀ ε' : ℝ, 0 < ε' →
      ∀ᶠ i in atTop, metricDerivNormSupOn K' p' (g_seq i 0) g₀_U g₀_U < ε' := by
    intro K' hK' p' ε' hε'
    obtain ⟨j₁, hj₁⟩ := hconv0 k (Subtype.val '' K') (hK'.image continuous_subtype_val) p' ε' hε'
    filter_upwards [hψ.tendsto_atTop.eventually (eventually_ge_atTop (N k)),
      eventually_ge_atTop j₁] with i hi hij₁
    obtain ⟨hi', hlt⟩ := hj₁ i hij₁
    dsimp only [g_seq]
    rw [dite_eq_left hi, DerivativeNorm.Restriction.metricDerivNormSupOn_restrictOpen]
    simpa only [A] using hlt
  have hLip_U : ∀ p' : ℕ, ∃ L : ℝ, ∀ᶠ i in atTop,
      ∀ t ∈ Icc (-c k) 0, ∀ t' ∈ Icc (-c k) 0, ∀ x : U, ∀ a : ℕ, a ≤ p' →
        metricDerivNorm a (g_seq i t) (g_seq i t') g₀_U x ≤ L * |t - t'| := by
    intro p'
    obtain ⟨L₀, hL₀⟩ := hLip k p'
    set L₀' := max L₀ 0
    have hL₀'0 : 0 ≤ L₀' := le_max_right _ _
    set D := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.metricCovariantDerivativeComparisonConstant (E := ThreeSpace) 2 p'
    have hD0 : 0 ≤ D := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.metric_covariant_derivative_comparison_constant_nonneg (E := ThreeSpace) 2 p'
    set Λ := Real.sqrt ((1 + 1) ^ (2 + p')) * (1 + 1 * D * ((p' : ℝ) + 1))
    refine ⟨Λ * L₀', ?_⟩
    have hswap := CheegerGromov.Pointed.Convergence.eventually_metricDerivNorm_swap_le hconvC hcl p'
      (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [hψ.tendsto_atTop.eventually (eventually_ge_atTop (N k)),
      hψ.tendsto_atTop.eventually himage, hfψ.eventually hL₀, hswap] with i hi ⟨_, himg⟩ hLi hsw
    have hball : ∀ y : V k, ((φ k (ψ i) hi y : W k (f (ψ i))) : (X.obj (f (ψ i))).M) ∈
        riemannianClosedBallOf (X.obj (f (ψ i))).metric (X.obj (f (ψ i))).basepoint
          ((k + 2 : ℕ) : ℝ) := by
      intro y
      rw [hφF]
      have h1 := himg ⟨y, hmemV y, rfl⟩
      have hb : F.map (ψ i) P.basepoint = (X.obj (f (ψ i))).basepoint := F.basepoint_map (ψ i)
      rw [hb] at h1
      exact riemannianClosedBallOf_mono _ _ (by
        push_cast
        linarith only [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) h1
    set Z := A i hi 0
    have hZ : ∀ y ∈ u, ∀ q : ℕ, q ≤ p' → metricDerivNorm q g₁ Z Z y ≤ 1 / 2 := fun y hy q hq => by
      simpa only [dite_eq_left hi, A, Z] using hsw y (subset_closure hy) q hq
    have hequiv : ∀ y ∈ u, ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
        (1 + 1 : ℝ)⁻¹ * Z.inner y v v ≤ g₁.inner y v v ∧
          g₁.inner y v v ≤ (1 + 1) * Z.inner y v v := fun y hy v => by
      have hb := Geometry.Metric.inner_bounds_of_metricDerivNorm_le Z g₁ y
        (hZ y hy 0 (Nat.zero_le _)) v
      have hnn : 0 ≤ Z.inner y v v := by
        by_cases hv : v = 0
        · simp [hv]
        · exact (Z.pos y v hv).le
      norm_num
      constructor <;> linarith only [hnn, hb.1, hb.2]
    have hcov : ∀ y ∈ u, ∀ q : ℕ, 1 ≤ q → q ≤ p' → DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm q g₁ Z y ≤ 1 := by
      intro y hy q hq1 hqp
      obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq1
      rw [← DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricDerivNorm_succ_self_reference]
      linarith only [hZ y hy _ hqp]
    intro t ht t' ht' x a ha
    dsimp only [g_seq]
    rw [dite_eq_left hi, dite_eq_left hi, DerivativeNorm.Restriction.metricDerivNorm_restrictOpen]
    have hpt : ∀ r ≤ p', metricDerivNorm r (A i hi t) (A i hi t') Z (x : V k) ≤ L₀' * |t - t'| := by
      intro r hr
      dsimp only [A, Z]
      rw [DerivativeNorm.metricDerivNorm_localPullMetric]
      exact (hLi t ht t' ht' _ (hball x) r hr).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    rcases Nat.eq_zero_or_pos a with rfl | hapos
    · have hzero := DerivativeNorm.diffNorm_zero_change (A i hi t) (A i hi t') g₁ Z (x : V k)
        (by norm_num) (hequiv (x : V k) x.2)
      have h1 : Real.sqrt ((1 + 1 : ℝ) ^ 2) ≤ Real.sqrt ((1 + 1 : ℝ) ^ (2 + p')) :=
        Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) (by omega))
      have h2 : (1 : ℝ) ≤ 1 + 1 * D * ((p' : ℝ) + 1) := by
        have : 0 ≤ 1 * D * ((p' : ℝ) + 1) := by positivity
        linarith
      have hΛ_ge : Real.sqrt ((1 + 1 : ℝ) ^ 2) ≤ Λ := by
        calc Real.sqrt ((1 + 1 : ℝ) ^ 2) ≤ Real.sqrt ((1 + 1 : ℝ) ^ (2 + p')) := h1
          _ ≤ Real.sqrt ((1 + 1 : ℝ) ^ (2 + p')) * (1 + 1 * D * ((p' : ℝ) + 1)) :=
              le_mul_of_one_le_right (Real.sqrt_nonneg _) h2
      calc metricDerivNorm 0 (A i hi t) (A i hi t') g₁ (x : V k)
          ≤ Real.sqrt ((1 + 1 : ℝ) ^ 2) * metricDerivNorm 0 (A i hi t) (A i hi t') Z (x : V k) :=
            hzero
        _ ≤ Λ * (L₀' * |t - t'|) :=
            mul_le_mul hΛ_ge (hpt 0 ha) (Real.sqrt_nonneg _) (by positivity)
        _ = Λ * L₀' * |t - t'| := by ring
    · have hswapPt := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricDerivNorm_le_of_reference_swap_of_covDerivNorm hu
        (A i hi t) (A i hi t') g₁ Z p' zero_le_one le_rfl hequiv hcov hapos ha x.2
      have hsum : ∑ q ∈ Finset.range a, metricDerivNorm q (A i hi t) (A i hi t') Z (x : V k) ≤
          (a : ℝ) * (L₀' * |t - t'|) := by
        have hb : ∀ q ∈ Finset.range a,
            metricDerivNorm q (A i hi t) (A i hi t') Z (x : V k) ≤ L₀' * |t - t'| :=
          fun q hq => hpt q (le_trans (Nat.le_of_lt (Finset.mem_range.mp hq)) ha)
        simpa only [Finset.card_range, nsmul_eq_mul] using
          Finset.sum_le_card_nsmul (Finset.range a) _ _ hb
      have hsum0 : 0 ≤ ∑ q ∈ Finset.range a, metricDerivNorm q (A i hi t) (A i hi t') Z (x : V k) :=
        Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
      have hap' : (a : ℝ) ≤ (p' : ℝ) := by exact_mod_cast ha
      have hbr : metricDerivNorm a (A i hi t) (A i hi t') Z (x : V k) +
          1 * D * ∑ q ∈ Finset.range a, metricDerivNorm q (A i hi t) (A i hi t') Z (x : V k) ≤
          (1 + 1 * D * ((p' : ℝ) + 1)) * (L₀' * |t - t'|) := by
        have h1 := hpt a ha
        have h2 : 1 * D * ∑ q ∈ Finset.range a, metricDerivNorm q (A i hi t) (A i hi t') Z (x : V k) ≤
            1 * D * ((a : ℝ) * (L₀' * |t - t'|)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        have h3 : 1 * D * ((a : ℝ) * (L₀' * |t - t'|)) ≤
            1 * D * (((p' : ℝ) + 1) * (L₀' * |t - t'|)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [hap', show 0 ≤ L₀' * |t - t'| by positivity])
            (by positivity)
        linarith
      have hfa : Real.sqrt ((1 + 1 : ℝ) ^ (2 + a)) ≤ Real.sqrt ((1 + 1 : ℝ) ^ (2 + p')) :=
        Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) (by omega))
      calc metricDerivNorm a (A i hi t) (A i hi t') g₁ (x : V k)
          ≤ Real.sqrt ((1 + 1 : ℝ) ^ (2 + a)) *
              (metricDerivNorm a (A i hi t) (A i hi t') Z (x : V k) +
                1 * D * ∑ q ∈ Finset.range a,
                  metricDerivNorm q (A i hi t) (A i hi t') Z (x : V k)) := hswapPt
        _ ≤ Real.sqrt ((1 + 1 : ℝ) ^ (2 + p')) *
              ((1 + 1 * D * ((p' : ℝ) + 1)) * (L₀' * |t - t'|)) :=
            mul_le_mul hfa hbr (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity) hsum0))
              (Real.sqrt_nonneg _)
        _ = Λ * L₀' * |t - t'| := by ring
  have himgK : (Subtype.val '' (Subtype.val ⁻¹' K : Set U)) = K := by
    ext y
    simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hy⟩ => hy, fun hy => ⟨hKu hy, hy⟩⟩
  have hK_U : IsCompact (Subtype.val ⁻¹' K : Set U) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_iff.mpr (by rw [himgK]; exact hK)
  have hlim := Geometry.Metric.tendsto_metricDerivNormSupOn_of_time_lipschitz (hc k) hσ_sub hσI_ev
    hconv_U hLip_U (Subtype.val ⁻¹' K) hK_U p η hη
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp
    ((hψ.tendsto_atTop.eventually (eventually_ge_atTop (N k))).and (hσI_ev.and hlim))
  refine ⟨j₀, fun i hij => ?_⟩
  obtain ⟨hi, hσi, hlt⟩ := hj₀ i hij
  refine ⟨hi, hσi, ?_⟩
  dsimp only [g_seq] at hlt
  rw [dite_eq_left hi, DerivativeNorm.Restriction.metricDerivNormSupOn_restrictOpen, himgK] at hlt
  exact hlt

theorem tendsto_metricDerivNormSupOn_localPull_shifted_of_time_lipschitz_on_window
    {X : PointedRiemannianSeq.{w, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {P : PointedRiemannianManifold.{w, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel}
    {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M}
    {h : ∀ k n, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (W k n)} {f : ℕ → ℕ} (hf : StrictMono f)
    (F : PointedRiemannianConvergenceMaps X P f) (Cd : MetricConvergenceData F)
    (hcan : ∀ n, Cd.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    (hPc : MetricComplete P) {V : ℕ → Opens P.M}
    (hV : ∀ k, (V k : Set P.M) = riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2))
    {N : ℕ → ℕ} {φ : ∀ k j, N k ≤ j → V k → W k (f j)}
    {hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (φ k j hj)}
    (hφF : ∀ k j (hj : N k ≤ j) (z : V k),
      ((φ k j hj z : W k (f j)) : (X.obj (f j)).M) = F.map j z)
    {c : ℕ → ℝ} {G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M} (hG0 : G 0 = P.metric) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ)
    (hconv : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ t ∈ Icc (-c k) 0,
        metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) t) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    (hLip : ∀ k p : ℕ, ∃ L : ℝ, ∀ᶠ n in atTop, ∀ σ ∈ Icc (-c k) 0,
      ∀ σ' ∈ Icc (-c k) 0,
        ∀ z : W k n, (z : (X.obj n).M) ∈
            riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint ((k + 2 : ℕ) : ℝ) →
          ∀ a : ℕ, a ≤ p → metricDerivNorm a (h k n σ) (h k n σ') (h k n 0) z ≤ L * |σ - σ'|)
    {s : ℝ} (hs : s ≤ 0) {σ : ℕ → ℝ} (hσ : Tendsto σ atTop (𝓝 s)) (hσs : ∀ n, σ n ≤ s)
    (k : ℕ) (hk : -c k < s) (K : Set (V k)) (hK : IsCompact K) (p : ℕ) {η : ℝ}
    (hη : 0 < η) :
    ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i,
      σ (f (ψ i)) ∈ Icc (-c k) 0 ∧
      metricDerivNormSupOn K p
        (localPullMetric (h k (f (ψ i)) (σ (f (ψ i)))) (φ k (ψ i) hi) (hφ k (ψ i) hi))
        ((G s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η := by
  obtain ⟨L, hL⟩ := hLip k p
  set L' := max L 0 with hL'_def
  have hL'0 : 0 ≤ L' := le_max_right _ _
  set D := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.metricCovariantDerivativeComparisonConstant (E := ThreeSpace) 2 p with hD_def
  have hD0 : 0 ≤ D := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.metric_covariant_derivative_comparison_constant_nonneg (E := ThreeSpace) 2 p
  set Λ := Real.sqrt ((1 + 1) ^ (2 + p)) * (1 + 1 * D * ((p : ℝ) + 1)) with hΛ_def
  have hΛ0 : 0 ≤ Λ := by positivity
  have hsk : s ∈ Icc (-c k) 0 := ⟨hk.le, hs⟩
  have h0k : (0 : ℝ) ∈ Icc (-c k) 0 := ⟨by linarith only [hk, hs], le_rfl⟩
  let _ : LocallyCompactSpace (V k) := ChartedSpace.locallyCompactSpace ThreeSpace (V k)
  obtain ⟨u, hu, hKu, hcl⟩ := exists_isOpen_superset_and_isCompact_closure hK
  have hconvAt : ∀ {t : ℝ}, t ∈ Icc (-c k) 0 → MetricCInfConvergenceOnCompacts
      (fun i => if hi : N k ≤ ψ i then
        localPullMetric (h k (f (ψ i)) t) (φ k (ψ i) hi) (hφ k (ψ i) hi)
      else (G t).restrictOpen (V k)) ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) := by
    intro t ht K' hK' p' η' hη'
    obtain ⟨j₀, hj₀⟩ := hconv k K' hK' p' η' hη'
    refine ⟨j₀, fun i hi => ?_⟩
    obtain ⟨hi', hb⟩ := hj₀ i hi
    simp only [dite_eq_left hi']
    exact hb t ht
  have hconv0 := hconvAt h0k
  rw [hG0] at hconv0
  have hswap := CheegerGromov.Pointed.Convergence.eventually_metricDerivNorm_swap_le hconv0 hcl p
    (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨j₁, hj₁⟩ := hconvAt hsk K hK p (η / 2) (by positivity)
  have href : ∀ i, (Cd.domain i).referenceMetric = (Cd.domain i).limitMetric := by
    intro i
    rw [hcan i]
    rfl
  have hkr : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / 2 := by positivity
  have himage := F.eventually_image_closed_ball_subset Cd href hPc P.basepoint hkr
    (show (1 : ℝ) < 3 / 2 by norm_num)
  have hfψ : Tendsto (fun i => f (ψ i)) atTop atTop := (hf.comp hψ).tendsto_atTop
  set δ' := min (s + c k) (η / (2 * (Λ * L' + 1))) with hδ'_def
  have hδ' : 0 < δ' := lt_min (by linarith only [hk]) (by positivity)
  have hσlim := Metric.tendsto_nhds.mp (hσ.comp hfψ) δ' hδ'
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp
    ((hψ.tendsto_atTop.eventually (eventually_ge_atTop (N k))).and
      ((hψ.tendsto_atTop.eventually himage).and ((hfψ.eventually hL).and
        (hswap.and ((eventually_ge_atTop j₁).and hσlim)))))
  refine ⟨j₀, fun i hij => ?_⟩
  obtain ⟨hi, ⟨hsrc, himg⟩, hLi, hsw, hij₁, hσi⟩ := hj₀ i hij
  have hσd : |σ (f (ψ i)) - s| < δ' := by
    have h1 := hσi
    rwa [Function.comp_apply, Real.dist_eq] at h1
  have hσI : σ (f (ψ i)) ∈ Icc (-c k) 0 := by
    have h1 := (abs_lt.mp (hσd.trans_le (min_le_left _ _))).1
    exact ⟨by linarith only [h1], (hσs _).trans hs⟩
  refine ⟨hi, hσI, ?_⟩
  have hmemV : ∀ y : V k,
      (y : P.M) ∈ riemannianClosedBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2) := by
    intro y
    have hy : (y : P.M) ∈ (V k : Set P.M) := y.2
    rw [hV] at hy
    exact (show riemannianEDistOf P.metric P.basepoint y < _ from hy).le
  have hball : ∀ y : V k, ((φ k (ψ i) hi y : W k (f (ψ i))) : (X.obj (f (ψ i))).M) ∈
      riemannianClosedBallOf (X.obj (f (ψ i))).metric (X.obj (f (ψ i))).basepoint
        ((k + 2 : ℕ) : ℝ) := by
    intro y
    rw [hφF]
    have h1 := himg ⟨y, hmemV y, rfl⟩
    have hb : F.map (ψ i) P.basepoint = (X.obj (f (ψ i))).basepoint := F.basepoint_map (ψ i)
    rw [hb] at h1
    exact riemannianClosedBallOf_mono _ _ (by push_cast; linarith only [show (0 : ℝ) ≤ (k : ℝ) by positivity]) h1
  have hZ : ∀ x ∈ u, ∀ q : ℕ, q ≤ p → metricDerivNorm q (P.metric.restrictOpen (V k))
      (localPullMetric (h k (f (ψ i)) 0) (φ k (ψ i) hi) (hφ k (ψ i) hi))
      (localPullMetric (h k (f (ψ i)) 0) (φ k (ψ i) hi) (hφ k (ψ i) hi)) x ≤ 1 / 2 := by
    intro x hx q hq
    have h1 := hsw x (subset_closure hx) q hq
    simpa only [dite_eq_left hi] using h1
  have hS2 : metricDerivNormSupOn K p
      (localPullMetric (h k (f (ψ i)) s) (φ k (ψ i) hi) (hφ k (ψ i) hi))
      ((G s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η / 2 := by
    have h1 := hj₁ i hij₁
    simpa only [dite_eq_left hi] using h1
  set σi := σ (f (ψ i)) with hσi_def
  set A := localPullMetric (h k (f (ψ i)) σi) (φ k (ψ i) hi) (hφ k (ψ i) hi) with hA_def
  set B := localPullMetric (h k (f (ψ i)) s) (φ k (ψ i) hi) (hφ k (ψ i) hi) with hB_def
  set Z := localPullMetric (h k (f (ψ i)) 0) (φ k (ψ i) hi) (hφ k (ψ i) hi) with hZ_def
  set g₁ := P.metric.restrictOpen (V k) with hg₁_def
  have hequiv : ∀ x ∈ u, ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
      (1 + 1 : ℝ)⁻¹ * Z.inner x v v ≤ g₁.inner x v v ∧
        g₁.inner x v v ≤ (1 + 1) * Z.inner x v v := by
    intro x hx v
    have hb := Geometry.Metric.inner_bounds_of_metricDerivNorm_le Z g₁ x
      (hZ x hx 0 (Nat.zero_le _)) v
    have hnn : 0 ≤ Z.inner x v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact (Z.pos x v hv).le
    norm_num
    constructor <;> linarith only [hb.1, hb.2, hnn]
  have hcov : ∀ x ∈ u, ∀ q : ℕ, 1 ≤ q → q ≤ p → DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm q g₁ Z x ≤ 1 := by
    intro x hx q hq1 hqp
    obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq1
    rw [← DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricDerivNorm_succ_self_reference]
    exact (hZ x hx _ hqp).trans (by norm_num)
  have hlipK : ∀ r : ℕ, r ≤ p → metricDerivNormSupOn K r A B Z ≤ L' * |σi - s| := by
    intro r hr
    refine DifferentialGeometry.Geometry.Metric.Convergence.Time.metricDerivNormSupOn_le_of_forall K r _ _ _ _ (by positivity) fun a ha x _ => ?_
    rw [hA_def, hB_def, hZ_def, DerivativeNorm.metricDerivNorm_localPullMetric]
    exact (hLi σi hσI s hsk _ (hball x) a (ha.trans hr)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have hswapK := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricDerivNormSupOn_le_of_reference_swap_of_covDerivNorm hK hu hKu A B g₁ Z p
    zero_le_one le_rfl (by positivity : 0 ≤ L' * |σi - s|) hequiv hcov hlipK
  have hS2nn : 0 ≤ metricDerivNormSupOn K p B ((G s).restrictOpen (V k)) g₁ :=
    Real.sSup_nonneg fun r ⟨a, _, x, _, hr⟩ => hr ▸ Real.sqrt_nonneg _
  have hsmall : Λ * (L' * |σi - s|) < η / 2 := by
    have hlt : |σi - s| < η / (2 * (Λ * L' + 1)) := hσd.trans_le (min_le_right _ _)
    have hpos : 0 < 2 * (Λ * L' + 1) := by positivity
    rw [lt_div_iff₀ hpos] at hlt
    have h1 := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one : Λ * L' ≤ Λ * L' + 1) (abs_nonneg (σi - s))
    nlinarith only [hlt, h1]
  refine lt_of_le_of_lt (DifferentialGeometry.Geometry.Metric.Convergence.Time.metricDerivNormSupOn_le_of_forall K p _ _ _
    (Λ * (L' * |σi - s|) + metricDerivNormSupOn K p B ((G s).restrictOpen (V k)) g₁)
    (by positivity) fun a ha x hx => ?_) (by simpa only [add_halves] using add_lt_add hsmall hS2)
  exact (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricDerivNorm_triangle a A B _ g₁ x).trans (add_le_add
    ((DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.derivNorm_le_sup hK ha A B g₁ hx).trans hswapK) (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.derivNorm_le_sup hK ha B _ g₁ hx))

end ShiftedConvergenceAtZero

end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricFamilyShift
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.AncientPointedFlowLimitShiftedTransfer
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.AncientPointedFlowLimitShiftedTransfer
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Analysis.Pinching.Admissible

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood (metricDerivNorm_localPullMetric_of_injective)
open TopologicalSpace DifferentialGeometry.CheegerGromovCompactness

universe w

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

private local instance _root_.DifferentialGeometry.CheegerGromovCompactness.opensSigmaCompactWindowTransfer {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ThreeSpace Y] [SigmaCompactSpace Y] (U : Opens Y) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen Topology.Manifold.ThreeSpaceModel U.isOpen)

theorem abs_derivWithin_scalar_le_of_local_flow_limit_of_shrinking_sliver_on_window
    {X : PointedRiemannianSeq.{w, 0, 0} Topology.Manifold.ThreeSpaceModel} {P : PointedRiemannianManifold.{w, 0, 0} Topology.Manifold.ThreeSpaceModel}
    {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M}
    {h : ∀ k n, ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel (W k n)} {f : ℕ → ℕ} (hf : StrictMono f)
    {V : ℕ → Opens P.M} (hVmono : Monotone V) (hVcover : ∀ x : P.M, ∃ k, x ∈ V k)
    {N : ℕ → ℕ} {φ : ∀ k j, N k ≤ j → V k → W k (f j)}
    {hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel ∞ (φ k j hj)}
    {T : ℝ} (hT : 0 < T) {c τ : ℕ → ℝ} (hτ : ∀ k, 0 < τ k) (hcτ : ∀ k, c k < τ k)
    (hcmono : Monotone c) (hcT : ∀ s ∈ Ioc (-T) 0, ∃ k, -c k < s)
    {G : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P.M}
    (hG : IsSolutionOn ({ base.metric := G } : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P.M)
      (RealTimeInterval.openClosed (-T) 0 0 ⟨neg_lt_zero.mpr hT, le_rfl⟩)))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hconv : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ t ∈ Icc (-c k) 0,
        metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) t) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    (hsol : ∀ k : ℕ, ∀ᶠ n in atTop, IsSolutionOn ({ base.metric := h k n } :
      SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := W k n)
        (RealTimeInterval.closed (-τ k) 0 (neg_nonpos.mpr (hτ k).le))))
    {E : ℕ → Set ℝ} {ζ : ℕ → ℝ} (hζ : Tendsto ζ atTop (𝓝 0))
    (hE : ∀ n, (E n \ Icc (-(ζ n)) 0).Finite) {q Ctime : ℝ}
    (hderiv : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ s ∈ Ioo (-τ k) 0, s ∉ E n →
      ∀ z : W k n, q < metricScalarAt (h k n s) z →
        |derivWithin (fun v => metricScalarAt (h k n v) z) (Iic s) s| ≤
          Ctime * metricScalarAt (h k n s) z ^ 2) :
    ∀ t ∈ Ioo (-T) 0, ∀ x : P.M, 4 * max q 1 < metricScalarAt (G t) x →
      |derivWithin (fun v => metricScalarAt (G v) x) (Iic t) t| ≤
        16 * max Ctime 0 * metricScalarAt (G t) x ^ 2 := by
  intro t ht x hxq
  obtain ⟨k₁, hk₁⟩ := hVcover x
  obtain ⟨l, hl⟩ := hcT t ⟨ht.1, ht.2.le⟩
  set k := max k₁ l with hk_def
  have hxk : x ∈ V k := hVmono (le_max_left _ _) hk₁
  have htk : -c k < t := lt_of_le_of_lt (neg_le_neg (hcmono (le_max_right k₁ l))) hl
  have hckτ := hcτ k
  have hmin : -t < min T (c k) := lt_min (by linarith [ht.1]) (by linarith)
  set T' := (-t + min T (c k)) / 2 with hT'_def
  have hT'pos : 0 < T' := by
    have hsum : 0 < -t + min T (c k) := by linarith [hmin, ht.2]
    rw [hT'_def]
    exact half_pos hsum
  have hT'leT : T' ≤ T := by
    have hle : min T (c k) ≤ T := min_le_left _ _
    rw [hT'_def]
    linarith
  have hT'leck : T' ≤ c k := by
    have hle : min T (c k) ≤ c k := min_le_right _ _
    rw [hT'_def]
    linarith
  have htT' : t ∈ Ioo (-T') 0 := by
    constructor
    · rw [hT'_def]
      linarith
    · exact ht.2
  have hsubT : Ioo (-T') 0 ⊆ Ioo (-T) 0 := by
    intro s hs
    exact ⟨by linarith [hs.1, hT'leT], hs.2⟩
  have hsubck : Ioo (-T') 0 ⊆ Ioo (-c k) 0 := by
    intro s hs
    exact ⟨by linarith [hs.1, hT'leck], hs.2⟩
  let _ : SigmaCompactSpace (V k) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen Topology.Manifold.ThreeSpaceModel (V k).isOpen)
  let xk : V k := ⟨x, hxk⟩
  let seq : ℕ → ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel (V k) := fun i s =>
    if hi : N k ≤ ψ i then localPullMetric (h k (f (ψ i)) s) (φ k (ψ i) hi) (hφ k (ψ i) hi)
    else (G s).restrictOpen (V k)
  let F : ℕ → ℝ → ℝ := fun i s => metricScalarAt (seq i s) xk
  have hlim : ∀ s ∈ Icc (-c k) 0,
      Tendsto (fun i => F i s) atTop (𝓝 (metricScalarAt (G s) x)) := by
    intro s hs
    have hcp : MetricCPConvergenceOn {xk} 2 (fun i => seq i s) ((G s).restrictOpen (V k))
        (P.metric.restrictOpen (V k)) := by
      intro η hη
      obtain ⟨j₀, hj₀⟩ := hconv k {xk} isCompact_singleton 2 η hη
      refine ⟨j₀, fun i hi => ?_⟩
      obtain ⟨hi', hb⟩ := hj₀ i hi
      change metricDerivNormSupOn {xk} 2 (if hi : N k ≤ ψ i then _ else _) _ _ < η
      rw [dite_eq_left hi']
      exact hb s hs
    have hu := (hcp.tendstoUniformlyOn_metricScalarAt isCompact_singleton).tendsto_at
      (mem_singleton xk)
    rwa [metricScalarAt_restrictOpen] at hu
  have hFeq : ∀ i (hi : N k ≤ ψ i) (s : ℝ),
      F i s = metricScalarAt (h k (f (ψ i)) s) (φ k (ψ i) hi xk) := by
    intro i hi s
    change metricScalarAt (if hi : N k ≤ ψ i then _ else _) xk = _
    rw [dite_eq_left hi, metricScalarAt_localPull]
  have hfψ : Tendsto (fun i => f (ψ i)) atTop atTop := (hf.comp hψ).tendsto_atTop
  have hsolψ : ∀ᶠ i in atTop, IsSolutionOn ({ base.metric := h k (f (ψ i)) } :
      SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := W k (f (ψ i)))
        (RealTimeInterval.closed (-τ k) 0 (neg_nonpos.mpr (hτ k).le))) :=
    hfψ.eventually (hsol k)
  have hhi : ∀ᶠ i in atTop, N k ≤ ψ i :=
    hψ.tendsto_atTop.eventually (eventually_ge_atTop (N k))
  have hconv' : ∀ s ∈ Ioo (-T') 0,
      Tendsto (fun i => F i s) atTop (𝓝 (metricScalarAt (G s) x)) := by
    intro s hs
    exact hlim s ⟨(hsubck hs).1.le, hs.2.le⟩
  have hdiff' : ∀ᶠ i in atTop, ∀ s ∈ Ioo (-T') 0,
      DifferentiableAt ℝ (F i) s := by
    filter_upwards [hsolψ, hhi] with i hsi hhii
    intro s hs
    have hsτ : s ∈ Ioo (-τ k) 0 := ⟨by linarith [hT'leck, hs.1, hckτ], hs.2⟩
    have hfi : F i =
        fun v => metricScalarAt (h k (f (ψ i)) v) (φ k (ψ i) hhii xk) :=
      funext (hFeq i hhii)
    rw [hfi]
    have h := hsi.scalarTime (K := Ioo (-τ k) 0) (t := s) hsτ
      (fun u hu => ⟨hu.1.le, hu.2.le⟩) (φ k (ψ i) hhii xk)
    exact h.differentiableAt (Ioo_mem_nhds hsτ.1 hsτ.2)
  have hderψ : ∀ᶠ i in atTop,
      ∀ s ∈ Ioo (-τ k) 0, s ∉ E (f (ψ i)) →
        ∀ z : W k (f (ψ i)), q < metricScalarAt (h k (f (ψ i)) s) z →
          |derivWithin (fun v => metricScalarAt (h k (f (ψ i)) v) z) (Iic s) s| ≤
            Ctime * metricScalarAt (h k (f (ψ i)) s) z ^ 2 :=
    hfψ.eventually (hderiv k)
  have hderiv' : ∀ᶠ i in atTop,
      ∀ s ∈ Ioo (-T') 0, s ∉ E (f (ψ i)) → q < F i s →
        |deriv (F i) s| ≤ Ctime * (F i s) ^ 2 := by
    filter_upwards [hsolψ, hderψ, hhi] with i hsi hdi hhii
    intro s hs hsE hq
    have hsτ : s ∈ Ioo (-τ k) 0 := ⟨by linarith [hT'leck, hs.1, hckτ], hs.2⟩
    have hfi : F i =
        fun v => metricScalarAt (h k (f (ψ i)) v) (φ k (ψ i) hhii xk) :=
      funext (hFeq i hhii)
    have hdm : DifferentiableAt ℝ
        (fun v => metricScalarAt (h k (f (ψ i)) v) (φ k (ψ i) hhii xk)) s := by
      have h := hsi.scalarTime (K := Ioo (-τ k) 0) (t := s) hsτ
        (fun u hu => ⟨hu.1.le, hu.2.le⟩) (φ k (ψ i) hhii xk)
      exact h.differentiableAt (Ioo_mem_nhds hsτ.1 hsτ.2)
    have hd : DifferentiableAt ℝ (fun v => F i v) s := by
      rw [hfi]
      exact hdm
    have hderEq : deriv (fun v => F i v) s =
        derivWithin (fun v => metricScalarAt (h k (f (ψ i)) v)
          (φ k (ψ i) hhii xk)) (Iic s) s := by
      rw [hfi]
      exact (hdm.derivWithin (uniqueDiffWithinAt_Iic s)).symm
    have hq' : q < metricScalarAt (h k (f (ψ i)) s) (φ k (ψ i) hhii xk) := by
      rw [← hFeq i hhii s]
      exact hq
    rw [hderEq]
    simpa only [hFeq i hhii s] using
      hdi s hsτ hsE (φ k (ψ i) hhii xk) hq'
  have hf0 : DifferentiableOn ℝ (fun s => metricScalarAt (G s) x) (Ioo (-T') 0) := by
    intro s hs
    have hsT : s ∈ Ioo (-T) 0 := hsubT hs
    have h := hG.scalarTime (K := Ioo (-T) 0) (t := s) hsT
      (fun u hu => ⟨hu.1, hu.2.le⟩) x
    exact (h.differentiableAt (Ioo_mem_nhds hsT.1 hsT.2)).differentiableWithinAt
  exact DifferentialGeometry.Analysis.abs_derivWithin_le_of_eventually_abs_deriv_le_sq
    (f := F) (f₀ := fun s => metricScalarAt (G s) x)
    (E := fun i => E (f (ψ i))) (ζ := fun i => ζ (f (ψ i)))
    (C := Ctime) (q := q) (T := T')
    hT'pos hconv' (fun i => hE (f (ψ i))) (hζ.comp hfψ) hdiff' hderiv' hf0
    t htT' hxq

theorem _root_.DifferentialGeometry.CheegerGromovCompactness.tendsto_metricDerivNormSupOn_localPull_shifted_of_time_lipschitz_on_window
    {X : PointedRiemannianSeq.{w, 0, 0} Topology.Manifold.ThreeSpaceModel} {P : PointedRiemannianManifold.{w, 0, 0} Topology.Manifold.ThreeSpaceModel}
    {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M}
    {h : ∀ k n, ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel (W k n)} {f : ℕ → ℕ} (hf : StrictMono f)
    (F : PointedRiemannianConvergenceMaps X P f) (Cd : MetricConvergenceData F)
    (hcan : ∀ n, Cd.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    (hPc : MetricComplete P) {V : ℕ → Opens P.M}
    (hV : ∀ k, (V k : Set P.M) = riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2))
    {N : ℕ → ℕ} {φ : ∀ k j, N k ≤ j → V k → W k (f j)}
    {hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel ∞ (φ k j hj)}
    (hφF : ∀ k j (hj : N k ≤ j) (z : V k),
      ((φ k j hj z : W k (f j)) : (X.obj (f j)).M) = F.map j z)
    {c : ℕ → ℝ} {G : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P.M} (hG0 : G 0 = P.metric) {ψ : ℕ → ℕ}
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
  set D := metricCovariantDerivativeComparisonConstant (E := ThreeSpace) 2 p with hD_def
  have hD0 : 0 ≤ D := metric_covariant_derivative_comparison_constant_nonneg (E := ThreeSpace) 2 p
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
  have hswap := Geometry.Neck.eventually_metricDerivNorm_swap_le hconv0 hcl p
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
  have hinj : Function.Injective (φ k (ψ i) hi) := by
    intro z z' hzz
    have h1 : F.map (ψ i) z = F.map (ψ i) z' := by
      rw [← hφF k (ψ i) hi z, ← hφF k (ψ i) hi z', hzz]
    exact Subtype.ext ((F.partialDiffeomorph (ψ i)).injOn (hsrc (hmemV z)) (hsrc (hmemV z')) h1)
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
  have hequiv : ∀ x ∈ u, ∀ v : TangentSpace Topology.Manifold.ThreeSpaceModel x,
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
  have hcov : ∀ x ∈ u, ∀ q : ℕ, 1 ≤ q → q ≤ p → metricCovDerivNorm q g₁ Z x ≤ 1 := by
    intro x hx q hq1 hqp
    obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq1
    rw [← metricDerivNorm_succ_self_reference]
    exact (hZ x hx _ hqp).trans (by norm_num)
  have hlipK : ∀ r : ℕ, r ≤ p → metricDerivNormSupOn K r A B Z ≤ L' * |σi - s| := by
    intro r hr
    refine metricDerivNormSupOn_le_of_forall K r _ _ _ _ (by positivity) fun a ha x _ => ?_
    rw [metricDerivNorm_localPullMetric_of_injective _ _ _ _ hinj]
    exact (hLi σi hσI s hsk _ (hball x) a (ha.trans hr)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have hswapK := metricDerivNormSupOn_le_of_reference_swap_of_covDerivNorm hK hu hKu A B g₁ Z p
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
  refine lt_of_le_of_lt (metricDerivNormSupOn_le_of_forall K p _ _ _
    (Λ * (L' * |σi - s|) + metricDerivNormSupOn K p B ((G s).restrictOpen (V k)) g₁)
    (by positivity) fun a ha x hx => ?_) (by simpa only [add_halves] using add_lt_add hsmall hS2)
  exact (metricDerivNorm_triangle a A B _ g₁ x).trans (add_le_add
    ((derivNorm_le_sup hK ha A B g₁ hx).trans hswapK) (derivNorm_le_sup hK ha B _ g₁ hx))

theorem _root_.DifferentialGeometry.CheegerGromovCompactness.curvatureOperator_nonnegative_of_local_pinching_limit_on_window
    {X : PointedRiemannianSeq.{w, 0, 0} Topology.Manifold.ThreeSpaceModel} {P : PointedRiemannianManifold.{w, 0, 0} Topology.Manifold.ThreeSpaceModel}
    {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M} {h : ∀ k n, ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel (W k n)}
    {f : ℕ → ℕ} (hf : StrictMono f) {V : ℕ → Opens P.M} (hV : Monotone V)
    (hcover : ∀ x : P.M, ∃ k, x ∈ V k) {N : ℕ → ℕ}
    {φ : ∀ k j, N k ≤ j → V k → W k (f j)}
    {hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel ∞ (φ k j hj)}
    {T : ℝ} {c : ℕ → ℝ} (hcmono : Monotone c) (hcT : ∀ s ∈ Ioc (-T) 0, ∃ k, -c k < s)
    {G : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P.M} {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hconv : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ t ∈ Icc (-c k) 0,
        metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) t) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    {Q : ℕ → ℝ} (hQ : Tendsto Q atTop atTop) {Phi : ℝ → ℝ}
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ t ∈ Icc (-c k) 0, ∀ x : W k n,
      curvatureOperatorLowerBoundAt (h k n t) x (metricAlgebraicCurvatureTensorAt (h k n t) x)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (Q n) Phi (metricScalarAt (h k n t) x))) :
    ∀ t ∈ Ioc (-T) 0, ∀ x : P.M,
      metricAlgebraicCurvatureTensorAt (G t) x ∈ algebraicCurvatureOperatorNonnegativeCone := by
  intro t ht x
  obtain ⟨k, hxk⟩ := hcover x
  obtain ⟨l, hl⟩ := hcT t ht
  set n := max k l
  have hxn : x ∈ V n := hV (le_max_left k l) hxk
  have htn : t ∈ Icc (-c n) 0 :=
    ⟨(neg_le_neg (hcmono (le_max_right k l))).trans hl.le, ht.2⟩
  let _ : SigmaCompactSpace (V n) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen Topology.Manifold.ThreeSpaceModel (V n).isOpen)
  have hfψ : Tendsto (fun i => f (ψ i)) atTop atTop := (hf.comp hψ).tendsto_atTop
  obtain ⟨i0, hi0⟩ := eventually_atTop.mp
    ((hψ.tendsto_atTop.eventually (eventually_ge_atTop (N n))).and
      ((hQ.comp hfψ).eventually (eventually_gt_atTop (0 : ℝ))))
  let seq : ℕ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel (V n) := fun i =>
    localPullMetric (h n (f (ψ (i + i0))) t) (φ n (ψ (i + i0)) (hi0 (i + i0) (by omega)).1)
      (hφ n (ψ (i + i0)) (hi0 (i + i0) (by omega)).1)
  have hconvU : MetricCInfConvergenceOnCompacts seq ((G t).restrictOpen (V n))
      (P.metric.restrictOpen (V n)) := by
    intro K hK p η hη
    obtain ⟨j₀, hj₀⟩ := hconv n K hK p η hη
    refine ⟨j₀, fun i hi => ?_⟩
    obtain ⟨hi', hb⟩ := hj₀ (i + i0) (by omega)
    exact hb t htn
  have hpinchU : ∀ᶠ i in atTop, ∀ y : V n,
      curvatureOperatorLowerBoundAt (seq i) y (metricAlgebraicCurvatureTensorAt (seq i) y)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (Q (f (ψ (i + i0)))) Phi (metricScalarAt (seq i) y)) := by
    filter_upwards [(hfψ.comp (tendsto_add_atTop_nat i0)).eventually (hpinch n)] with i hi y
    have h1 := hi t htn (φ n (ψ (i + i0)) (hi0 (i + i0) (by omega)).1 y)
    rw [curvatureOperatorLowerBoundAt_localPullMetric_iff, metricScalarAt_localPull]
    exact h1
  have hnonneg := DifferentialGeometry.CheegerGromovCompactness.curvatureOperator_nonnegative_of_metricCInf_admissible_pinching_of_reference seq
    ((G t).restrictOpen (V n)) (P.metric.restrictOpen (V n)) hconvU hPhi
    (fun i => Q (f (ψ (i + i0)))) (fun i => (hi0 (i + i0) (by omega)).2)
    ((hQ.comp hfψ).comp (tendsto_add_atTop_nat i0)) hpinchU ⟨x, hxn⟩
  exact (metricAlgebraicCurvatureTensorAt_restrictOpen_mem_curvatureOperatorNonnegativeCone_iff
    (G t) (V n) ⟨x, hxn⟩).mp hnonneg

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

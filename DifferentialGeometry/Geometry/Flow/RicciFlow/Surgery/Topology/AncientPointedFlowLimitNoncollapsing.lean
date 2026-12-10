module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ParabolicNoncollapseLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.AncientLimitCanonicalWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.AncientPointedFlowLimitCurvature
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.AncientLimitCanonicalWitness
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Geometry.Comparison.ScalarComparison
public import DifferentialGeometry.Geometry.Comparison.ParabolicVolume

public section

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Surgery.Topology (opensInclusion opensInclusion_symm_apply)
open DifferentialGeometry (mfderiv_restrict_open)

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

open scoped TopologicalSpace.Opens



private theorem localPullMetric_inner_eq_partialDiffeomorph
    {L M : Type u} [TopologicalSpace L] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace L] [IsManifold CapCore.ThreeSpaceModel ∞ L]
    [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold CapCore.ThreeSpaceModel ∞ M]
    [T2Space L]
    (g : SmoothRiemannianMetric CapCore.ThreeSpaceModel M) (V : Opens L)
    (E : PartialDiffeomorph CapCore.ThreeSpaceModel CapCore.ThreeSpaceModel L M ∞) (φ : V → M)
    (hφ : IsLocalDiffeomorph CapCore.ThreeSpaceModel CapCore.ThreeSpaceModel ∞ φ)
    (heq : ∀ z : V, E z = φ z) (x : V) (v w : TangentSpace CapCore.ThreeSpaceModel x) :
    (localPullMetric g φ hφ).inner x v w =
      g.inner (E x) (mfderiv CapCore.ThreeSpaceModel CapCore.ThreeSpaceModel E (x : L) v) (mfderiv CapCore.ThreeSpaceModel CapCore.ThreeSpaceModel E (x : L) w) := by
  have hfun : φ = fun z : V => E z := funext fun z => (heq z).symm
  rw [localPullMetric_inner, hfun]
  simp only [DifferentialGeometry.mfderiv_restrict_open]
  rfl

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.isKappaNoncollapsed_of_local_flow_limit
    {X : PointedRiemannianSeq.{u, 0, 0} CapCore.ThreeSpaceModel} {P : PointedRiemannianManifold.{u, 0, 0} CapCore.ThreeSpaceModel}
    {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M}
    {h : ∀ k n, ℝ → SmoothRiemannianMetric CapCore.ThreeSpaceModel (W k n)}
    (hsol : ∀ k : ℕ, ∀ᶠ n in atTop, IsSolutionOn ({ metric := h k n } :
      SolutionBasic.SolutionFamily (I := CapCore.ThreeSpaceModel) (M := W k n)) (Analysis.TimeInterval.RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _))))
    {κ : ℝ} (hκ : 0 < κ) {radii : ℕ → ℝ} (hradii : Tendsto radii atTop atTop)
    (hnc : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ σ ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, ∀ z : W k n,
      ∀ r : ℝ, 0 < r → r ≤ radii n → Icc (σ - r ^ 2) σ ⊆ Icc (-((k + 2 : ℕ) : ℝ)) 0 →
      IsCompact (riemannianClosedBallOf (h k n σ) z r) →
      (∀ s ∈ Icc (σ - r ^ 2) σ, ∀ w ∈ riemannianBallOf (h k n σ) z r,
        r ^ 4 * CurvatureOperator.Derivatives.curvDerivNormSq 0 (h k n s) w ≤ 1) →
      ENNReal.ofReal (κ * r ^ 3) ≤
        riemannianVolumeMeasure CapCore.ThreeSpaceModel (W k n) (h k n σ) (riemannianBallOf (h k n σ) z r))
    {f : ℕ → ℕ} (hf : StrictMono f) (F : Convergence.PointedRiemannianConvergenceMaps X P f)
    {V : ℕ → Opens P.M} (hVmono : Monotone V) (hVcover : ∀ x : P.M, ∃ k, x ∈ V k)
    {N : ℕ → ℕ} (hVF : ∀ k j, N k ≤ j → (V k : Set P.M) ⊆ F.source j)
    (φ : ∀ k j, N k ≤ j → V k → W k (f j))
    (hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph CapCore.ThreeSpaceModel CapCore.ThreeSpaceModel ∞ (φ k j hj))
    (hφF : ∀ k j (hj : N k ≤ j) (z : V k),
      ((φ k j hj z : W k (f j)) : (X.obj (f j)).M) = F.map j z)
    {G : ℝ → SmoothRiemannianMetric CapCore.ThreeSpaceModel P.M}
    (hG : IsSolutionOn ({ metric := G } :
      SolutionBasic.SolutionFamily (I := CapCore.ThreeSpaceModel) (M := P.M)) ancientTimeInterval)
    (hcomplete : ∀ t ≤ 0, RiemannianMetricComplete (G t))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hconv : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
        Convergence.metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) s) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    {time : ancientTimeInterval.FlowTime}
    (B : Noncollapsing.FlowMetricBall ({ metric := G } :
      SolutionBasic.SolutionFamily (I := CapCore.ThreeSpaceModel) (M := P.M)) time)
    (hB : B.IsParabolicallyRmControlled) :
    B.IsKappaNoncollapsed (κ / 250) := by
  have hdim : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  set t : ℝ := (time : ℝ)
  set r : ℝ := B.radius
  set p : P.M := B.center
  have hr : 0 < r := B.radius_pos
  have ht0 : t ≤ 0 := time.2
  have hcpt : ∀ ρ : ℝ, IsCompact (riemannianClosedBallOf (G t) p ρ) :=
    fun ρ => (hcomplete t ht0).closedEBall_isCompact p ρ
  obtain ⟨k₁, hk₁⟩ := (hcpt r).elim_directed_cover (fun k => (V k : Set P.M))
    (fun k => (V k).isOpen) (fun x _ => mem_iUnion.2 (hVcover x)) hVmono.directed_le
  obtain ⟨k₂, hk₂⟩ := exists_nat_ge (r ^ 2 - t)
  set k : ℕ := max k₁ k₂
  have hKV : riemannianClosedBallOf (G t) p r ⊆ (V k : Set P.M) :=
    hk₁.trans (hVmono (le_max_left k₁ k₂))
  have hk : r ^ 2 - t ≤ (k : ℝ) :=
    hk₂.trans (Nat.cast_le.mpr (le_max_right k₁ k₂))
  have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hk2 : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
  have hpK : p ∈ riemannianClosedBallOf (G t) p r := by
    change riemannianEDistOf _ _ _ ≤ _
    rw [riemannianEDistOf_self]
    exact bot_le
  have hpV : p ∈ (V k : Set P.M) := hKV hpK
  set eps : ℝ := min (1 / 10) (1 / (40 * r ^ 2))
  have hr2 : 0 < r ^ 2 := by positivity
  have heps : 0 < eps := lt_min (by norm_num) (by positivity)
  have heps10 : eps ≤ 1 / 10 := min_le_left _ _
  have hepsK : 40 * eps ≤ 1 / r ^ 2 := by
    have h1 : eps ≤ 1 / (40 * r ^ 2) := min_le_right _ _
    have h2 : 40 * (1 / (40 * r ^ 2)) = 1 / r ^ 2 := by field_simp
    linarith only [h1, h2]
  have hfψ : Tendsto (fun i => f (ψ i)) atTop atTop := (hf.comp hψ).tendsto_atTop
  have hev : ∀ᶠ i in atTop, N k ≤ ψ i ∧
      IsSolutionOn ({ metric := h k (f (ψ i)) } :
        SolutionBasic.SolutionFamily (I := CapCore.ThreeSpaceModel) (M := W k (f (ψ i)))) (Analysis.TimeInterval.RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0
            (neg_nonpos.mpr (Nat.cast_nonneg _))) ∧
      r / 5 ≤ radii (f (ψ i)) ∧
      ∀ σ ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, ∀ z : W k (f (ψ i)),
        ∀ r' : ℝ, 0 < r' → r' ≤ radii (f (ψ i)) →
        Icc (σ - r' ^ 2) σ ⊆ Icc (-((k + 2 : ℕ) : ℝ)) 0 →
        IsCompact (riemannianClosedBallOf (h k (f (ψ i)) σ) z r') →
        (∀ s ∈ Icc (σ - r' ^ 2) σ, ∀ w ∈ riemannianBallOf (h k (f (ψ i)) σ) z r',
          r' ^ 4 * CurvatureOperator.Derivatives.curvDerivNormSq 0 (h k (f (ψ i)) s) w ≤ 1) →
        ENNReal.ofReal (κ * r' ^ 3) ≤
          riemannianVolumeMeasure CapCore.ThreeSpaceModel (W k (f (ψ i))) (h k (f (ψ i)) σ)
            (riemannianBallOf (h k (f (ψ i)) σ) z r') :=
    (hψ.tendsto_atTop.eventually (eventually_ge_atTop (N k))).and
      ((hfψ.eventually (hsol k)).and (((hradii.comp hfψ).eventually_ge_atTop (r / 5)).and
        (hfψ.eventually (hnc k))))
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 hev
  set m : ℕ → ℕ := fun i => ψ (i + i₀)
  have hm : ∀ i, i₀ ≤ i + i₀ := fun i => Nat.le_add_left _ _
  have hNk : ∀ i, N k ≤ m i := fun i => (hi₀ _ (hm i)).1
  let E : ∀ i, PartialDiffeomorph CapCore.ThreeSpaceModel CapCore.ThreeSpaceModel P.M (W k (f (m i))) ∞ := fun i =>
    (F.partialDiffeomorph (m i)).trans
      (opensInclusion (W k (f (m i))) (φ k (m i) (hNk i) ⟨p, hpV⟩)).symm
  have hsrcE : ∀ i, (V k : Set P.M) ⊆ (E i).source := by
    intro i z hz
    refine ⟨hVF k (m i) (hNk i) hz, ?_⟩
    have h1 := (φ k (m i) (hNk i) ⟨z, hz⟩).2
    rw [hφF] at h1
    exact h1
  have hEφ : ∀ i (z : V k), (E i) z = φ k (m i) (hNk i) z := by
    intro i z
    have hmem : (F.partialDiffeomorph (m i)) z ∈ W k (f (m i)) := by
      have h1 := (φ k (m i) (hNk i) z).2
      rw [hφF] at h1
      exact h1
    change (opensInclusion (W k (f (m i))) _).symm ((F.partialDiffeomorph (m i)) z) = _
    rw [opensInclusion_symm_apply _ _ hmem]
    exact Subtype.ext (hφF k (m i) (hNk i) z).symm
  let Sw : ∀ i, SolutionBasic.SolutionFamily (I := CapCore.ThreeSpaceModel) (M := V k) :=
    fun i => ({ metric := h k (f (m i)) } : SolutionBasic.SolutionFamily (I := CapCore.ThreeSpaceModel) (M := W k (f (m i)))).localPullback
      (φ k (m i) (hNk i)) (hφ k (m i) (hNk i))
  have hSw : ∀ i, IsSolutionOn (Sw i) (Analysis.TimeInterval.RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _))) := fun i =>
    (hi₀ _ (hm i)).2.1.localPullback _ _
  let Glim : SolutionBasic.SolutionFamily (I := CapCore.ThreeSpaceModel) (M := P.M) :=
    ({ metric := G } : SolutionBasic.SolutionFamily (I := CapCore.ThreeSpaceModel) (M := P.M))
  have hGlim : IsSolutionOn Glim (Analysis.TimeInterval.RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _))) :=
    isSolutionOn_timeRestrict hG (fun s hs => (show s ≤ 0 from hs.2))
      (fun s hs => (show s < 0 from hs.2))
  have hpair : ∀ i s, ∀ x : V k, ∀ v w : TangentSpace CapCore.ThreeSpaceModel x,
      ((Sw i).metric s).inner x v w =
        (h k (f (m i)) s).inner (E i x) (mfderiv CapCore.ThreeSpaceModel CapCore.ThreeSpaceModel (E i) (x : P.M) v)
          (mfderiv CapCore.ThreeSpaceModel CapCore.ThreeSpaceModel (E i) (x : P.M) w) := by
    intro i s x v w
    change (localPullMetric (h k (f (m i)) s) (φ k (m i) (hNk i)) (hφ k (m i) (hNk i))).inner
      x v w = _
    exact localPullMetric_inner_eq_partialDiffeomorph (h k (f (m i)) s) (V k)
      (E i) (φ k (m i) (hNk i)) (hφ k (m i) (hNk i)) (hEφ i) x v w
  have hconvW : ∀ K : Set (V k), IsCompact K → ∀ q : ℕ, ∀ e : ℝ, 0 < e →
      ∃ N' : ℕ, ∀ i ≥ N', ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
        Convergence.metricDerivNormSupOn K q ((Sw i).metric s)
          ((Glim.metric s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < e := by
    intro K hK q e he
    obtain ⟨j₀, hj⟩ := hconv k K hK q e he
    refine ⟨j₀, fun i hi s hs => ?_⟩
    obtain ⟨_, hb⟩ := hj (i + i₀) (hi.trans (Nat.le_add_right i i₀))
    exact hb s hs
  have hJ : Icc (t - r ^ 2) t ⊆ Icc (-((k + 1 : ℕ) : ℝ)) 0 := by
    intro s hs
    refine ⟨?_, hs.2.trans ht0⟩
    rw [hk1]
    linarith only [hk, hs.1]
  have hcmp := eventually_metricComparisonOn_of_local_flow_convergence (V k) Sw hSw Glim hGlim
    (a := -((k + 2 : ℕ) : ℝ)) (c := -((k + 1 : ℕ) : ℝ)) (b := 0)
    (by rw [hk1, hk2]; linarith only [])
    (by rw [hk1]; linarith only [(Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))])
    rfl (fun _ hx => hx)
    (P.metric.restrictOpen (V k)) hconvW (fun i => h k (f (m i)))
    (fun i => (E i : P.M → W k (f (m i)))) hpair
    (uniqueDiffOn_Icc (sub_lt_self t hr2)) hJ (hcpt r) hKV 2 heps
  obtain ⟨i, ⟨C⟩⟩ := hcmp.exists
  have hti := hi₀ _ (hm i)
  have htk : t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0 :=
    ⟨by rw [hk1]; linarith only [hk, hr2], ht0⟩
  have hwin5 : Icc (t - (r / 5) ^ 2) t ⊆ Icc (-((k + 2 : ℕ) : ℝ)) 0 := by
    intro s hs
    refine ⟨?_, hs.2.trans ht0⟩
    nlinarith only [hs.1, hr, hk, hk2]
  have hcurvG : ∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ riemannianBallOf (G t) p r,
      r ^ 4 * normSq0S (G s) y 4 (metricRm04At (G s) y) ≤ 1 := by
    intro s hs y hy
    simpa only [Noncollapsing.FlowMetricBall.rmNormSq, SolutionBasic.SolutionFamily.rm04, metricRm04_apply] using
      hB.2 s hs y hy
  refine ⟨div_pos hκ (by norm_num), ?_⟩
  rw [hdim]
  exact DifferentialGeometry.Geometry.Neck.MetricComparisonOn.volume_ball_ge_of_image_parabolic_volume_bound
    C hr (hcomplete t ht0)
    (hKV.trans (hsrcE i)) heps heps10 hepsK hκ.le hcurvG
    (hti.2.2.2 t htk (E i p) (r / 5) (div_pos hr (by norm_num)) hti.2.2.1 hwin5)

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.parabolicallyKappaNoncollapsedBelowScale_of_local_flow_limit
    {X : PointedRiemannianSeq.{u, 0, 0} CapCore.ThreeSpaceModel} {P : PointedRiemannianManifold.{u, 0, 0} CapCore.ThreeSpaceModel}
    {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M}
    {h : ∀ k n, ℝ → SmoothRiemannianMetric CapCore.ThreeSpaceModel (W k n)}
    (hsol : ∀ k : ℕ, ∀ᶠ n in atTop, IsSolutionOn ({ metric := h k n } :
      SolutionBasic.SolutionFamily (I := CapCore.ThreeSpaceModel) (M := W k n)) (Analysis.TimeInterval.RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _))))
    {κ : ℝ} (hκ : 0 < κ) {radii : ℕ → ℝ} (hradii : Tendsto radii atTop atTop)
    (hnc : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ σ ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, ∀ z : W k n,
      ∀ r : ℝ, 0 < r → r ≤ radii n → Icc (σ - r ^ 2) σ ⊆ Icc (-((k + 2 : ℕ) : ℝ)) 0 →
      IsCompact (riemannianClosedBallOf (h k n σ) z r) →
      (∀ s ∈ Icc (σ - r ^ 2) σ, ∀ w ∈ riemannianBallOf (h k n σ) z r,
        r ^ 4 * CurvatureOperator.Derivatives.curvDerivNormSq 0 (h k n s) w ≤ 1) →
      ENNReal.ofReal (κ * r ^ 3) ≤
        riemannianVolumeMeasure CapCore.ThreeSpaceModel (W k n) (h k n σ) (riemannianBallOf (h k n σ) z r))
    {f : ℕ → ℕ} (hf : StrictMono f) (F : Convergence.PointedRiemannianConvergenceMaps X P f)
    {V : ℕ → Opens P.M} (hVmono : Monotone V) (hVcover : ∀ x : P.M, ∃ k, x ∈ V k)
    {N : ℕ → ℕ} (hVF : ∀ k j, N k ≤ j → (V k : Set P.M) ⊆ F.source j)
    (φ : ∀ k j, N k ≤ j → V k → W k (f j))
    (hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph CapCore.ThreeSpaceModel CapCore.ThreeSpaceModel ∞ (φ k j hj))
    (hφF : ∀ k j (hj : N k ≤ j) (z : V k),
      ((φ k j hj z : W k (f j)) : (X.obj (f j)).M) = F.map j z)
    {G : ℝ → SmoothRiemannianMetric CapCore.ThreeSpaceModel P.M}
    (hG : IsSolutionOn ({ metric := G } :
      SolutionBasic.SolutionFamily (I := CapCore.ThreeSpaceModel) (M := P.M)) ancientTimeInterval)
    (hcomplete : ∀ t ≤ 0, RiemannianMetricComplete (G t))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hconv : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
        Convergence.metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) s) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ParabolicallyKappaNoncollapsedBelowScale ({ metric := G } :
      SolutionBasic.SolutionFamily (I := CapCore.ThreeSpaceModel) (M := P.M)) ancientTimeInterval (κ / 250) ρ :=
  ⟨hρ, fun _ B _ hB => isKappaNoncollapsed_of_local_flow_limit hsol hκ hradii hnc hf F hVmono
    hVcover hVF φ hφ hφF hG hcomplete hψ hconv B hB⟩

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.parabolicallyKappaNoncollapsedBelowScale_of_local_pinching_flow_limit
    {X : PointedRiemannianSeq.{u, 0, 0} CapCore.ThreeSpaceModel} {P : PointedRiemannianManifold.{u, 0, 0} CapCore.ThreeSpaceModel}
    {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M}
    {h : ∀ k n, ℝ → SmoothRiemannianMetric CapCore.ThreeSpaceModel (W k n)}
    (hsol : ∀ k : ℕ, ∀ᶠ n in atTop, IsSolutionOn ({ metric := h k n } :
      SolutionBasic.SolutionFamily (I := CapCore.ThreeSpaceModel) (M := W k n)) (Analysis.TimeInterval.RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _))))
    {κ : ℝ} (hκ : 0 < κ) {R : ℕ → ℝ} (hRlim : Tendsto R atTop atTop) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hnc : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ σ ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, ∀ z : W k n,
      ∀ r : ℝ, 0 < r → r ≤ ρ₀ * Real.sqrt (R n) →
      Icc (σ - r ^ 2) σ ⊆ Icc (-((k + 2 : ℕ) : ℝ)) 0 →
      IsCompact (riemannianClosedBallOf (h k n σ) z r) →
      (∀ s ∈ Icc (σ - r ^ 2) σ, ∀ w ∈ riemannianBallOf (h k n σ) z r,
        r ^ 4 * CurvatureOperator.Derivatives.curvDerivNormSq 0 (h k n s) w ≤ 1) →
      ENNReal.ofReal (κ * r ^ 3) ≤
        riemannianVolumeMeasure CapCore.ThreeSpaceModel (W k n) (h k n σ) (riemannianBallOf (h k n σ) z r))
    {f : ℕ → ℕ} (hf : StrictMono f) (F : Convergence.PointedRiemannianConvergenceMaps X P f)
    (hPc : MetricComplete P) (hconn : ConnectedSpace P.M) {V : ℕ → Opens P.M}
    (hV : ∀ k, (V k : Set P.M) = riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2))
    {N : ℕ → ℕ} (hVF : ∀ k j, N k ≤ j → (V k : Set P.M) ⊆ F.source j)
    (φ : ∀ k j, N k ≤ j → V k → W k (f j))
    (hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph CapCore.ThreeSpaceModel CapCore.ThreeSpaceModel ∞ (φ k j hj))
    (hφF : ∀ k j (hj : N k ≤ j) (z : V k),
      ((φ k j hj z : W k (f j)) : (X.obj (f j)).M) = F.map j z)
    {G : ℝ → SmoothRiemannianMetric CapCore.ThreeSpaceModel P.M} (hG0 : G 0 = P.metric)
    (hG : IsSolutionOn ({ metric := G } :
      SolutionBasic.SolutionFamily (I := CapCore.ThreeSpaceModel) (M := P.M)) ancientTimeInterval)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hconv : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
        Convergence.metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) s) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    {Q : ℕ → ℝ} (hQ : Tendsto Q atTop atTop) {Phi : ℝ → ℝ}
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, ∀ x : W k n,
      curvatureOperatorLowerBoundAt (h k n t) x (metricAlgebraicCurvatureTensorAt (h k n t) x)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (Q n) Phi (metricScalarAt (h k n t) x)))
    (ρ : ℝ) (hρ : 0 < ρ) :
    ParabolicallyKappaNoncollapsedBelowScale ({ metric := G } :
      SolutionBasic.SolutionFamily (I := CapCore.ThreeSpaceModel) (M := P.M)) ancientTimeInterval (κ / 250) ρ := by
  have hmono : Monotone V := by
    intro k l hkl z hz
    change z ∈ (V l : Set P.M)
    have hz' : z ∈ (V k : Set P.M) := hz
    rw [hV] at hz' ⊢
    refine DifferentialGeometry.riemannianBallOf_mono _ _ ?_ hz'
    have : ((k + 1 : ℕ) : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hkl 1
    linarith
  have hcover : ∀ x : P.M, ∃ k, x ∈ V k := by
    intro x
    have hne := riemannianEDistOf_ne_top P.metric P.basepoint x
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * (riemannianEDistOf P.metric P.basepoint x).toReal)
    refine ⟨k, ?_⟩
    change x ∈ (V k : Set P.M)
    rw [hV]
    refine (ENNReal.lt_ofReal_iff_toReal_lt hne).mpr ?_
    push_cast
    linarith
  have hcomplete := (ancient_pointed_flow_limit_curvatureOperator_nonnegative_and_complete hf hPc
    hconn hV hG0 hG hψ hconv hQ hPhi hpinch).2
  have hradii : Tendsto (fun n => ρ₀ * Real.sqrt (R n)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp hRlim).const_mul_atTop hρ₀
  exact parabolicallyKappaNoncollapsedBelowScale_of_local_flow_limit hsol hκ hradii hnc hf F hmono
    hcover hVF φ hφ hφF hG hcomplete hψ hconv ρ hρ

end DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology

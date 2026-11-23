module

public import Batteries.Tactic.OpenPrivate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessProjection
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.AncientLimitCanonicalWitness
public import DifferentialGeometry.Topology.SigmaCompactOpen
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.AncientLimitCanonicalWitness
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Metric.Comparison.IsometricBalls
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.ScalarConvergence
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricFamilyShift
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialScalarBound
public import DifferentialGeometry.Geometry.Neck.ScalarBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.AncientPointedFlowLimitBoundedCurvature
public import DifferentialGeometry.Analysis.Calculus.DifferentialInequalityStability
public import DifferentialGeometry.Geometry.Metric.Isometry.PartialDiffeomorph
public import DifferentialGeometry.Geometry.Metric.BallChain
public import DifferentialGeometry.Geometry.Neck.RelativeNeckPath
public import DifferentialGeometry.Geometry.Neck.SpatialTolerance
public import DifferentialGeometry.Topology.Connected.MonotoneCover
public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Construction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.LineFromSeparatingSet

@[expose] public section

section AncientLimitSurvivorCanonicalWitnessSource

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology
open KappaSolutions
open DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood (opensInclusion opensInclusion_symm_apply windowedModelWitnessOfLimitComparison)

universe u

open scoped TopologicalSpace.Opens

section Limit

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

private theorem localPullMetric_inner_of_eq_partialDiffeomorph
    {A B : Type u} [TopologicalSpace A] [ChartedSpace ThreeSpace A] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ A]
    [T2Space A] [TopologicalSpace B] [ChartedSpace ThreeSpace B] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ B]
    (U : Opens A) (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel B)
    (e : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel A B ∞) (φ : U → B)
    (hφ : IsLocalDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel ∞ φ)
    (heq : ∀ x : U, e x = φ x) :
    ∀ (x : U) (v w : TangentSpace Topology.Manifold.ThreeSpaceModel x),
      (localPullMetric g φ hφ).inner x v w =
        g.inner (e x) (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel e (x : A) v) (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel e (x : A) w) := by
  intro x v w
  have hfun : φ = fun z : U => e z := funext fun z => (heq z).symm
  rw [localPullMetric_inner, hfun]
  simp only [DifferentialGeometry.mfderiv_restrict_open]
  rfl

theorem eventually_exists_canonicalWitness_survivor_of_ancient_pointed_flow_limit
    {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1 / 11) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (X : PointedRiemannianSeq.{u, 0, 0} Topology.Manifold.ThreeSpaceModel) (D : ℕ → RealTimeInterval)
      (S : ∀ n, SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := (X.obj n).M) (D n)) (t R : ℕ → ℝ)
      (hR : ∀ n, 0 < R n), (∀ n, IsSolutionOn (S n)) →
      (∀ n, (S n).scalar (t n) (X.obj n).basepoint = R n) →
      (∀ n, (X.obj n).metric = scaleMetric (R n) (hR n) ((S n).base.metric (t n))) →
      (∀ n, ∃ η : ℝ, 0 < η ∧ Icc (t n - η) (t n) ⊆ (D n).carrier) →
    ∀ (W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M)
      (h : ∀ k n, ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel (W k n)),
      (∀ k : ℕ, ∀ᶠ n in atTop, IsSolutionOn ({ base.metric := h k n } :
        SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := W k n)
          (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _))))) →
      (∀ k : ℕ, ∀ᶠ n in atTop,
        (W k n : Set (X.obj n).M) =
          riemannianBallOf (X.obj n).metric (X.obj n).basepoint ((k + 3 : ℕ) : ℝ) ∧
        ∀ s ∈ Icc (-((k + 2 : ℕ) : ℝ)) 0, t n + s / R n ∈ (D n).carrier →
          h k n s = scaleMetric (R n) (hR n) (((S n).base.metric (t n + s / R n)).restrictOpen
            (W k n))) →
    ∀ (f : ℕ → ℕ), StrictMono f → ∀ (P : PointedRiemannianManifold.{u, 0, 0} Topology.Manifold.ThreeSpaceModel)
      (F : PointedRiemannianConvergenceMaps X P f), MetricComplete P →
      (∀ r : ℝ, 0 < r → ∀ᶠ n in atTop,
        riemannianClosedBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint r ⊆ F.target n) →
    ∀ (V : ℕ → Opens P.M) (N : ℕ → ℕ),
      (∀ k, (V k : Set P.M) = riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2)) →
      (∀ k j, N k ≤ j → (V k : Set P.M) ⊆ F.source j) →
    ∀ (φ : ∀ k j, N k ≤ j → V k → W k (f j))
      (hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel ∞ (φ k j hj)),
      (∀ k j (hj : N k ≤ j) (z : V k),
        ((φ k j hj z : W k (f j)) : (X.obj (f j)).M) = F.map j z) →
    ∀ (G : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P.M)
      (hG : IsSolutionOn ({ base.metric := G } :
        SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P.M) ancientTimeInterval)), G 0 = P.metric →
    ∀ ψ : ℕ → ℕ, StrictMono ψ →
      (∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
        ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
          metricDerivNormSupOn K p
            (localPullMetric (h k (f (ψ i)) s) (φ k (ψ i) hi) (hφ k (ψ i) hi))
            ((G s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η) →
    ∀ κ : ℝ, IsAncientKappaSolution κ (flowOfMetric ancientTimeInterval P G hG) →
      PointedFlowScalarAtBase (flowOfMetric ancientTimeInterval P G hG) 1 →
      TangentOrientationSection P.M →
      ∃ k : ℕ, 2 * C + 1 < ((k + 3 : ℕ) : ℝ) ∧ ∀ᶠ i in atTop,
        ∃ hy : (X.obj (f (ψ i))).basepoint ∈ W k (f (ψ i)),
        ∃ K : CanonicalWitness ({ base.metric := h k (f (ψ i)) } :
            SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := W k (f (ψ i)))
              (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _))))
            ε C C ⟨_, hy⟩ 0, K.capTubeHasNeckChart ε := by
  obtain ⟨C, δ, hC, hδ, hδ1, htr⟩ :=
    exists_uniform_canonicalWitness_with_cap_neck_charts_of_windowedModelWitness.{u} hε hsmall
  refine ⟨C, hC, ?_⟩
  intro X D S t R hR hS hRdef hX hleft W h hsolh hid f hf P F hPc hcap V N hV hVF φ hφ hφF G
    hG hG0 ψ hψ hconv κ hanc hbase o
  set T : ℝ := δ⁻¹
  set rad : ℝ := modelRadius δ
  have hT : 0 < T := inv_pos.mpr hδ
  have hrad : 0 < rad := inv_pos.mpr (Real.sqrt_pos.mpr hδ)
  have hθ : (0 : ℝ) ≤ T + 1 := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * (rad + 1) + T + 1 + 2 * C)
  have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hk2 : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
  have hk3 : ((k + 3 : ℕ) : ℝ) = (k : ℝ) + 3 := by push_cast; ring
  refine ⟨k, by rw [hk3]; linarith only [hk, hrad, hT], ?_⟩
  have hKV : riemannianClosedBallOf P.metric P.basepoint (rad + 1) ⊆ (V k : Set P.M) := by
    rw [hV k]
    intro y hy
    refine lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
    rw [hk1]
    linarith only [hk, hT, hC]
  have hKsub : riemannianClosedBallOf P.metric P.basepoint rad ⊆
      riemannianClosedBallOf P.metric P.basepoint (rad + 1) :=
    riemannianClosedBallOf_mono _ _ (by linarith only)
  have hcomplete : DifferentialGeometry.RiemannianMetricComplete (I := Topology.Manifold.ThreeSpaceModel) P.metric :=
    ⟨MetricComplete.complete P hPc⟩
  have hKc : IsCompact (riemannianClosedBallOf P.metric P.basepoint rad) :=
    hcomplete.closedEBall_isCompact _ _
  have hfψ : Tendsto (fun i => f (ψ i)) atTop atTop := (hf.comp hψ).tendsto_atTop
  have hev : ∀ᶠ i in atTop, N k ≤ ψ i ∧
      IsSolutionOn ({ base.metric := h k (f (ψ i)) } :
        SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := W k (f (ψ i)))
          (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _)))) ∧
      ((W k (f (ψ i)) : Set (X.obj (f (ψ i))).M) =
          riemannianBallOf (X.obj (f (ψ i))).metric (X.obj (f (ψ i))).basepoint
            ((k + 3 : ℕ) : ℝ) ∧
        ∀ s ∈ Icc (-((k + 2 : ℕ) : ℝ)) 0,
          t (f (ψ i)) + s / R (f (ψ i)) ∈ (D (f (ψ i))).carrier →
          h k (f (ψ i)) s = scaleMetric (R (f (ψ i))) (hR _)
            (((S (f (ψ i))).base.metric (t (f (ψ i)) + s / R (f (ψ i)))).restrictOpen
              (W k (f (ψ i))))) ∧
      riemannianClosedBallOf (X.obj (f (ψ i))).metric (X.obj (f (ψ i))).basepoint rad ⊆
        F.target (ψ i) :=
    (hψ.tendsto_atTop.eventually (eventually_ge_atTop (N k))).and
      ((hfψ.eventually (hsolh k)).and ((hfψ.eventually (hid k)).and
        (hψ.tendsto_atTop.eventually (hcap rad hrad))))
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 hev
  set m : ℕ → ℕ := fun i => ψ (i + i₀)
  have hm : ∀ i, i₀ ≤ i + i₀ := fun i => Nat.le_add_left _ _
  have hNk : ∀ i, N k ≤ m i := fun i => (hi₀ _ (hm i)).1
  have hyW : ∀ i, (X.obj (f (m i))).basepoint ∈ W k (f (m i)) := by
    intro i
    change (X.obj (f (m i))).basepoint ∈ (W k (f (m i)) : Set (X.obj (f (m i))).M)
    rw [(hi₀ _ (hm i)).2.2.1.1]
    change riemannianEDistOf _ _ _ < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 (by rw [hk3]; positivity)
  let E : ∀ i, PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel P.M (W k (f (m i))) ∞ := fun i =>
    (F.partialDiffeomorph (m i)).trans (opensInclusion (W k (f (m i))) ⟨_, hyW i⟩).symm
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
    change (opensInclusion (W k (f (m i))) ⟨_, hyW i⟩).symm ((F.partialDiffeomorph (m i)) z) = _
    rw [opensInclusion_symm_apply _ _ hmem]
    exact Subtype.ext (hφF k (m i) (hNk i) z).symm
  let Sw : ∀ i, SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := V k)
      (RealTimeInterval.closed (-(T + 1)) 0 (neg_nonpos.mpr hθ)) := fun i =>
    (({ base.metric := h k (f (m i)) } : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := W k (f (m i)))
      (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0
        (neg_nonpos.mpr (Nat.cast_nonneg _)))).timeRestrict
      (RealTimeInterval.closed (-(T + 1)) 0 (neg_nonpos.mpr hθ))).localPullback
      (φ k (m i) (hNk i)) (hφ k (m i) (hNk i))
  have hSw : ∀ i, IsSolutionOn (Sw i) := fun i =>
    (isSolutionOn_timeRestrict
      (D' := RealTimeInterval.closed (-(T + 1)) 0 (neg_nonpos.mpr hθ)) (hi₀ _ (hm i)).2.1
      (fun s (hs : s ∈ Icc (-(T + 1)) 0) => (⟨by rw [hk2]; linarith only [hk, hrad, hC, hs.1], hs.2⟩ :
        s ∈ Icc (-((k + 2 : ℕ) : ℝ)) 0))
      (fun s (hs : s ∈ Ioo (-(T + 1)) 0) => (⟨by rw [hk2]; linarith only [hk, hrad, hC, hs.1], hs.2⟩ :
        s ∈ Ioo (-((k + 2 : ℕ) : ℝ)) 0))).localPullback _ _
  let Glim : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P.M)
      (RealTimeInterval.closed (-(T + 1)) 0 (neg_nonpos.mpr hθ)) :=
    ({ base.metric := G } : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P.M) ancientTimeInterval).timeRestrict _
  have hGlim : IsSolutionOn Glim :=
    isSolutionOn_timeRestrict hG (fun s hs => (show s ≤ 0 from hs.2))
      (fun s hs => (show s < 0 from hs.2))
  have hpair := fun i s =>
    localPullMetric_inner_of_eq_partialDiffeomorph (V k) (h k (f (m i)) s) (E i)
      (φ k (m i) (hNk i)) (hφ k (m i) (hNk i)) (hEφ i)
  have hconvW : ∀ K : Set (V k), IsCompact K → ∀ r : ℕ, ∀ e : ℝ, 0 < e →
      ∃ N' : ℕ, ∀ i ≥ N', ∀ s ∈ Icc (-T) 0,
        metricDerivNormSupOn K r ((Sw i).base.metric s)
          ((Glim.base.metric s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < e := by
    intro K hK r e he
    obtain ⟨j₀, hj⟩ := hconv k K hK r e he
    refine ⟨j₀, fun i hi s hs => ?_⟩
    obtain ⟨_, hb⟩ := hj (i + i₀) (hi.trans (Nat.le_add_right _ _))
    exact hb s ⟨by rw [hk1]; linarith only [hk, hrad, hC, hs.1], hs.2⟩
  have hcmp := eventually_metricComparisonOn_of_local_flow_convergence (V k) Sw hSw Glim hGlim
    (a := -(T + 1)) (c := -T) (b := 0) (by linarith only) (by linarith only [hT]) rfl (fun _ hx => hx)
    (P.metric.restrictOpen (V k)) hconvW (fun i => h k (f (m i)))
    (fun i => (E i : P.M → W k (f (m i)))) hpair
    (uniqueDiffOn_Icc (show -T < 0 by linarith only [hT])) subset_rfl hKc (hKsub.trans hKV)
    (modelOrder δ) hδ
  have hwit : ∀ i, Nonempty (Geometry.Metric.Comparison.MetricComparisonOn Glim.base.metric (h k (f (m i)))
      (E i : P.M → W k (f (m i)))
      (riemannianClosedBallOf P.metric P.basepoint rad) (Icc (-T) 0) (modelOrder δ) δ) →
      ∃ hy : (X.obj (f (m i))).basepoint ∈ W k (f (m i)),
      ∃ K : CanonicalWitness ({ base.metric := h k (f (m i)) } :
          SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := W k (f (m i)))
            (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _))))
          ε C C ⟨_, hy⟩ 0, K.capTubeHasNeckChart ε := by
    rintro i ⟨cmp⟩
    have hRn := hR (f (m i))
    obtain ⟨η, hη, hηs⟩ := hleft (f (m i))
    have hid' := (hi₀ _ (hm i)).2.2.1.2
    have hL : -(((k + 2 : ℕ) : ℝ)) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg _)
    have ht0 : t (f (m i)) + 0 / R (f (m i)) ∈ (D (f (m i))).carrier := by
      rw [zero_div, add_zero]
      exact hηs ⟨by linarith only [hη], le_rfl⟩
    have h0mem : (0 : ℝ) ∈ Icc (-((k + 2 : ℕ) : ℝ)) 0 := ⟨hL, le_rfl⟩
    have hh0 : h k (f (m i)) 0 = (X.obj (f (m i))).metric.restrictOpen (W k (f (m i))) := by
      rw [hid' 0 h0mem ht0]
      simp only [zero_div, add_zero]
      rw [hX, DifferentialGeometry.scaleMetric_restrictOpen
        ((S (f (m i))).base.metric (t (f (m i)))) (W k (f (m i))) (hR (f (m i)))]
    have hQ1 : metricScalarAt (h k (f (m i)) 0) ⟨_, hyW i⟩ = 1 := by
      rw [hh0, metricScalarAt_restrictOpen, hX, Geometry.Curvature.metricScalarAt_scaleMetric]
      change (R (f (m i)))⁻¹ *
        metricScalarAt ((S (f (m i))).base.metric (t (f (m i)))) _ = 1
      have hscalar : metricScalarAt ((S (f (m i))).base.metric (t (f (m i))))
          (X.obj (f (m i))).basepoint = R (f (m i)) := hRdef (f (m i))
      rw [hscalar, inv_mul_cancel₀ hRn.ne']
    have hbV : P.basepoint ∈ V k := hKV (by
      change riemannianEDistOf _ _ _ ≤ _
      rw [riemannianEDistOf_self]
      exact bot_le)
    have hcapW : riemannianBallOf (h k (f (m i)) 0) ⟨_, hyW i⟩ (modelRadius δ - 1) ⊆
        (E i) '' (E i).source := by
      rw [hh0]
      intro w hw
      have hamb := lt_of_le_of_lt (riemannianEDistOf_le_restrictOpen _ _ ⟨_, hyW i⟩ w) hw
      have hwT : (w : (X.obj (f (m i))).M) ∈ (F.partialDiffeomorph (m i)).target :=
        (hi₀ _ (hm i)).2.2.2 (le_trans hamb.le (ENNReal.ofReal_le_ofReal (by linarith only)))
      have hzw := (F.partialDiffeomorph (m i)).toPartialEquiv.right_inv hwT
      have hmem : (F.partialDiffeomorph (m i))
          ((F.partialDiffeomorph (m i)).toPartialEquiv.symm w) ∈ W k (f (m i)) := by
        rw [hzw]
        exact w.2
      refine ⟨(F.partialDiffeomorph (m i)).toPartialEquiv.symm w,
        ⟨(F.partialDiffeomorph (m i)).toPartialEquiv.map_target hwT, hmem⟩, ?_⟩
      change (opensInclusion _ _).symm ((F.partialDiffeomorph (m i))
        ((F.partialDiffeomorph (m i)).toPartialEquiv.symm w)) = w
      rw [opensInclusion_symm_apply _ _ hmem]
      exact Subtype.ext hzw
    let Wit := windowedModelWitnessOfLimitComparison hL (h k (f (m i)))
      ⟨_, hyW i⟩ hQ1 (κ := κ) hδ hδ1 (by rw [hk2]; linarith only [hk, hrad, hC]) P G hG hG0 hanc hbase (E i)
      (hKV.trans (hsrcE i))
      ((hEφ i ⟨_, hbV⟩).trans
        (Subtype.ext ((hφF k (m i) (hNk i) ⟨_, hbV⟩).trans (F.basepoint_map (m i))))) cmp hcapW
    have hregh : Ioo (0 - (δ * metricScalarAt (h k (f (m i)) 0) ⟨_, hyW i⟩)⁻¹) 0 ⊆
        (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 hL).regular := by
      rw [hQ1, mul_one]
      intro s hs
      exact ⟨by rw [hk2]; linarith only [hk, hrad, hC, hs.1], hs.2⟩
    exact ⟨hyW i, htr κ (W k (f (m i))) _ _ (hi₀ _ (hm i)).2.1 δ _ 0 Wit le_rfl hregh o⟩
  obtain ⟨i₁, hi₁⟩ := eventually_atTop.1 (hcmp.mono fun i hi => hwit i hi)
  refine eventually_atTop.2 ⟨i₁ + i₀, fun i hi => ?_⟩
  obtain ⟨l, rfl⟩ : ∃ l, i = l + i₀ :=
    ⟨i - i₀, (Nat.sub_add_cancel ((Nat.le_add_left i₀ i₁).trans hi)).symm⟩
  exact hi₁ l (Nat.le_of_add_le_add_right hi)

end Limit

section Conversion

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private theorem exists_neck_of_cast_metric {g g' : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M} (hg : g = g')
    {ε C1 C2 : ℝ} {x : M} (W : SpatialCanonicalWitness g ε C1 C2 x)
    (hW : W.capTubeHasNeckChart ε) :
    ∃ W' : SpatialCanonicalWitness g' ε C1 C2 x, W'.capTubeHasNeckChart ε ∧
      ((∃ n, W'.alternative = SpatialCanonicalAlternative.neck n) → ∃ n, W.alternative = SpatialCanonicalAlternative.neck n) ∧
      W'.radius = W.radius := by
  subst hg
  exact ⟨W, hW, id, rfl⟩

private theorem exists_neck_of_cast_point {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M} {ε C1 C2 : ℝ}
    {p q : M} (hpq : p = q) (W : SpatialCanonicalWitness g ε C1 C2 p)
    (h : ∃ n, (hpq ▸ W : SpatialCanonicalWitness g ε C1 C2 q).alternative = SpatialCanonicalAlternative.neck n) :
    ∃ n, W.alternative = SpatialCanonicalAlternative.neck n := by
  subst hpq
  exact h

omit [SigmaCompactSpace M] in
private theorem exists_neck_of_alternative_pushforward_eq_neck
    {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ N]
    [T2Space N] {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M}
    {h : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel N} {eps C : ℝ} {x : N} {V : Set N}
    {A : SpatialCanonicalAlternative h eps C x V} {e : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel N M ∞}
    {hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace Topology.Manifold.ThreeSpaceModel z,
      g.inner (e z) (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel e z v) (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel e z w) = h.inner z v w}
    {hV : V ⊆ e.source} {hVc : IsCompact V}
    {hdist : ∀ y ∈ V, Geometry.Metric.metricDistance h x y ≤ Geometry.Metric.metricDistance g (e x) (e y)}
    {hneck : ∀ n, A = SpatialCanonicalAlternative.neck n → ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, n.neck.map z ∈ e.source}
    {hcap : ∀ c d, A = SpatialCanonicalAlternative.cap c d →
      ∀ i, ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, (c.chain.necks i).map z ∈ e.source}
    {n : SpatialLocalNeck g eps (e x) (e '' V)}
    (heq : A.pushforward e hiso hV hVc hdist hneck hcap = SpatialCanonicalAlternative.neck n) :
    ∃ n', A = SpatialCanonicalAlternative.neck n' := by
  cases A with
  | neck data => exact ⟨data, rfl⟩
  | cap data deep => cases heq
  | positive whole data sec => cases heq
  | round whole data => cases heq

private theorem exists_neck_of_witness_pushforward_eq_neck
    {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ N]
    [T2Space N] [SigmaCompactSpace N] {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M}
    {h : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel N} {eps C1 C2 : ℝ} {x : N}
    (W : SpatialCanonicalWitness h eps C1 C2 x) (e : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace Topology.Manifold.ThreeSpaceModel z,
      g.inner (e z) (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel e z v) (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel e z w) = h.inner z v w)
    {R : ℝ} (hR : 2 * W.radius < R) (hcpt : IsCompact (riemannianClosedBallOf h x R))
    (hsrc : riemannianClosedBallOf h x R ⊆ e.source)
    (hneck : ∀ n, W.alternative = SpatialCanonicalAlternative.neck n →
      ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, n.neck.map z ∈ e.source)
    (hcap : ∀ c d, W.alternative = SpatialCanonicalAlternative.cap c d →
      ∀ i, ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, (c.chain.necks i).map z ∈ e.source)
    {n : SpatialLocalNeck g eps (e x) (W.pushforward e hiso hR hcpt hsrc hneck hcap).domain.carrier}
    (heq : (W.pushforward e hiso hR hcpt hsrc hneck hcap).alternative = SpatialCanonicalAlternative.neck n) :
    ∃ n', W.alternative = SpatialCanonicalAlternative.neck n' := by
  change W.alternative.pushforward e hiso (domain_subset_of_ball_subset W hR hsrc)
    W.domain.compact (metricDistance_le_image W e hiso hR hcpt hsrc) hneck hcap = _ at heq
  exact exists_neck_of_alternative_pushforward_eq_neck heq

omit [SigmaCompactSpace M] in
private theorem exists_neck_of_alternative_scaleMetric_eq_neck
    {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M} {eps C : ℝ} {x : M} {V : Set M} {c : ℝ} {hc : 0 < c}
    {A : SpatialCanonicalAlternative g eps C x V}
    {n : SpatialLocalNeck (scaleMetric c hc g) eps x V}
    (heq : A.scaleMetric c hc = SpatialCanonicalAlternative.neck n) : ∃ n', A = SpatialCanonicalAlternative.neck n' := by
  cases A with
  | neck data => exact ⟨data, rfl⟩
  | cap data deep => cases heq
  | positive whole data sec => cases heq
  | round whole data => cases heq

private theorem exists_neck_of_toSpatial_eq_neck {D : RealTimeInterval}
    {S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D} {eps C1 C2 t : ℝ} {x : M}
    (K : CanonicalWitness S eps C1 C2 x t)
    (h : ∃ n, K.toSpatial.alternative = SpatialCanonicalAlternative.neck n) : ∃ n, K.alternative = CanonicalAlternative.neck n := by
  obtain ⟨n, hn⟩ := h
  change K.alternative.toSpatial = SpatialCanonicalAlternative.neck n at hn
  cases halt : K.alternative with
  | neck data => exact ⟨data, rfl⟩
  | cap data deep =>
    rw [halt] at hn
    cases hn
  | positive whole data sec =>
    rw [halt] at hn
    cases hn
  | round whole data =>
    rw [halt] at hn
    cases hn

theorem exists_spatialCanonicalWitness_of_canonicalWitness_restrictOpen [CompactSpace M]
    (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M) {R : ℝ} (hR : 0 < R) (U : Opens M) (x : U)
    (hQ : metricScalarAt g x.val = R) {L : ℝ} (hL : -L ≤ 0)
    (h : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel U) (hh0 : h 0 = scaleMetric R hR (g.restrictOpen U))
    {ε C : ℝ}
    (K : CanonicalWitness ({ base.metric := h } : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := U)
      (RealTimeInterval.closed (-L) 0 hL)) ε C C x 0)
    (hK : K.capTubeHasNeckChart ε)
    (hball : riemannianClosedBallOf (scaleMetric R hR g) x.val (2 * C + 1) ⊆ U) :
    ∃ W : SpatialCanonicalWitness g ε C C x.val, W.capTubeHasNeckChart ε ∧
      ((∃ n, W.alternative = SpatialCanonicalAlternative.neck n) → ∃ n, K.alternative = CanonicalAlternative.neck n) := by
  set g' : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M := scaleMetric R hR g with hg'
  have hpull : h 0 = localPullMetric g' Subtype.val (isLocalDiffeomorph_subtype_val U) := by
    rw [hh0, DifferentialGeometry.scaleMetric_restrictOpen g U hR, localPullMetric_subtype_val]
  have hscal : metricScalarAt (h 0) x = 1 := by
    rw [hh0, Geometry.Curvature.metricScalarAt_scaleMetric, metricScalarAt_restrictOpen, hQ,
      inv_mul_cancel₀ hR.ne']
  have hrad0 : K.toSpatial.radius ≤ C := by
    have h1 := K.radius_upper
    change K.radius ≤ C / Real.sqrt (metricScalarAt (h 0) x) at h1
    rw [hscal, Real.sqrt_one, div_one] at h1
    exact h1
  obtain ⟨W₀, hW₀, hn₀, hrad⟩ : ∃ W₀ : SpatialCanonicalWitness
      (localPullMetric g' Subtype.val (isLocalDiffeomorph_subtype_val U)) ε C C x,
      W₀.capTubeHasNeckChart ε ∧
      ((∃ n, W₀.alternative = SpatialCanonicalAlternative.neck n) → ∃ n, K.alternative = CanonicalAlternative.neck n) ∧ W₀.radius ≤ C := by
    obtain ⟨W₀, hW₀, hn₀, hr⟩ := exists_neck_of_cast_metric hpull K.toSpatial
      (K.capTubeHasNeckChart_toSpatial hK)
    exact ⟨W₀, hW₀, fun hn => exists_neck_of_toSpatial_eq_neck K (hn₀ hn), hr ▸ hrad0⟩
  have hR' : 2 * W₀.radius < 2 * C + 1 := by linarith
  have hcl : IsCompact (riemannianClosedBallOf g' x.val (2 * C + 1)) :=
    (Geometry.Metric.isClosed_riemannianClosedBallOf g' x.val _).isCompact
  have hpre : IsCompact {z : U | z.val ∈ riemannianClosedBallOf g' x.val (2 * C + 1)} :=
    _root_.Topology.IsInducing.subtypeVal.isCompact_preimage' hcl
      (by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hball)
  have hcpt : IsCompact (riemannianClosedBallOf
      (localPullMetric g' Subtype.val (isLocalDiffeomorph_subtype_val U)) x (2 * C + 1)) := by
    refine hpre.of_isClosed_subset (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _) ?_
    intro z hz
    change riemannianEDistOf _ _ _ ≤ _ at hz ⊢
    rw [localPullMetric_subtype_val] at hz
    exact (riemannianEDistOf_le_restrictOpen g' U x z).trans hz
  let W₁ := W₀.pushforwardOfInjective (isLocalDiffeomorph_subtype_val U) Subtype.val_injective
    hR' hcpt
  have hW₁ : W₁.capTubeHasNeckChart ε := hW₀.pushforwardOfInjective _ _ hR' hcpt
  have hn₁ : (∃ n, W₁.alternative = SpatialCanonicalAlternative.neck n) → ∃ n, K.alternative = CanonicalAlternative.neck n := by
    intro hn
    refine hn₀ ?_
    obtain ⟨n, hn'⟩ := exists_neck_of_cast_point _ _ hn
    exact exists_neck_of_witness_pushforward_eq_neck _ _ _ _ _ _ _ _ hn'
  have heq : scaleMetric R⁻¹ (inv_pos.mpr hR) g' = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [hg', scaleMetric_inner, scaleMetric_inner, inv_mul_cancel_left₀ hR.ne']
  obtain ⟨W, hW, hn, -⟩ := exists_neck_of_cast_metric heq (W₁.scaleMetric R⁻¹ (inv_pos.mpr hR))
    (hW₁.scaleMetric R⁻¹ (inv_pos.mpr hR))
  refine ⟨W, hW, fun hW' => hn₁ ?_⟩
  obtain ⟨n, hn'⟩ := hn hW'
  exact exists_neck_of_alternative_scaleMetric_eq_neck hn'

end Conversion

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end AncientLimitSurvivorCanonicalWitnessSource

section AncientLimitSurvivorCanonicalWitnessLocalFlowSource

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.PartialDiffeomorph (image_riemannianBall_eq_of_isometric_on_compact_ball)
open KappaSolutions

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood (opensInclusion opensInclusion_symm_apply windowedModelWitnessOfLimitComparison)
open DifferentialGeometry (mfderiv_restrict_open scaleMetric_restrictOpen)

universe u

open scoped TopologicalSpace.Opens

section Limit

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem eventually_exists_canonicalWitness_survivor_of_normalized_local_flow_limit
    {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1 / 11) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (X : PointedRiemannianSeq.{u, 0, 0} Topology.Manifold.ThreeSpaceModel),
      (∀ n, metricScalarAt (X.obj n).metric (X.obj n).basepoint = 1) →
    ∀ (W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M)
      (h : ∀ k n, ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel (W k n)),
      (∀ k : ℕ, ∀ᶠ n in atTop, IsSolutionOn ({ base.metric := h k n } :
        SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := W k n)
          (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _))))) →
      (∀ k : ℕ, ∀ᶠ n in atTop,
        (W k n : Set (X.obj n).M) =
          riemannianBallOf (X.obj n).metric (X.obj n).basepoint ((k + 3 : ℕ) : ℝ) ∧
        h k n 0 = (X.obj n).metric.restrictOpen (W k n)) →
    ∀ (f : ℕ → ℕ), StrictMono f → ∀ (P : PointedRiemannianManifold.{u, 0, 0} Topology.Manifold.ThreeSpaceModel)
      (F : PointedRiemannianConvergenceMaps X P f), MetricComplete P →
      (∀ r : ℝ, 0 < r → ∀ᶠ n in atTop,
        riemannianClosedBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint r ⊆ F.target n) →
    ∀ (V : ℕ → Opens P.M) (N : ℕ → ℕ),
      (∀ k, (V k : Set P.M) = riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2)) →
      (∀ k j, N k ≤ j → (V k : Set P.M) ⊆ F.source j) →
    ∀ (φ : ∀ k j, N k ≤ j → V k → W k (f j))
      (hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel ∞ (φ k j hj)),
      (∀ k j (hj : N k ≤ j) (z : V k),
        ((φ k j hj z : W k (f j)) : (X.obj (f j)).M) = F.map j z) →
    ∀ (G : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P.M)
      (hG : IsSolutionOn ({ base.metric := G } :
        SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P.M) ancientTimeInterval)), G 0 = P.metric →
    ∀ ψ : ℕ → ℕ, StrictMono ψ →
      (∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
        ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
          metricDerivNormSupOn K p
            (localPullMetric (h k (f (ψ i)) s) (φ k (ψ i) hi) (hφ k (ψ i) hi))
            ((G s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η) →
    ∀ κ : ℝ, IsAncientKappaSolution κ (flowOfMetric ancientTimeInterval P G hG) →
      PointedFlowScalarAtBase (flowOfMetric ancientTimeInterval P G hG) 1 →
      TangentOrientationSection P.M →
      ∃ k : ℕ, 2 * C + 1 < ((k + 3 : ℕ) : ℝ) ∧ ∀ᶠ i in atTop,
        ∃ hy : (X.obj (f (ψ i))).basepoint ∈ W k (f (ψ i)),
        ∃ K : CanonicalWitness ({ base.metric := h k (f (ψ i)) } :
            SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := W k (f (ψ i)))
              (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _))))
            ε C C ⟨_, hy⟩ 0, K.capTubeHasNeckChart ε := by
  obtain ⟨C, δ, hC, hδ, hδ1, htr⟩ :=
    exists_uniform_canonicalWitness_with_cap_neck_charts_of_windowedModelWitness.{u} hε hsmall
  refine ⟨C, hC, ?_⟩
  intro X hbaseX W h hsolh hid f hf P F hPc hcap V N hV hVF φ hφ hφF G
    hG hG0 ψ hψ hconv κ hanc hbase o
  set T : ℝ := δ⁻¹
  set rad : ℝ := modelRadius δ
  have hT : 0 < T := inv_pos.mpr hδ
  have hrad : 0 < rad := inv_pos.mpr (Real.sqrt_pos.mpr hδ)
  have hθ : (0 : ℝ) ≤ T + 1 := hT.le.trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * (rad + 1) + T + 1 + 2 * C)
  have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hk2 : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
  have hk3 : ((k + 3 : ℕ) : ℝ) = (k : ℝ) + 3 := by push_cast; ring
  have hTk1 : T < ((k + 1 : ℕ) : ℝ) := by
    rw [hk1]
    linarith only [hk, hrad, hC]
  have hTk2 : T + 1 < ((k + 2 : ℕ) : ℝ) := by
    rw [hk2]
    linarith only [hTk1, hk1]
  have hTk2' : T < ((k + 2 : ℕ) : ℝ) :=
    (lt_add_of_pos_right T zero_lt_one).trans hTk2
  refine ⟨k, by rw [hk3]; linarith only [hk, hT, hrad], ?_⟩
  have hKV : riemannianClosedBallOf P.metric P.basepoint (rad + 1) ⊆ (V k : Set P.M) := by
    rw [hV k]
    intro y hy
    refine lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
    rw [hk1]
    linarith only [hk, hT, hC]
  have hKsub : riemannianClosedBallOf P.metric P.basepoint rad ⊆
      riemannianClosedBallOf P.metric P.basepoint (rad + 1) :=
    riemannianClosedBallOf_mono _ _ (le_add_of_nonneg_right zero_le_one)
  have hcomplete : DifferentialGeometry.RiemannianMetricComplete (I := Topology.Manifold.ThreeSpaceModel) P.metric :=
    ⟨MetricComplete.complete P hPc⟩
  have hKc : IsCompact (riemannianClosedBallOf P.metric P.basepoint rad) :=
    hcomplete.closedEBall_isCompact _ _
  have hfψ : Tendsto (fun i => f (ψ i)) atTop atTop := (hf.comp hψ).tendsto_atTop
  have hev : ∀ᶠ i in atTop, N k ≤ ψ i ∧
      IsSolutionOn ({ base.metric := h k (f (ψ i)) } :
        SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := W k (f (ψ i)))
          (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _)))) ∧
      ((W k (f (ψ i)) : Set (X.obj (f (ψ i))).M) =
          riemannianBallOf (X.obj (f (ψ i))).metric (X.obj (f (ψ i))).basepoint
            ((k + 3 : ℕ) : ℝ) ∧
        h k (f (ψ i)) 0 =
          (X.obj (f (ψ i))).metric.restrictOpen (W k (f (ψ i)))) ∧
      riemannianClosedBallOf (X.obj (f (ψ i))).metric (X.obj (f (ψ i))).basepoint rad ⊆
        F.target (ψ i) :=
    (hψ.tendsto_atTop.eventually (eventually_ge_atTop (N k))).and
      ((hfψ.eventually (hsolh k)).and ((hfψ.eventually (hid k)).and
        (hψ.tendsto_atTop.eventually (hcap rad hrad))))
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 hev
  set m : ℕ → ℕ := fun i => ψ (i + i₀)
  have hm : ∀ i, i₀ ≤ i + i₀ := fun i => Nat.le_add_left _ _
  have hNk : ∀ i, N k ≤ m i := fun i => (hi₀ _ (hm i)).1
  have hyW : ∀ i, (X.obj (f (m i))).basepoint ∈ W k (f (m i)) := by
    intro i
    change (X.obj (f (m i))).basepoint ∈ (W k (f (m i)) : Set (X.obj (f (m i))).M)
    rw [(hi₀ _ (hm i)).2.2.1.1]
    change riemannianEDistOf _ _ _ < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 (by rw [hk3]; positivity)
  let E : ∀ i, PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel P.M (W k (f (m i))) ∞ := fun i =>
    (F.partialDiffeomorph (m i)).trans (opensInclusion (W k (f (m i))) ⟨_, hyW i⟩).symm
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
    change (opensInclusion (W k (f (m i))) ⟨_, hyW i⟩).symm ((F.partialDiffeomorph (m i)) z) = _
    rw [opensInclusion_symm_apply _ _ hmem]
    exact Subtype.ext (hφF k (m i) (hNk i) z).symm
  let Sw : ∀ i, SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := V k)
      (RealTimeInterval.closed (-(T + 1)) 0 (neg_nonpos.mpr hθ)) := fun i =>
    (({ base.metric := h k (f (m i)) } : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := W k (f (m i)))
      (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0
        (neg_nonpos.mpr (Nat.cast_nonneg _)))).timeRestrict
      (RealTimeInterval.closed (-(T + 1)) 0 (neg_nonpos.mpr hθ))).localPullback
      (φ k (m i) (hNk i)) (hφ k (m i) (hNk i))
  have hSw : ∀ i, IsSolutionOn (Sw i) := fun i =>
    (isSolutionOn_timeRestrict
      (D' := RealTimeInterval.closed (-(T + 1)) 0 (neg_nonpos.mpr hθ)) (hi₀ _ (hm i)).2.1
      (fun s (hs : s ∈ Icc (-(T + 1)) 0) =>
        (⟨(neg_lt_neg hTk2).le.trans hs.1, hs.2⟩ :
        s ∈ Icc (-((k + 2 : ℕ) : ℝ)) 0))
      (fun s (hs : s ∈ Ioo (-(T + 1)) 0) =>
        (⟨(neg_lt_neg hTk2).trans hs.1, hs.2⟩ :
        s ∈ Ioo (-((k + 2 : ℕ) : ℝ)) 0))).localPullback _ _
  let Glim : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P.M)
      (RealTimeInterval.closed (-(T + 1)) 0 (neg_nonpos.mpr hθ)) :=
    ({ base.metric := G } : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P.M) ancientTimeInterval).timeRestrict _
  have hGlim : IsSolutionOn Glim :=
    isSolutionOn_timeRestrict hG (fun s hs => (show s ≤ 0 from hs.2))
      (fun s hs => (show s < 0 from hs.2))
  have hpair : ∀ i s, ∀ x : V k, ∀ v w : TangentSpace Topology.Manifold.ThreeSpaceModel x,
      ((Sw i).base.metric s).inner x v w =
        (h k (f (m i)) s).inner (E i x) (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (E i) (x : P.M) v)
          (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (E i) (x : P.M) w) := by
    intro i s x v w
    have hfun : φ k (m i) (hNk i) = fun z : V k => E i z := funext fun z => (hEφ i z).symm
    change (localPullMetric (h k (f (m i)) s) (φ k (m i) (hNk i)) (hφ k (m i) (hNk i))).inner
      x v w = _
    rw [localPullMetric_inner, hfun]
    simp only [DifferentialGeometry.mfderiv_restrict_open]
    rfl
  have hconvW : ∀ K : Set (V k), IsCompact K → ∀ r : ℕ, ∀ e : ℝ, 0 < e →
      ∃ N' : ℕ, ∀ i ≥ N', ∀ s ∈ Icc (-T) 0,
        metricDerivNormSupOn K r ((Sw i).base.metric s)
          ((Glim.base.metric s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < e := by
    intro K hK r e he
    obtain ⟨j₀, hj⟩ := hconv k K hK r e he
    refine ⟨j₀, fun i hi s hs => ?_⟩
    obtain ⟨_, hb⟩ := hj (i + i₀) (hi.trans (Nat.le_add_right i i₀))
    exact hb s ⟨(neg_lt_neg hTk1).le.trans hs.1, hs.2⟩
  have hcmp := eventually_metricComparisonOn_of_local_flow_convergence (V k) Sw hSw Glim hGlim
    (a := -(T + 1)) (c := -T) (b := 0) (by linarith only) (by linarith only [hT])
    rfl (fun _ hx => hx)
    (P.metric.restrictOpen (V k)) hconvW (fun i => h k (f (m i)))
    (fun i => (E i : P.M → W k (f (m i)))) hpair
    (uniqueDiffOn_Icc (neg_neg_of_pos hT)) subset_rfl hKc (hKsub.trans hKV)
    (modelOrder δ) hδ
  have hwit : ∀ i, Nonempty (Geometry.Metric.Comparison.MetricComparisonOn Glim.base.metric (h k (f (m i)))
      (E i : P.M → W k (f (m i)))
      (riemannianClosedBallOf P.metric P.basepoint rad) (Icc (-T) 0) (modelOrder δ) δ) →
      ∃ hy : (X.obj (f (m i))).basepoint ∈ W k (f (m i)),
      ∃ K : CanonicalWitness ({ base.metric := h k (f (m i)) } :
          SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := W k (f (m i)))
            (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _))))
          ε C C ⟨_, hy⟩ 0, K.capTubeHasNeckChart ε := by
    rintro i ⟨cmp⟩
    have hL : -(((k + 2 : ℕ) : ℝ)) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg _)
    have hh0 : h k (f (m i)) 0 = (X.obj (f (m i))).metric.restrictOpen (W k (f (m i))) :=
      (hi₀ _ (hm i)).2.2.1.2
    have hQ1 : ({ base.metric := h k (f (m i)) } : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := W k (f (m i)))
        (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 hL)).scalar 0 ⟨_, hyW i⟩ = 1 := by
      change metricScalarAt (h k (f (m i)) 0) ⟨_, hyW i⟩ = 1
      rw [hh0, metricScalarAt_restrictOpen]
      exact hbaseX (f (m i))
    have hbV : P.basepoint ∈ V k := hKV (by
      change riemannianEDistOf _ _ _ ≤ _
      rw [riemannianEDistOf_self]
      exact bot_le)
    have hcapW : riemannianBallOf (h k (f (m i)) 0) ⟨_, hyW i⟩ (modelRadius δ - 1) ⊆
        (E i) '' (E i).source := by
      rw [hh0]
      intro w hw
      have hamb := lt_of_le_of_lt (riemannianEDistOf_le_restrictOpen _ _ ⟨_, hyW i⟩ w) hw
      have hwT : (w : (X.obj (f (m i))).M) ∈ (F.partialDiffeomorph (m i)).target :=
        (hi₀ _ (hm i)).2.2.2
          (le_trans hamb.le (ENNReal.ofReal_le_ofReal (sub_le_self _ zero_le_one)))
      have hzw := (F.partialDiffeomorph (m i)).toPartialEquiv.right_inv hwT
      have hmem : (F.partialDiffeomorph (m i))
          ((F.partialDiffeomorph (m i)).toPartialEquiv.symm w) ∈ W k (f (m i)) := by
        rw [hzw]
        exact w.2
      refine ⟨(F.partialDiffeomorph (m i)).toPartialEquiv.symm w,
        ⟨(F.partialDiffeomorph (m i)).toPartialEquiv.map_target hwT, hmem⟩, ?_⟩
      change (opensInclusion _ _).symm ((F.partialDiffeomorph (m i))
        ((F.partialDiffeomorph (m i)).toPartialEquiv.symm w)) = w
      rw [opensInclusion_symm_apply _ _ hmem]
      exact Subtype.ext hzw
    let Wit := windowedModelWitnessOfLimitComparison hL (h k (f (m i)))
      ⟨_, hyW i⟩ hQ1 (κ := κ) hδ hδ1
      (by linarith only [hTk2']) P G hG hG0 hanc hbase (E i)
      (hKV.trans (hsrcE i))
      ((hEφ i ⟨_, hbV⟩).trans
        (Subtype.ext ((hφF k (m i) (hNk i) ⟨_, hbV⟩).trans (F.basepoint_map (m i))))) cmp hcapW
    have hregh : Ioo (0 - (δ * ({ base.metric := h k (f (m i)) } :
        SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := W k (f (m i)))
          (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 hL)).scalar 0 ⟨_, hyW i⟩)⁻¹) 0 ⊆
        (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 hL).regular := by
      rw [hQ1, mul_one]
      intro s hs
      exact ⟨by linarith only [hTk2', hs.1], hs.2⟩
    exact ⟨hyW i, htr κ (W k (f (m i))) _ _ (hi₀ _ (hm i)).2.1 δ _ 0 Wit le_rfl hregh o⟩
  obtain ⟨i₁, hi₁⟩ := eventually_atTop.1 (hcmp.mono fun i hi => hwit i hi)
  refine eventually_atTop.2 ⟨i₁ + i₀, fun i hi => ?_⟩
  obtain ⟨l, rfl⟩ : ∃ l, i = l + i₀ :=
    ⟨i - i₀, (Nat.sub_add_cancel ((Nat.le_add_left i₀ i₁).trans hi)).symm⟩
  exact hi₁ l (Nat.le_of_add_le_add_right hi)

end Limit

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end AncientLimitSurvivorCanonicalWitnessLocalFlowSource

section AncientPointedFlowLimitTransferSource

set_option autoImplicit false

noncomputable section
open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck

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

open DifferentialGeometry.RicciFlow.Surgery.Topology

section PointedLimit

open TopologicalSpace DifferentialGeometry.CheegerGromovCompactness

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem _root_.DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.abs_derivWithin_scalar_le_of_local_flow_limit
    {X : PointedRiemannianSeq.{u, 0, 0} ThreeSpaceModel} {P : PointedRiemannianManifold.{u, 0, 0} ThreeSpaceModel}
    {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M}
    {h : ∀ k n, ℝ → SmoothRiemannianMetric ThreeSpaceModel (W k n)} {f : ℕ → ℕ} (hf : StrictMono f)
    {V : ℕ → Opens P.M} (hVmono : Monotone V) (hVcover : ∀ x : P.M, ∃ k, x ∈ V k)
    {N : ℕ → ℕ} {φ : ∀ k j, N k ≤ j → V k → W k (f j)}
    {hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph ThreeSpaceModel ThreeSpaceModel ∞ (φ k j hj)}
    {G : ℝ → SmoothRiemannianMetric ThreeSpaceModel P.M}
    (hG : IsSolutionOn ({ base.metric := G } : SolutionOn (I := ThreeSpaceModel) (M := P.M)
      ancientTimeInterval))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hconv : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
        metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) t) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    (hsol : ∀ k : ℕ, ∀ᶠ n in atTop, IsSolutionOn ({ base.metric := h k n } :
      SolutionOn (I := ThreeSpaceModel) (M := W k n)
        (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _)))))
    {E : ℕ → Set ℝ} (hE : ∀ n, (E n).Finite) {q Ctime : ℝ}
    (hderiv : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ s ∈ Ioo (-((k + 2 : ℕ) : ℝ)) 0, s ∉ E n →
      ∀ z : W k n, q < metricScalarAt (h k n s) z →
        |derivWithin (fun v => metricScalarAt (h k n v) z) (Iic s) s| ≤
          Ctime * metricScalarAt (h k n s) z ^ 2) :
    ∀ t < 0, ∀ x : P.M, 4 * max q 1 < metricScalarAt (G t) x →
      |derivWithin (fun v => metricScalarAt (G v) x) (Iic t) t| ≤
        16 * max Ctime 0 * metricScalarAt (G t) x ^ 2 := by
  intro t ht x hxq
  set a := metricScalarAt (G t) x with ha_def
  set K := max Ctime 0 with hK_def
  have hK : 0 ≤ K := le_max_right _ _
  have hq1 : 1 ≤ max q 1 := le_max_right _ _
  have hqq : q ≤ max q 1 := le_max_left _ _
  have ha : 0 < a := by linarith
  obtain ⟨k₁, hk₁⟩ := hVcover x
  obtain ⟨l, hl⟩ := exists_nat_gt (-t)
  set k := max k₁ l with hk_def
  have hxk : x ∈ V k := hVmono (le_max_left _ _) hk₁
  have hlk : (l : ℝ) ≤ k := by exact_mod_cast le_max_right k₁ l
  have htk : -((k + 1 : ℕ) : ℝ) < t := by push_cast; linarith
  set δ := min (min (1 / (8 * (K + 1) * a)) ((t + ((k + 1 : ℕ) : ℝ)) / 2)) (-t / 2)
    with hδ_def
  have hδ1 : δ ≤ 1 / (8 * (K + 1) * a) := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ (t + ((k + 1 : ℕ) : ℝ)) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ -t / 2 := min_le_right _ _
  have hδ : 0 < δ := lt_min (lt_min (by positivity) (by linarith)) (by linarith)
  let J := Icc (t - δ) (t + δ)
  have hJwin : J ⊆ Icc (-((k + 1 : ℕ) : ℝ)) 0 :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hJreg : J ⊆ Ioo (-((k + 2 : ℕ) : ℝ)) 0 := fun s hs =>
    ⟨by push_cast at hδ2 ⊢; linarith [hs.1], by linarith [hs.2]⟩
  let _ : SigmaCompactSpace (V k) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen ThreeSpaceModel (V k).isOpen)
  let xk : V k := ⟨x, hxk⟩
  let seq : ℕ → ℝ → SmoothRiemannianMetric ThreeSpaceModel (V k) := fun i s =>
    if hi : N k ≤ ψ i then localPullMetric (h k (f (ψ i)) s) (φ k (ψ i) hi) (hφ k (ψ i) hi)
    else (G s).restrictOpen (V k)
  let F : ℕ → ℝ → ℝ := fun i s => metricScalarAt (seq i s) xk
  have hlim : ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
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
  have hta : Tendsto (fun i => F i t) atTop (𝓝 a) := hlim t ⟨htk.le, ht.le⟩
  have hev : ∀ᶠ i in atTop, ∃ hi : N k ≤ ψ i,
      IsSolutionOn ({ base.metric := h k (f (ψ i)) } : SolutionOn (I := ThreeSpaceModel)
        (M := W k (f (ψ i))) (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0
          (neg_nonpos.mpr (Nat.cast_nonneg _)))) ∧
      (∀ s ∈ Ioo (-((k + 2 : ℕ) : ℝ)) 0, s ∉ E (f (ψ i)) → ∀ z : W k (f (ψ i)),
        q < metricScalarAt (h k (f (ψ i)) s) z →
          |derivWithin (fun v => metricScalarAt (h k (f (ψ i)) v) z) (Iic s) s| ≤
            Ctime * metricScalarAt (h k (f (ψ i)) s) z ^ 2) ∧
      a / 2 ≤ F i t ∧ F i t ≤ 2 * a := by
    filter_upwards [hψ.tendsto_atTop.eventually (eventually_ge_atTop (N k)),
      hfψ.eventually (hsol k), hfψ.eventually (hderiv k),
      hta.eventually (Icc_mem_nhds (by linarith : a / 2 < a) (by linarith : a < 2 * a))]
      with i hi hs hd hF
    exact ⟨hi, hs, hd, hF.1, hF.2⟩
  have hlip_i : ∀ᶠ i in atTop, ∀ s ∈ J, ∀ s' ∈ J,
      |F i s - F i s'| ≤ K * (2 * (2 * a)) ^ 2 * |s - s'| := by
    filter_upwards [hev] with i ⟨hi, hs, hd, hlow, hup⟩
    have hFe := hFeq i hi
    set z := φ k (ψ i) hi xk
    have hfun : (fun v => F i v) = fun v => metricScalarAt (h k (f (ψ i)) v) z :=
      funext fun v => hFe v
    have hdiff : ∀ s ∈ J, DifferentiableAt ℝ (fun v => F i v) s := by
      intro s hsJ
      have h1 := hs.scalarTime (K := Ioo (-((k + 2 : ℕ) : ℝ)) 0) (t := s) (hJreg hsJ)
        Ioo_subset_Icc_self z
      rw [hfun]
      exact h1.differentiableAt (Ioo_mem_nhds (hJreg hsJ).1 (hJreg hsJ).2)
    have hder : ∀ s ∈ J, s ∉ E (f (ψ i)) → a / 2 / 2 < F i s →
        |deriv (fun v => F i v) s| ≤ K * F i s ^ 2 := by
      intro s hsJ hsE hs2
      have hderiv' : deriv (fun v => F i v) s =
          derivWithin (fun v => metricScalarAt (h k (f (ψ i)) v) z) (Iic s) s := by
        have hd' := hdiff s hsJ
        rw [hfun] at hd' ⊢
        exact (hd'.derivWithin (uniqueDiffWithinAt_Iic s)).symm
      rw [hderiv', hFe s]
      rw [hFe s] at hs2
      exact (hd s (hJreg hsJ) hsE z (by linarith)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    have hlen : K * (t + δ - (t - δ)) ≤ 1 / (2 * (2 * a)) := by
      have h1 : K * (t + δ - (t - δ)) = 2 * K * δ := by ring
      rw [h1]
      have h2 : 2 * K * δ ≤ 2 * (K + 1) * (1 / (8 * (K + 1) * a)) :=
        mul_le_mul (by linarith) hδ1 hδ.le (by positivity)
      have h3 : 2 * (K + 1) * (1 / (8 * (K + 1) * a)) = 1 / (4 * a) := by
        field_simp
        ring
      have h4 : 1 / (2 * (2 * a)) = 1 / (4 * a) := by ring
      linarith
    exact Analysis.abs_sub_le_of_abs_deriv_le_mul_sq_of_finite (u := fun v => F i v) (A := a / 2)
      (B := 2 * a) (hE (f (ψ i))) (by positivity) (by linarith) hK hdiff hder
      ⟨by linarith, by linarith⟩ hlow hup hlen
  have hlip : ∀ s ∈ J, ∀ s' ∈ J, |metricScalarAt (G s) x - metricScalarAt (G s') x| ≤
      K * (2 * (2 * a)) ^ 2 * |s - s'| := by
    intro s hs s' hs'
    have ht1 := ((hlim s (hJwin hs)).sub (hlim s' (hJwin hs'))).abs
    exact le_of_tendsto ht1 (hlip_i.mono fun i hi => hi s hs s' hs')
  have hLip : LipschitzOnWith (Real.toNNReal (K * (2 * (2 * a)) ^ 2))
      (fun v => metricScalarAt (G v) x) J := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs s' hs' => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    exact hlip s hs s' hs'
  have hnorm := norm_deriv_le_of_lipschitzOn
    (Icc_mem_nhds (show t - δ < t by linarith) (show t < t + δ by linarith)) hLip
  have hdiffG : DifferentiableAt ℝ (fun v => metricScalarAt (G v) x) t := by
    have h := hG.scalarTime (K := Iio 0) (t := t) ht (fun s hs => by
      rw [ancientTimeInterval_carrier]
      exact mem_Iic.mpr hs.le) x
    exact h.differentiableAt (Iio_mem_nhds ht)
  rw [hdiffG.derivWithin (uniqueDiffWithinAt_Iic t)]
  rw [Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity)] at hnorm
  exact hnorm.trans (le_of_eq (by ring))

end PointedLimit

universe v

theorem neck_alternatives_of_spatialCanonicalWitness {M : Type v} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric ThreeSpaceModel M} {eps C1 C2 : ℝ} {x : M}
    (W : SpatialCanonicalWitness g eps C1 C2 x) (hW : W.capTubeHasNeckChart eps) :
    Nonempty (SpatialNeck g eps x) ∨
      (∃ w ∈ W.domain.carrier, Nonempty (SpatialNeck g eps w) ∧
        metricScalarAt g x ≤ C2 * metricScalarAt g w ∧
          metricScalarAt g w ≤ C2 * metricScalarAt g x) ∨
      (W.domain.carrier = connectedComponent x ∧
        ∀ y ∈ W.domain.carrier, metricScalarAt g y ≤ C2 * metricScalarAt g x) := by
  have hC2 : 1 ≤ C2 := W.one_le_comparison_constant
  cases halt : W.alternative with
  | neck data => exact Or.inl ⟨data.neck⟩
  | cap data deep =>
    obtain ⟨v, nk, hmap⟩ := hW data deep halt
    have hvtube : v ∈ data.tube := by
      rw [← data.tube_eq]
      refine ⟨(nk.center, 0), ⟨mem_univ _, by norm_num⟩, ?_⟩
      rw [hmap]
      exact nk.center_eq
    have hv : v ∈ W.domain.carrier := by
      rw [data.union_eq]
      exact Or.inr hvtube
    have hlow := (W.scalar_bounds v hv).1
    have hx' : metricScalarAt g x ≤ C2 * metricScalarAt g v := by
      have h1 := mul_le_mul_of_nonneg_left hlow (by linarith : (0 : ℝ) ≤ C2)
      rwa [← mul_assoc, mul_inv_cancel₀ (by linarith : C2 ≠ 0), one_mul] at h1
    exact Or.inr (Or.inl ⟨v, hv, ⟨nk⟩, hx', (W.scalar_bounds v hv).2⟩)
  | positive whole data sec => exact Or.inr (Or.inr ⟨whole, fun y hy => (W.scalar_bounds y hy).2⟩)
  | round whole data => exact Or.inr (Or.inr ⟨whole, fun y hy => (W.scalar_bounds y hy).2⟩)

theorem SpatialNeck.exists_uniform_transport_tolerance {alpha r₀ r₁ : ℝ} (ha : 0 < alpha)
    (hsmall : 2 * alpha < 1 / 11) (hr₀ : 0 < r₀) :
    ∃ delta eta : ℝ, 0 < delta ∧ 0 < eta ∧
      ∀ {P : Type v} [TopologicalSpace P] [ChartedSpace ThreeSpace P] [IsManifold ThreeSpaceModel ∞ P]
        [T2Space P] [SigmaCompactSpace P] {g : SmoothRiemannianMetric ThreeSpaceModel P} {p : P}
        (nk : SpatialNeck g (neckModelTolerance alpha) p),
        r₀ ≤ metricScalarAt g p → metricScalarAt g p ≤ r₁ →
        ∀ (U : TopologicalSpace.Opens P),
          (∀ y ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹, nk.map y ∈ U) →
        ∀ {N : Type v} [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold ThreeSpaceModel ∞ N]
          [T2Space N] [SigmaCompactSpace N] (g' : SmoothRiemannianMetric ThreeSpaceModel N)
          (F : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel P N ∞), (U : Set P) ⊆ F.source →
          MetricComparisonOn (fun _ => g) (fun _ => g') F U {0} ⌈(2 * alpha)⁻¹⌉₊ delta →
          |metricScalarAt g' (F p) - metricScalarAt g p| < eta →
          Nonempty (SpatialNeck g' (2 * alpha) (F p)) := by
  set order := ⌈(2 * alpha)⁻¹⌉₊
  set target := neckSourceTolerance alpha
  have ht : 0 < target := neckSourceTolerance_pos ha
  set n : ℝ := Real.sqrt (Module.finrank ℝ ThreeSpace : ℝ)
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  set B : ℝ := (∑ a ∈ Finset.range (order + 1), Real.sqrt (r₀⁻¹ ^ (a + 2))) + 1
  have hBsum : 0 ≤ ∑ a ∈ Finset.range (order + 1), Real.sqrt (r₀⁻¹ ^ (a + 2)) :=
    Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hB : 0 < B := by linarith
  have hr₁ : 0 < max r₁ r₀ := lt_max_of_lt_right hr₀
  set eta := min (r₀ / 2) (r₀ * target / (2 * (n + 1)))
  have heta : 0 < eta := lt_min (by positivity) (by positivity)
  refine ⟨target / (4 * max r₁ r₀ * B), eta, by positivity, heta, ?_⟩
  intro P _ _ _ _ _ g p nk hq0 hq1 U hout N _ _ _ _ _ g' F hUF C hclose
  set q := metricScalarAt g p
  have hq : 0 < q := nk.Q_pos
  have hqinv : q⁻¹ ≤ r₀⁻¹ := inv_anti₀ hr₀ hq0
  have hweight (a : ℕ) (ha' : a ≤ order) : Real.sqrt (q⁻¹ ^ (a + 2)) ≤ B := by
    have h0 := Finset.single_le_sum (fun b (_ : b ∈ Finset.range (order + 1)) =>
      Real.sqrt_nonneg (r₀⁻¹ ^ (b + 2))) (Finset.mem_range.mpr (by omega : a < order + 1))
    have h1 : Real.sqrt (q⁻¹ ^ (a + 2)) ≤ Real.sqrt (r₀⁻¹ ^ (a + 2)) :=
      Real.sqrt_le_sqrt (pow_le_pow_left₀ (inv_nonneg.mpr hq.le) hqinv _)
    linarith
  set c := metricScalarAt g' (F p)
  have hlow := (abs_lt.mp hclose).1
  have hupp := (abs_lt.mp hclose).2
  have hetaq : eta ≤ q / 2 := (min_le_left _ _).trans (by linarith)
  have hc : 0 < c := by linarith
  have hc2 : c ≤ 2 * max r₁ r₀ := by linarith [le_max_left r₁ r₀]
  have hratio : |c / q - 1| * n ≤ target / 2 := by
    have he : c / q - 1 = (c - q) / q := by field_simp
    rw [he, abs_div, abs_of_pos hq]
    have h1 : |c - q| / q ≤ target / (2 * (n + 1)) := by
      rw [div_le_iff₀ hq]
      have h2 := hclose.le.trans (min_le_right (r₀ / 2) (r₀ * target / (2 * (n + 1))))
      have h3 : r₀ * target / (2 * (n + 1)) ≤ q * target / (2 * (n + 1)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right hq0 ht.le
      calc |c - q| ≤ q * target / (2 * (n + 1)) := h2.trans h3
        _ = target / (2 * (n + 1)) * q := by ring
    calc |c - q| / q * n ≤ target / (2 * (n + 1)) * n :=
          mul_le_mul_of_nonneg_right h1 hn
      _ ≤ target / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have hcmp := C.staticRescale (t := 0) rfl q c hq hc ht.le (fun a ha' => by
    have h1 : Real.sqrt (q⁻¹ ^ (a + 2)) * c * (target / (4 * max r₁ r₀ * B)) ≤
        B * (2 * max r₁ r₀) * (target / (4 * max r₁ r₀ * B)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (hweight a ha') hc2 hc.le hB.le) (by positivity)
    have h2 : B * (2 * max r₁ r₀) * (target / (4 * max r₁ r₀ * B)) = target / 2 := by
      field_simp
      ring
    linarith)
  obtain ⟨nk', -⟩ := nk.exists_transport_of_local_comparisons hc F hcmp ha hsmall ht.le le_rfl
    le_rfl rfl hout hUF
  exact ⟨nk'⟩

theorem nonempty_metricComparisonOn_refl_of_metricDerivNorm_le {M : Type v}
    [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeSpaceModel ∞ M] [T2Space M]
    [SigmaCompactSpace M] (g g' : SmoothRiemannianMetric ThreeSpaceModel M) {K : Set M} (hK : IsCompact K)
    (order : ℕ) {delta : ℝ} (hdelta : 0 ≤ delta)
    (hbound : ∀ x ∈ K, ∀ a : ℕ, a ≤ order →
      CheegerGromovCompactness.metricDerivNorm a g' g g x ≤ delta) :
    Nonempty (MetricComparisonOn (fun _ => g) (fun _ => g') (PartialDiffeomorph.refl (I := ThreeSpaceModel) M)
      K {0} order delta) := by
  let U : TopologicalSpace.Opens M := ⊤
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen ThreeSpaceModel U.isOpen)
  refine DifferentialGeometry.Geometry.Metric.exists_metricComparisonOn_of_pullback_close g g'
    (PartialDiffeomorph.refl (I := ThreeSpaceModel) M) U (g'.restrictOpen U) ?_ K hK
    (fun x _ => trivial) order hdelta ?_ {0}
  · intro x v w
    have hid : (PartialDiffeomorph.refl (I := ThreeSpaceModel) M : M → M) = id := rfl
    rw [hid, mfderiv_id, SmoothRiemannianMetric.restrictOpen_inner]
    rfl
  · intro x hx a ha
    rw [CheegerGromovCompactness.metricDerivNorm_restrictOpen]
    exact hbound x hx a ha

theorem exists_uniform_neck_transfer_tolerance {alpha r₀ r₁ : ℝ} (ha : 0 < alpha)
    (hsmall : 2 * alpha < 1 / 11) (hr₀ : 0 < r₀) :
    ∃ delta eta : ℝ, 0 < delta ∧ 0 < eta ∧
      ∀ {M : Type v} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeSpaceModel ∞ M]
        [T2Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric ThreeSpaceModel M),
        RiemannianMetricComplete g → ∀ (V : TopologicalSpace.Opens M) [SigmaCompactSpace V]
        {Wm : Type v} [TopologicalSpace Wm] [ChartedSpace ThreeSpace Wm] [IsManifold ThreeSpaceModel ∞ Wm]
        [T2Space Wm] [SigmaCompactSpace Wm] (h : SmoothRiemannianMetric ThreeSpaceModel Wm) (φ : V → Wm)
        (hφ : IsLocalDiffeomorph ThreeSpaceModel ThreeSpaceModel ∞ φ), Function.Injective φ →
        ∀ (x : V) {R : ℝ}, 0 < R → riemannianClosedBallOf g (x : M) (2 * R) ⊆ V →
        (∀ y : V, (y : M) ∈ riemannianClosedBallOf g (x : M) (2 * R) → ∀ v : TangentSpace ThreeSpaceModel y,
          (g.restrictOpen V).inner y v v ≤ 2 * (localPullMetric h φ hφ).inner y v v) →
        (∀ y : V, (y : M) ∈ riemannianClosedBallOf g (x : M) (2 * R) → ∀ a : ℕ,
          a ≤ ⌈(2 * alpha)⁻¹⌉₊ → CheegerGromovCompactness.metricDerivNorm a
            (g.restrictOpen V) (localPullMetric h φ hφ) (localPullMetric h φ hφ) y ≤ delta) →
        (∀ y : V, (y : M) ∈ riemannianClosedBallOf g (x : M) (2 * R) →
          |metricScalarAt (g.restrictOpen V) y - metricScalarAt (localPullMetric h φ hφ) y| <
            eta) →
        ∀ {p : Wm} (nk : SpatialNeck h (neckModelTolerance alpha) p),
          r₀ ≤ metricScalarAt h p → metricScalarAt h p ≤ r₁ →
          (∀ y ∈ univ ×ˢ Ioo (-(neckModelTolerance alpha)⁻¹) (neckModelTolerance alpha)⁻¹,
            nk.map y ∈ riemannianBallOf h (φ x) (R / Real.sqrt 2)) →
          ∃ w : V, φ w = p ∧ (w : M) ∈ riemannianClosedBallOf g (x : M) R ∧
            Nonempty (SpatialNeck g (2 * alpha) (w : M)) := by
  obtain ⟨delta, eta, hdelta, heta, htr⟩ :=
    SpatialNeck.exists_uniform_transport_tolerance (r₁ := r₁) ha hsmall hr₀
  refine ⟨delta, eta, hdelta, heta, ?_⟩
  intro M _ _ _ _ _ g hg V _ Wm _ _ _ _ _ h φ hφ hinj x R hR hball hquad hjet hscal p nk hp0 hp1
    hregion
  set gh := localPullMetric h φ hφ with hgh
  obtain ⟨Φ, hΦs, -, hΦf⟩ := IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn
    (hφ.isLocalDiffeomorphOn univ) isOpen_univ ⟨x, trivial⟩ hinj.injOn
  have hΦ : ∀ z : V, Φ z = φ z := fun z => congrFun hΦf z
  have hisoΦ : ∀ z ∈ Φ.source, ∀ v w : TangentSpace ThreeSpaceModel z,
      h.inner (Φ z) (mfderiv ThreeSpaceModel ThreeSpaceModel Φ z v) (mfderiv ThreeSpaceModel ThreeSpaceModel Φ z w) = gh.inner z v w := by
    intro z _ v w
    rw [hgh, localPullMetric_inner, hΦf]
  have hcptM : IsCompact (riemannianClosedBallOf g (x : M) (2 * R)) :=
    RiemannianMetricComplete.closedEBall_isCompact hg (x : M) (2 * R)
  have hRR : R ≤ 2 * R := by linarith
  let Kbig : Set V := Subtype.val ⁻¹' riemannianClosedBallOf g (x : M) (2 * R)
  have hKbig : IsCompact Kbig := by
    rw [Subtype.isCompact_iff]
    change IsCompact (Subtype.val '' (Subtype.val ⁻¹' riemannianClosedBallOf g (x : M) (2 * R)))
    rw [Set.image_preimage_eq_of_subset (by
      intro z hz
      exact ⟨⟨z, hball hz⟩, rfl⟩)]
    exact hcptM
  let Kin := riemannianClosedBallOf (g.restrictOpen V) x R
  have hKin_sub : ∀ y ∈ Kin, (y : M) ∈ riemannianClosedBallOf g (x : M) R := fun y hy =>
    (riemannianEDistOf_le_restrictOpen g V x y).trans hy
  have hKin_big : Kin ⊆ Kbig := fun y hy =>
    riemannianClosedBallOf_mono _ _ hRR (hKin_sub y hy)
  have hKin : IsCompact Kin := by
    refine hKbig.of_isClosed_subset ?_ hKin_big
    exact isClosed_le (by
      unfold riemannianEDistOf
      exact Geometry.Riemannian.continuous_riemannianEDist _ _) continuous_const
  have hcapture := PartialDiffeomorph.ball_subset_image_closedBall_of_metric_lower (g.restrictOpen V) h Φ x
    (R := R) (L := Real.sqrt 2) hR (Real.sqrt_pos.mpr (by norm_num)) hKin
    (fun y _ => hΦs ▸ mem_univ y) (fun y hy v => by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hisoΦ y (hΦs ▸ mem_univ y)]
      exact hquad y (hKin_big hy) v)
  rw [hΦ] at hcapture
  have hpt : ∀ y ∈ univ ×ˢ Ioo (-(neckModelTolerance alpha)⁻¹) (neckModelTolerance alpha)⁻¹,
      ∃ z ∈ Kin, Φ z = nk.map y := fun y hy => hcapture (hregion y hy)
  have hwin : ∀ y ∈ univ ×ˢ Ioo (-(neckModelTolerance alpha)⁻¹) (neckModelTolerance alpha)⁻¹,
      nk.map y ∈ Φ.symm.source := by
    intro y hy
    obtain ⟨z, -, hz⟩ := hpt y hy
    rw [← hz]
    exact Φ.map_source (hΦs ▸ mem_univ z)
  have hsymm : ∀ y ∈ univ ×ˢ Ioo (-(neckModelTolerance alpha)⁻¹) (neckModelTolerance alpha)⁻¹,
      Φ.symm (nk.map y) ∈ Kin := by
    intro y hy
    obtain ⟨z, hzK, hz⟩ := hpt y hy
    rw [← hz]
    convert hzK using 1
    exact Φ.left_inv' (hΦs ▸ mem_univ z)
  let nkV := nk.pushforward Φ.symm (DifferentialGeometry.Geometry.Metric.isometryOn_symm_of_isometryOn Φ hisoΦ) hwin
  have hnmt : neckModelTolerance alpha ≤ alpha := neckModelTolerance_le alpha
  have hnmt0 : 0 < neckModelTolerance alpha := neckModelTolerance_pos ha
  have hinv : alpha⁻¹ ≤ (neckModelTolerance alpha)⁻¹ := inv_anti₀ hnmt0 hnmt
  have hsub : univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹ ⊆
      (univ ×ˢ Ioo (-(neckModelTolerance alpha)⁻¹) (neckModelTolerance alpha)⁻¹ : Set Cylinder) :=
    fun y hy => ⟨hy.1, by linarith [hy.2.1], by linarith [hy.2.2]⟩
  have hcen : nk.map (nk.center, 0) = p := nk.center_eq
  have hcenwin : ((nk.center, 0) : Cylinder) ∈
      (univ ×ˢ Ioo (-(neckModelTolerance alpha)⁻¹) (neckModelTolerance alpha)⁻¹ : Set Cylinder) :=
    ⟨trivial, neg_neg_of_pos (inv_pos.mpr hnmt0), inv_pos.mpr hnmt0⟩
  have hpKin : Φ.symm p ∈ Kin := hcen ▸ hsymm _ hcenwin
  have hptarget : p ∈ Φ.target := hcen ▸ hwin _ hcenwin
  have hφp : φ (Φ.symm p) = p := by rw [← hΦ]; exact Φ.right_inv' hptarget
  let U : TopologicalSpace.Opens V :=
    ⟨Subtype.val ⁻¹' riemannianBallOf g (x : M) (2 * R), (isOpen_lt (by
      unfold riemannianEDistOf
      exact Geometry.Riemannian.continuous_riemannianEDist _ _) continuous_const).preimage
      continuous_subtype_val⟩
  have hUK : (U : Set V) ⊆ Kbig := fun y hy =>
    le_of_lt (show riemannianEDistOf g (x : M) (y : M) < ENNReal.ofReal (2 * R) from hy)
  have hout : ∀ y ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹, nkV.map y ∈ U := by
    intro y hy
    change Φ.symm (nk.map y) ∈ U
    have h1 := hKin_sub _ (hsymm y (hsub hy))
    change riemannianEDistOf g (x : M) _ < ENNReal.ofReal (2 * R)
    exact lt_of_le_of_lt h1 ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  obtain ⟨C⟩ := nonempty_metricComparisonOn_refl_of_metricDerivNorm_le gh (g.restrictOpen V)
    hKbig ⌈(2 * alpha)⁻¹⌉₊ hdelta.le (fun y hy a ha' => hjet y hy a ha')
  have hscalar_p : metricScalarAt gh (Φ.symm p) = metricScalarAt h p := by
    rw [hgh, metricScalarAt_localPull, hφp]
  have hclose : |metricScalarAt (g.restrictOpen V)
      (PartialDiffeomorph.refl (I := ThreeSpaceModel) V (Φ.symm p)) - metricScalarAt gh (Φ.symm p)| < eta :=
    hscal _ (hKin_big hpKin)
  obtain ⟨nk2⟩ := htr (P := V) (g := gh) nkV (by rw [hscalar_p]; exact hp0)
    (by rw [hscalar_p]; exact hp1) U hout (g.restrictOpen V)
    (PartialDiffeomorph.refl (I := ThreeSpaceModel) V) (fun _ _ => trivial) (MetricComparisonOn.mono C hUK le_rfl le_rfl) hclose
  have hisoV : ∀ z ∈ (Manifold.openSubtypePartialDiffeomorph ThreeSpaceModel V ⟨x⟩).source,
      ∀ v w : TangentSpace ThreeSpaceModel z,
        g.inner (Manifold.openSubtypePartialDiffeomorph ThreeSpaceModel V ⟨x⟩ z)
          (mfderiv ThreeSpaceModel ThreeSpaceModel (Manifold.openSubtypePartialDiffeomorph ThreeSpaceModel V ⟨x⟩) z v)
          (mfderiv ThreeSpaceModel ThreeSpaceModel (Manifold.openSubtypePartialDiffeomorph ThreeSpaceModel V ⟨x⟩) z w) =
        (g.restrictOpen V).inner z v w := by
    intro z _ v w
    have hfun : (Manifold.openSubtypePartialDiffeomorph ThreeSpaceModel V ⟨x⟩ : V → M) = Subtype.val := rfl
    rw [hfun, mfderiv_subtype_val_apply, mfderiv_subtype_val_apply,
      SmoothRiemannianMetric.restrictOpen_inner]
  let nk3 := nk2.pushforward (Manifold.openSubtypePartialDiffeomorph ThreeSpaceModel V ⟨x⟩) hisoV
    (fun _ _ => trivial)
  exact ⟨Φ.symm p, hφp, hKin_sub _ hpKin, ⟨nk3⟩⟩

section PointedWitnessTransfer

open TopologicalSpace DifferentialGeometry.CheegerGromovCompactness

universe w

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

private local instance opensSigmaCompactTransfer {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ThreeSpace Y] [SigmaCompactSpace Y] (U : Opens Y) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen ThreeSpaceModel U.isOpen)

end PointedWitnessTransfer

theorem neckAlternatives_of_spatialCanonicalWitness {M : Type v} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric ThreeSpaceModel M} {eps C1 C2 : ℝ} {x : M}
    (W : SpatialCanonicalWitness g eps C1 C2 x) (hW : W.capTubeHasNeckChart eps) :
    Nonempty (SpatialNeck g eps x) ∨
      (∃ w : M, Nonempty (SpatialNeck g eps w) ∧
        metricScalarAt g x ≤ max (2 * |C1|) C2 * metricScalarAt g w ∧
        metricScalarAt g w ≤ max (2 * |C1|) C2 * metricScalarAt g x ∧
        riemannianEDistOf g x w <
          ENNReal.ofReal (max (2 * |C1|) C2 / Real.sqrt (metricScalarAt g x))) ∨
      ∀ y ∈ connectedComponent x,
        metricScalarAt g y ≤ max (2 * |C1|) C2 * metricScalarAt g x := by
  have hQ := W.Q_pos
  have hC2 : C2 ≤ max (2 * |C1|) C2 := le_max_right _ _
  rcases neck_alternatives_of_spatialCanonicalWitness W hW with h1 | ⟨w, hw, hnk, hxw, hwx⟩ |
    ⟨hdom, hb⟩
  · exact Or.inl h1
  · have hw0 : 0 ≤ metricScalarAt g w := by
      have := (W.scalar_bounds w hw).1
      have hC21 : 1 ≤ C2 := W.one_le_comparison_constant
      have : 0 ≤ C2⁻¹ * metricScalarAt g x := mul_nonneg (by positivity) hQ.le
      linarith
    refine Or.inr (Or.inl ⟨w, hnk, hxw.trans (mul_le_mul_of_nonneg_right hC2 hw0),
      hwx.trans (mul_le_mul_of_nonneg_right hC2 hQ.le), ?_⟩)
    refine (W.inside_ball hw).trans_le (ENNReal.ofReal_le_ofReal ?_)
    have hrad := W.radius_upper
    have hs : 0 < Real.sqrt (metricScalarAt g x) := Real.sqrt_pos.mpr hQ
    have h1 : 2 * W.radius ≤ 2 * |C1| / Real.sqrt (metricScalarAt g x) := by
      have := div_le_div_of_nonneg_right (le_abs_self C1) hs.le
      rw [mul_div_assoc]
      linarith
    exact h1.trans (div_le_div_of_nonneg_right (le_max_left _ _) hs.le)
  · refine Or.inr (Or.inr fun y hy => ?_)
    rw [← hdom] at hy
    exact (hb y hy).trans (mul_le_mul_of_nonneg_right hC2 hQ.le)

theorem exists_neck_transfer_of_edist_lt {alpha r₀ r₁ : ℝ} (halpha : 0 < alpha)
    (hsmall : 2 * alpha < 1 / 11) (hr₀ : 0 < r₀) :
    ∃ D delta eta : ℝ, 0 < D ∧ 0 < delta ∧ 0 < eta ∧
      ∀ {M : Type v} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeSpaceModel ∞ M]
        [T2Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric ThreeSpaceModel M),
        RiemannianMetricComplete g → ∀ (V : TopologicalSpace.Opens M) [SigmaCompactSpace V]
        {Wm : Type v} [TopologicalSpace Wm] [ChartedSpace ThreeSpace Wm] [IsManifold ThreeSpaceModel ∞ Wm]
        [T2Space Wm] [SigmaCompactSpace Wm] (hm : SmoothRiemannianMetric ThreeSpaceModel Wm) (φ : V → Wm)
        (hφ : IsLocalDiffeomorph ThreeSpaceModel ThreeSpaceModel ∞ φ), Function.Injective φ →
        ∀ (x : V) {R : ℝ}, 0 < R → riemannianClosedBallOf g (x : M) (2 * R) ⊆ V →
        (∀ y : V, (y : M) ∈ riemannianClosedBallOf g (x : M) (2 * R) → ∀ v : TangentSpace ThreeSpaceModel y,
          (g.restrictOpen V).inner y v v ≤ 2 * (localPullMetric hm φ hφ).inner y v v) →
        (∀ y : V, (y : M) ∈ riemannianClosedBallOf g (x : M) (2 * R) → ∀ a : ℕ,
          a ≤ ⌈(2 * alpha)⁻¹⌉₊ → CheegerGromovCompactness.metricDerivNorm a
            (g.restrictOpen V) (localPullMetric hm φ hφ) (localPullMetric hm φ hφ) y ≤ delta) →
        (∀ y : V, (y : M) ∈ riemannianClosedBallOf g (x : M) (2 * R) →
          |metricScalarAt (g.restrictOpen V) y - metricScalarAt (localPullMetric hm φ hφ) y| <
            eta) →
        ∀ {p : Wm}, SpatialNeck hm (neckModelTolerance alpha) p →
          r₀ ≤ metricScalarAt hm p → metricScalarAt hm p ≤ r₁ → ∀ {d : ℝ},
          riemannianEDistOf hm (φ x) p < ENNReal.ofReal d →
          d + (D + 2 * (neckModelTolerance alpha)⁻¹) / Real.sqrt r₀ ≤ R / Real.sqrt 2 →
          ∃ w : V, φ w = p ∧ (w : M) ∈ riemannianClosedBallOf g (x : M) R ∧
            Nonempty (SpatialNeck g (2 * alpha) (w : M)) := by
  obtain ⟨D, hD, hwin⟩ := exists_spatialNeck_window_edist_le.{v}
  obtain ⟨δ, η, hδ, hη, hNT⟩ :=
    exists_uniform_neck_transfer_tolerance (r₀ := r₀) (r₁ := r₁) halpha hsmall hr₀
  refine ⟨D, δ, η, hD, hδ, hη, ?_⟩
  intro M _ _ _ _ _ g hg V _ Wm _ _ _ _ _ hm φ hφ hinj x R hR hball hquad hjet hscal p nk hp0 hp1
    d hd hdR
  refine hNT g hg V hm φ hφ hinj x hR hball hquad hjet hscal nk hp0 hp1 fun y hy => ?_
  have hr0 : 0 < Real.sqrt r₀ := Real.sqrt_pos.mpr hr₀
  have h1 : riemannianEDistOf hm p (nk.map y) ≤
      ENNReal.ofReal ((D + 2 * (neckModelTolerance alpha)⁻¹) / Real.sqrt r₀) := by
    refine (hwin hm nk y hy).trans (ENNReal.ofReal_le_ofReal ?_)
    have hn0 : 0 < neckModelTolerance alpha := neckModelTolerance_pos halpha
    exact div_le_div_of_nonneg_left (by positivity) hr0 (Real.sqrt_le_sqrt hp0)
  have hd0 : 0 ≤ d := by
    by_contra hneg
    push Not at hneg
    rw [ENNReal.ofReal_of_nonpos hneg.le] at hd
    exact absurd hd (not_lt.mpr zero_le)
  change riemannianEDistOf hm (φ x) (nk.map y) < ENNReal.ofReal (R / Real.sqrt 2)
  calc riemannianEDistOf hm (φ x) (nk.map y)
      ≤ riemannianEDistOf hm (φ x) p + riemannianEDistOf hm p (nk.map y) :=
        DifferentialGeometry.riemannianEDistOf_triangle _ _ _ _
    _ < ENNReal.ofReal d +
          ENNReal.ofReal ((D + 2 * (neckModelTolerance alpha)⁻¹) / Real.sqrt r₀) :=
        ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1) hd h1
    _ = ENNReal.ofReal (d + (D + 2 * (neckModelTolerance alpha)⁻¹) / Real.sqrt r₀) :=
        (ENNReal.ofReal_add hd0 (by
          have hn0 : 0 < neckModelTolerance alpha := neckModelTolerance_pos halpha
          positivity)).symm
    _ ≤ ENNReal.ofReal (R / Real.sqrt 2) := ENNReal.ofReal_le_ofReal hdR

theorem le_four_mul_of_near_neck_scalars {a z v w ε C : ℝ} (ha : 0 < a) (hC : 1 ≤ C)
    (hz : |a - z| < ε) (hzv : z ≤ C * v) (hvw : |w - v| < ε) (hv : a / (2 * C) ≤ v)
    (hε : ε ≤ a / (8 * C)) : a ≤ 4 * C * w := by
  have hwv := (abs_lt.mp hvw).1
  have hvw' := (abs_lt.mp hvw).2
  have hRw : 3 * a / (8 * C) ≤ w := by
    have h1 : a / (2 * C) - a / (8 * C) = 3 * a / (8 * C) := by
      field_simp
      ring
    linarith
  have hεw : ε ≤ w / 3 := by
    have : a / (8 * C) = (3 * a / (8 * C)) / 3 := by ring
    linarith
  have hw0 : 0 ≤ w := le_trans (by positivity) hRw
  have hA1 : a < z + ε := by linarith [(abs_lt.mp hz).2]
  have h1 : C * v ≤ C * (w + ε) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : (C + 1) * ε ≤ (C + 1) * (w / 3) := mul_le_mul_of_nonneg_left hεw (by linarith)
  have h3 : (C + 1) * (w / 3) ≤ C * w := by
    have h4 := mul_le_mul_of_nonneg_right (show C + 1 ≤ 2 * C by linarith) hw0
    linarith
  have h5 : C * w ≤ 3 * C * w := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ C) hw0
    linarith
  have h6 : C * (w + ε) + ε = C * w + (C + 1) * ε := by ring
  linarith

theorem exists_neck_alternatives_transfer_constants {alpha : ℝ} (halpha : 0 < alpha)
    (hsmall : 2 * alpha < 1 / 11) {C : ℝ} (hC : 1 ≤ C) {a : ℝ} (ha : 0 < a) :
    ∃ R delta ε : ℝ, 0 < R ∧ 0 < delta ∧ 0 < ε ∧ ε ≤ a / 8 ∧
      ∀ {M : Type v} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeSpaceModel ∞ M]
        [T2Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric ThreeSpaceModel M),
        RiemannianMetricComplete g → ∀ (V : TopologicalSpace.Opens M) [SigmaCompactSpace V]
        {Wm : Type v} [TopologicalSpace Wm] [ChartedSpace ThreeSpace Wm] [IsManifold ThreeSpaceModel ∞ Wm]
        [T2Space Wm] [SigmaCompactSpace Wm] (hm : SmoothRiemannianMetric ThreeSpaceModel Wm) (φ : V → Wm)
        (hφ : IsLocalDiffeomorph ThreeSpaceModel ThreeSpaceModel ∞ φ), Function.Injective φ → ∀ x : V,
        metricScalarAt g (x : M) = a →
        riemannianClosedBallOf g (x : M) (2 * R) ⊆ V →
        (∀ y : V, (y : M) ∈ riemannianClosedBallOf g (x : M) (2 * R) → ∀ v : TangentSpace ThreeSpaceModel y,
          (g.restrictOpen V).inner y v v ≤ 2 * (localPullMetric hm φ hφ).inner y v v) →
        (∀ y : V, (y : M) ∈ riemannianClosedBallOf g (x : M) (2 * R) → ∀ r : ℕ,
          r ≤ ⌈(2 * alpha)⁻¹⌉₊ → CheegerGromovCompactness.metricDerivNorm r
            (g.restrictOpen V) (localPullMetric hm φ hφ) (localPullMetric hm φ hφ) y ≤ delta) →
        (∀ y : V, (y : M) ∈ riemannianClosedBallOf g (x : M) (2 * R) →
          |metricScalarAt (g.restrictOpen V) y - metricScalarAt (localPullMetric hm φ hφ) y| <
            ε) →
        (Nonempty (SpatialNeck hm (neckModelTolerance alpha) (φ x)) ∨
          (∃ w : Wm, Nonempty (SpatialNeck hm (neckModelTolerance alpha) w) ∧
            metricScalarAt hm (φ x) ≤ C * metricScalarAt hm w ∧
            metricScalarAt hm w ≤ C * metricScalarAt hm (φ x) ∧
            riemannianEDistOf hm (φ x) w <
              ENNReal.ofReal (C / Real.sqrt (metricScalarAt hm (φ x)))) ∨
          ∀ y ∈ connectedComponent (φ x), metricScalarAt hm y ≤ C * metricScalarAt hm (φ x)) →
        Nonempty (SpatialNeck g (2 * alpha) (x : M)) ∨
          (∃ w : M, Nonempty (SpatialNeck g (2 * alpha) w) ∧
            metricScalarAt g (x : M) ≤ 4 * max C 1 * metricScalarAt g w) ∨
          ∀ y ∈ connectedComponent (φ x), metricScalarAt hm y ≤ C * metricScalarAt hm (φ x) := by
  set C' := max C 1 with hC'_def
  have hC' : 1 ≤ C' := le_max_right _ _
  have hCle : C ≤ C' := le_max_left _ _
  set r₀ := a / (2 * C') with hr₀_def
  set r₁ := 2 * C' * a with hr₁_def
  have hr₀ : 0 < r₀ := by positivity
  obtain ⟨D, δ, η, hD, hδ, hη, hNT⟩ :=
    exists_neck_transfer_of_edist_lt (r₀ := r₀) (r₁ := r₁) halpha hsmall hr₀
  set ε := min η (a / (8 * C')) with hε_def
  have hε : 0 < ε := lt_min hη (by positivity)
  have hεη : ε ≤ η := min_le_left _ _
  have hεa : ε ≤ a / (8 * C') := min_le_right _ _
  have hεa' : ε ≤ a / 8 := hεa.trans (div_le_div_of_nonneg_left ha.le (by norm_num)
    (by linarith))
  set eps := neckModelTolerance alpha with heps_def
  have heps0 : 0 < eps := neckModelTolerance_pos halpha
  set Dn := (D + 2 * eps⁻¹) / Real.sqrt r₀ with hDn_def
  have hDn : 0 ≤ Dn := by positivity
  set d := |C| / Real.sqrt (a / 2) with hd_def
  have hd : 0 ≤ d := by positivity
  set R := Real.sqrt 2 * (d + Dn + 1) with hR_def
  have hR : 0 < R := by positivity
  have hRρ : R / Real.sqrt 2 = d + Dn + 1 := by
    rw [hR_def]
    field_simp
  refine ⟨R, δ, ε, hR, hδ, hε, hεa', ?_⟩
  intro M _ _ _ _ _ g hg V _ Wm _ _ _ _ _ hm φ hφ hinj x hxa hball hquad hjet hscal halt
  have hscV : ∀ y : V, (y : M) ∈ riemannianClosedBallOf g (x : M) (2 * R) →
      |metricScalarAt (g.restrictOpen V) y - metricScalarAt (localPullMetric hm φ hφ) y| < η :=
    fun y hy => (hscal y hy).trans_le hεη
  have hxball : (x : M) ∈ riemannianClosedBallOf g (x : M) (2 * R) := by
    change riemannianEDistOf g (x : M) (x : M) ≤ _
    rw [riemannianEDistOf_self]
    exact zero_le
  have hax : |a - metricScalarAt hm (φ x)| < ε := by
    have := hscal x hxball
    rwa [CheegerGromovCompactness.metricScalarAt_restrictOpen, metricScalarAt_localPull,
      hxa] at this
  have hz_lo : 7 * a / 8 < metricScalarAt hm (φ x) := by linarith [(abs_lt.mp hax).2]
  have hz_hi : metricScalarAt hm (φ x) < 9 * a / 8 := by linarith [(abs_lt.mp hax).1]
  have hr0a : r₀ ≤ a / 2 := div_le_div_of_nonneg_left ha.le (by norm_num) (by linarith)
  rcases halt with hnk | ⟨v, hnkv, hzv, hvz, hdist⟩ | hwhole
  · obtain ⟨nk⟩ := hnk
    have hzr1 : metricScalarAt hm (φ x) ≤ r₁ := by nlinarith
    obtain ⟨w, hwz, -, hnkw⟩ := hNT g hg V hm φ hφ hinj x hR hball hquad hjet hscV nk
      (by linarith) hzr1 (d := 1) (by
        rw [riemannianEDistOf_self]
        exact ENNReal.ofReal_pos.mpr one_pos) (by rw [hRρ]; linarith)
    left
    rw [hinj hwz] at hnkw
    exact hnkw
  · obtain ⟨nk⟩ := hnkv
    have hv0 : 0 ≤ metricScalarAt hm v :=
      (pos_of_mul_pos_right (lt_of_lt_of_le (by linarith) hzv) (by linarith)).le
    have hzC : metricScalarAt hm (φ x) ≤ C' * metricScalarAt hm v :=
      hzv.trans (mul_le_mul_of_nonneg_right hCle hv0)
    have hvr0 : r₀ ≤ metricScalarAt hm v := by
      rw [hr₀_def, div_le_iff₀ (by positivity)]
      nlinarith
    have hvr1 : metricScalarAt hm v ≤ r₁ := by
      have h1 : metricScalarAt hm v ≤ C' * metricScalarAt hm (φ x) :=
        hvz.trans (mul_le_mul_of_nonneg_right hCle (by linarith))
      rw [hr₁_def]
      nlinarith
    have hdist' : riemannianEDistOf hm (φ x) v < ENNReal.ofReal d := by
      refine hdist.trans_le (ENNReal.ofReal_le_ofReal ?_)
      have hsa : Real.sqrt (a / 2) ≤ Real.sqrt (metricScalarAt hm (φ x)) :=
        Real.sqrt_le_sqrt (by linarith)
      have hsa0 : 0 < Real.sqrt (a / 2) := Real.sqrt_pos.mpr (by positivity)
      exact (div_le_div_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)).trans
        (div_le_div_of_nonneg_left (abs_nonneg C) hsa0 hsa)
    obtain ⟨w, hwv, hwball, hnkw⟩ := hNT g hg V hm φ hφ hinj x hR hball hquad hjet hscV nk
      hvr0 hvr1 hdist' (by rw [hRρ]; linarith)
    right
    left
    refine ⟨(w : M), hnkw, ?_⟩
    have hwK : (w : M) ∈ riemannianClosedBallOf g (x : M) (2 * R) :=
      riemannianClosedBallOf_mono _ _ (by linarith) hwball
    have hw_sc := hscal w hwK
    rw [CheegerGromovCompactness.metricScalarAt_restrictOpen, metricScalarAt_localPull,
      hwv] at hw_sc
    rw [hxa]
    exact le_four_mul_of_near_neck_scalars ha hC' hax hzC hw_sc hvr0 hεa
  · exact Or.inr (Or.inr hwhole)

section PointedWitnessTransferMain

open TopologicalSpace DifferentialGeometry.CheegerGromovCompactness

universe w

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

private local instance opensSigmaCompactTransferMain {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ThreeSpace Y] [SigmaCompactSpace Y] (U : Opens Y) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen ThreeSpaceModel U.isOpen)

theorem neck_alternatives_of_local_flow_limit {alpha : ℝ} (halpha : 0 < alpha)
    (hsmall : 2 * alpha < 1 / 11)
    {X : PointedRiemannianSeq.{w, 0, 0} ThreeSpaceModel} {P : PointedRiemannianManifold.{w, 0, 0} ThreeSpaceModel}
    {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M}
    {h : ∀ k n, ℝ → SmoothRiemannianMetric ThreeSpaceModel (W k n)} {f : ℕ → ℕ} (hf : StrictMono f)
    (F : PointedRiemannianConvergenceMaps X P f) (Cd : MetricConvergenceData F)
    (hcan : ∀ n, Cd.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    (hPc : MetricComplete P) (hconn : ConnectedSpace P.M) {V : ℕ → Opens P.M}
    (hV : ∀ k, (V k : Set P.M) = riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2))
    {N : ℕ → ℕ} (hVF : ∀ k j, N k ≤ j → (V k : Set P.M) ⊆ F.source j)
    {φ : ∀ k j, N k ≤ j → V k → W k (f j)}
    {hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph ThreeSpaceModel ThreeSpaceModel ∞ (φ k j hj)}
    (hφF : ∀ k j (hj : N k ≤ j) (z : V k),
      ((φ k j hj z : W k (f j)) : (X.obj (f j)).M) = F.map j z)
    {G : ℝ → SmoothRiemannianMetric ThreeSpaceModel P.M} {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hconv : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
        metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) t) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    (hcomplete : ∀ t ≤ 0, RiemannianMetricComplete (G t)) {E : ℕ → Set ℝ}
    (hEreg : ∀ s ≤ 0, ∀ᶠ n in atTop, s ∉ E n) {q C2 : ℝ} (hC2 : 1 ≤ C2)
    (hW : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, s ∉ E n → ∀ z : W k n,
      (z : (X.obj n).M) ∈
        riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint ((k + 1 : ℕ) : ℝ) →
      q < metricScalarAt (h k n s) z →
      Nonempty (SpatialNeck (h k n s) (neckModelTolerance alpha) z) ∨
        (∃ w : W k n, Nonempty (SpatialNeck (h k n s) (neckModelTolerance alpha) w) ∧
          metricScalarAt (h k n s) z ≤ C2 * metricScalarAt (h k n s) w ∧
          metricScalarAt (h k n s) w ≤ C2 * metricScalarAt (h k n s) z ∧
          riemannianEDistOf (h k n s) z w <
            ENNReal.ofReal (C2 / Real.sqrt (metricScalarAt (h k n s) z))) ∨
        ∀ y ∈ connectedComponent z, metricScalarAt (h k n s) y ≤ C2 * metricScalarAt (h k n s) z) :
    ∀ s ≤ 0, ∀ x : P.M, 4 * max q 1 < metricScalarAt (G s) x →
      Nonempty (SpatialNeck (G s) (2 * alpha) x) ∨
      (∃ w : P.M, Nonempty (SpatialNeck (G s) (2 * alpha) w) ∧
        metricScalarAt (G s) x ≤ 4 * max C2 1 * metricScalarAt (G s) w) ∨
      ∀ y : P.M, metricScalarAt (G s) y ≤ 4 * max C2 1 * metricScalarAt (G s) x := by
  intro s hs x hxq
  set a := metricScalarAt (G s) x with ha_def
  set C2' := max C2 1 with hC2'_def
  have hC2' : 1 ≤ C2' := le_max_right _ _
  have hC2le : C2 ≤ C2' := le_max_left _ _
  have ha : 0 < a := by linarith only [hxq, le_max_right q 1]
  have hqa : q < a / 4 := by linarith only [hxq, le_max_left q 1]
  obtain ⟨hVmono, hVcover⟩ := Geometry.Metric.monotone_and_cover_of_riemannianBallOf_eq hconn hV
  have hgs := hcomplete s hs
  obtain ⟨R, δ, ε, hR, hδ, hε, hεa, hcore⟩ :=
    exists_neck_alternatives_transfer_constants.{w} halpha hsmall hC2 ha
  have hcpt2R : IsCompact (riemannianClosedBallOf (G s) x (2 * R)) :=
    RiemannianMetricComplete.closedEBall_isCompact hgs x (2 * R)
  obtain ⟨k₁, hk₁⟩ := hcpt2R.elim_directed_cover (fun k => (V k : Set P.M))
    (fun k => (V k).isOpen) (fun z _ => mem_iUnion.mpr (hVcover z)) hVmono.directed_le
  obtain ⟨k₂, hk₂⟩ := exists_nat_ge (-s)
  set k₀ := max k₁ k₂ with hk₀_def
  have hball_k : ∀ k, k₀ ≤ k → riemannianClosedBallOf (G s) x (2 * R) ⊆ V k :=
    fun k hk => hk₁.trans (hVmono ((le_max_left _ _).trans hk))
  have hxself : x ∈ riemannianClosedBallOf (G s) x (2 * R) := by
    change riemannianEDistOf (G s) x x ≤ _
    rw [riemannianEDistOf_self]
    exact zero_le
  have hxmem : ∀ k, k₀ ≤ k → x ∈ V k := fun k hk => hball_k k hk hxself
  have hs_k : ∀ k, k₀ ≤ k → s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0 := by
    intro k hk
    refine ⟨?_, hs⟩
    have : (k₂ : ℝ) ≤ k := by exact_mod_cast (le_max_right k₁ k₂).trans hk
    push_cast
    linarith only [hk₂, this]
  have hfψ : Tendsto (fun i => f (ψ i)) atTop atTop := (hf.comp hψ).tendsto_atTop
  let seq : ∀ k, ℕ → SmoothRiemannianMetric ThreeSpaceModel (V k) := fun k i =>
    if hi : N k ≤ ψ i then localPullMetric (h k (f (ψ i)) s) (φ k (ψ i) hi) (hφ k (ψ i) hi)
    else (G s).restrictOpen (V k)
  have hseq_eq : ∀ k i (hi : N k ≤ ψ i),
      seq k i = localPullMetric (h k (f (ψ i)) s) (φ k (ψ i) hi) (hφ k (ψ i) hi) :=
    fun k i hi => dite_eq_left hi
  have hconvk : ∀ k, k₀ ≤ k → MetricCInfConvergenceOnCompacts (seq k)
      ((G s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) := fun k hk =>
    metricCInfConvergenceOnCompacts_localPull_of_local_flow_limit hconv k (hs_k k hk)
  have hlimpt : ∀ k (hk : k₀ ≤ k) (y : V k), Tendsto (fun i => metricScalarAt (seq k i) y)
      atTop (𝓝 (metricScalarAt (G s) y)) := by
    intro k hk y
    have hu := ((hconvk k hk {y} isCompact_singleton 2).tendstoUniformlyOn_metricScalarAt
      isCompact_singleton).tendsto_at (mem_singleton y)
    rwa [metricScalarAt_restrictOpen] at hu
  have hinj : ∀ k j (hj : N k ≤ j), Function.Injective (φ k j hj) := by
    intro k j hj z z' hzz
    have h1 : F.map j z = F.map j z' := by
      rw [← hφF k j hj z, ← hφF k j hj z', hzz]
    exact Subtype.ext ((F.partialDiffeomorph j).injOn (hVF k j hj z.2) (hVF k j hj z'.2) h1)
  have href : ∀ i, (Cd.domain i).referenceMetric = (Cd.domain i).limitMetric := by
    intro i
    rw [hcan i]
    rfl
  let WholeType : ∀ k, V k → ℕ → Prop := fun k xk i => ∃ hi : N k ≤ ψ i,
    ∀ y ∈ connectedComponent xk, metricScalarAt (h k (f (ψ i)) s) (φ k (ψ i) hi y) ≤
      C2' * metricScalarAt (h k (f (ψ i)) s) (φ k (ψ i) hi xk)
  by_cases hwhole : ∀ k (hk : k₀ ≤ k), ∀ᶠ i in atTop, WholeType k ⟨x, hxmem k hk⟩ i
  · refine Or.inr (Or.inr fun y => ?_)
    let _ : PathConnectedSpace P.M := by
      let _ : LocallyPathConnectedSpace P.M :=
        ChartedSpace.locallyPathConnectedSpace ThreeSpace P.M
      exact pathConnectedSpace_iff_connectedSpace.mpr hconn
    obtain ⟨k, hk, hxk, hyk, hcomp⟩ :=
      DifferentialGeometry.Topology.exists_mem_connectedComponent_of_monotone_cover hVmono hVcover x y k₀
    have hle : metricScalarAt (G s) y ≤ C2' * a := by
      refine le_of_tendsto_of_tendsto (hlimpt k hk ⟨y, hyk⟩)
        ((hlimpt k hk ⟨x, hxk⟩).const_mul C2') ?_
      filter_upwards [hwhole k hk] with i ⟨hi, hbound⟩
      rw [hseq_eq k i hi, metricScalarAt_localPull, metricScalarAt_localPull]
      exact hbound ⟨y, hyk⟩ hcomp
    have h4 : C2' * a ≤ 4 * C2' * a :=
      mul_le_mul_of_nonneg_right (by linarith only [hC2']) ha.le
    exact hle.trans h4
  push Not at hwhole
  obtain ⟨k, hk, hfreq⟩ := hwhole
  set xk : V k := ⟨x, hxmem k hk⟩ with hxk_def
  let Kbig : Set (V k) := Subtype.val ⁻¹' riemannianClosedBallOf (G s) x (2 * R)
  have hKbig : IsCompact Kbig := by
    rw [Subtype.isCompact_iff]
    have himg : Subtype.val '' Kbig = riemannianClosedBallOf (G s) x (2 * R) := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hz
        exact ⟨⟨z, hball_k k hk hz⟩, hz, rfl⟩
    rw [himg]
    exact hcpt2R
  have hunif := (hconvk k hk Kbig hKbig 2).tendstoUniformlyOn_metricScalarAt hKbig
  have hquad := (hconvk k hk Kbig hKbig 0).eventually_quadratic_bounds hKbig
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have hjet := eventually_metricDerivNorm_swap_le (hconvk k hk) hKbig ⌈(2 * alpha)⁻¹⌉₊ hδ
  have hkr : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / 2 := by positivity
  have himage := F.eventually_image_closed_ball_subset Cd href hPc P.basepoint hkr
    (show (1 : ℝ) < 3 / 2 by norm_num)
  have hxball : x ∈ riemannianClosedBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2) := by
    have hx' : x ∈ (V k : Set P.M) := xk.2
    rw [hV] at hx'
    exact (show riemannianEDistOf P.metric P.basepoint x < _ from hx').le
  obtain ⟨i, hnot, hi, ⟨hWi, hsE⟩, himg, hsc, hq2, hj⟩ := (hfreq.and_eventually
    ((hψ.tendsto_atTop.eventually (eventually_ge_atTop (N k))).and
      ((hfψ.eventually ((hW k).and (hEreg s hs))).and ((hψ.tendsto_atTop.eventually himage).and
        ((Metric.tendstoUniformlyOn_iff.mp hunif ε hε).and (hquad.and hjet)))))).exists
  have hseq := hseq_eq k i hi
  have hzball : ((φ k (ψ i) hi xk : W k (f (ψ i))) : (X.obj (f (ψ i))).M) ∈
      riemannianClosedBallOf (X.obj (f (ψ i))).metric (X.obj (f (ψ i))).basepoint
        ((k + 1 : ℕ) : ℝ) := by
    rw [hφF]
    have h1 := himg.2 ⟨x, hxball, rfl⟩
    have hb : F.map (ψ i) P.basepoint = (X.obj (f (ψ i))).basepoint := F.basepoint_map (ψ i)
    rw [hb] at h1
    exact riemannianClosedBallOf_mono _ _ (by linarith only [hkr]) h1
  have hzpos : a / 2 < metricScalarAt (h k (f (ψ i)) s) (φ k (ψ i) hi xk) := by
    have h1 := hsc xk hxself
    rw [Real.dist_eq, hseq, metricScalarAt_localPull, metricScalarAt_restrictOpen] at h1
    have h2 := (abs_lt.mp h1).2
    have h3 : metricScalarAt (G s) x = a := rfl
    linarith only [h2, h3, hεa, ha]
  have hzq : q < metricScalarAt (h k (f (ψ i)) s) (φ k (ψ i) hi xk) := by
    linarith only [hzpos, hqa, ha]
  have halt := hWi s (hs_k k hk) hsE _ hzball hzq
  have hcases := hcore (G s) hgs (V k) (h k (f (ψ i)) s) (φ k (ψ i) hi) (hφ k (ψ i) hi)
    (hinj k (ψ i) hi) xk rfl (hball_k k hk)
    (fun y hy v => by
      have h1 := ((hq2 y hy v).1)
      rw [hseq] at h1
      linarith only [h1])
    (fun y hy r hr => by
      have h1 := hj y hy r hr
      rw [hseq] at h1
      exact h1)
    (fun y hy => by
      have h1 := hsc y hy
      rw [Real.dist_eq, hseq] at h1
      exact h1)
    halt
  rcases hcases with h1 | h2 | hdomb
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · refine absurd ⟨hi, fun y hy => ?_⟩ hnot
    have hy' : φ k (ψ i) hi y ∈ connectedComponent (φ k (ψ i) hi xk) :=
      ((isPreconnected_connectedComponent.image _
        (hφ k (ψ i) hi).contMDiff.continuous.continuousOn).subset_connectedComponent
          ⟨xk, mem_connectedComponent, rfl⟩) ⟨y, hy, rfl⟩
    have hz0 : 0 ≤ metricScalarAt (h k (f (ψ i)) s) (φ k (ψ i) hi xk) :=
      ((half_pos ha).trans hzpos).le
    exact (hdomb _ hy').trans (mul_le_mul_of_nonneg_right hC2le hz0)

end PointedWitnessTransferMain

section PointedBoundedCurvature

open TopologicalSpace DifferentialGeometry.CheegerGromovCompactness

universe w

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

private local instance opensSigmaCompactBounded {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ThreeSpace Y] [SigmaCompactSpace Y] (U : Opens Y) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen ThreeSpaceModel U.isOpen)

theorem _root_.DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.exists_scalar_bound_of_ancient_pointed_flow_limit_of_approximants :
    ∃ epsW : ℝ, 0 < epsW ∧ ∀ {X : PointedRiemannianSeq.{w, 0, 0} ThreeSpaceModel}
      {P : PointedRiemannianManifold.{w, 0, 0} ThreeSpaceModel} {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M}
      {h : ∀ k n, ℝ → SmoothRiemannianMetric ThreeSpaceModel (W k n)} {f : ℕ → ℕ}, StrictMono f →
      ∀ (F : PointedRiemannianConvergenceMaps X P f) (Cd : MetricConvergenceData F),
      (∀ n, Cd.domain n = CanonicalMetricCompactness.canonicalSourceData F n) →
      MetricComplete P → ConnectedSpace P.M → ∀ {V : ℕ → Opens P.M},
      (∀ k, (V k : Set P.M) = riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2)) →
      ∀ {N : ℕ → ℕ}, (∀ k j, N k ≤ j → (V k : Set P.M) ⊆ F.source j) →
      ∀ {φ : ∀ k j, N k ≤ j → V k → W k (f j)}
        {hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph ThreeSpaceModel ThreeSpaceModel ∞ (φ k j hj)},
      (∀ k j (hj : N k ≤ j) (z : V k),
        ((φ k j hj z : W k (f j)) : (X.obj (f j)).M) = F.map j z) →
      ∀ {G : ℝ → SmoothRiemannianMetric ThreeSpaceModel P.M}, G 0 = P.metric →
      IsSolutionOn ({ base.metric := G } : SolutionOn (I := ThreeSpaceModel) (M := P.M)
        (RealTimeInterval.infiniteClosed 0 0 le_rfl)) →
      ∀ {ψ : ℕ → ℕ}, StrictMono ψ →
      (∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
        ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
          metricDerivNormSupOn K p
            (localPullMetric (h k (f (ψ i)) t) (φ k (ψ i) hi) (hφ k (ψ i) hi))
            ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η) →
      (∀ k : ℕ, ∀ᶠ n in atTop, IsSolutionOn ({ base.metric := h k n } :
        SolutionOn (I := ThreeSpaceModel) (M := W k n)
          (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0
            (neg_nonpos.mpr (Nat.cast_nonneg _))))) →
      ∀ {Q : ℕ → ℝ}, Tendsto Q atTop atTop → ∀ {Phi : ℝ → ℝ}, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
      (∀ k : ℕ, ∀ᶠ n in atTop, ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, ∀ x : W k n,
        curvatureOperatorLowerBoundAt (h k n t) x (metricAlgebraicCurvatureTensorAt (h k n t) x)
          (DifferentialGeometry.Analysis.rescalePinchingFunction (Q n) Phi (metricScalarAt (h k n t) x))) →
      ∀ {E : ℕ → Set ℝ}, (∀ n, (E n).Finite) → (∀ s ≤ 0, ∀ᶠ n in atTop, s ∉ E n) →
      ∀ {eps qW C2 qD Ctime : ℝ}, 0 < eps → eps ≤ epsW → 1 ≤ C2 →
      (∀ k : ℕ, ∀ᶠ n in atTop, ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, s ∉ E n → ∀ z : W k n,
        (z : (X.obj n).M) ∈
          riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint ((k + 1 : ℕ) : ℝ) →
        qW < metricScalarAt (h k n s) z →
        Nonempty (SpatialNeck (h k n s) eps z) ∨
          (∃ w : W k n, Nonempty (SpatialNeck (h k n s) eps w) ∧
            metricScalarAt (h k n s) z ≤ C2 * metricScalarAt (h k n s) w ∧
            metricScalarAt (h k n s) w ≤ C2 * metricScalarAt (h k n s) z ∧
            riemannianEDistOf (h k n s) z w <
              ENNReal.ofReal (C2 / Real.sqrt (metricScalarAt (h k n s) z))) ∨
          ∀ y ∈ connectedComponent z,
            metricScalarAt (h k n s) y ≤ C2 * metricScalarAt (h k n s) z) →
      (∀ k : ℕ, ∀ᶠ n in atTop, ∀ s ∈ Ioo (-((k + 2 : ℕ) : ℝ)) 0, s ∉ E n → ∀ z : W k n,
        qD < metricScalarAt (h k n s) z →
          |derivWithin (fun v => metricScalarAt (h k n v) z) (Iic s) s| ≤
            Ctime * metricScalarAt (h k n s) z ^ 2) →
      ∃ C : ℝ, ∀ t ≤ 0, ∀ x : P.M, metricScalarAt (G t) x ≤ C := by
  obtain ⟨η₀, hη₀, hslice⟩ :=
    Geometry.Neck.exists_scalar_bound_of_curvatureOperator_nonnegative_of_neck_alternatives.{w}
  set alpha := min (η₀ / 2) (1 / 44) with halpha_def
  have halpha : 0 < alpha := lt_min (by positivity) (by norm_num)
  have h2α : 2 * alpha ≤ η₀ := by
    have := min_le_left (η₀ / 2) (1 / 44 : ℝ)
    linarith
  have hsmall : 2 * alpha < 1 / 11 := by
    have := min_le_right (η₀ / 2) (1 / 44 : ℝ)
    linarith
  have hnmt : neckModelTolerance alpha < 1 / 11 :=
    (neckModelTolerance_le alpha).trans_lt (by linarith)
  refine ⟨neckModelTolerance alpha, neckModelTolerance_pos halpha, ?_⟩
  intro X P W h f hf F Cd hcan hPc hconn V hV N hVF φ hφ hφF G hG0 hGsol ψ hψ hconv hsol Q hQ
    Phi hPhi hpinch E hEfin hEreg eps qW C2 qD Ctime heps hle hC2 hW hderiv
  obtain ⟨hcone, hcomplete⟩ :=
    ancient_pointed_flow_limit_curvatureOperator_nonnegative_and_complete hf hPc hconn hV hG0
      hGsol hψ hconv hQ hPhi hpinch
  obtain ⟨hVmono, hVcover⟩ := Geometry.Metric.monotone_and_cover_of_riemannianBallOf_eq hconn hV
  have hW' : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, s ∉ E n →
      ∀ z : W k n, (z : (X.obj n).M) ∈
        riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint ((k + 1 : ℕ) : ℝ) →
      qW < metricScalarAt (h k n s) z →
      Nonempty (SpatialNeck (h k n s) (neckModelTolerance alpha) z) ∨
        (∃ w : W k n, Nonempty (SpatialNeck (h k n s) (neckModelTolerance alpha) w) ∧
          metricScalarAt (h k n s) z ≤ C2 * metricScalarAt (h k n s) w ∧
          metricScalarAt (h k n s) w ≤ C2 * metricScalarAt (h k n s) z ∧
          riemannianEDistOf (h k n s) z w <
            ENNReal.ofReal (C2 / Real.sqrt (metricScalarAt (h k n s) z))) ∨
        ∀ y ∈ connectedComponent z,
          metricScalarAt (h k n s) y ≤ C2 * metricScalarAt (h k n s) z := by
    intro k
    filter_upwards [hW k] with n hn s hs hsE z hz hq
    rcases hn s hs hsE z hz hq with hnk | ⟨w, hnk, h1⟩ | h3
    · obtain ⟨nk⟩ := hnk
      exact Or.inl ⟨nk.mono hle hnmt⟩
    · obtain ⟨nk⟩ := hnk
      exact Or.inr (Or.inl ⟨w, ⟨nk.mono hle hnmt⟩, h1⟩)
    · exact Or.inr (Or.inr h3)
  have halt := neck_alternatives_of_local_flow_limit halpha hsmall hf F Cd hcan hPc hconn hV
    hVF hφF hψ hconv hcomplete hEreg hC2 hW'
  let _ : ConnectedSpace P.M := hconn
  have hslices : ∀ t ≤ 0, ∃ C : ℝ, ∀ x : P.M, metricScalarAt (G t) x ≤ C := fun t ht =>
    hslice (G t) (hcomplete t ht) (hcone t ht) h2α (halt t ht)
  have hder := abs_derivWithin_scalar_le_of_local_flow_limit hf hVmono hVcover hGsol hψ hconv
    hsol hEfin hderiv
  exact exists_scalar_bound_of_ancient_curvatureOperator_nonnegative_of_slice_bounds hGsol
    hcomplete hcone hslices hder

end PointedBoundedCurvature

end DifferentialGeometry.Geometry.Neck

end
end AncientPointedFlowLimitTransferSource

section ScaledPointedLimitLineSource

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem exists_line_of_scaled_pointed_limit_of_separating_set
    (H : ℕ → ObservedHistory.{u}) (t : ∀ n, Icc (0 : ℝ) (H n).horizon)
    (y : ∀ n, ((H n).stageAt (t n)).Carrier) (R : ℕ → ℝ) (hR : ∀ n, 0 < R n) :
    let X : PointedRiemannianSeq.{u, 0, 0} ThreeModel :=
      { obj := fun n =>
          { M := ((H n).stageAt (t n)).Carrier
            basepoint := y n
            metric := scaleMetric (R n) (hR n)
              ((H n).stageMetric ((H n).activeStage (t n)) (t n)) } }
    ∀ {f : ℕ → ℕ}, StrictMono f → ∀ {P : PointedRiemannianManifold.{u, 0, 0} ThreeModel}
      (F : PointedRiemannianConvergenceMaps X P f) (C : MetricConvergenceData F),
      (∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F n) →
      MetricComplete P → ConnectedSpace P.M →
    ∀ (S V W : ∀ n, Set ((H n).stageAt (t n)).Carrier), (∀ n, IsOpen (V n)) →
      (∀ n, IsOpen (W n)) → (∀ n, Disjoint (V n) (W n)) → ∀ {B : ℝ}, 0 ≤ B →
    (∀ n, ∀ z ∈ S n,
      riemannianEDistOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n) z ≤
        ENNReal.ofReal (B / Real.sqrt (R n))) →
    (∀ A : ℝ, B < A → ∀ᶠ n in atTop,
      riemannianClosedBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
          (3 * A / Real.sqrt (R n)) \ S n ⊆ V n ∪ W n ∧
      ∃ p ∈ V n, ∃ q ∈ W n,
        ENNReal.ofReal (A / Real.sqrt (R n)) ≤
          riemannianEDistOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n) p ∧
        riemannianEDistOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n) p <
          ENNReal.ofReal (3 * A / Real.sqrt (R n)) ∧
        ENNReal.ofReal (A / Real.sqrt (R n)) ≤
          riemannianEDistOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n) q ∧
        riemannianEDistOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n) q <
          ENNReal.ofReal (3 * A / Real.sqrt (R n))) →
    ∃ line : ℝ → P.M, ∀ a b : ℝ,
      riemannianEDistOf P.metric (line a) (line b) = ENNReal.ofReal |a - b| := by
  intro X f hf P F C hcan hPc hconn S V W hV hW hVW B hB hS hpoints
  let g : ∀ n, SmoothRiemannianMetric ThreeModel ((H n).stageAt (t n)).Carrier :=
    fun n => (H n).stageMetric ((H n).activeStage (t n)) (t n)
  have hsq : ∀ n, 0 < Real.sqrt (R n) := fun n => Real.sqrt_pos.mpr (hR n)
  have hscaled : ∀ n (z : ((H n).stageAt (t n)).Carrier),
      riemannianEDistOf (scaleMetric (R n) (hR n) (g n)) (y n) z =
        ENNReal.ofReal (Real.sqrt (R n)) * riemannianEDistOf (g n) (y n) z := fun n z =>
    edistOf_scale (R n) (hR n) (g n) (y n) z
  have hmulA : ∀ n (a : ℝ), ENNReal.ofReal (Real.sqrt (R n)) *
      ENNReal.ofReal (a / Real.sqrt (R n)) = ENNReal.ofReal a := by
    intro n a
    rw [← ENNReal.ofReal_mul (hsq n).le, mul_div_cancel₀ _ (hsq n).ne']
  have href : ∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric := by
    intro k
    rw [hcan]
    rfl
  refine exists_pointed_metric_line_of_separating_sets
    (subseq := f) (Phi := F) X P C href hPc hconn
    (S := fun n => S (f n)) (V := fun n => V (f n)) (W := fun n => W (f n))
    (fun n => hV (f n)) (fun n => hW (f n)) (fun n => hVW (f n)) hB ?_ ?_ ?_
  · intro n z hz
    change riemannianEDistOf (scaleMetric (R (f n)) (hR (f n)) (g (f n))) (y (f n)) z ≤ _
    rw [hscaled (f n), ← hmulA (f n) B]
    gcongr
    exact hS (f n) z hz
  · intro n A hA
    change IsCompact {z | riemannianEDistOf (X.obj (f n)).metric (y (f n)) z ≤
      ENNReal.ofReal (3 * A + 1)}
    exact (isClosed_le (continuous_riemannianEDist (X.obj (f n)).metric (y (f n)))
      continuous_const).isCompact
  · intro A hA
    filter_upwards [hf.tendsto_atTop.eventually (hpoints A hA)] with n hn
    obtain ⟨hcov, p, hpV, q, hqW, hpa, hpc, hqa, hqc⟩ := hn
    have hball : riemannianClosedBallOf
        (scaleMetric (R (f n)) (hR (f n)) (g (f n))) (y (f n)) (3 * A) =
        riemannianClosedBallOf (g (f n)) (y (f n))
          (3 * A / Real.sqrt (R (f n))) := by
      rw [← riemannianClosedBallOf_scaleMetric (R (f n)) (hR (f n)) (g (f n))
        (y (f n)) (3 * A / Real.sqrt (R (f n))), mul_div_cancel₀ _ (hsq (f n)).ne']
    refine ⟨?_, p, hpV, q, hqW, ?_, ?_, ?_, ?_⟩
    · rw [hball]
      exact hcov
    · change ENNReal.ofReal A ≤
        riemannianEDistOf (scaleMetric (R (f n)) (hR (f n)) (g (f n))) (y (f n)) p
      rw [hscaled (f n), ← hmulA (f n) A]
      exact mul_le_mul' le_rfl hpa
    · change riemannianEDistOf (scaleMetric (R (f n)) (hR (f n)) (g (f n))) (y (f n)) p <
        ENNReal.ofReal (3 * A)
      rw [hscaled (f n), ← hmulA (f n) (3 * A)]
      exact (ENNReal.mul_lt_mul_iff_right
        (ENNReal.ofReal_ne_zero_iff.mpr (hsq (f n))) ENNReal.ofReal_ne_top).mpr hpc
    · change ENNReal.ofReal A ≤
        riemannianEDistOf (scaleMetric (R (f n)) (hR (f n)) (g (f n))) (y (f n)) q
      rw [hscaled (f n), ← hmulA (f n) A]
      exact mul_le_mul' le_rfl hqa
    · change riemannianEDistOf (scaleMetric (R (f n)) (hR (f n)) (g (f n))) (y (f n)) q <
        ENNReal.ofReal (3 * A)
      rw [hscaled (f n), ← hmulA (f n) (3 * A)]
      exact (ENNReal.mul_lt_mul_iff_right
        (ENNReal.ofReal_ne_zero_iff.mpr (hsq (f n))) ENNReal.ofReal_ne_top).mpr hqc
end DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

end
end ScaledPointedLimitLineSource

module

public import Batteries.Tactic.OpenPrivate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.AncientLimitCanonicalWitness
public import DifferentialGeometry.Geometry.Metric.Comparison.IsometricBalls
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.AncientLimitCanonicalWitness
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorph (image_riemannianBall_eq_of_isometric_on_compact_ball)
open Perelman.KappaSolutions

open DifferentialGeometry.RicciFlow.Surgery.Topology (opensInclusion opensInclusion_symm_apply windowedModelWitnessOfLimitComparison)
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
    ∀ (X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel),
      (∀ n, metricScalarAt (X.obj n).metric (X.obj n).basepoint = 1) →
    ∀ (W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M)
      (h : ∀ k n, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (W k n)),
      (∀ k : ℕ, ∀ᶠ n in atTop, IsSolutionOn ({ metric := h k n } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := W k n)) (Analysis.TimeInterval.RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _)))) →
      (∀ k : ℕ, ∀ᶠ n in atTop,
        (W k n : Set (X.obj n).M) =
          riemannianBallOf (X.obj n).metric (X.obj n).basepoint ((k + 3 : ℕ) : ℝ) ∧
        h k n 0 = (X.obj n).metric.restrictOpen (W k n)) →
    ∀ (f : ℕ → ℕ), StrictMono f → ∀ (P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      (F : Convergence.PointedRiemannianConvergenceMaps X P f), MetricComplete P →
      (∀ r : ℝ, 0 < r → ∀ᶠ n in atTop,
        riemannianClosedBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint r ⊆ F.target n) →
    ∀ (V : ℕ → Opens P.M) (N : ℕ → ℕ),
      (∀ k, (V k : Set P.M) = riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2)) →
      (∀ k j, N k ≤ j → (V k : Set P.M) ⊆ F.source j) →
    ∀ (φ : ∀ k j, N k ≤ j → V k → W k (f j))
      (hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (φ k j hj)),
      (∀ k j (hj : N k ≤ j) (z : V k),
        ((φ k j hj z : W k (f j)) : (X.obj (f j)).M) = F.map j z) →
    ∀ (G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M)
      (hG : IsSolutionOn ({ metric := G } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)) DifferentialGeometry.Geometry.Neck.ancientTimeInterval), G 0 = P.metric →
    ∀ ψ : ℕ → ℕ, StrictMono ψ →
      (∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
        ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p
            (localPullMetric (h k (f (ψ i)) s) (φ k (ψ i) hi) (hφ k (ψ i) hi))
            ((G s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η) →
    ∀ κ : ℝ, Perelman.CanonicalNeighborhood.IsAncientKappaSolution κ (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.flowOfMetric DifferentialGeometry.Geometry.Neck.ancientTimeInterval P G hG) →
      Perelman.CanonicalNeighborhood.PointedFlowScalarAtBase (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.flowOfMetric DifferentialGeometry.Geometry.Neck.ancientTimeInterval P G hG) 1 →
      DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection P.M →
      ∃ k : ℕ, 2 * C + 1 < ((k + 3 : ℕ) : ℝ) ∧ ∀ᶠ i in atTop,
        ∃ hy : (X.obj (f (ψ i))).basepoint ∈ W k (f (ψ i)),
        ∃ K : Perelman.CanonicalNeighborhood.CanonicalWitness ({ metric := h k (f (ψ i)) } :
            DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := W k (f (ψ i)))) (Analysis.TimeInterval.RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _)))
            ε C C ⟨_, hy⟩ 0, K.capTubeHasNeckChart ε := by
  obtain ⟨C, δ, hC, hδ, hδ1, htr⟩ :=
    Perelman.CanonicalNeighborhood.exists_uniform_canonicalWitness_with_cap_neck_charts_of_windowedModelWitness.{u} hε hsmall
  refine ⟨C, hC, ?_⟩
  intro X hbaseX W h hsolh hid f hf P F hPc hcap V N hV hVF φ hφ hφF G
    hG hG0 ψ hψ hconv κ hanc hbase o
  set T : ℝ := δ⁻¹
  set rad : ℝ := Perelman.CanonicalNeighborhood.modelRadius δ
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
  have hcomplete : DifferentialGeometry.RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.metric :=
    ⟨MetricComplete.complete P hPc⟩
  have hKc : IsCompact (riemannianClosedBallOf P.metric P.basepoint rad) :=
    hcomplete.closedEBall_isCompact _ _
  have hfψ : Tendsto (fun i => f (ψ i)) atTop atTop := (hf.comp hψ).tendsto_atTop
  have hev : ∀ᶠ i in atTop, N k ≤ ψ i ∧
      IsSolutionOn ({ metric := h k (f (ψ i)) } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := W k (f (ψ i)))) (Analysis.TimeInterval.RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _))) ∧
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
  let E : ∀ i, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M (W k (f (m i))) ∞ := fun i =>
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
  let Sw : ∀ i, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := V k) := fun i =>
    (({ metric := h k (f (m i)) } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := W k (f (m i))))).localPullback
      (φ k (m i) (hNk i)) (hφ k (m i) (hNk i))
  have hSw : ∀ i, IsSolutionOn (Sw i) (Analysis.TimeInterval.RealTimeInterval.closed (-(T + 1)) 0 (neg_nonpos.mpr hθ)) := fun i =>
    (isSolutionOn_timeRestrict
      (D' := Analysis.TimeInterval.RealTimeInterval.closed (-(T + 1)) 0 (neg_nonpos.mpr hθ)) (hi₀ _ (hm i)).2.1
      (fun s (hs : s ∈ Icc (-(T + 1)) 0) =>
        (⟨(neg_lt_neg hTk2).le.trans hs.1, hs.2⟩ :
        s ∈ Icc (-((k + 2 : ℕ) : ℝ)) 0))
      (fun s (hs : s ∈ Ioo (-(T + 1)) 0) =>
        (⟨(neg_lt_neg hTk2).trans hs.1, hs.2⟩ :
        s ∈ Ioo (-((k + 2 : ℕ) : ℝ)) 0))).localPullback _ _
  let Glim : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M) :=
    ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M))
  have hGlim : IsSolutionOn Glim (Analysis.TimeInterval.RealTimeInterval.closed (-(T + 1)) 0 (neg_nonpos.mpr hθ)) :=
    isSolutionOn_timeRestrict hG (fun s hs => (show s ≤ 0 from hs.2))
      (fun s hs => (show s < 0 from hs.2))
  have hpair : ∀ i s, ∀ x : V k, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
      ((Sw i).metric s).inner x v w =
        (h k (f (m i)) s).inner (E i x) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (E i) (x : P.M) v)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (E i) (x : P.M) w) := by
    intro i s x v w
    have hfun : φ k (m i) (hNk i) = fun z : V k => E i z := funext fun z => (hEφ i z).symm
    change (localPullMetric (h k (f (m i)) s) (φ k (m i) (hNk i)) (hφ k (m i) (hNk i))).inner
      x v w = _
    rw [localPullMetric_inner, hfun]
    simp only [DifferentialGeometry.mfderiv_restrict_open]
    rfl
  have hconvW : ∀ K : Set (V k), IsCompact K → ∀ r : ℕ, ∀ e : ℝ, 0 < e →
      ∃ N' : ℕ, ∀ i ≥ N', ∀ s ∈ Icc (-T) 0,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K r ((Sw i).metric s)
          ((Glim.metric s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < e := by
    intro K hK r e he
    obtain ⟨j₀, hj⟩ := hconv k K hK r e he
    refine ⟨j₀, fun i hi s hs => ?_⟩
    obtain ⟨_, hb⟩ := hj (i + i₀) (hi.trans (Nat.le_add_right i i₀))
    exact hb s ⟨(neg_lt_neg hTk1).le.trans hs.1, hs.2⟩
  have hcmp := Perelman.CanonicalNeighborhood.eventually_metricComparisonOn_of_local_flow_convergence (V k) Sw hSw Glim hGlim
    (a := -(T + 1)) (c := -T) (b := 0) (by linarith only) (by linarith only [hT])
    rfl (fun _ hx => hx)
    (P.metric.restrictOpen (V k)) hconvW (fun i => h k (f (m i)))
    (fun i => (E i : P.M → W k (f (m i)))) hpair
    (uniqueDiffOn_Icc (neg_neg_of_pos hT)) subset_rfl hKc (hKsub.trans hKV)
    (Perelman.CanonicalNeighborhood.modelOrder δ) hδ
  have hwit : ∀ i, Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn Glim.metric (h k (f (m i)))
      (E i : P.M → W k (f (m i)))
      (riemannianClosedBallOf P.metric P.basepoint rad) (Icc (-T) 0) (Perelman.CanonicalNeighborhood.modelOrder δ) δ) →
      ∃ hy : (X.obj (f (m i))).basepoint ∈ W k (f (m i)),
      ∃ K : Perelman.CanonicalNeighborhood.CanonicalWitness ({ metric := h k (f (m i)) } :
          DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := W k (f (m i)))) (Analysis.TimeInterval.RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _)))
          ε C C ⟨_, hy⟩ 0, K.capTubeHasNeckChart ε := by
    rintro i ⟨cmp⟩
    have hL : -(((k + 2 : ℕ) : ℝ)) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg _)
    have hh0 : h k (f (m i)) 0 = (X.obj (f (m i))).metric.restrictOpen (W k (f (m i))) :=
      (hi₀ _ (hm i)).2.2.1.2
    have hQ1 : ({ metric := h k (f (m i)) } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := W k (f (m i)))).scalar 0 ⟨_, hyW i⟩ = 1 := by
      change metricScalarAt (h k (f (m i)) 0) ⟨_, hyW i⟩ = 1
      rw [hh0, RicciRestriction.metricScalarAt_restrictOpen]
      exact hbaseX (f (m i))
    have hbV : P.basepoint ∈ V k := hKV (by
      change riemannianEDistOf _ _ _ ≤ _
      rw [riemannianEDistOf_self]
      exact bot_le)
    have hcapW : riemannianBallOf (h k (f (m i)) 0) ⟨_, hyW i⟩ (Perelman.CanonicalNeighborhood.modelRadius δ - 1) ⊆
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
    have hregh : Ioo (0 - (δ * ({ metric := h k (f (m i)) } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := W k (f (m i)))).scalar 0 ⟨_, hyW i⟩)⁻¹) 0 ⊆
        (Analysis.TimeInterval.RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 hL).regular := by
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

end DifferentialGeometry.RicciFlow.Surgery.Topology

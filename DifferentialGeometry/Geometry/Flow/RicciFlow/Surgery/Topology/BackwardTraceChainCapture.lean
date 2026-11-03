module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceDistortionTerminal
public import DifferentialGeometry.Geometry.Metric.BallChain
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceDistortion
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceDistortionTerminal

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.Surgery.Topology (ObservedHistory.activeStage_eq_of_time_mem ObservedHistory.backwardSurvivorInitialMetric_inner_le_exp ObservedHistory.initialMetric_inner_le_exp_of_normSq_le BackwardPointTrace.apply_point_eq_of_stage_eq RetainedCoreHistory.exists_window_point_of_edist_le)
open DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory (time_lt_succ_of_activeStage_eq_castSucc)

open DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory (initialMetric_inner_le_exp_of_normSq_le_of_eq_last)
open DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory (normSq_stageMetric_le_of_backwardPointTrace_of_final)

section Chain

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M]

theorem riemannianEDistOf_lt_sqrt_mul_sum_of_ball_chain (g : SmoothRiemannianMetric ThreeModel M)
    (U : Opens M) [T2Space U] (h : SmoothRiemannianMetric ThreeModel U) {c : ℝ} (hc : 0 < c)
    {N : ℕ} {p : ℕ → M} {δ : ℕ → ℝ} (hδ : ∀ k ≤ N, 0 < δ k)
    (hU : ∀ k ≤ N, riemannianBallOf g (p k) (δ k) ⊆ U)
    (hchain : ∀ k < N, p (k + 1) ∈ riemannianBallOf g (p k) (δ k))
    (hdom : ∀ q : U, (∃ k ≤ N, (q : M) ∈ riemannianBallOf g (p k) (δ k)) →
      ∀ v : TangentSpace ThreeModel q, h.inner q v v ≤ c * (g.restrictOpen U).inner q v v)
    (y : U) (hy : (y : M) = p 0) :
    ∀ k ≤ N, ∀ w : U, (w : M) ∈ riemannianBallOf g (p k) (δ k) →
      riemannianEDistOf h y w <
        ENNReal.ofReal (Real.sqrt c * ∑ i ∈ Finset.range (k + 1), δ i) := by
  let gU := g.restrictOpen U
  have hbase : p 0 ∈ U := by
    have h0 : p 0 ∈ riemannianBallOf g (p 0) (δ 0) := by
      change riemannianEDistOf g (p 0) (p 0) < ENNReal.ofReal (δ 0)
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr (hδ 0 (Nat.zero_le N))
    exact hU 0 (Nat.zero_le N) h0
  let base : U := ⟨p 0, hbase⟩
  let pU : ℕ → U := fun k =>
    if hk : k ≤ N then
      if h0 : k = 0 then base
      else
        ⟨p k, by
          have hkpos : 0 < k := Nat.pos_of_ne_zero h0
          have hkpred : k - 1 < N := by omega
          have hpred : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.succ_le_of_lt hkpos)
          have hmem := hU (k - 1) hkpred.le (hchain (k - 1) hkpred)
          rw [hpred] at hmem
          exact hmem⟩
    else base
  have hpU (k : ℕ) (hk : k ≤ N) : (pU k : M) = p k := by
    by_cases h0 : k = 0
    · subst k
      simp only [pU, Nat.zero_le, dite_true, base]
    · simp only [pU, hk, dite_true, h0, dite_false]
  have hchainU : ∀ k < N, pU (k + 1) ∈ riemannianBallOf gU (pU k) (δ k) := by
    intro k hk
    change riemannianEDistOf gU (pU k) (pU (k + 1)) < ENNReal.ofReal (δ k)
    have hk0 : k ≤ N := hk.le
    have hk1 : k + 1 ≤ N := hk
    have hamb : riemannianEDistOf g (pU k : M) (pU (k + 1) : M) <
        ENNReal.ofReal (δ k) := by
      change (pU (k + 1) : M) ∈ riemannianBallOf g (pU k) (δ k)
      simpa only [hpU k hk0, hpU (k + 1) hk1] using hchain k hk
    have hball : riemannianBallOf g (pU k : M) (δ k) ⊆ U := by
      simpa only [hpU k hk0] using hU k hk0
    exact Geometry.Metric.riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset
      g U (pU k) (pU (k + 1)) hball hamb
  have hdomU : ∀ q : U, (∃ k ≤ N, q ∈ riemannianBallOf gU (pU k) (δ k)) →
      ∀ v : TangentSpace ThreeModel q, h.inner q v v ≤ c * gU.inner q v v := by
    intro q hq v
    obtain ⟨k, hk, hqk⟩ := hq
    have hqk' : riemannianEDistOf gU (pU k) q < ENNReal.ofReal (δ k) := hqk
    have hamb : (q : M) ∈ riemannianBallOf g (p k) (δ k) := by
      change riemannianEDistOf g (p k) (q : M) < ENNReal.ofReal (δ k)
      have hlt : riemannianEDistOf g (pU k : M) (q : M) < ENNReal.ofReal (δ k) :=
        (riemannianEDistOf_le_restrictOpen g U (pU k) q).trans_lt hqk'
      simpa only [hpU k hk] using hlt
    simpa only [gU] using hdom q ⟨k, hk, hamb⟩ v
  have hmain := Geometry.Metric.riemannianEDistOf_lt_sqrt_mul_sum_of_ball_chain
    gU h hc hδ hchainU hdomU
  have hpU0 : pU 0 = y := by
    apply Subtype.ext
    rw [hpU 0 (Nat.zero_le N), ← hy]
  intro k hk w hw
  have hwU : w ∈ riemannianBallOf gU (pU k) (δ k) := by
    change riemannianEDistOf gU (pU k) w < ENNReal.ofReal (δ k)
    have hamb : riemannianEDistOf g (pU k : M) (w : M) < ENNReal.ofReal (δ k) := by
      change (w : M) ∈ riemannianBallOf g (pU k) (δ k)
      simpa only [hpU k hk] using hw
    have hball : riemannianBallOf g (pU k : M) (δ k) ⊆ U := by
      simpa only [hpU k hk] using hU k hk
    exact Geometry.Metric.riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset
      g U (pU k) w hball hamb
  simpa only [hpU0] using hmain k hk w hwU

end Chain

namespace RetainedCoreHistory

variable (H : RetainedCoreHistory.{u})

private theorem exists_cap_capture_of_chain_point_without_trace_of_comparison
    {p : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p)
    (hcan : ∀ i b, ((records i).static b).hasCanonicalWindow)
    (hscale : ∀ i b z, ((records i).static b).neck.scale / 2 ≤
      metricScalarAt ((records i).static b).witness.metric (((records i).static b).witness.cap z))
    (hacc : p.modelAccuracy ≤ 1 / 2)
    {Ctime : ℝ≥0} {qcan M Dcap Dstar : ℝ} {phi : ℝ → ℝ}
    (hphi : Perelman.AdmissiblePinchingFunction phi) (hpinch : H.EventSlabsPinched phi)
    {u t : Icc (0 : ℝ) H.toHistory.horizon} (hut : u ≤ t)
    (hlast : H.toHistory.activeStage t = Fin.last H.eventCount →
      ∃ h : H.time (Fin.last H.eventCount) < H.horizon,
        Perelman.PhiAlmostNonnegative (H.finalSlab h).flow
          (Icc (H.time (Fin.last H.eventCount)) H.horizon) phi)
    (hcmp : ∀ (q : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier) (C : ℝ),
      (∀ s ∈ Icc (H.toHistory.time (H.toHistory.activeStage t)) (t : ℝ),
        normSq0S (H.toHistory.stageMetric (H.toHistory.activeStage t) s) q 4
          (metricRm04At (H.toHistory.stageMetric (H.toHistory.activeStage t) s) q) ≤ C) →
      ∀ w : TangentSpace ThreeModel q,
        (H.toHistory.initialMetric (H.toHistory.activeStage t)).inner q w w ≤
          Real.exp (18 * Real.sqrt C * ((t : ℝ) - H.toHistory.time (H.toHistory.activeStage t))) *
            (H.toHistory.stageMetric (H.toHistory.activeStage t) t).inner q w w)
    {N : ℕ} (pc : ℕ → (H.toHistory.stage (H.toHistory.activeStage t)).Carrier) (δ : ℕ → ℝ)
    (hδ : ∀ k ≤ N, 0 < δ k)
    (hchain : ∀ k < N, pc (k + 1) ∈
      riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) (pc k) (δ k))
    (z : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier)
    (hz : ∃ k ≤ N,
      z ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) (pc k) (δ k))
    (hzt : IsEmpty (BackwardPointTrace H.toHistory (H.toHistory.activeStage u)
      (H.toHistory.activeStage t) (H.toHistory.activeStage_mono hut) z))
    (hslabs : H.EventSlabsDerivative Ctime qcan (H.toHistory.activeStage t))
    (hcur : ∀ j : Fin H.eventCount, j.castSucc = H.toHistory.activeStage t →
      (H.toHistory.event j).incoming.DerivativeBoundBefore Ctime qcan t)
    (hfinal : ∀ h : H.time (Fin.last H.eventCount) < H.horizon,
      H.toHistory.activeStage t = Fin.last H.eventCount →
      ((H.finalSlab h).restrictIncoming le_rfl h le_rfl).DerivativeBoundBefore Ctime qcan t)
    (hM : 1 ≤ M) (hqcan : qcan ≤ M)
    (hspace : ∀ k ≤ N, ∀ x ∈ riemannianBallOf
        (H.toHistory.stageMetric (H.toHistory.activeStage t) t) (pc k) (δ k),
      metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) x ≤ M)
    (htime : Ctime * M * ((t : ℝ) - u) ≤ 1 / 2)
    (hDstar : Dcap ≤ Dstar) (hDmodel : Dstar ≤ p.modelRadius)
    (hwin : 2 * StandardCap.transitionEnd + Real.sqrt (8 * M) *
      Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) * ((t : ℝ) - u)) *
        ∑ i ∈ Finset.range (N + 1), δ i < Dcap) :
    ∃ (j : Fin H.eventCount) (hl : j.succ ≤ H.toHistory.activeStage t)
      (A : BackwardPointTrace H.toHistory j.succ (H.toHistory.activeStage t) hl (pc 0))
      (b : (H.toHistory.event j).RetainedBoundaryIndex) (x : standardCapWindow p.modelRadius),
      A.point j.succ le_rfl hl = ((records j).static b).window x ∧ ‖x.val‖ < Dcap ∧
      ((records j).static b).neck.scale ≤ 4 * M ∧
      ((records j).static b).neck.scale * ((t : ℝ) - H.time j.succ) ≤
        4 * M * ((t : ℝ) - u) := by
  classical
  set S : Set (H.toHistory.stage (H.toHistory.activeStage t)).Carrier :=
    {w | ∃ k ≤ N, w ∈ riemannianBallOf
      (H.toHistory.stageMetric (H.toHistory.activeStage t) t) (pc k) (δ k)} with hSdef
  let good : Fin H.eventCount → Prop := fun j =>
    H.toHistory.activeStage u ≤ j.castSucc ∧ ∃ (hl : j.succ ≤ H.toHistory.activeStage t)
      (w : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier), w ∈ S ∧
      ∃ A : BackwardPointTrace H.toHistory j.succ (H.toHistory.activeStage t) hl w,
        ∀ p' : (H.toHistory.stage j.castSucc).Carrier,
          ¬ (H.toHistory.event j).RegularCrossing p' (A.point j.succ le_rfl hl)
  obtain ⟨j₀, hf₀, hl₀, A₀, hno₀⟩ :=
    H.toHistory.exists_latest_event_without_regularCrossing _ z hzt
  let T := Finset.univ.filter good
  have hTne : T.Nonempty :=
    ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₀, hl₀, z, hz, A₀, hno₀⟩⟩
  obtain ⟨j, hjT, hjmax⟩ : ∃ j ∈ T, ∀ j' ∈ T, j' ≤ j :=
    ⟨T.max' hTne, T.max'_mem hTne, fun j' h => T.le_max' j' h⟩
  obtain ⟨-, hfj, hlj, zs, hzs, As, hnos⟩ := Finset.mem_filter.mp hjT
  have htr : ∀ w ∈ S,
      Nonempty (BackwardPointTrace H.toHistory j.succ (H.toHistory.activeStage t) hlj w) := by
    intro w hw
    by_contra hn
    obtain ⟨j', hf', hl', A', hno'⟩ :=
      H.toHistory.exists_latest_event_without_regularCrossing hlj w (not_nonempty_iff.mp hn)
    have hmem : j' ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hfj.trans ((Fin.castSucc_lt_succ (i := j)).le.trans hf'), hl', w, hw, A', hno'⟩
    have h1 : j'.val ≤ j.val := hjmax j' hmem
    have h2 : j.val + 1 ≤ j'.val := hf'
    omega
  have hyS : pc 0 ∈ S := by
    refine ⟨0, Nat.zero_le _, ?_⟩
    change riemannianEDistOf _ (pc 0) (pc 0) < ENNReal.ofReal (δ 0)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (hδ 0 (Nat.zero_le _))
  let u' : Icc (0 : ℝ) H.toHistory.horizon :=
    ⟨H.toHistory.time j.succ, H.toHistory.time_nonneg _, H.toHistory.time_le_horizon_at _⟩
  have hau' : H.toHistory.activeStage u' = j.succ := H.toHistory.activeStage_at_time j.succ
  have hu'u : u ≤ u' := by
    change (u : ℝ) ≤ H.toHistory.time j.succ
    by_contra hle
    have h := H.toHistory.le_activeStage u j.succ (not_le.mp hle).le
    exact absurd (h.trans hfj) (not_le_of_gt (Fin.castSucc_lt_succ (i := j)))
  have hu't : u' ≤ t := by
    change H.toHistory.time j.succ ≤ (t : ℝ)
    exact (H.toHistory.time_strictMono.monotone hlj).trans (H.toHistory.activeStage_time_le t)
  have htime' : Ctime * M * ((t : ℝ) - u') ≤ 1 / 2 := by
    have hu : (u : ℝ) ≤ u' := hu'u
    have hC : 0 ≤ (Ctime : ℝ) * M :=
      mul_nonneg Ctime.coe_nonneg (zero_le_one.trans hM)
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hu (t : ℝ)) hC).trans htime
  have hspaceS : ∀ q ∈ S,
      metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) q ≤ M := by
    rintro q ⟨k, hk, hq⟩
    exact hspace k hk q hq
  have hRm : ∀ q ∈ S,
      ∀ Aq : BackwardPointTrace H.toHistory j.succ (H.toHistory.activeStage t) hlj q,
      ∀ (v : Icc (0 : ℝ) H.toHistory.horizon) (huv : u' ≤ v) (hvt : v ≤ t),
        normSq0S (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
            ((Aq.restrictFirst (le_of_eq hau'.symm) (H.toHistory.activeStage_mono hu't)).point
              (H.toHistory.activeStage v) (H.toHistory.activeStage_mono huv)
              (H.toHistory.activeStage_mono hvt)) 4
          (metricRm04At (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
            ((Aq.restrictFirst (le_of_eq hau'.symm) (H.toHistory.activeStage_mono hu't)).point
              (H.toHistory.activeStage v) (H.toHistory.activeStage_mono huv)
              (H.toHistory.activeStage_mono hvt))) ≤
          (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) ^ 2 := fun q hq Aq v huv hvt =>
    RetainedCoreHistory.normSq_stageMetric_le_of_backwardPointTrace_of_final H hphi hpinch hu't
      hlast
      (Aq.restrictFirst (le_of_eq hau'.symm) (H.toHistory.activeStage_mono hu't)) hslabs hcur
      hfinal hM hqcan (hspaceS q hq) htime' v huv hvt
  obtain ⟨b, zc, hzc⟩ := (records j).exists_cap_of_not_regularCrossing_target hnos
  obtain ⟨-, -, -, -, -, -, -, hcap⟩ := hcan j b
  obtain ⟨xz, hxzn, hxz⟩ := hcap zc
  have hsM : ((records j).static b).neck.scale ≤ 4 * M := by
    have hb := H.scalar_le_two_mul_of_backwardPointTrace_of_derivative_bounds hu't
      (As.restrictFirst (le_of_eq hau'.symm) (H.toHistory.activeStage_mono hu't)) hslabs hcur
      hfinal (zero_lt_one.trans_le hM) hqcan (hspaceS zs hzs) htime' u' le_rfl hu't
    have heq := BackwardPointTrace.apply_point_eq_of_stage_eq As
      (fun m q => metricScalarAt (H.toHistory.stageMetric m (H.toHistory.time j.succ)) q)
      hau' ((le_of_eq hau'.symm).trans (H.toHistory.activeStage_mono (le_refl u')))
      (H.toHistory.activeStage_mono hu't) le_rfl hlj
    have h2 : metricScalarAt ((records j).static b).witness.metric
        (((records j).static b).witness.cap zc) ≤ 2 * M := by
      rw [((records j).static b).scalar_eq, ← hzc, H.toHistory.event_output j,
        ← H.toHistory.stageMetric_initial]
      exact heq.symm.le.trans hb
    linarith only [hscale j b zc, h2]
  have hage : ((records j).static b).neck.scale * ((t : ℝ) - H.time j.succ) ≤
      4 * M * ((t : ℝ) - u) := by
    have hu : (u : ℝ) ≤ H.time j.succ := hu'u
    have hT : H.time j.succ ≤ (t : ℝ) := hu't
    exact (mul_le_mul_of_nonneg_right hsM (sub_nonneg.mpr hT)).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hu (t : ℝ))
        (mul_nonneg (by norm_num) (zero_le_one.trans hM)))
  have hΛ0 : 0 ≤ 8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M := by
    have := hphi.pos 0
    have := hphi.pos 1
    have : 0 ≤ M := zero_le_one.trans hM
    positivity
  have hlocal : ∀ q : H.toHistory.backwardSurvivorDomain j.succ (H.toHistory.activeStage t) hlj,
      q.val ∈ S → ∀ v : TangentSpace ThreeModel q,
        (H.toHistory.backwardSurvivorInitialMetric j.succ (H.toHistory.activeStage t) hlj j.succ
          le_rfl hlj).inner q v v ≤
        Real.exp (18 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) *
          ((t : ℝ) - H.toHistory.time j.succ)) *
          ((H.toHistory.stageMetric (H.toHistory.activeStage t) t).restrictOpen
            (H.toHistory.backwardSurvivorDomain j.succ (H.toHistory.activeStage t) hlj)).inner
            q v v := by
    intro q hq v
    have hb1 : ∀ v : Icc (0 : ℝ) H.toHistory.horizon, H.toHistory.time j.succ ≤ v →
        (v : ℝ) ≤ H.toHistory.time (H.toHistory.activeStage t) →
        ∀ (hf : j.succ ≤ H.toHistory.activeStage v)
          (hl : H.toHistory.activeStage v ≤ H.toHistory.activeStage t),
          normSq0S (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
              ((Classical.choice q.property).point (H.toHistory.activeStage v) hf hl) 4
            (metricRm04At (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
              ((Classical.choice q.property).point (H.toHistory.activeStage v) hf hl)) ≤
            (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) ^ 2 := fun v hv1 hv2 _ _ =>
      hRm q.val hq (Classical.choice q.property) v hv1
        (hv2.trans (H.toHistory.activeStage_time_le t))
    have hb2 : ∀ s ∈ Icc (H.toHistory.time (H.toHistory.activeStage t)) (t : ℝ),
        normSq0S (H.toHistory.stageMetric (H.toHistory.activeStage t) s) q.val 4
          (metricRm04At (H.toHistory.stageMetric (H.toHistory.activeStage t) s) q.val) ≤
          (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) ^ 2 := by
      intro s hs
      let v : Icc (0 : ℝ) H.toHistory.horizon :=
        ⟨s, (H.toHistory.time_nonneg _).trans hs.1, hs.2.trans t.2.2⟩
      have hav : H.toHistory.activeStage v = H.toHistory.activeStage t :=
        ObservedHistory.activeStage_eq_of_time_mem H.toHistory v _ hs.1 (fun i' h =>
          hs.2.trans_lt
            (ObservedHistory.time_lt_succ_of_activeStage_eq_castSucc H.toHistory t i' h))
      have huv : u' ≤ v := by
        change H.toHistory.time j.succ ≤ s
        exact (H.toHistory.time_strictMono.monotone hlj).trans hs.1
      have hb := hRm q.val hq (Classical.choice q.property) v huv hs.2
      have heq := BackwardPointTrace.apply_point_eq_of_stage_eq
        ((Classical.choice q.property).restrictFirst (le_of_eq hau'.symm)
          (H.toHistory.activeStage_mono hu't))
        (fun m x => normSq0S (H.toHistory.stageMetric m s) x 4
          (metricRm04At (H.toHistory.stageMetric m s) x))
        hav (H.toHistory.activeStage_mono huv) (H.toHistory.activeStage_mono hs.2)
        (H.toHistory.activeStage_mono hu't) le_rfl
      rw [BackwardPointTrace.endpoint_eq] at heq
      exact heq.symm.le.trans hb
    have h1 := ObservedHistory.backwardSurvivorInitialMetric_inner_le_exp H.toHistory hlj q hb1 v
    have h2 := hcmp q.val _ hb2 v
    rw [Real.sqrt_sq hΛ0] at h1 h2
    rw [SmoothRiemannianMetric.restrictOpen_inner]
    calc _ ≤ _ := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = _ := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
  set U := H.toHistory.backwardSurvivorDomain j.succ (H.toHistory.activeStage t) hlj with hUdef
  let y' : U := ⟨pc 0, htr (pc 0) hyS⟩
  let z' : U := ⟨zs, htr zs hzs⟩
  obtain ⟨kz, hkz, hzk⟩ := hzs
  have hz'' := riemannianEDistOf_lt_sqrt_mul_sum_of_ball_chain
    (H.toHistory.stageMetric (H.toHistory.activeStage t) t) U
    (H.toHistory.backwardSurvivorInitialMetric j.succ (H.toHistory.activeStage t) hlj j.succ
      le_rfl hlj) (Real.exp_pos (18 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) *
        ((t : ℝ) - H.toHistory.time j.succ))) hδ
    (fun k hk w hw => htr w ⟨k, hk, hw⟩) hchain (fun q hq v => hlocal q hq v) y' rfl kz hkz
    z' hzk
  have hmono : ∑ i ∈ Finset.range (kz + 1), δ i ≤ ∑ i ∈ Finset.range (N + 1), δ i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      (fun i hi _ => (hδ i (by have := Finset.mem_range.mp hi; omega)).le)
  have hmap := Geometry.Metric.edistOf_le_of_quad_of_localDiffeomorph
    (H.toHistory.backwardSurvivorInitialMetric j.succ (H.toHistory.activeStage t) hlj j.succ
      le_rfl hlj)
    (H.toHistory.initialMetric j.succ)
    (H.toHistory.backwardSurvivorMap j.succ (H.toHistory.activeStage t) hlj j.succ le_rfl hlj)
    (H.toHistory.backwardSurvivorMap_isLocalDiffeomorph _ _ hlj j.succ le_rfl hlj) one_pos
    (fun x v => by
      rw [one_mul, ObservedHistory.backwardSurvivorInitialMetric, localPullMetric_inner])
    y' z'
  have hΦz : H.toHistory.backwardSurvivorMap j.succ (H.toHistory.activeStage t) hlj j.succ le_rfl
      hlj z' = As.point j.succ le_rfl hlj :=
    H.toHistory.backwardSurvivorMap_eq_point _ _ hlj j.succ le_rfl hlj z' As
  have hexp : Real.sqrt (Real.exp (18 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) *
      ((t : ℝ) - H.toHistory.time j.succ))) =
      Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) *
        ((t : ℝ) - H.toHistory.time j.succ)) := by
    rw [show 18 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) *
        ((t : ℝ) - H.toHistory.time j.succ) =
        9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) * ((t : ℝ) - H.toHistory.time j.succ) +
        9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) * ((t : ℝ) - H.toHistory.time j.succ)
        by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  have hsum0 : 0 ≤ ∑ i ∈ Finset.range (N + 1), δ i :=
    Finset.sum_nonneg fun i hi => (hδ i (by have := Finset.mem_range.mp hi; omega)).le
  set dd := Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) *
      ((t : ℝ) - H.toHistory.time j.succ)) * ∑ i ∈ Finset.range (N + 1), δ i with hdd
  have hnear : riemannianEDistOf (H.toHistory.initialMetric j.succ)
      (((records j).static b).window xz)
      ((Classical.choice (htr (pc 0) hyS)).point j.succ le_rfl hlj) ≤ ENNReal.ofReal dd := by
    rw [hxz, ← hzc, ← hΦz, riemannianEDistOf_comm]
    rw [hexp] at hz''
    refine hmap.trans ?_
    rw [Real.sqrt_one, _root_.ENNReal.ofReal_one, one_mul]
    refine hz''.le.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
  have hwin' : 2 * StandardCap.transitionEnd + Real.sqrt (8 * M) *
      (Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) * ((t : ℝ) - u)) *
        ∑ i ∈ Finset.range (N + 1), δ i) < Dcap := by
    rw [← mul_assoc]
    exact hwin
  have hdd' : dd ≤ Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) *
      ((t : ℝ) - u)) * ∑ i ∈ Finset.range (N + 1), δ i := by
    have hu : (u : ℝ) ≤ H.toHistory.time j.succ := hu'u
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hsum0
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hu (t : ℝ))
      (mul_nonneg (by norm_num) hΛ0)
  obtain ⟨x, hxn', hxeq⟩ := RetainedCoreHistory.exists_window_point_of_edist_le H records hcan
    hacc j b hsM hDstar hDmodel xz hxzn _ (hnear.trans (ENNReal.ofReal_le_ofReal hdd'))
    (mul_nonneg (Real.exp_pos _).le hsum0) hwin'
  exact ⟨j, hlj, Classical.choice (htr (pc 0) hyS), b, x, hxeq.symm, hxn', hsM, hage⟩

theorem capWindowPoint_of_chain_point_without_trace {p : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p)
    (hcan : ∀ i b, ((records i).static b).hasCanonicalWindow)
    (hscale : ∀ i b z, ((records i).static b).neck.scale / 2 ≤
      metricScalarAt ((records i).static b).witness.metric (((records i).static b).witness.cap z))
    (hacc : p.modelAccuracy ≤ 1 / 2)
    {Ctime : ℝ≥0} {qcan M Dcap Dstar θcap : ℝ} {phi : ℝ → ℝ}
    (hphi : Perelman.AdmissiblePinchingFunction phi) (hpinch : H.EventSlabsPinched phi)
    {u t : Icc (0 : ℝ) H.toHistory.horizon} (hut : u ≤ t) (i : Fin H.eventCount)
    (hi : H.toHistory.activeStage t = i.castSucc)
    {N : ℕ} (pc : ℕ → (H.toHistory.stage (H.toHistory.activeStage t)).Carrier) (δ : ℕ → ℝ)
    (hδ : ∀ k ≤ N, 0 < δ k)
    (hchain : ∀ k < N, pc (k + 1) ∈
      riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) (pc k) (δ k))
    (z : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier)
    (hz : ∃ k ≤ N,
      z ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) (pc k) (δ k))
    (hzt : IsEmpty (BackwardPointTrace H.toHistory (H.toHistory.activeStage u)
      (H.toHistory.activeStage t) (H.toHistory.activeStage_mono hut) z))
    (hslabs : H.EventSlabsDerivative Ctime qcan (H.toHistory.activeStage t))
    (hcurrent : (H.toHistory.event i).incoming.DerivativeBoundBefore Ctime qcan t)
    (hM : 1 ≤ M) (hqcan : qcan ≤ M)
    (hspace : ∀ k ≤ N, ∀ x ∈ riemannianBallOf
        (H.toHistory.stageMetric (H.toHistory.activeStage t) t) (pc k) (δ k),
      metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) x ≤ M)
    (htime : Ctime * M * ((t : ℝ) - u) ≤ 1 / 2)
    (hDstar : Dcap ≤ Dstar) (hDmodel : Dstar ≤ p.modelRadius)
    (hθ : 4 * M * ((t : ℝ) - u) ≤ θcap)
    (hwin : 2 * StandardCap.transitionEnd + Real.sqrt (8 * M) *
      Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) * ((t : ℝ) - u)) *
        ∑ i ∈ Finset.range (N + 1), δ i < Dcap) :
    H.CapWindowPoint records (H.toHistory.activeStage t) (pc 0) t Dcap θcap := by
  have hne : H.toHistory.activeStage t ≠ Fin.last H.eventCount := by
    rw [hi]
    exact Fin.castSucc_ne_last i
  obtain ⟨j, hl, A, b, x, hx, hxn, -, hage⟩ :=
    exists_cap_capture_of_chain_point_without_trace_of_comparison H records hcan hscale hacc
      hphi hpinch hut (fun h => absurd h hne)
      (fun q _ hb w => ObservedHistory.initialMetric_inner_le_exp_of_normSq_le H.toHistory hi q
        (H.toHistory.activeStage_time_le t)
        (ObservedHistory.time_lt_succ_of_activeStage_eq_castSucc H.toHistory t i hi) hb w)
      pc δ hδ hchain z hz hzt hslabs
      (fun j hj => by
        have : j = i := Fin.castSucc_injective _ (hj.trans hi)
        subst this
        exact hcurrent)
      (fun _ h => absurd h hne) hM hqcan hspace htime hDstar hDmodel hwin
  refine ⟨j, hl, A, b, x, hx, hxn.trans (lt_add_of_pos_right Dcap zero_lt_one), ?_⟩
  rw [← div_eq_mul_inv, le_div_iff₀ ((records j).static b).neck.scale_pos]
  exact (mul_comm _ _).le.trans (hage.trans hθ)

theorem capWindowPoint_of_chain_point_without_trace_of_activeStage_eq_last
    {p : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p)
    (hcan : ∀ i b, ((records i).static b).hasCanonicalWindow)
    (hscale : ∀ i b z, ((records i).static b).neck.scale / 2 ≤
      metricScalarAt ((records i).static b).witness.metric (((records i).static b).witness.cap z))
    (hacc : p.modelAccuracy ≤ 1 / 2)
    {Ctime : ℝ≥0} {qcan M Dcap Dstar θcap : ℝ} {phi : ℝ → ℝ}
    (hphi : Perelman.AdmissiblePinchingFunction phi) (hpinch : H.EventSlabsPinched phi)
    {u t : Icc (0 : ℝ) H.toHistory.horizon} (hut : u ≤ t)
    (h : H.time (Fin.last H.eventCount) < H.horizon)
    (hlastA : H.toHistory.activeStage t = Fin.last H.eventCount)
    (hfinalPinch : Perelman.PhiAlmostNonnegative (H.finalSlab h).flow
      (Icc (H.time (Fin.last H.eventCount)) H.horizon) phi)
    {N : ℕ} (pc : ℕ → (H.toHistory.stage (H.toHistory.activeStage t)).Carrier) (δ : ℕ → ℝ)
    (hδ : ∀ k ≤ N, 0 < δ k)
    (hchain : ∀ k < N, pc (k + 1) ∈
      riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) (pc k) (δ k))
    (z : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier)
    (hz : ∃ k ≤ N,
      z ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) (pc k) (δ k))
    (hzt : IsEmpty (BackwardPointTrace H.toHistory (H.toHistory.activeStage u)
      (H.toHistory.activeStage t) (H.toHistory.activeStage_mono hut) z))
    (hslabs : H.EventSlabsDerivative Ctime qcan (H.toHistory.activeStage t))
    (hfinal : ((H.finalSlab h).restrictIncoming le_rfl h le_rfl).DerivativeBoundBefore Ctime
      qcan t)
    (hM : 1 ≤ M) (hqcan : qcan ≤ M)
    (hspace : ∀ k ≤ N, ∀ x ∈ riemannianBallOf
        (H.toHistory.stageMetric (H.toHistory.activeStage t) t) (pc k) (δ k),
      metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) x ≤ M)
    (htime : Ctime * M * ((t : ℝ) - u) ≤ 1 / 2)
    (hDstar : Dcap ≤ Dstar) (hDmodel : Dstar ≤ p.modelRadius)
    (hθ : 4 * M * ((t : ℝ) - u) ≤ θcap)
    (hwin : 2 * StandardCap.transitionEnd + Real.sqrt (8 * M) *
      Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) * ((t : ℝ) - u)) *
        ∑ i ∈ Finset.range (N + 1), δ i < Dcap) :
    H.CapWindowPoint records (H.toHistory.activeStage t) (pc 0) t Dcap θcap := by
  obtain ⟨j, hl, A, b, x, hx, hxn, -, hage⟩ :=
    exists_cap_capture_of_chain_point_without_trace_of_comparison H records hcan hscale hacc
      hphi hpinch hut (fun _ => ⟨h, hfinalPinch⟩)
      (fun q _ hb w => ObservedHistory.initialMetric_inner_le_exp_of_normSq_le_of_eq_last
        H.toHistory hlastA h q (H.toHistory.activeStage_time_le t) t.2.2 hb w)
      pc δ hδ hchain z hz hzt hslabs
      (fun j hj => absurd (hj.trans hlastA) (Fin.castSucc_ne_last j))
      (fun _ _ => hfinal) hM hqcan hspace htime hDstar hDmodel hwin
  refine ⟨j, hl, A, b, x, hx, hxn.trans (lt_add_of_pos_right Dcap zero_lt_one), ?_⟩
  rw [← div_eq_mul_inv, le_div_iff₀ ((records j).static b).neck.scale_pos]
  exact (mul_comm _ _).le.trans (hage.trans hθ)

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

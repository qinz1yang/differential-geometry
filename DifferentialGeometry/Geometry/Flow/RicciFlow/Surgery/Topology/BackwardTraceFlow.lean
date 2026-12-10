module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceDistortion
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceDistortion
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ProspectiveNeckSurvival
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

section BackwardTraceDistortionTerminalSource

set_option autoImplicit false

noncomputable section

open Set TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (activeStage_eq_of_time_mem backwardSurvivorInitialMetric_inner_le_exp)
open DifferentialGeometry.RicciFlow.Surgery.Topology (BackwardPointTrace.apply_point_eq_of_stage_eq RetainedCoreHistory.exists_window_point_of_edist_le)
open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (lt_time_succ_of_activeStage_eq)

namespace ObservedHistory

variable (K : EventData.ObservedHistory.{u})

private theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.initialMetric_inner_le_exp_of_normSq_le_of_eq_last {k : Fin (K.eventCount + 1)}
    (hk : k = Fin.last K.eventCount) (h : K.time (Fin.last K.eventCount) < K.horizon)
    (x : (K.stage k).Carrier) {t C : ℝ} (htk : K.time k ≤ t) (htb : t ≤ K.horizon)
    (hbound : ∀ r ∈ Icc (K.time k) t,
      normSq0S (K.stageMetric k r) x 4 (metricRm04At (K.stageMetric k r) x) ≤ C)
    (w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
    (K.initialMetric k).inner x w w ≤
      Real.exp (18 * Real.sqrt C * (t - K.time k)) * (K.stageMetric k t).inner x w w := by
  subst hk
  have hdim : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  rw [← K.stageMetric_initial]
  simp only [EventData.ObservedHistory.stageMetric_last_of_lt (h := h)] at hbound ⊢
  have hc := (metric_inner_exp_bounds_of_curvature_bound (K.finalSlab h).flow
    (K.finalSlab h).equation (a := K.time (Fin.last K.eventCount)) (b := t)
    (fun r hr => ⟨hr.1, hr.2.trans htb⟩) (fun r hr => ⟨hr.1, hr.2.trans_le htb⟩) x hbound
    (s := K.time (Fin.last K.eventCount)) (t := t) ⟨le_rfl, htk⟩ ⟨htk, le_rfl⟩ w).2
  rw [hdim, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr htk)] at hc
  convert hc using 3
  push_cast
  ring

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.activeStage_eq_last_of_time_last_le (t : Icc (0 : ℝ) K.horizon)
    (ht : K.time (Fin.last K.eventCount) ≤ t) : K.activeStage t = Fin.last K.eventCount :=
  le_antisymm (Fin.le_last _) (K.le_activeStage t _ ht)

end ObservedHistory

namespace RetainedCoreHistory

variable (H : RetainedCoreHistory.{u})

private theorem normSq_stageMetric_le_of_backwardPointTrace_of_final
    {Ctime : ℝ≥0} {qcan M : ℝ} {phi : ℝ → ℝ}
    (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) (hpinch : H.EventSlabsPinched phi)
    {u t : Icc (0 : ℝ) H.toHistory.horizon} (hut : u ≤ t)
    (hlast : H.toHistory.activeStage t = Fin.last H.eventCount →
      ∃ h : H.time (Fin.last H.eventCount) < H.horizon,
        Perelman.PhiAlmostNonnegative (H.finalSlab h).flow
          (Icc (H.time (Fin.last H.eventCount)) H.horizon) phi)
    {p : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier}
    (A : BackwardPointTrace H.toHistory (H.toHistory.activeStage u)
      (H.toHistory.activeStage t) (H.toHistory.activeStage_mono hut) p)
    (hslabs : H.EventSlabsDerivative Ctime qcan (H.toHistory.activeStage t))
    (hcurrent : ∀ j : Fin H.eventCount, j.castSucc = H.toHistory.activeStage t →
      (H.toHistory.event j).incoming.DerivativeBoundBefore Ctime qcan t)
    (hfinal : ∀ h : H.time (Fin.last H.eventCount) < H.horizon,
      H.toHistory.activeStage t = Fin.last H.eventCount →
      ((H.finalSlab h).restrictIncoming le_rfl h le_rfl).DerivativeBoundBefore Ctime qcan t)
    (hM : 1 ≤ M) (hqcan : qcan ≤ M)
    (hscalar : metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) p ≤ M)
    (htime : Ctime * M * ((t : ℝ) - u) ≤ 1 / 2)
    (v : Icc (0 : ℝ) H.toHistory.horizon) (huv : u ≤ v) (hvt : v ≤ t) :
    normSq0S (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
        (A.point (H.toHistory.activeStage v) (H.toHistory.activeStage_mono huv)
          (H.toHistory.activeStage_mono hvt)) 4
        (metricRm04At (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
          (A.point (H.toHistory.activeStage v) (H.toHistory.activeStage_mono huv)
            (H.toHistory.activeStage_mono hvt))) ≤
      (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) ^ 2 := by
  have hC : 0 ≤ 4 * Real.sqrt 3 * (1 + phi 1 + phi 0) := by
    have := hphi.pos 0
    have := hphi.pos 1
    positivity
  have hscal := H.scalar_le_two_mul_of_backwardPointTrace_of_derivative_bounds hut A hslabs
    hcurrent hfinal (by linarith only [hM]) hqcan hscalar htime v huv hvt
  have hs := H.sqrt_rmNormSq_stageMetric_le_of_pinched hphi hpinch v
    (fun h => hlast (le_antisymm (Fin.le_last _) (h ▸ H.toHistory.activeStage_mono hvt)))
    (A.point (H.toHistory.activeStage v) (H.toHistory.activeStage_mono huv)
      (H.toHistory.activeStage_mono hvt))
  have hmax : max (metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
      (A.point (H.toHistory.activeStage v) (H.toHistory.activeStage_mono huv)
        (H.toHistory.activeStage_mono hvt))) 1 ≤ 2 * M :=
    max_le hscal (by linarith only [hM])
  have h1 := hs.trans (mul_le_mul_of_nonneg_left hmax hC)
  have hN := normSq0S_nonneg (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
    (A.point (H.toHistory.activeStage v) (H.toHistory.activeStage_mono huv)
      (H.toHistory.activeStage_mono hvt)) 4
    (metricRm04At (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
      (A.point (H.toHistory.activeStage v) (H.toHistory.activeStage_mono huv)
        (H.toHistory.activeStage_mono hvt)))
  rw [← Real.sq_sqrt hN]
  calc _ ≤ (4 * Real.sqrt 3 * (1 + phi 1 + phi 0) * (2 * M)) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    _ = (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) ^ 2 := by ring

private theorem exists_cap_capture_of_ball_point_without_trace_of_comparison
    {p : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p)
    (hcan : ∀ i b, ((records i).static b).hasCanonicalWindow)
    (hscale : ∀ i b z, ((records i).static b).neck.scale / 2 ≤
      metricScalarAt ((records i).static b).witness.metric (((records i).static b).witness.cap z))
    (hacc : p.modelAccuracy ≤ 1 / 2)
    {Ctime : ℝ≥0} {qcan M r Dcap Dstar : ℝ} {phi : ℝ → ℝ}
    (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) (hpinch : H.EventSlabsPinched phi)
    {u t : Icc (0 : ℝ) H.toHistory.horizon} (hut : u ≤ t)
    (hlast : H.toHistory.activeStage t = Fin.last H.eventCount →
      ∃ h : H.time (Fin.last H.eventCount) < H.horizon,
        Perelman.PhiAlmostNonnegative (H.finalSlab h).flow
          (Icc (H.time (Fin.last H.eventCount)) H.horizon) phi)
    (hcmp : ∀ (q : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier) (C : ℝ),
      (∀ s ∈ Icc (H.toHistory.time (H.toHistory.activeStage t)) (t : ℝ),
        normSq0S (H.toHistory.stageMetric (H.toHistory.activeStage t) s) q 4
          (metricRm04At (H.toHistory.stageMetric (H.toHistory.activeStage t) s) q) ≤ C) →
      ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q,
        (H.toHistory.initialMetric (H.toHistory.activeStage t)).inner q w w ≤
          Real.exp (18 * Real.sqrt C * ((t : ℝ) - H.toHistory.time (H.toHistory.activeStage t))) *
            (H.toHistory.stageMetric (H.toHistory.activeStage t) t).inner q w w)
    (y z : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier)
    (hz : z ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y r)
    (hzt : IsEmpty (BackwardPointTrace H.toHistory (H.toHistory.activeStage u)
      (H.toHistory.activeStage t) (H.toHistory.activeStage_mono hut) z))
    (hslabs : H.EventSlabsDerivative Ctime qcan (H.toHistory.activeStage t))
    (hcur : ∀ j : Fin H.eventCount, j.castSucc = H.toHistory.activeStage t →
      (H.toHistory.event j).incoming.DerivativeBoundBefore Ctime qcan t)
    (hfinal : ∀ h : H.time (Fin.last H.eventCount) < H.horizon,
      H.toHistory.activeStage t = Fin.last H.eventCount →
      ((H.finalSlab h).restrictIncoming le_rfl h le_rfl).DerivativeBoundBefore Ctime qcan t)
    (hM : 1 ≤ M) (hqcan : qcan ≤ M)
    (hspace : ∀ x ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t)
        y r,
      metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) x ≤ M)
    (htime : Ctime * M * ((t : ℝ) - u) ≤ 1 / 2)
    (hDstar : Dcap ≤ Dstar) (hDmodel : Dstar ≤ p.modelRadius)
    (hwin : 2 * DifferentialGeometry.Geometry.Neck.transitionEnd + Real.sqrt (8 * M) *
      Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) * ((t : ℝ) - u)) * r < Dcap) :
    ∃ (j : Fin H.eventCount) (hl : j.succ ≤ H.toHistory.activeStage t)
      (A : BackwardPointTrace H.toHistory j.succ (H.toHistory.activeStage t) hl y)
      (b : (H.toHistory.event j).RetainedBoundaryIndex)
      (zs : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier)
      (Az : BackwardPointTrace H.toHistory j.succ (H.toHistory.activeStage t) hl zs)
      (x xc : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius),
      zs ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y r ∧
      (∀ p' : (H.toHistory.stage j.castSucc).Carrier,
        ¬ (H.toHistory.event j).RegularCrossing p' (Az.point j.succ le_rfl hl)) ∧
      Az.point j.succ le_rfl hl = ((records j).static b).window xc ∧
      ‖xc.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd ∧
      A.point j.succ le_rfl hl = ((records j).static b).window x ∧ ‖x.val‖ < Dcap ∧
      riemannianEDistOf (H.toHistory.initialMetric j.succ) (((records j).static b).window xc)
          (A.point j.succ le_rfl hl) ≤
        ENNReal.ofReal
          (Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) * ((t : ℝ) - u)) * r) ∧
      ((records j).static b).neck.scale ≤ 4 * M ∧
      ((records j).static b).neck.scale * ((t : ℝ) - H.time j.succ) ≤
        4 * M * ((t : ℝ) - u) := by
  classical
  let good : Fin H.eventCount → Prop := fun j =>
    H.toHistory.activeStage u ≤ j.castSucc ∧ ∃ (hl : j.succ ≤ H.toHistory.activeStage t)
      (w : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier),
      w ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y r ∧
      ∃ A : BackwardPointTrace H.toHistory j.succ (H.toHistory.activeStage t) hl w,
        ∀ p' : (H.toHistory.stage j.castSucc).Carrier,
          ¬ (H.toHistory.event j).RegularCrossing p' (A.point j.succ le_rfl hl)
  obtain ⟨j₀, hf₀, hl₀, A₀, hno₀⟩ :=
    H.toHistory.exists_latest_event_without_regularCrossing _ z hzt
  let S := Finset.univ.filter good
  have hSne : S.Nonempty :=
    ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₀, hl₀, z, hz, A₀, hno₀⟩⟩
  obtain ⟨j, hjS, hjmax⟩ : ∃ j ∈ S, ∀ j' ∈ S, j' ≤ j :=
    ⟨S.max' hSne, S.max'_mem hSne, fun j' h => S.le_max' j' h⟩
  obtain ⟨-, hfj, hlj, zs, hzs, As, hnos⟩ := Finset.mem_filter.mp hjS
  have htr : ∀ w ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y r,
      Nonempty (BackwardPointTrace H.toHistory j.succ (H.toHistory.activeStage t) hlj w) := by
    intro w hw
    by_contra hn
    obtain ⟨j', hf', hl', A', hno'⟩ :=
      H.toHistory.exists_latest_event_without_regularCrossing hlj w (not_nonempty_iff.mp hn)
    have hmem : j' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hfj.trans ((Fin.castSucc_lt_succ (i := j)).le.trans hf'), hl', w, hw, A', hno'⟩
    have h1 : j'.val ≤ j.val := hjmax j' hmem
    have h2 : j.val + 1 ≤ j'.val := hf'
    omega
  have hr : 0 < r := by
    have h : riemannianEDistOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y z <
        ENNReal.ofReal r := hz
    exact ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le h)
  have hyB :
      y ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y r := by
    change riemannianEDistOf _ y y < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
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
      mul_nonneg Ctime.coe_nonneg (by linarith only [hM])
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hu (t : ℝ)) hC).trans htime
  have hRm : ∀ q ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y r,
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
    H.normSq_stageMetric_le_of_backwardPointTrace_of_final hphi hpinch hu't hlast
      (Aq.restrictFirst (le_of_eq hau'.symm) (H.toHistory.activeStage_mono hu't)) hslabs hcur
      hfinal hM hqcan (hspace q hq) htime' v huv hvt
  obtain ⟨b, zc, hzc⟩ := (records j).exists_cap_of_not_regularCrossing_target hnos
  obtain ⟨-, -, -, -, -, -, -, hcap⟩ := hcan j b
  obtain ⟨xz, hxzn, hxz⟩ := hcap zc
  have hspos : 0 < ((records j).static b).neck.scale := ((records j).static b).neck.scale_pos
  have hsM : ((records j).static b).neck.scale ≤ 4 * M := by
    have hb := H.scalar_le_two_mul_of_backwardPointTrace_of_derivative_bounds hu't
      (As.restrictFirst (le_of_eq hau'.symm) (H.toHistory.activeStage_mono hu't)) hslabs hcur
      hfinal (by linarith only [hM]) hqcan (hspace zs hzs) htime' u' le_rfl hu't
    have heq := BackwardPointTrace.apply_point_eq_of_stage_eq As
      (fun m q => metricScalarAt (H.toHistory.stageMetric m (H.toHistory.time j.succ)) q)
      hau' ((le_of_eq hau'.symm).trans (H.toHistory.activeStage_mono (le_refl u')))
      (H.toHistory.activeStage_mono hu't) le_rfl hlj
    have h2 : metricScalarAt ((records j).static b).witness.metric
        (((records j).static b).witness.cap zc) ≤ 2 * M := by
      rw [((records j).static b).scalar_eq, ← hzc, H.toHistory.event_output j,
        ← H.toHistory.stageMetric_initial]
      exact heq.symm.le.trans hb
    linarith only [h2, hscale j b zc]
  have hage : ((records j).static b).neck.scale * ((t : ℝ) - H.time j.succ) ≤
      4 * M * ((t : ℝ) - u) := by
    have hu : (u : ℝ) ≤ H.time j.succ := hu'u
    have hT : H.time j.succ ≤ (t : ℝ) := hu't
    calc
      _ ≤ 4 * M * ((t : ℝ) - H.time j.succ) :=
        mul_le_mul_of_nonneg_right hsM (sub_nonneg.mpr hT)
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left hu (t : ℝ))
        (by linarith only [hM])
  have hΛ0 : 0 ≤ 8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M := by
    have := hphi.pos 0
    have := hphi.pos 1
    have : 0 ≤ M := by linarith only [hM]
    positivity
  have hlocal : ∀ q : H.toHistory.backwardSurvivorDomain j.succ (H.toHistory.activeStage t) hlj,
      q.val ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y r →
      ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q,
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
        EventData.ObservedHistory.activeStage_eq_of_time_mem H.toHistory v _ hs.1 (fun i' h =>
          hs.2.trans_lt
            (EventData.ObservedHistory.lt_time_succ_of_activeStage_eq H.toHistory t i' h))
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
    have h1 := EventData.ObservedHistory.backwardSurvivorInitialMetric_inner_le_exp H.toHistory hlj q hb1 v
    have h2 := hcmp q.val _ hb2 v
    rw [Real.sqrt_sq hΛ0] at h1 h2
    rw [SmoothRiemannianMetric.restrictOpen_inner]
    calc _ ≤ _ := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = _ := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
  have hyz : riemannianEDistOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y zs <
      ENNReal.ofReal r := hzs
  let y' : H.toHistory.backwardSurvivorDomain j.succ (H.toHistory.activeStage t) hlj :=
    ⟨y, htr y hyB⟩
  let z' : H.toHistory.backwardSurvivorDomain j.succ (H.toHistory.activeStage t) hlj :=
    ⟨zs, htr zs hzs⟩
  have hyzU := Geometry.Metric.riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset
    (H.toHistory.stageMetric (H.toHistory.activeStage t) t)
    (H.toHistory.backwardSurvivorDomain j.succ (H.toHistory.activeStage t) hlj) y' z'
    (fun w hw => htr w hw) hyz
  have hsub := Geometry.Metric.riemannianBallOf_subset_of_inner_le_mul
    ((H.toHistory.stageMetric (H.toHistory.activeStage t) t).restrictOpen
      (H.toHistory.backwardSurvivorDomain j.succ (H.toHistory.activeStage t) hlj))
    (H.toHistory.backwardSurvivorInitialMetric j.succ (H.toHistory.activeStage t) hlj j.succ
      le_rfl hlj) y' (r := r) (Real.exp_pos _) (fun q hq v => hlocal q (by
        have h1 : riemannianEDistOf
            ((H.toHistory.stageMetric (H.toHistory.activeStage t) t).restrictOpen
              (H.toHistory.backwardSurvivorDomain j.succ (H.toHistory.activeStage t) hlj)) y' q <
            ENNReal.ofReal r := hq
        exact lt_of_le_of_lt (riemannianEDistOf_le_restrictOpen _ _ y' q) h1) v)
  have hz'' := hsub hyzU
  have hmap := Geometry.Metric.edistOf_le_of_quad_of_localDiffeomorph
    (H.toHistory.backwardSurvivorInitialMetric j.succ (H.toHistory.activeStage t) hlj j.succ
      le_rfl hlj)
    (H.toHistory.initialMetric j.succ)
    (H.toHistory.backwardSurvivorMap j.succ (H.toHistory.activeStage t) hlj j.succ le_rfl hlj)
    (H.toHistory.backwardSurvivorMap_isLocalDiffeomorph _ _ hlj j.succ le_rfl hlj) one_pos
    (fun x v => by
      rw [one_mul, EventData.ObservedHistory.backwardSurvivorInitialMetric, localPullMetric_inner])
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
  set dd := Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) *
      ((t : ℝ) - H.toHistory.time j.succ)) * r with hdd
  have hnear : riemannianEDistOf (H.toHistory.initialMetric j.succ)
      (((records j).static b).window xz)
      ((Classical.choice (htr y hyB)).point j.succ le_rfl hlj) ≤ ENNReal.ofReal dd := by
    rw [hxz, ← hzc, ← hΦz, riemannianEDistOf_comm]
    have h3 : riemannianEDistOf (H.toHistory.backwardSurvivorInitialMetric j.succ
        (H.toHistory.activeStage t) hlj j.succ le_rfl hlj) y' z' <
        ENNReal.ofReal (Real.sqrt (Real.exp (18 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) *
          ((t : ℝ) - H.toHistory.time j.succ))) * r) := hz''
    rw [hexp] at h3
    refine hmap.trans ?_
    rw [Real.sqrt_one, _root_.ENNReal.ofReal_one, one_mul]
    exact h3.le
  have hwin' : 2 * DifferentialGeometry.Geometry.Neck.transitionEnd + Real.sqrt (8 * M) *
      (Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) * ((t : ℝ) - u)) * r) <
        Dcap := by
    rw [← mul_assoc]
    exact hwin
  have hdd' : dd ≤ Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) *
      ((t : ℝ) - u)) * r := by
    have hu : (u : ℝ) ≤ H.toHistory.time j.succ := hu'u
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hr.le
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hu (t : ℝ)) (by positivity)
  obtain ⟨x, hxn', hxeq⟩ := RetainedCoreHistory.exists_window_point_of_edist_le H records hcan
    hacc j b hsM hDstar hDmodel xz hxzn _ (hnear.trans (ENNReal.ofReal_le_ofReal hdd'))
    (mul_nonneg (Real.exp_pos _).le hr.le) hwin'
  have hzxc : As.point j.succ le_rfl hlj = ((records j).static b).window xz := hzc.trans hxz.symm
  exact ⟨j, hlj, Classical.choice (htr y hyB), b, zs, As, x, xz, hzs, hnos, hzxc, hxzn,
    hxeq.symm, hxn', hnear.trans (ENNReal.ofReal_le_ofReal hdd'), hsM, hage⟩

theorem exists_cap_capture_of_ball_point_without_trace_of_activeStage_eq_last
    {p : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p)
    (hcan : ∀ i b, ((records i).static b).hasCanonicalWindow)
    (hscale : ∀ i b z, ((records i).static b).neck.scale / 2 ≤
      metricScalarAt ((records i).static b).witness.metric (((records i).static b).witness.cap z))
    (hacc : p.modelAccuracy ≤ 1 / 2)
    {Ctime : ℝ≥0} {qcan M r Dcap Dstar : ℝ} {phi : ℝ → ℝ}
    (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) (hpinch : H.EventSlabsPinched phi)
    {u t : Icc (0 : ℝ) H.toHistory.horizon} (hut : u ≤ t)
    (h : H.time (Fin.last H.eventCount) < H.horizon)
    (hlastA : H.toHistory.activeStage t = Fin.last H.eventCount)
    (hfinalPinch : Perelman.PhiAlmostNonnegative (H.finalSlab h).flow
      (Icc (H.time (Fin.last H.eventCount)) H.horizon) phi)
    (y z : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier)
    (hz : z ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y r)
    (hzt : IsEmpty (BackwardPointTrace H.toHistory (H.toHistory.activeStage u)
      (H.toHistory.activeStage t) (H.toHistory.activeStage_mono hut) z))
    (hslabs : H.EventSlabsDerivative Ctime qcan (H.toHistory.activeStage t))
    (hfinal : ((H.finalSlab h).restrictIncoming le_rfl h le_rfl).DerivativeBoundBefore Ctime
      qcan t)
    (hM : 1 ≤ M) (hqcan : qcan ≤ M)
    (hspace : ∀ x ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t)
        y r,
      metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) x ≤ M)
    (htime : Ctime * M * ((t : ℝ) - u) ≤ 1 / 2)
    (hDstar : Dcap ≤ Dstar) (hDmodel : Dstar ≤ p.modelRadius)
    (hwin : 2 * DifferentialGeometry.Geometry.Neck.transitionEnd + Real.sqrt (8 * M) *
      Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) * ((t : ℝ) - u)) * r < Dcap) :
    ∃ (j : Fin H.eventCount) (hl : j.succ ≤ H.toHistory.activeStage t)
      (A : BackwardPointTrace H.toHistory j.succ (H.toHistory.activeStage t) hl y)
      (b : (H.toHistory.event j).RetainedBoundaryIndex)
      (zs : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier)
      (Az : BackwardPointTrace H.toHistory j.succ (H.toHistory.activeStage t) hl zs)
      (x xc : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius),
      zs ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y r ∧
      (∀ p' : (H.toHistory.stage j.castSucc).Carrier,
        ¬ (H.toHistory.event j).RegularCrossing p' (Az.point j.succ le_rfl hl)) ∧
      Az.point j.succ le_rfl hl = ((records j).static b).window xc ∧
      ‖xc.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd ∧
      A.point j.succ le_rfl hl = ((records j).static b).window x ∧ ‖x.val‖ < Dcap ∧
      riemannianEDistOf (H.toHistory.initialMetric j.succ) (((records j).static b).window xc)
          (A.point j.succ le_rfl hl) ≤
        ENNReal.ofReal
          (Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) * ((t : ℝ) - u)) * r) ∧
      ((records j).static b).neck.scale ≤ 4 * M ∧
      ((records j).static b).neck.scale * ((t : ℝ) - H.time j.succ) ≤
        4 * M * ((t : ℝ) - u) :=
  H.exists_cap_capture_of_ball_point_without_trace_of_comparison records hcan hscale hacc hphi
    hpinch hut (fun _ => ⟨h, hfinalPinch⟩)
    (fun q _ hb w => H.toHistory.initialMetric_inner_le_exp_of_normSq_le_of_eq_last hlastA h q
      (H.toHistory.activeStage_time_le t) t.2.2 hb w)
    y z hz hzt hslabs (fun j hj => absurd (hj.trans hlastA) (Fin.castSucc_ne_last j))
    (fun _ _ => hfinal) hM hqcan hspace htime hDstar hDmodel hwin

theorem capWindowPoint_of_ball_point_without_trace_of_activeStage_eq_last
    {p : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p)
    (hcan : ∀ i b, ((records i).static b).hasCanonicalWindow)
    (hscale : ∀ i b z, ((records i).static b).neck.scale / 2 ≤
      metricScalarAt ((records i).static b).witness.metric (((records i).static b).witness.cap z))
    (hacc : p.modelAccuracy ≤ 1 / 2)
    {Ctime : ℝ≥0} {qcan M r Dcap Dstar θcap : ℝ} {phi : ℝ → ℝ}
    (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) (hpinch : H.EventSlabsPinched phi)
    {u t : Icc (0 : ℝ) H.toHistory.horizon} (hut : u ≤ t)
    (h : H.time (Fin.last H.eventCount) < H.horizon)
    (hlastA : H.toHistory.activeStage t = Fin.last H.eventCount)
    (hfinalPinch : Perelman.PhiAlmostNonnegative (H.finalSlab h).flow
      (Icc (H.time (Fin.last H.eventCount)) H.horizon) phi)
    (y z : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier)
    (hz : z ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y r)
    (hzt : IsEmpty (BackwardPointTrace H.toHistory (H.toHistory.activeStage u)
      (H.toHistory.activeStage t) (H.toHistory.activeStage_mono hut) z))
    (hslabs : H.EventSlabsDerivative Ctime qcan (H.toHistory.activeStage t))
    (hfinal : ((H.finalSlab h).restrictIncoming le_rfl h le_rfl).DerivativeBoundBefore Ctime
      qcan t)
    (hM : 1 ≤ M) (hqcan : qcan ≤ M)
    (hspace : ∀ x ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t)
        y r,
      metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) x ≤ M)
    (htime : Ctime * M * ((t : ℝ) - u) ≤ 1 / 2)
    (hDstar : Dcap ≤ Dstar) (hDmodel : Dstar ≤ p.modelRadius)
    (hθ : 4 * M * ((t : ℝ) - u) ≤ θcap)
    (hwin : 2 * DifferentialGeometry.Geometry.Neck.transitionEnd + Real.sqrt (8 * M) *
      Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) * ((t : ℝ) - u)) * r < Dcap) :
    H.CapWindowPoint records (H.toHistory.activeStage t) y t Dcap θcap := by
  obtain ⟨j, hl, A, b, -, -, x, -, -, -, -, -, hx, hxn, -, -, hage⟩ :=
    H.exists_cap_capture_of_ball_point_without_trace_of_activeStage_eq_last records hcan hscale
      hacc hphi hpinch hut h hlastA hfinalPinch y z hz hzt hslabs hfinal hM hqcan hspace htime
      hDstar hDmodel hwin
  refine ⟨j, hl, A, b, x, hx, by linarith only [hxn], ?_⟩
  rw [← div_eq_mul_inv, le_div_iff₀ ((records j).static b).neck.scale_pos]
  linarith only [hage, hθ]

private theorem scalar_le_four_mul_max_on_ball_of_gradient_bound_of_activeStage_eq_last
    (t : Icc (0 : ℝ) H.toHistory.horizon) (h : H.time (Fin.last H.eventCount) < H.horizon)
    (hlastA : H.toHistory.activeStage t = Fin.last H.eventCount)
    {Cgrad : ℝ≥0} {qcan r : ℝ}
    (hgrad : ∀ w, qcan < (H.finalSlab h).flow.scalar t w →
      ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel w,
        |Evolution.Curvature.scalarDifferential (H.finalSlab h).flow t w v| ≤
          Cgrad * (H.finalSlab h).flow.scalar t w *
            Real.sqrt ((H.finalSlab h).flow.scalar t w) *
            Real.sqrt (((H.finalSlab h).flow.metric t).inner w v v))
    (y : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier)
    (hy : 0 < metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y)
    (hr : (Cgrad : ℝ) * r *
      Real.sqrt (max (metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y)
        qcan) ≤ 1 / 4) :
    ∀ x ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y r,
      metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) x ≤
        4 * max (metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y)
          qcan := by
  revert y
  rw [hlastA]
  intro y hy hr x hx
  rw [EventData.ObservedHistory.stageMetric_last_of_lt (h := h)] at hy hr hx ⊢
  have hx' : x ∈ riemannianClosedBallOf ((H.finalSlab h).flow.metric t) y r :=
    le_of_lt (α := ENNReal) hx
  have : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 (H.stage (Fin.last H.eventCount)).Carrier :=
    IsManifold.of_le (n := ∞) (by decide)
  exact Surgery.Topology.scalar_le_four_mul_max_of_gradient_bound
    (H.finalSlab h).flow hgrad hy hr hx'

theorem exists_parabolicallyRmControlledBall_or_capWindowPoint_of_activeStage_eq_last
    {p : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p)
    (hcan : ∀ i b, ((records i).static b).hasCanonicalWindow)
    (hscale : ∀ i b z, ((records i).static b).neck.scale / 2 ≤
      metricScalarAt ((records i).static b).witness.metric (((records i).static b).witness.cap z))
    (hacc : p.modelAccuracy ≤ 1 / 2)
    {Ctime Cgrad : ℝ≥0} {qcan c Dcap θcap : ℝ} {phi : ℝ → ℝ}
    (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) (hpinch : H.EventSlabsPinched phi)
    (t : Icc (0 : ℝ) H.toHistory.horizon) (h : H.time (Fin.last H.eventCount) < H.horizon)
    (hlastA : H.toHistory.activeStage t = Fin.last H.eventCount)
    (hfinalPinch : Perelman.PhiAlmostNonnegative (H.finalSlab h).flow
      (Icc (H.time (Fin.last H.eventCount)) H.horizon) phi)
    (y : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier)
    (hqR : qcan ≤ metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y)
    (hR : 1 ≤ 4 * metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y)
    (hc : 0 < c) (hcgrad : (Cgrad : ℝ) * c ≤ 1 / 4) (hctime : 8 * Ctime * c ^ 2 ≤ 1)
    (hcpinch : 3072 * (1 + phi 1 + phi 0) ^ 2 * c ^ 4 ≤ 1)
    {u : Icc (0 : ℝ) H.toHistory.horizon} (hut : u ≤ t)
    (hu : (u : ℝ) = t - c ^ 2 /
      metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y)
    (hslabs : H.EventSlabsDerivative Ctime qcan (H.toHistory.activeStage t))
    (hfinal : ((H.finalSlab h).restrictIncoming le_rfl h le_rfl).DerivativeBoundBefore Ctime
      qcan t)
    (hgrad : ∀ w, qcan < (H.finalSlab h).flow.scalar t w →
      ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel w,
        |Evolution.Curvature.scalarDifferential (H.finalSlab h).flow t w v| ≤
          Cgrad * (H.finalSlab h).flow.scalar t w *
            Real.sqrt ((H.finalSlab h).flow.scalar t w) *
            Real.sqrt (((H.finalSlab h).flow.metric t).inner w v v))
    {Dstar : ℝ} (hDstar : Dcap ≤ Dstar) (hDmodel : Dstar ≤ p.modelRadius)
    (hθ : 16 * c ^ 2 ≤ θcap)
    (hwin : 2 * DifferentialGeometry.Geometry.Neck.transitionEnd +
      Real.sqrt 32 * c * Real.exp (288 * Real.sqrt 3 * (1 + phi 1 + phi 0) * c ^ 2) < Dcap) :
    H.toHistory.isParabolicallyRmControlledBall t y
        (c / Real.sqrt
          (metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y)) ∨
      H.CapWindowPoint records (H.toHistory.activeStage t) y t Dcap θcap := by
  by_cases hcw : H.CapWindowPoint records (H.toHistory.activeStage t) y t Dcap θcap
  · exact Or.inr hcw
  refine Or.inl ?_
  set R := metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y with hRdef
  have hRpos : 0 < R := by linarith only [hR]
  have hsq : 0 < Real.sqrt R := Real.sqrt_pos.mpr hRpos
  have hsqsq : Real.sqrt R ^ 2 = R := Real.sq_sqrt hRpos.le
  have hmax : max R qcan = R := max_eq_left hqR
  have hC : (0 : ℝ) ≤ Ctime := Ctime.coe_nonneg
  have htu : (t : ℝ) - u = c ^ 2 / R := by rw [hu]; ring
  have hr2 : (c / Real.sqrt R) ^ 2 = c ^ 2 / R := by rw [div_pow, hsqsq]
  have hr4 : (c / Real.sqrt R) ^ 4 = c ^ 4 / R ^ 2 := by
    rw [show (c / Real.sqrt R) ^ 4 = ((c / Real.sqrt R) ^ 2) ^ 2 by ring, hr2, div_pow]
    ring
  have hspace : ∀ w ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t)
      y (c / Real.sqrt R),
      metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) w ≤ 4 * R := by
    intro w hw
    have hs := H.scalar_le_four_mul_max_on_ball_of_gradient_bound_of_activeStage_eq_last t h
      hlastA hgrad y hRpos
      (by rw [← hRdef, hmax, mul_assoc, div_mul_cancel₀ c hsq.ne']; exact hcgrad) w hw
    rwa [← hRdef, hmax] at hs
  have hcur : ∀ j : Fin H.eventCount, j.castSucc = H.toHistory.activeStage t →
      (H.toHistory.event j).incoming.DerivativeBoundBefore Ctime qcan t := fun j hj =>
    absurd (hj.trans hlastA) (Fin.castSucc_ne_last j)
  apply H.isParabolicallyRmControlledBall_of_forall_nonempty_backwardPointTrace hphi hpinch
    (M := 4 * R) hut (by positivity) (by rw [hu, hr2]) (fun _ => ⟨h, hfinalPinch⟩) y hslabs
    hcur (fun _ _ => hfinal) hR (by linarith only [hqR, hRpos]) hspace
  · rw [hr2]
    field_simp
    nlinarith only [hctime, mul_le_mul_of_nonneg_right hctime hRpos.le]
  · rw [hr4]
    have hK : (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * (4 * R)) ^ 2 =
        3072 * (1 + phi 1 + phi 0) ^ 2 * R ^ 2 := by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      ring_nf
      rw [h3]
      ring
    rw [hK]
    field_simp
    nlinarith only [hcpinch, mul_le_mul_of_nonneg_right hcpinch (sq_nonneg R)]
  intro x hx
  by_contra hn
  apply hcw
  apply H.capWindowPoint_of_ball_point_without_trace_of_activeStage_eq_last records hcan hscale
    hacc hphi hpinch hut h hlastA hfinalPinch y x hx (not_nonempty_iff.mp hn) hslabs hfinal hR
    (by linarith only [hqR, hRpos]) hspace (hDstar := hDstar) (hDmodel := hDmodel)
  · rw [htu]
    field_simp
    nlinarith only [hctime, mul_le_mul_of_nonneg_right hctime hRpos.le]
  · rw [htu]
    field_simp
    nlinarith only [hθ, mul_le_mul_of_nonneg_right hθ hRpos.le]
  · have h32 : Real.sqrt (8 * (4 * R)) = Real.sqrt 32 * Real.sqrt R := by
      rw [show 8 * (4 * R) = 32 * R by ring, Real.sqrt_mul (by norm_num)]
    have harg : 9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * (4 * R)) * ((t : ℝ) - u) =
        288 * Real.sqrt 3 * (1 + phi 1 + phi 0) * c ^ 2 := by
      rw [htu]
      field_simp
      ring
    rw [h32, harg]
    have he : Real.sqrt 32 * Real.sqrt R *
        Real.exp (288 * Real.sqrt 3 * (1 + phi 1 + phi 0) * c ^ 2) * (c / Real.sqrt R) =
        Real.sqrt 32 * c * Real.exp (288 * Real.sqrt 3 * (1 + phi 1 + phi 0) * c ^ 2) := by
      field_simp
    rw [he]
    exact hwin

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

end BackwardTraceDistortionTerminalSource

section ProspectiveNeckBackwardFlowSource

noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_subsequence_selected_neck_append_backward_flow
    (D r eps a₀ : ℝ) (Ctime : ℝ≥0) (ha₀ : 0 < a₀)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D) :
    ∃ ε₀ δ₀ : ℝ, 0 < ε₀ ∧ 0 < δ₀ ∧
    ∀ (H : ℕ → EventData.ObservedHistory.{u}) (s : ℕ → ℝ) (Qstage : ℕ → DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
      (E : ∀ i, EventData.MetricCutCapEvent ((H i).stage (Fin.last (H i).eventCount)) (Qstage i)
        ((H i).time (Fin.last (H i).eventCount)) (s i)),
    ∀ hinit : ∀ i, (E i).incoming.flow.metric ((H i).time (Fin.last (H i).eventCount)) =
      (H i).initialMetric (Fin.last (H i).eventCount),
    ∀ (eta : ℕ → ℝ) (m : ℕ → ℕ)
      (O : ∀ i, StaticCap.NormalizedNeck (E i).terminal.metric (eta i) (m i)),
    Tendsto eta atTop (𝓝 0) → Tendsto m atTop atTop →
    Tendsto (fun i => (O i).scale) atTop atTop →
    ∀ {a : ℝ}, 0 < a → (∀ i, a ≤ s i) →
      ∀ (parameters : ℕ → CutoffParameters)
      (records : ∀ i, ∀ j : Fin (H i).eventCount, GeometricCutoffRecord (H i) j (parameters i)),
    (∀ i y, InFixedHamiltonIveyRegion ((H i).initialMetric 0) a₀ y) →
    (∀ i y, -3 / a₀ ≤ metricScalarAt ((H i).initialMetric 0) y) →
    (∀ᶠ i in atTop, ∀ j : Fin (H i).eventCount, j.succ ≤ Fin.last (H i).eventCount → ∀ b, (records i j).delta b ≤ δ₀) →
    (∀ᶠ i in atTop, (parameters i).modelAccuracy ≤ ε₀) →
    (∀ i, D + 1 ≤ (parameters i).modelRadius) →
    (∀ i, ⌈eps⁻¹⌉₊ + 2 ≤ (parameters i).modelOrder) →
    ∀ (q₀ : ℝ), 0 < q₀ →
    (∀ i (j : Fin (H i).eventCount), j.succ ≤ Fin.last (H i).eventCount →
      ∀ y : ((H i).stage j.castSucc).Carrier,
      ∀ t ∈ Ioo ((H i).time j.castSucc) ((H i).time j.succ),
        q₀ < ((H i).event j).incoming.flow.scalar t y →
        |derivWithin (fun v => ((H i).event j).incoming.flow.scalar v y) (Iic t) t| ≤
          Ctime * ((H i).event j).incoming.flow.scalar t y ^ 2) →
    (∀ i y, ∀ t ∈ Ioo ((H i).time (Fin.last (H i).eventCount)) (s i), q₀ < (E i).incoming.flow.scalar t y →
      |derivWithin (fun v => (E i).incoming.flow.scalar v y) (Iic t) t| ≤ Ctime * (E i).incoming.flow.scalar t y ^ 2) →
    ∀ {phi : ℝ → ℝ}, DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi →
    (∀ i (j : Fin (H i).eventCount), j.succ ≤ Fin.last (H i).eventCount →
      Perelman.PhiAlmostNonnegative ((H i).event j).incoming.flow
        (Ico ((H i).time j.castSucc) ((H i).time j.succ)) phi) →
    (∀ i, Perelman.PhiAlmostNonnegative (E i).incoming.flow
      (Ico ((H i).time (Fin.last (H i).eventCount)) (s i)) phi) →
    (∀ i (j : Fin (H i).eventCount), j.succ ≤ Fin.last (H i).eventCount →
      ∀ (b : ((H i).event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
        ((records i j).static b).neck.scale / 2 ≤ metricScalarAt ((records i j).static b).witness.metric
          (((records i j).static b).witness.cap z)) →
    ∀ (center : ∀ i (j : Fin (H i).eventCount), j.succ ≤ Fin.last (H i).eventCount →
        ((H i).event j).RetainedBoundaryIndex → ((H i).event j).incoming.terminalRegularOpen)
      (precision : ∀ i (j : Fin (H i).eventCount), j.succ ≤ Fin.last (H i).eventCount →
        ((H i).event j).RetainedBoundaryIndex → ℝ)
      (order : ∀ i (j : Fin (H i).eventCount), j.succ ≤ Fin.last (H i).eventCount →
        ((H i).event j).RetainedBoundaryIndex → ℕ)
      (d : ∀ i (j : Fin (H i).eventCount) (hj : j.succ ≤ Fin.last (H i).eventCount)
        (b : ((H i).event j).RetainedBoundaryIndex),
        normalizedDatum ((H i).event j).terminal.metric (center i j hj b) (precision i j hj b) (order i j hj b))
      (w : ∀ i (j : Fin (H i).eventCount) (hj : j.succ ≤ Fin.last (H i).eventCount)
        (b : ((H i).event j).RetainedBoundaryIndex),
        StandardCap.CanonicalStaticInsertionWitness (d i j hj b)
          (parameters i).fixed.collarLength (parameters i).fixed.collar_pos (parameters i).modelRadius
          (parameters i).modelOrder (parameters i).modelAccuracy)
      (Jbig : ∀ i (j : Fin (H i).eventCount), j.succ ≤ Fin.last (H i).eventCount →
        ((H i).event j).RetainedBoundaryIndex → StaticCap.standardCapWindow (parameters i).modelRadius → ((H i).stage j.succ).Carrier),
    (∀ i j hj b, IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Jbig i j hj b)) →
    (∀ i j hj b y (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y), (w i j hj b).windowMetric.inner y v z =
      ((records i j).static b).neck.scale * ((H i).initialMetric j.succ).inner (Jbig i j hj b y)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Jbig i j hj b) y v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Jbig i j hj b) y z)) →
    (∀ i j hj b z, ∃ u : StaticCap.standardCapWindow (parameters i).modelRadius,
      ‖u.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd ∧
      Jbig i j hj b u = ((records i j).static b).inclusion (((records i j).static b).witness.cap z)) →
    ∀ {δ : ℝ}, 0 < δ → ∀ hδ1 : δ < 1, ∀ k : ℕ,
    ∃ (ind : ℕ → ℕ), StrictMono ind ∧
      ∃ (hprecision : ∀ i, eta (ind i) ≤ δ) (horder : ∀ i, k ≤ m (ind i)),
      let N := fun i => ((O (ind i)).monoDelta (hprecision i) hδ1).lowerOrder (horder i)
      ∀ᶠ i in atTop,
        ∃ (first : Fin ((H (ind i)).eventCount + 1)) (hle : first ≤ Fin.last (H (ind i)).eventCount),
      (H (ind i)).time first ≤ (s (ind i)) - 2 / (N i).scale ∧
      ∃ (K : Set (E (ind i)).incoming.terminalRegularOpen)
        (Phi : StaticCap.neckBuffer δ → (H (ind i)).backwardSurvivorIncomingFootprint first
          (Fin.last (H (ind i)).eventCount) hle (E (ind i)).incoming K)
        (hPhi : IsLocalDiffeomorph StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Phi)
        (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          ((H (ind i)).backwardSurvivorIncomingFootprint first (Fin.last (H (ind i)).eventCount) hle (E (ind i)).incoming K))
        (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := StaticCap.NeckCylinderModel) (M := StaticCap.neckBuffer δ)),
        ((H (ind i)).backwardSurvivorIncomingFootprintMap first
          (Fin.last (H (ind i)).eventCount) hle (E (ind i)).incoming K ∘ Phi = (N i).chart) ∧
        IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (-2) 0 (by norm_num)) ∧ S.metric 0 = (N i).normalizedMetric ∧
        (∀ t, S.metric t = localPullMetric
          (scaleMetric (N i).scale (N i).scale_pos (gflow ((s (ind i)) + t / (N i).scale))) Phi hPhi) ∧
        (∀ (j : Fin (H (ind i)).eventCount) (hf : first ≤ j.castSucc)
          (hl : j.succ ≤ Fin.last (H (ind i)).eventCount),
          ∀ t ∈ Icc ((H (ind i)).time j.castSucc) ((H (ind i)).time j.succ),
            gflow t = (((H (ind i)).backwardSurvivorSlabMetric first (Fin.last (H (ind i)).eventCount) hle
              j hf hl t).restrictOpen
              ((H (ind i)).backwardSurvivorIncomingDomain first (Fin.last (H (ind i)).eventCount) hle
                (E (ind i)).incoming)).restrictOpen
                ((H (ind i)).backwardSurvivorIncomingFootprint first (Fin.last (H (ind i)).eventCount) hle (E (ind i)).incoming K)) ∧
        (∀ t ∈ Icc ((H (ind i)).time (Fin.last (H (ind i)).eventCount)) (s (ind i)),
          gflow t = ((H (ind i)).backwardSurvivorIncomingMetric first (Fin.last (H (ind i)).eventCount) hle
            (E (ind i)).incoming (E (ind i)).terminal t).restrictOpen
            ((H (ind i)).backwardSurvivorIncomingFootprint first (Fin.last (H (ind i)).eventCount) hle (E (ind i)).incoming K)) ∧
        (∀ t ∈ Icc (-(3 / 2 : ℝ)) 0,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (StaticCap.neckClosedTest δ) k (S.metric t)
            ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) t).restrictOpen
              (StaticCap.neckBuffer δ)) (StaticCap.roundCylinderMetric.restrictOpen (StaticCap.neckBuffer δ)) < δ) ∧
        (∃ Zextra : (b : ℕ) → Icc (-(5 / 4 : ℝ)) 0 →
          DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := StaticCap.NeckCylinderModel) (M := StaticCap.neckBuffer δ) ∞ 2,
          (∀ b v x, Zextra b v x = iteratedDerivWithin b (fun t =>
            DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (S.metric t) x -
              DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField ((StaticCap.shrinkingCylinderMetric
                ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩).restrictOpen
                  (StaticCap.neckBuffer δ)) x) (Icc (-(5 / 4 : ℝ)) 0) v.1) ∧
          ∃ η : ℝ, η < δ ∧ ∀ r q : ℕ, r + 2 * q ≤ k →
            ∀ v : Icc (-(5 / 4 : ℝ)) 0, ∀ x ∈ StaticCap.neckClosedTest δ,
              let g := (StaticCap.shrinkingCylinderMetric
                ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen (StaticCap.neckBuffer δ)
              Real.sqrt (normSq0S g x (r + 2)
                (cylinderTensorCovDeriv g (Zextra q v) r x)) ≤ η) ∧
        ∃ N' : StaticCap.NormalizedNeck (((H (ind i)).appendEvent (E (ind i)).incoming.lt (E (ind i)) (hinit (ind i))).event
          (Fin.last (H (ind i)).eventCount)).terminal.metric δ k,
          HEq N' (N i) ∧ ∃ B : IncomingBackwardNeck ((H (ind i)).appendEvent (E (ind i)).incoming.lt (E (ind i)) (hinit (ind i)))
            (Fin.last (H (ind i)).eventCount) N' (Real.sqrt (N i).scale⁻¹), B.metric = S.metric := by
  obtain ⟨ε₀, δ₀, hε₀, hδ₀, hrec⟩ :=
    exists_prospective_neck_convergence_of_improving_necks D r eps a₀ Ctime ha₀ heps hepssmall hr hfit
  refine ⟨ε₀, δ₀, hε₀, hδ₀, ?_⟩
  intro H s Qstage E hinit eta m O heta hm hscale a ha hsa
    parameters records hfixed hlower hdelta haccuracy hmargin horder q0 hq0 hderiv hfinal
    phi hphi hpinch hpinchFinal hcap center precision order d w Jbig hJbig hzero hmark δ hδ hδ1 k
  obtain ⟨ind, hind, first, hle, hprec, hord, hstart, K, Phi, hPhi, gflow, S, rho, hrho,
    hmap, hS, hterminal, hmetric, hslabs, hlast, hconv, hjets⟩ :=
    hrec H (fun i => Fin.last (H i).eventCount) s (fun i => (E i).incoming)
      (fun i => (E i).terminal) hinit eta m O heta hm hscale ha hsa
      parameters records hfixed hlower hdelta haccuracy hmargin horder q0 hq0 hderiv hfinal
      hphi hpinch hpinchFinal hcap center precision order d w Jbig hJbig hzero hmark hδ hδ1 k
  let N := fun i => ((O (ind i)).monoDelta (hprec i) hδ1).lowerOrder (hord i)
  refine ⟨ind ∘ rho, hind.comp hrho, (fun i => hprec (rho i)), (fun i => hord (rho i)), ?_⟩
  obtain ⟨j, hj⟩ := hconv (StaticCap.neckClosedTest δ) (isCompact_neckClosedTest δ) k δ hδ
  have hextra := eventually_exists_neck_time_difference_jets_on_Icc_of_spatial_convergence
    (a := (-2 : ℝ)) (c := -(5 / 4 : ℝ)) hδ (by norm_num) (by norm_num) k
    (fun i => S (rho i)) (fun i => hS (rho i)) Subset.rfl Subset.rfl
    (fun A hA p η hη => by
      obtain ⟨j, hj⟩ := hconv A hA p η hη
      exact ⟨j, fun i hi t ht => hj i hi t ⟨by linarith [ht.1], ht.2⟩⟩)
  filter_upwards [hjets, eventually_ge_atTop j, hextra] with i hi hij hiExtra
  obtain ⟨Z, hZ, eta', heta', hclose⟩ := hi
  have hclock : (H (ind (rho i))).time (first (rho i)) ≤ s (ind (rho i)) - (N (rho i)).scale⁻¹ := by
    apply (hstart (rho i)).trans
    have hscale : (N (rho i)).scale = (O (ind (rho i))).scale := rfl
    rw [hscale, inv_eq_one_div]
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) (O (ind (rho i))).scale_pos.le
  obtain ⟨N', hN', B, hBmetric, _⟩ := StaticCap.NormalizedNeck.exists_incomingBackwardNeck_appendEvent
    (H (ind (rho i))) (first (rho i)) (hle (rho i)) (E (ind (rho i))) (hinit (ind (rho i)))
    (N (rho i)) (K (rho i)) (Phi (rho i)) (hPhi (rho i)) (hmap (rho i)) (gflow (rho i))
    (by norm_num : (1 : ℝ) < 2) (S (rho i)) (hS (rho i)) (hterminal (rho i))
    (fun t _ => hmetric (rho i) t) (hslabs (rho i)) (hlast (rho i)) hclock Z hZ ⟨eta', heta', hclose⟩
  exact ⟨first (rho i), hle (rho i), hstart (rho i), K (rho i), Phi (rho i), hPhi (rho i),
    gflow (rho i), S (rho i), hmap (rho i), hS (rho i), hterminal (rho i), hmetric (rho i),
    hslabs (rho i), hlast (rho i), hj i hij, hiExtra, N', hN', B, hBmetric⟩

private theorem exists_selected_neck_append_backward_flow_threshold
    (D r tol a₀ : ℝ) (Ctime : ℝ≥0) (ha₀ : 0 < a₀)
    (htol : 0 < tol) (htolsmall : tol ≤ 1 / 1000)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + tol⁻¹ + 1 < r)
    (hfit : 64 * (r + tol⁻¹) < D) :
    ∃ ε₀ δ₀ : ℝ, 0 < ε₀ ∧ 0 < δ₀ ∧
    ∀ {δ : ℝ}, 0 < δ → ∀ hδ1 : δ < 1, ∀ k : ℕ,
    ∀ (a q₀ : ℝ), 0 < a → 0 < q₀ →
    ∀ phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi →
    ∃ ηstar : ℝ, ∃ mstar : ℕ, ∃ Qmin : ℝ,
      0 < ηstar ∧ ηstar ≤ δ ∧ k ≤ mstar ∧ 0 < Qmin ∧
    ∀ (H : EventData.ObservedHistory.{u}) (s : ℝ) (Qstage : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
      (E : EventData.MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Qstage
        (H.time (Fin.last H.eventCount)) s)
      (hinit : E.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
        H.initialMetric (Fin.last H.eventCount)),
    a ≤ s →
    ∀ (parameters : CutoffParameters) (records : ∀ j : Fin H.eventCount,
      GeometricCutoffRecord H j parameters),
    (∀ y, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
    (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
    (∀ j b, (records j).delta b ≤ δ₀) → parameters.modelAccuracy ≤ ε₀ →
    D + 1 ≤ parameters.modelRadius → ⌈tol⁻¹⌉₊ + 2 ≤ parameters.modelOrder →
    (∀ j : Fin H.eventCount, ∀ y : (H.stage j.castSucc).Carrier,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q₀ < (H.event j).incoming.flow.scalar t y →
        |derivWithin (fun v => (H.event j).incoming.flow.scalar v y) (Iic t) t| ≤
          Ctime * (H.event j).incoming.flow.scalar t y ^ 2) →
    (∀ y, ∀ t ∈ Ioo (H.time (Fin.last H.eventCount)) s, q₀ < E.incoming.flow.scalar t y →
      |derivWithin (fun v => E.incoming.flow.scalar v y) (Iic t) t| ≤ Ctime * E.incoming.flow.scalar t y ^ 2) →
    (∀ j : Fin H.eventCount, Perelman.PhiAlmostNonnegative (H.event j).incoming.flow
      (Ico (H.time j.castSucc) (H.time j.succ)) phi) →
    Perelman.PhiAlmostNonnegative E.incoming.flow (Ico (H.time (Fin.last H.eventCount)) s) phi →
    (∀ (j : Fin H.eventCount) (b : (H.event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
      ((records j).static b).neck.scale / 2 ≤ metricScalarAt ((records j).static b).witness.metric
        (((records j).static b).witness.cap z)) →
    ∀ (center : ∀ j : Fin H.eventCount, (H.event j).RetainedBoundaryIndex →
        (H.event j).incoming.terminalRegularOpen)
      (precision : ∀ j : Fin H.eventCount, (H.event j).RetainedBoundaryIndex → ℝ)
      (order : ∀ j : Fin H.eventCount, (H.event j).RetainedBoundaryIndex → ℕ)
      (d : ∀ (j : Fin H.eventCount) (b : (H.event j).RetainedBoundaryIndex),
        normalizedDatum (H.event j).terminal.metric (center j b) (precision j b) (order j b))
      (w : ∀ (j : Fin H.eventCount) (b : (H.event j).RetainedBoundaryIndex),
        StandardCap.CanonicalStaticInsertionWitness (d j b)
          parameters.fixed.collarLength parameters.fixed.collar_pos parameters.modelRadius
          parameters.modelOrder parameters.modelAccuracy)
      (Jbig : ∀ j : Fin H.eventCount, (H.event j).RetainedBoundaryIndex →
        StaticCap.standardCapWindow parameters.modelRadius → (H.stage j.succ).Carrier),
    (∀ j b, IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Jbig j b)) →
    (∀ j b y (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y), (w j b).windowMetric.inner y v z =
      ((records j).static b).neck.scale * (H.initialMetric j.succ).inner (Jbig j b y)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Jbig j b) y v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Jbig j b) y z)) →
    (∀ j b z, ∃ u : StaticCap.standardCapWindow parameters.modelRadius,
      ‖u.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd ∧
      Jbig j b u = ((records j).static b).inclusion (((records j).static b).witness.cap z)) →
    ∀ (η : ℝ) (m : ℕ) (O : StaticCap.NormalizedNeck E.terminal.metric η m),
    η ≤ ηstar → mstar ≤ m → Qmin ≤ O.scale →
    ∀ (hprec : η ≤ δ) (hord : k ≤ m),
    let N := (O.monoDelta hprec hδ1).lowerOrder hord
    ∃ (first : Fin (H.eventCount + 1)) (hle : first ≤ Fin.last H.eventCount),
      H.time first ≤ s - 2 / N.scale ∧
      ∃ (K : Set E.incoming.terminalRegularOpen)
        (Phi : StaticCap.neckBuffer δ → H.backwardSurvivorIncomingFootprint first
          (Fin.last H.eventCount) hle E.incoming K)
        (hPhi : IsLocalDiffeomorph StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Phi)
        (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          (H.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount) hle E.incoming K))
        (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := StaticCap.NeckCylinderModel) (M := StaticCap.neckBuffer δ)),
        (H.backwardSurvivorIncomingFootprintMap first
          (Fin.last H.eventCount) hle E.incoming K ∘ Phi = N.chart) ∧
        IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (-2) 0 (by norm_num)) ∧ S.metric 0 = N.normalizedMetric ∧
        (∀ t, S.metric t = localPullMetric
          (scaleMetric N.scale N.scale_pos (gflow (s + t / N.scale))) Phi hPhi) ∧
        (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc)
          (hl : j.succ ≤ Fin.last H.eventCount),
          ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
            gflow t = ((H.backwardSurvivorSlabMetric first (Fin.last H.eventCount) hle
              j hf hl t).restrictOpen
              (H.backwardSurvivorIncomingDomain first (Fin.last H.eventCount) hle
                E.incoming)).restrictOpen
                (H.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount) hle E.incoming K)) ∧
        (∀ t ∈ Icc (H.time (Fin.last H.eventCount)) s,
          gflow t = (H.backwardSurvivorIncomingMetric first (Fin.last H.eventCount) hle
            E.incoming E.terminal t).restrictOpen
            (H.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount) hle E.incoming K)) ∧
        (∀ t ∈ Icc (-(3 / 2 : ℝ)) 0,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (StaticCap.neckClosedTest δ) k (S.metric t)
            ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) t).restrictOpen
              (StaticCap.neckBuffer δ)) (StaticCap.roundCylinderMetric.restrictOpen (StaticCap.neckBuffer δ)) < δ) ∧
        (∃ Zextra : (b : ℕ) → Icc (-(5 / 4 : ℝ)) 0 →
          DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := StaticCap.NeckCylinderModel) (M := StaticCap.neckBuffer δ) ∞ 2,
          (∀ b v x, Zextra b v x = iteratedDerivWithin b (fun t =>
            DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (S.metric t) x -
              DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField ((StaticCap.shrinkingCylinderMetric
                ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩).restrictOpen
                  (StaticCap.neckBuffer δ)) x) (Icc (-(5 / 4 : ℝ)) 0) v.1) ∧
          ∃ η : ℝ, η < δ ∧ ∀ r q : ℕ, r + 2 * q ≤ k →
            ∀ v : Icc (-(5 / 4 : ℝ)) 0, ∀ x ∈ StaticCap.neckClosedTest δ,
              let g := (StaticCap.shrinkingCylinderMetric
                ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen (StaticCap.neckBuffer δ)
              Real.sqrt (normSq0S g x (r + 2)
                (cylinderTensorCovDeriv g (Zextra q v) r x)) ≤ η) ∧
        ∃ N' : StaticCap.NormalizedNeck ((H.appendEvent E.incoming.lt E hinit).event
          (Fin.last H.eventCount)).terminal.metric δ k,
          HEq N' N ∧ ∃ B : IncomingBackwardNeck (H.appendEvent E.incoming.lt E hinit)
            (Fin.last H.eventCount) N' (Real.sqrt N.scale⁻¹), B.metric = S.metric := by
  classical
  obtain ⟨ε₀, δ₀, hε₀, hδ₀, hseq⟩ :=
    exists_subsequence_selected_neck_append_backward_flow D r tol a₀ Ctime ha₀ htol htolsmall hr hfit
  refine ⟨ε₀, δ₀, hε₀, hδ₀, ?_⟩
  intro δ hδ hδ1 k a q0 ha hq0 phi hphi
  by_contra hnot
  push Not at hnot
  have hfail (n : ℕ) := hnot (min (δ / 2) (1 / ((n : ℝ) + 1))) (k + n) ((n : ℝ) + 1)
    (lt_min (half_pos hδ) (by positivity))
    ((min_le_left _ _).trans (half_le_self hδ.le)) (Nat.le_add_right k n) (by positivity)
  choose H s Qstage E hinit hsa parameters records hfixed hlower hdelta haccuracy hmargin horder
    hderiv hfinal hpinch hpinchFinal hcap center precision order d w Jbig hJbig hzero hmark
    η m O hη hm hscale hprec hord hbad using hfail
  have hηlim : Tendsto η atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (O n).delta_pos.le)
      (fun n => (hη n).trans (min_le_right _ _))
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hmlim : Tendsto m atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_add_atTop_nat k)
    intro n
    have hn := hm n
    omega
  have hscaleLim : Tendsto (fun n => (O n).scale) atTop atTop :=
    tendsto_atTop_mono hscale
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  obtain ⟨ind, hind, hprecision, horder', hsuccess⟩ :=
    hseq H s Qstage E hinit η m O hηlim hmlim hscaleLim ha hsa parameters records
      hfixed hlower (Eventually.of_forall fun i j _ => hdelta i j)
      (Eventually.of_forall haccuracy) hmargin horder q0 hq0
      (fun i j _ => hderiv i j) hfinal hphi (fun i j _ => hpinch i j) hpinchFinal
      (fun i j _ => hcap i j)
      (fun i j _ => center i j) (fun i j _ => precision i j) (fun i j _ => order i j)
      (fun i j _ => d i j) (fun i j _ => w i j) (fun i j _ => Jbig i j)
      (fun i j _ => hJbig i j) (fun i j _ => hzero i j) (fun i j _ => hmark i j)
      hδ hδ1 k
  obtain ⟨n, hn⟩ := hsuccess.exists
  exact hbad (ind n) hn

theorem exists_uniform_selected_neck_append_backward_flow
    (D r tol a₀ : ℝ) (Ctime : ℝ≥0) (ha₀ : 0 < a₀)
    (htol : 0 < tol) (htolsmall : tol ≤ 1 / 1000)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + tol⁻¹ + 1 < r)
    (hfit : 64 * (r + tol⁻¹) < D) :
    ∃ ε₀ δ₀ : ℝ, 0 < ε₀ ∧ 0 < δ₀ ∧
    ∀ {δ : ℝ}, 0 < δ → ∀ hδ1 : δ < 1, ∀ k : ℕ,
    ∀ (a q₀ : ℝ), 0 < a → 0 < q₀ →
    ∀ phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi →
    ∃ (ηstar : ℝ) (mstar : ℕ) (Qmin : ℝ)
      (hηδ : ηstar ≤ δ) (hkm : k ≤ mstar),
      0 < ηstar ∧ 0 < Qmin ∧
    ∀ (H : EventData.ObservedHistory.{u}) (s : ℝ) (Qstage : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
      (E : EventData.MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Qstage
        (H.time (Fin.last H.eventCount)) s)
      (hinit : E.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
        H.initialMetric (Fin.last H.eventCount)),
    a ≤ s →
    ∀ (parameters : CutoffParameters) (records : ∀ j : Fin H.eventCount,
      GeometricCutoffRecord H j parameters),
    (∀ y, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
    (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
    (∀ j b, (records j).delta b ≤ δ₀) → parameters.modelAccuracy ≤ ε₀ →
    D + 1 ≤ parameters.modelRadius → ⌈tol⁻¹⌉₊ + 2 ≤ parameters.modelOrder →
    (∀ j : Fin H.eventCount, ∀ y : (H.stage j.castSucc).Carrier,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q₀ < (H.event j).incoming.flow.scalar t y →
        |derivWithin (fun v => (H.event j).incoming.flow.scalar v y) (Iic t) t| ≤
          Ctime * (H.event j).incoming.flow.scalar t y ^ 2) →
    (∀ y, ∀ t ∈ Ioo (H.time (Fin.last H.eventCount)) s, q₀ < E.incoming.flow.scalar t y →
      |derivWithin (fun v => E.incoming.flow.scalar v y) (Iic t) t| ≤ Ctime * E.incoming.flow.scalar t y ^ 2) →
    (∀ j : Fin H.eventCount, Perelman.PhiAlmostNonnegative (H.event j).incoming.flow
      (Ico (H.time j.castSucc) (H.time j.succ)) phi) →
    Perelman.PhiAlmostNonnegative E.incoming.flow (Ico (H.time (Fin.last H.eventCount)) s) phi →
    (∀ (j : Fin H.eventCount) (b : (H.event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
      ((records j).static b).neck.scale / 2 ≤ metricScalarAt ((records j).static b).witness.metric
        (((records j).static b).witness.cap z)) →
    ∀ (center : ∀ j : Fin H.eventCount, (H.event j).RetainedBoundaryIndex →
        (H.event j).incoming.terminalRegularOpen)
      (precision : ∀ j : Fin H.eventCount, (H.event j).RetainedBoundaryIndex → ℝ)
      (order : ∀ j : Fin H.eventCount, (H.event j).RetainedBoundaryIndex → ℕ)
      (d : ∀ (j : Fin H.eventCount) (b : (H.event j).RetainedBoundaryIndex),
        normalizedDatum (H.event j).terminal.metric (center j b) (precision j b) (order j b))
      (w : ∀ (j : Fin H.eventCount) (b : (H.event j).RetainedBoundaryIndex),
        StandardCap.CanonicalStaticInsertionWitness (d j b)
          parameters.fixed.collarLength parameters.fixed.collar_pos parameters.modelRadius
          parameters.modelOrder parameters.modelAccuracy)
      (Jbig : ∀ j : Fin H.eventCount, (H.event j).RetainedBoundaryIndex →
        StaticCap.standardCapWindow parameters.modelRadius → (H.stage j.succ).Carrier),
    (∀ j b, IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Jbig j b)) →
    (∀ j b y (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y), (w j b).windowMetric.inner y v z =
      ((records j).static b).neck.scale * (H.initialMetric j.succ).inner (Jbig j b y)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Jbig j b) y v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Jbig j b) y z)) →
    (∀ j b z, ∃ u : StaticCap.standardCapWindow parameters.modelRadius,
      ‖u.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd ∧
      Jbig j b u = ((records j).static b).inclusion (((records j).static b).witness.cap z)) →
    ∀ (η : ℝ) (m : ℕ) (O : StaticCap.NormalizedNeck E.terminal.metric η m),
    ∀ (hη : η ≤ ηstar) (hm : mstar ≤ m), Qmin ≤ O.scale →
    let N := (O.monoDelta (hη.trans hηδ) hδ1).lowerOrder (hkm.trans hm)
    ∃ (first : Fin (H.eventCount + 1)) (hle : first ≤ Fin.last H.eventCount),
      H.time first ≤ s - 2 / N.scale ∧
      ∃ (K : Set E.incoming.terminalRegularOpen)
        (Phi : StaticCap.neckBuffer δ → H.backwardSurvivorIncomingFootprint first
          (Fin.last H.eventCount) hle E.incoming K)
        (hPhi : IsLocalDiffeomorph StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Phi)
        (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          (H.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount) hle E.incoming K))
        (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := StaticCap.NeckCylinderModel) (M := StaticCap.neckBuffer δ)),
        (H.backwardSurvivorIncomingFootprintMap first
          (Fin.last H.eventCount) hle E.incoming K ∘ Phi = N.chart) ∧
        IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (-2) 0 (by norm_num)) ∧ S.metric 0 = N.normalizedMetric ∧
        (∀ t, S.metric t = localPullMetric
          (scaleMetric N.scale N.scale_pos (gflow (s + t / N.scale))) Phi hPhi) ∧
        (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc)
          (hl : j.succ ≤ Fin.last H.eventCount),
          ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
            gflow t = ((H.backwardSurvivorSlabMetric first (Fin.last H.eventCount) hle
              j hf hl t).restrictOpen
              (H.backwardSurvivorIncomingDomain first (Fin.last H.eventCount) hle
                E.incoming)).restrictOpen
                (H.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount) hle E.incoming K)) ∧
        (∀ t ∈ Icc (H.time (Fin.last H.eventCount)) s,
          gflow t = (H.backwardSurvivorIncomingMetric first (Fin.last H.eventCount) hle
            E.incoming E.terminal t).restrictOpen
            (H.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount) hle E.incoming K)) ∧
        (∀ t ∈ Icc (-(3 / 2 : ℝ)) 0,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (StaticCap.neckClosedTest δ) k (S.metric t)
            ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) t).restrictOpen
              (StaticCap.neckBuffer δ)) (StaticCap.roundCylinderMetric.restrictOpen (StaticCap.neckBuffer δ)) < δ) ∧
        (∃ Zextra : (b : ℕ) → Icc (-(5 / 4 : ℝ)) 0 →
          DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := StaticCap.NeckCylinderModel) (M := StaticCap.neckBuffer δ) ∞ 2,
          (∀ b v x, Zextra b v x = iteratedDerivWithin b (fun t =>
            DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (S.metric t) x -
              DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField ((StaticCap.shrinkingCylinderMetric
                ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩).restrictOpen
                  (StaticCap.neckBuffer δ)) x) (Icc (-(5 / 4 : ℝ)) 0) v.1) ∧
          ∃ η : ℝ, η < δ ∧ ∀ r q : ℕ, r + 2 * q ≤ k →
            ∀ v : Icc (-(5 / 4 : ℝ)) 0, ∀ x ∈ StaticCap.neckClosedTest δ,
              let g := (StaticCap.shrinkingCylinderMetric
                ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen (StaticCap.neckBuffer δ)
              Real.sqrt (normSq0S g x (r + 2)
                (cylinderTensorCovDeriv g (Zextra q v) r x)) ≤ η) ∧
        ∃ N' : StaticCap.NormalizedNeck ((H.appendEvent E.incoming.lt E hinit).event
          (Fin.last H.eventCount)).terminal.metric δ k,
          HEq N' N ∧ ∃ B : IncomingBackwardNeck (H.appendEvent E.incoming.lt E hinit)
            (Fin.last H.eventCount) N' (Real.sqrt N.scale⁻¹), B.metric = S.metric := by
  obtain ⟨ε₀, δ₀, hε₀, hδ₀, hthreshold⟩ :=
    exists_selected_neck_append_backward_flow_threshold D r tol a₀ Ctime ha₀ htol htolsmall hr hfit
  refine ⟨ε₀, δ₀, hε₀, hδ₀, ?_⟩
  intro δ hδ hδ1 k a q0 ha hq0 phi hphi
  obtain ⟨ηstar, mstar, Qmin, hηstar, hηδ, hkm, hQmin, hmain⟩ :=
    hthreshold hδ hδ1 k a q0 ha hq0 phi hphi
  refine ⟨ηstar, mstar, Qmin, hηδ, hkm, hηstar, hQmin, ?_⟩
  intro H s Qstage E hinit hsa parameters records hfixed hlower hdelta haccuracy hmargin horder
    hderiv hfinal hpinch hpinchFinal hcap center precision order d w Jbig hJbig hzero hmark
    η m O hη hm hscale
  exact hmain H s Qstage E hinit hsa parameters records hfixed hlower hdelta haccuracy hmargin horder
    hderiv hfinal hpinch hpinchFinal hcap center precision order d w Jbig hJbig hzero hmark
    η m O hη hm hscale (hη.trans hηδ) (hkm.trans hm)

theorem exists_uniform_selected_neck_append_backward_flow_of_initialIdentification
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (D Dbig r tol : ℝ) (Ctime : ℝ≥0)
    (hmargin : D + 1 ≤ Dbig) (htol : 0 < tol) (htolsmall : tol ≤ 1 / 1000)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + tol⁻¹ + 1 < r)
    (hfit : 64 * (r + tol⁻¹) < D) :
    ∃ ε₀ δ₀ : ℝ, 0 < ε₀ ∧ 0 < δ₀ ∧
    ∀ {δ : ℝ}, 0 < δ → ∀ hδ1 : δ < 1, ∀ k : ℕ,
    ∀ q₀ : ℝ, 0 < q₀ →
    ∃ (ηstar : ℝ) (mstar : ℕ) (Qmin : ℝ)
      (hηδ : ηstar ≤ δ) (hkm : k ≤ mstar),
      0 < ηstar ∧ 0 < Qmin ∧
    ∀ (p₀ : CutoffParameters), p₀.modelRadius = Dbig →
      ⌈tol⁻¹⌉₊ + 2 ≤ p₀.modelOrder → p₀.modelAccuracy ≤ ε₀ →
    ∀ (H : RetainedCoreHistory.{u}), InitialIdentification P g H.toHistory →
    ∀ ρ : ℝ, H.hasCanonicalCutoffRecords p₀ δ₀ ρ →
    ∀ (s : ℝ) (Qstage : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
      (E : EventData.MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Qstage
        (H.time (Fin.last H.eventCount)) s)
      (hinit : E.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
        H.initialMetric (Fin.last H.eventCount)),
    E.incoming.SingularEndpoint →
    (∀ j : Fin H.eventCount, ∀ y : (H.stage j.castSucc).Carrier,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q₀ < (H.toHistory.event j).incoming.flow.scalar t y →
        |derivWithin (fun v => (H.toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
          Ctime * (H.toHistory.event j).incoming.flow.scalar t y ^ 2) →
    (∀ y, ∀ t ∈ Ioo (H.time (Fin.last H.eventCount)) s, q₀ < E.incoming.flow.scalar t y →
      |derivWithin (fun v => E.incoming.flow.scalar v y) (Iic t) t| ≤ Ctime * E.incoming.flow.scalar t y ^ 2) →
    ∀ (η : ℝ) (m : ℕ) (O : StaticCap.NormalizedNeck E.terminal.metric η m),
    ∀ (hη : η ≤ ηstar) (hm : mstar ≤ m), Qmin ≤ O.scale →
    let N := (O.monoDelta (hη.trans hηδ) hδ1).lowerOrder (hkm.trans hm)
    ∃ (first : Fin (H.eventCount + 1)) (hle : first ≤ Fin.last H.eventCount),
      H.time first ≤ s - 2 / N.scale ∧
      ∃ (K : Set E.incoming.terminalRegularOpen)
        (Phi : StaticCap.neckBuffer δ → H.toHistory.backwardSurvivorIncomingFootprint first
          (Fin.last H.eventCount) hle E.incoming K)
        (hPhi : IsLocalDiffeomorph StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Phi)
        (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount) hle E.incoming K))
        (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := StaticCap.NeckCylinderModel) (M := StaticCap.neckBuffer δ)),
        (H.toHistory.backwardSurvivorIncomingFootprintMap first
          (Fin.last H.eventCount) hle E.incoming K ∘ Phi = N.chart) ∧
        IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (-2) 0 (by norm_num)) ∧ S.metric 0 = N.normalizedMetric ∧
        (∀ t, S.metric t = localPullMetric
          (scaleMetric N.scale N.scale_pos (gflow (s + t / N.scale))) Phi hPhi) ∧
        (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc)
          (hl : j.succ ≤ Fin.last H.eventCount),
          ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
            gflow t = ((H.toHistory.backwardSurvivorSlabMetric first (Fin.last H.eventCount) hle
              j hf hl t).restrictOpen
              (H.toHistory.backwardSurvivorIncomingDomain first (Fin.last H.eventCount) hle
                E.incoming)).restrictOpen
                (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount) hle E.incoming K)) ∧
        (∀ t ∈ Icc (H.time (Fin.last H.eventCount)) s,
          gflow t = (H.toHistory.backwardSurvivorIncomingMetric first (Fin.last H.eventCount) hle
            E.incoming E.terminal t).restrictOpen
            (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount) hle E.incoming K)) ∧
        (∀ t ∈ Icc (-(3 / 2 : ℝ)) 0,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (StaticCap.neckClosedTest δ) k (S.metric t)
            ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) t).restrictOpen
              (StaticCap.neckBuffer δ)) (StaticCap.roundCylinderMetric.restrictOpen (StaticCap.neckBuffer δ)) < δ) ∧
        (∃ Zextra : (b : ℕ) → Icc (-(5 / 4 : ℝ)) 0 →
          DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := StaticCap.NeckCylinderModel) (M := StaticCap.neckBuffer δ) ∞ 2,
          (∀ b v x, Zextra b v x = iteratedDerivWithin b (fun t =>
            DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (S.metric t) x -
              DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField ((StaticCap.shrinkingCylinderMetric
                ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩).restrictOpen
                  (StaticCap.neckBuffer δ)) x) (Icc (-(5 / 4 : ℝ)) 0) v.1) ∧
          ∃ η : ℝ, η < δ ∧ ∀ r q : ℕ, r + 2 * q ≤ k →
            ∀ v : Icc (-(5 / 4 : ℝ)) 0, ∀ x ∈ StaticCap.neckClosedTest δ,
              let g := (StaticCap.shrinkingCylinderMetric
                ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen (StaticCap.neckBuffer δ)
              Real.sqrt (normSq0S g x (r + 2)
                (cylinderTensorCovDeriv g (Zextra q v) r x)) ≤ η) ∧
        ∃ N' : StaticCap.NormalizedNeck ((H.toHistory.appendEvent E.incoming.lt E hinit).event
          (Fin.last H.eventCount)).terminal.metric δ k,
          HEq N' N ∧ ∃ B : IncomingBackwardNeck (H.toHistory.appendEvent E.incoming.lt E hinit)
            (Fin.last H.eventCount) N' (Real.sqrt N.scale⁻¹), B.metric = S.metric := by
  classical
  obtain ⟨a₀, ha₀, hinitial⟩ := exists_pos_fixedHamiltonIveyRegion_for_identified_histories P g
  obtain ⟨Phi, hPhi, hpinch⟩ := Surgery.Topology.exists_admissiblePinchingFunction_for_identified_incomingSlabs P g
  obtain ⟨a, ha, htime⟩ := exists_pos_le_singular_incoming_time_of_initialIdentification P g
  obtain ⟨εback, δ₀, hεback, hδ₀, hback⟩ := exists_uniform_selected_neck_append_backward_flow
    D r tol a₀ Ctime ha₀ htol htolsmall hr hfit
  have hDbig : DifferentialGeometry.Geometry.Neck.transitionEnd < Dbig := by
    have := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
    have := inv_pos.mpr htol
    linarith
  obtain ⟨εscalar, hεscalar, hscalar⟩ := exists_presented_cap_scalar_lower_bound_of_canonical_window Dbig hDbig
  refine ⟨min εback εscalar, δ₀, lt_min hεback hεscalar, hδ₀, ?_⟩
  intro δ hδ hδ1 k q₀ hq₀
  obtain ⟨ηstar,mstar,Qmin,hηδ,hkm,hηstar,hQmin,hmain⟩ := hback hδ hδ1 k a q₀ ha hq₀ Phi hPhi
  refine ⟨ηstar,mstar,Qmin,hηδ,hkm,hηstar,hQmin,?_⟩
  intro p₀ hpD hpm hpε H A ρ hInv s Qstage E hinit hsing hderiv hfinal η m O hη hm hscale
  obtain ⟨p,_,hmodel,horder,haccuracy,_,records,hcanonical,hδold,_⟩ := hInv
  have hstart := hinitial H.toHistory A
  have hs := htime H.toHistory A (fun j => (records j).singular) (Fin.last H.eventCount) s E.incoming hinit hsing
  have hcap : ∀ (j : Fin H.eventCount) (b : (H.toHistory.event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
      ((records j).static b).neck.scale / 2 ≤
        metricScalarAt ((records j).static b).witness.metric (((records j).static b).witness.cap z) := by
    intro j b z
    have hh := hscalar (H.toHistory.event j) (fixed := p.fixed) (m := p.modelOrder) (ε := p.modelAccuracy)
    rw [← hpD, ← hmodel] at hh
    exact hh (haccuracy.trans_le (hpε.trans (min_le_right _ _))) (by omega) ((records j).static b)
      (hcanonical j b) z
  choose center precision order datum w hdatum hmetric hmark using hcanonical
  have hzero (j : Fin H.eventCount) (b : (H.toHistory.event j).RetainedBoundaryIndex)
      (y : StaticCap.standardCapWindow p.modelRadius) (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y) :
      (w j b).windowMetric.inner y v z = ((records j).static b).neck.scale *
        (H.initialMetric j.succ).inner (((records j).static b).window y)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((records j).static b).window y v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((records j).static b).window y z) := by
    have he : (H.toHistory.event j).outputMetric = H.initialMetric j.succ := H.event_output j
    have hh := hmetric j b y v z
    rw [he] at hh
    exact hh
  exact hmain H.toHistory s Qstage E hinit hs p records hstart.1 hstart.2
    (fun j b => ((records j).delta_le b).trans (hδold j))
    (haccuracy.trans_le (hpε.trans (min_le_left _ _)))
    (by rw [hmodel,hpD]; exact hmargin) (by omega) hderiv hfinal
    (fun j => hpinch H.toHistory A p records j.castSucc (H.time j.succ)
      (H.toHistory.event j).incoming (H.toHistory.event_initial j))
    (hpinch H.toHistory A p records (Fin.last H.eventCount) s E.incoming hinit)
    hcap center precision order datum w (fun j b => ((records j).static b).window)
    (fun j b => ((records j).static b).window_smooth) hzero hmark η m O hη hm hscale

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

end ProspectiveNeckBackwardFlowSource

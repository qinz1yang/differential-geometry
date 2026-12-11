module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Dist.Curvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CrossingLeftWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StageDistanceLeftWindow

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace

universe u

variable {H : EventData.ObservedHistory.{u}} {a t : Icc (0 : ℝ) H.horizon} {hat : a ≤ t}
  {p q : (H.stageAt t).Carrier}

def pairEDist
    (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) p)
    (B : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) q)
    (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t) : ℝ≥0∞ :=
  riemannianEDistOf (H.stageMetric (H.activeStage v) v)
    (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
    (B.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))

private theorem pairEDist_eq_stage
    (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) p)
    (B : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) q)
    (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t)
    (j : Fin (H.eventCount + 1)) (hf : H.activeStage a ≤ j) (hl : j ≤ H.activeStage t)
    (hact : H.activeStage v = j) :
    A.pairEDist (hat := hat) B v hav hvt =
      riemannianEDistOf (H.stageMetric j v) (A.point j hf hl) (B.point j hf hl) := by
  subst j
  rfl

theorem exists_left_pair_distance_window
    (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) p)
    (B : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) q)
    {params : CutoffParameters}
    (records : ∀ e : Fin H.eventCount, GeometricCutoffRecord H e params)
    (hOld : ∀ e : Fin H.eventCount,
      (H.event e).old = (H.event e).transition.trace.retainedCore)
    (hcan : ∀ e b, ((records e).static b).hasCanonicalWindow)
    (hacc : params.modelAccuracy ≤ 1 / 2)
    (hD : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < params.modelRadius)
    (v : Icc (0 : ℝ) H.horizon) (hav : a < v) (hvt : v ≤ t)
    (hprot : ∀ (e : Fin H.eventCount) (hf : H.activeStage a ≤ e.castSucc)
      (hl : e.succ ≤ H.activeStage t), H.time e.succ = (v : ℝ) → ∀ b,
      A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∉
          ((records e).static b).window ''
            {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius |
              ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10} ∧
        B.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∉
          ((records e).static b).window ''
            {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius |
              ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    {X : ℝ≥0∞}
    (hpost : A.pairEDist (hat := hat) B v hav.le hvt < X) :
    ∃ d ∈ Ico (a : ℝ) (v : ℝ),
      ∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ t),
        d < (w : ℝ) → w < v → A.pairEDist (hat := hat) B w haw hwt < X := by
  by_cases hage : H.time (H.activeStage v) < (v : ℝ)
  · obtain ⟨d, hd, hnear⟩ := H.exists_stage_left_window v hage
      (A.point (H.activeStage v) (H.activeStage_mono hav.le) (H.activeStage_mono hvt))
      (B.point (H.activeStage v) (H.activeStage_mono hav.le) (H.activeStage_mono hvt)) hpost
    refine ⟨max (a : ℝ) d, ⟨le_max_left _ _, max_lt hav hd.2⟩, ?_⟩
    intro w haw hwt hdw hwv
    have hdw' : d < (w : ℝ) := (le_max_right _ _).trans_lt hdw
    have hact : H.activeStage w = H.activeStage v :=
      H.activeStage_eq_of_time_le w v (hd.1.trans hdw'.le) hwv.le
    rw [pairEDist_eq_stage (hat := hat) A B w haw hwt _ _ _ hact]
    exact hnear w ⟨hdw', hwv⟩
  · have hbirth : H.time (H.activeStage v) = (v : ℝ) :=
      le_antisymm (H.activeStage_time_le v) (le_of_not_gt hage)
    have hnzero : H.activeStage v ≠ 0 := by
      intro hz
      have hvzero : (v : ℝ) = 0 := by simpa only [hz, H.time_zero] using hbirth.symm
      have hav' : (a : ℝ) < v := hav
      linarith [a.2.1]
    obtain ⟨e, he⟩ := Fin.exists_succ_eq_of_ne_zero hnzero
    have htime : H.time e.succ = (v : ℝ) := by rw [he]; exact hbirth
    have hf : H.activeStage a ≤ e.castSucc :=
      Fin.le_castSucc_iff.mpr (H.time_strictMono.lt_iff_lt.mp
        (((H.activeStage_time_le a).trans_lt hav).trans_eq htime.symm))
    have hl : e.succ ≤ H.activeStage t := he.le.trans (H.activeStage_mono hvt)
    have hpost' : riemannianEDistOf (H.stageMetric e.succ (H.time e.succ))
        (A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl)
        (B.point e.succ (hf.trans e.castSucc_lt_succ.le) hl) < X := by
      rw [htime]
      rwa [pairEDist_eq_stage (hat := hat) A B v hav.le hvt e.succ _ _ he.symm] at hpost
    obtain ⟨d, hd, hnear⟩ := H.exists_left_window_of_protected_crossing e
      (records e).static (hOld e) (hcan e) hacc hD (A.crossing e hf hl) (B.crossing e hf hl)
      (fun b => (hprot e hf hl htime b).1) (fun b => (hprot e hf hl htime b).2) hpost'
    have hdv : d < (v : ℝ) := hd.2.trans_eq htime
    refine ⟨max (a : ℝ) d, ⟨le_max_left _ _, max_lt hav hdv⟩, ?_⟩
    intro w haw hwt hdw hwv
    have hdw' : d < (w : ℝ) := (le_max_right _ _).trans_lt hdw
    have hwτ : (w : ℝ) < H.time e.succ := (show (w : ℝ) < v from hwv).trans_eq htime.symm
    have hact : H.activeStage w = e.castSucc :=
      H.activeStage_eq_castSucc e w (hd.1.trans hdw'.le) hwτ
    rw [pairEDist_eq_stage (hat := hat) A B w haw hwt _ _ _ hact]
    exact hnear w ⟨hdw', hwτ⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace

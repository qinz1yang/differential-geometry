module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.AbsoluteContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.AttainedPhysicalSupportPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.C1Attainment
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.DistinctPoleWeightedTemporalSupportPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.SmoothCollarSupportPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CapWindowActionRecentNodePort
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.DistinctPoleWeightedTemporalSupportPort
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open Set
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

universe u

variable (H : ObservedHistory.{u})

theorem zero_mem_regularizedActionValues_self
    (j : Fin (H.eventCount + 1)) (B : ℝ) (p : (H.stage j).Carrier) :
    (0 : WithTop ℝ) ∈ H.regularizedActionValues j j le_rfl (H.time j) B 0 0 p p := by
  have hupper : H.time j - (0 : ℝ) ^ 2 ∈ Icc (H.time j) (H.stageEndTime j) := by
    simpa only [zero_pow two_ne_zero, sub_zero] using
      (show H.time j ∈ Icc (H.time j) (H.stageEndTime j) from
        ⟨le_rfl, H.time_le_stageEndTime j⟩)
  have hpast : H.time j - (0 : ℝ) ^ 2 ∈ H.stageDomain j := by
    simpa only [zero_pow two_ne_zero, sub_zero] using H.time_mem_stageDomain j
  have hconstant : (0 : ℝ) ∈ H.regularizedC1ActionValues j j le_rfl
      (H.time j) 0 0 p p := by
    apply (H.mem_regularizedC1ActionValues_self j p p).2
    refine ⟨le_rfl, le_rfl, hupper, hpast, (fun _ => p), contMDiff_const,
      IntervalIntegrable.refl, rfl, rfl, ?_⟩
    simp only [stageRegularizedAction, intervalIntegral.integral_same]
  have hfloor : ∀ k : H.StageInterval j j,
      ∀ r ∈ Ioo (H.regularizedStageStart (H.time j) 0 k.val)
          (H.regularizedStageEnd (H.time j) 0 k.val),
      ∀ x : (H.stage k.val).Carrier,
        -B ≤ metricScalarAt (H.stageMetric k.val (H.time j - r ^ 2)) x := by
    intro k r hr x
    have hbounds := H.regularizedStage_bounds (first := j) (last := j)
      (T := H.time j) (u := 0) (v := 0) le_rfl le_rfl hupper hpast k
    exact (not_lt_of_ge (hbounds.2.2.trans hbounds.1) (hr.1.trans hr.2)).elim
  exact H.coe_mem_regularizedActionValues_of_mem_regularizedC1ActionValues
    j j le_rfl hfloor p p hconstant

theorem regularizedActionValues_subset_of_zero_pole
    (first : Fin (H.eventCount + 1)) (i : Fin H.eventCount)
    (hf : first ≤ i.castSucc) (B w : ℝ)
    (z : (H.event i).old) (y : (H.stage first).Carrier) :
    H.regularizedActionValues first i.castSucc hf (H.time i.succ) B 0 w z.val.val y ⊆
      H.regularizedActionValues first i.succ (hf.trans i.castSucc_le_succ)
        (H.time i.succ) B 0 w ((H.event i).oldOutput z) y := by
  intro A hA
  have hw : 0 ≤ w := hA.2.1
  have hpast : H.time i.succ - w ^ 2 ∈ H.stageDomain first := hA.2.2.2.1
  have hupper : H.time i.succ - (0 : ℝ) ^ 2 ∈
      Icc (H.time i.succ) (H.stageEndTime i.succ) := by
    simpa only [zero_pow two_ne_zero, sub_zero] using
      (show H.time i.succ ∈ Icc (H.time i.succ) (H.stageEndTime i.succ) from
        ⟨le_rfl, H.time_le_stageEndTime i.succ⟩)
  apply (H.mem_regularizedActionValues_split_at_event (hf.trans i.castSucc_le_succ)
    i hf le_rfl le_rfl hw hupper hpast ((H.event i).oldOutput z) y).2
  refine ⟨z, A, 0, ?_, ?_, add_zero A⟩
  · simpa only [sub_self, Real.sqrt_zero] using hA
  · simpa only [sub_self, Real.sqrt_zero] using
      H.zero_mem_regularizedActionValues_self i.succ B ((H.event i).oldOutput z)

theorem regularizedCost_le_of_zero_pole
    (first : Fin (H.eventCount + 1)) (i : Fin H.eventCount)
    (hf : first ≤ i.castSucc) (B w : ℝ)
    (z : (H.event i).old) (y : (H.stage first).Carrier) :
    H.regularizedCost first i.succ (hf.trans i.castSucc_le_succ)
      (H.time i.succ) B 0 w ((H.event i).oldOutput z) y ≤
    H.regularizedCost first i.castSucc hf
      (H.time i.succ) B 0 w z.val.val y := by
  change _ ≤ sInf (H.regularizedActionValues first i.castSucc hf
    (H.time i.succ) B 0 w z.val.val y)
  apply (WithTop.isGLB_sInf' (H.regularizedActionValues_bddBelow first i.castSucc hf
    (H.time i.succ) B 0 w z.val.val y)).2
  intro A hA
  exact H.regularizedCost_le_of_competitor first i.succ (hf.trans i.castSucc_le_succ)
    (H.time i.succ) B 0 w ((H.event i).oldOutput z) y
    (H.regularizedActionValues_subset_of_zero_pole first i hf B w z y hA)

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end

end

section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open Set Filter _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.RicciFlow.Perelman
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators Interval

universe u uP

theorem regularizedCost_attained_of_zero_pole_restriction
    (H : ObservedHistory.{u})
    (first : Fin (H.eventCount + 1)) (i : Fin H.eventCount)
    (hf : first ≤ i.castSucc) {B v : ℝ} (hv : 0 ≤ v)
    (hpast : H.time i.succ - v ^ 2 ∈ H.stageDomain first)
    (gamma : (j : H.StageInterval first i.succ) → ℝ → (H.stage j.val).Carrier)
    (hAC : ∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma j)
      (H.regularizedStageStart (H.time i.succ) 0 j.val)
      (H.regularizedStageEnd (H.time i.succ) v j.val))
    (hInt : ∀ j, IntervalIntegrable
      (H.stageRegularizedLagrangian j.val (H.time i.succ) (gamma j)) volume
      (H.regularizedStageStart (H.time i.succ) 0 j.val)
      (H.regularizedStageEnd (H.time i.succ) v j.val))
    (hNodes : ∀ (k : Fin H.eventCount)
      (hkf : first ≤ k.castSucc) (hkl : k.succ ≤ i.succ),
      ∃ z : (H.event k).old,
        z.val.val = gamma ⟨k.castSucc, hkf, k.castSucc_le_succ.trans hkl⟩
          (Real.sqrt (H.time i.succ - H.time k.succ)) ∧
        (H.event k).oldOutput z = gamma ⟨k.succ, hkf.trans k.castSucc_le_succ, hkl⟩
          (Real.sqrt (H.time i.succ - H.time k.succ)))
    (hscalar : ∀ j t, t ∈ H.stageDomain j →
      ∀ x : (H.stage j).Carrier, -B ≤ metricScalarAt (H.stageMetric j t) x)
    (hattain : H.regularizedExtendedAction first i.succ (H.time i.succ) B 0 v gamma =
      H.regularizedCost first i.succ (hf.trans i.castSucc_le_succ)
        (H.time i.succ) B 0 v
        (gamma ⟨i.succ, hf.trans i.castSucc_le_succ, le_rfl⟩ 0)
        (gamma ⟨first, le_rfl, hf.trans i.castSucc_le_succ⟩ v))
    (z : (H.event i).old)
    (hzOld : z.val.val = gamma ⟨i.castSucc, hf, i.castSucc_le_succ⟩ 0)
    (hzNew : (H.event i).oldOutput z =
      gamma ⟨i.succ, hf.trans i.castSucc_le_succ, le_rfl⟩ 0) :
    let gammaOld : (j : H.StageInterval first i.castSucc) → ℝ → (H.stage j.val).Carrier :=
      fun j => gamma ⟨j.val, j.property.1, j.property.2.trans i.castSucc_le_succ⟩
    (∑ j : H.StageInterval first i.succ,
      H.stageRegularizedAction j.val (H.time i.succ) (gamma j)
        (H.regularizedStageStart (H.time i.succ) 0 j.val)
        (H.regularizedStageEnd (H.time i.succ) v j.val)) =
      (∑ j : H.StageInterval first i.castSucc,
        H.stageRegularizedAction j.val (H.time i.succ) (gammaOld j)
          (H.regularizedStageStart (H.time i.succ) 0 j.val)
          (H.regularizedStageEnd (H.time i.succ) v j.val)) ∧
    H.regularizedExtendedAction first i.succ (H.time i.succ) B 0 v gamma =
      H.regularizedExtendedAction first i.castSucc (H.time i.succ) B 0 v gammaOld ∧
    H.regularizedExtendedAction first i.castSucc (H.time i.succ) B 0 v gammaOld =
      H.regularizedCost first i.castSucc hf (H.time i.succ) B 0 v
        (gammaOld ⟨i.castSucc, hf, le_rfl⟩ 0)
        (gammaOld ⟨first, le_rfl, hf⟩ v) := by
  classical
  intro gammaOld
  have hOldAC (j : H.StageInterval first i.castSucc) :
      Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gammaOld j)
        (H.regularizedStageStart (H.time i.succ) 0 j.val)
        (H.regularizedStageEnd (H.time i.succ) v j.val) :=
    hAC ⟨j.val, j.property.1, j.property.2.trans i.castSucc_le_succ⟩
  have hOldInt (j : H.StageInterval first i.castSucc) :
      IntervalIntegrable (H.stageRegularizedLagrangian j.val (H.time i.succ) (gammaOld j))
        volume (H.regularizedStageStart (H.time i.succ) 0 j.val)
          (H.regularizedStageEnd (H.time i.succ) v j.val) :=
    hInt ⟨j.val, j.property.1, j.property.2.trans i.castSucc_le_succ⟩
  have hOldNodes : ∀ (k : Fin H.eventCount)
      (hkf : first ≤ k.castSucc) (hkl : k.succ ≤ i.castSucc),
      ∃ z : (H.event k).old,
        z.val.val = gammaOld ⟨k.castSucc, hkf, k.castSucc_le_succ.trans hkl⟩
          (Real.sqrt (H.time i.succ - H.time k.succ)) ∧
        (H.event k).oldOutput z = gammaOld ⟨k.succ, hkf.trans k.castSucc_le_succ, hkl⟩
          (Real.sqrt (H.time i.succ - H.time k.succ)) :=
    fun k hkf hkl => hNodes k hkf (hkl.trans i.castSucc_le_succ)
  obtain ⟨beta, _, _, hbetaOld, hbetaLast, _, hsum⟩ :=
    H.extend_stage_family_by_zero_pole_stage first i hf v gamma gammaOld
      hOldAC hOldInt hOldNodes rfl ⟨z, hzOld, hzNew⟩
  have hbetaEq (j : H.StageInterval first i.succ) : beta j = gamma j := by
    by_cases hj : j.val ≤ i.castSucc
    · exact hbetaOld ⟨j.val, j.property.1, hj⟩
    · have heq : j = ⟨i.succ, hf.trans i.castSucc_le_succ, le_rfl⟩ := by
        apply Subtype.ext
        apply Fin.ext
        have hh := j.property.2
        change j.val.val ≤ i.val + 1 at hh
        change ¬j.val.val ≤ i.val at hj
        change j.val.val = i.val + 1
        omega
      subst j
      exact hbetaLast
  have hreal :
      (∑ j : H.StageInterval first i.succ,
        H.stageRegularizedAction j.val (H.time i.succ) (gamma j)
          (H.regularizedStageStart (H.time i.succ) 0 j.val)
          (H.regularizedStageEnd (H.time i.succ) v j.val)) =
      (∑ j : H.StageInterval first i.castSucc,
        H.stageRegularizedAction j.val (H.time i.succ) (gammaOld j)
          (H.regularizedStageStart (H.time i.succ) 0 j.val)
          (H.regularizedStageEnd (H.time i.succ) v j.val)) := by
    simpa only [hbetaEq] using hsum
  have hupperNew : H.time i.succ - (0 : ℝ) ^ 2 ∈
      Icc (H.time i.succ) (H.stageEndTime i.succ) := by
    simpa only [zero_pow two_ne_zero, sub_zero] using
      (show H.time i.succ ∈ Icc (H.time i.succ) (H.stageEndTime i.succ) from
        ⟨le_rfl, H.time_le_stageEndTime i.succ⟩)
  have hupperOld : H.time i.succ - (0 : ℝ) ^ 2 ∈
      Icc (H.time i.castSucc) (H.stageEndTime i.castSucc) := by
    rw [zero_pow two_ne_zero, sub_zero, H.stageEndTime_castSucc]
    exact ⟨(H.time_strictMono i.castSucc_lt_succ).le, le_rfl⟩
  have hfull := H.regularizedExtendedAction_eq_sum_action first i.succ
    le_rfl hv hupperNew hpast gamma hInt (fun j => by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact hscalar j.val (H.time i.succ - r ^ 2)
        (H.mapsTo_regularizedStage_Ioo (H.time i.succ) 0 v j.val hr) (gamma j r))
  have hold := H.regularizedExtendedAction_eq_sum_action first i.castSucc
    le_rfl hv hupperOld hpast gammaOld hOldInt (fun j => by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact hscalar j.val (H.time i.succ - r ^ 2)
        (H.mapsTo_regularizedStage_Ioo (H.time i.succ) 0 v j.val hr) (gammaOld j r))
  have hExt : H.regularizedExtendedAction first i.succ (H.time i.succ) B 0 v gamma =
      H.regularizedExtendedAction first i.castSucc (H.time i.succ) B 0 v gammaOld :=
    hfull.trans ((congrArg (fun A : ℝ => (A : WithTop ℝ)) hreal).trans hold.symm)
  have hmember : H.regularizedExtendedAction first i.castSucc (H.time i.succ) B 0 v gammaOld ∈
      H.regularizedActionValues first i.castSucc hf (H.time i.succ) B 0 v
        (gammaOld ⟨i.castSucc, hf, le_rfl⟩ 0) (gammaOld ⟨first, le_rfl, hf⟩ v) :=
    ⟨le_rfl, hv, hupperOld, hpast, gammaOld, hOldAC, rfl, rfl, hOldNodes, rfl⟩
  have hcostOld := H.regularizedCost_le_of_competitor first i.castSucc hf
    (H.time i.succ) B 0 v (gammaOld ⟨i.castSucc, hf, le_rfl⟩ 0)
      (gammaOld ⟨first, le_rfl, hf⟩ v) hmember
  have hcompare := H.regularizedCost_le_of_zero_pole first i hf B v z
    (gammaOld ⟨first, le_rfl, hf⟩ v)
  rw [hzNew, hzOld] at hcompare
  have hcostLower : H.regularizedExtendedAction first i.castSucc (H.time i.succ) B 0 v gammaOld ≤
      H.regularizedCost first i.castSucc hf (H.time i.succ) B 0 v
        (gammaOld ⟨i.castSucc, hf, le_rfl⟩ 0) (gammaOld ⟨first, le_rfl, hf⟩ v) :=
    hExt.symm.trans_le (hattain.trans_le hcompare)
  exact ⟨hreal, hExt, le_antisymm hcostLower hcostOld⟩

theorem exists_smooth_collar_cost_support_at_zero_pole
    {P : Type uP} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (H : ObservedHistory.{u}) (first : Fin (H.eventCount + 1)) (i : Fin H.eventCount)
    (hf : first ≤ i.castSucc) {v : ℝ} (hv : 0 < v)
    (hpast : H.time i.succ - v ^ 2 ∈ Ioo (H.time first) (H.stageEndTime first)) (Bfloor : ℝ)
    (hscalar : ∀ j (t : ℝ), t ∈ H.stageDomain j →
      ∀ x : (H.stage j).Carrier, -Bfloor ≤ metricScalarAt (H.stageMetric j t) x) :
    let T := H.time i.succ;
    let last := i.castSucc;
    let hle : first ≤ last := hf;
    let Jfull := H.StageInterval first i.succ;
    let Jstage := H.StageInterval first last;
    let Eevent := {i : Fin H.eventCount // first ≤ i.castSucc ∧ i.succ ≤ last};
    let jo (i : Eevent) : Jstage := ⟨i.val.castSucc, i.property.1,
      i.val.castSucc_le_succ.trans i.property.2⟩;
    let jn (i : Eevent) : Jstage := ⟨i.val.succ,
      i.property.1.trans i.val.castSucc_le_succ, i.property.2⟩;
    let jf : Jstage := ⟨first, le_rfl, hle⟩;
    let jl : Jstage := ⟨last, hle, le_rfl⟩;
    ∀ (gammaFull : (j : Jfull) → ℝ → (H.stage j.val).Carrier),
      (∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gammaFull j)
        (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val)) →
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (gammaFull j)) volume
        (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val)) →
      (∀ (k : Fin H.eventCount) (hkf : first ≤ k.castSucc) (hkl : k.succ ≤ i.succ),
        ∃ z : (H.event k).old,
          z.val.val = gammaFull ⟨k.castSucc, hkf, k.castSucc_le_succ.trans hkl⟩
            (Real.sqrt (T - H.time k.succ)) ∧
          (H.event k).oldOutput z = gammaFull ⟨k.succ, hkf.trans k.castSucc_le_succ, hkl⟩
            (Real.sqrt (T - H.time k.succ))) →
      H.regularizedExtendedAction first i.succ T Bfloor 0 v gammaFull =
        H.regularizedCost first i.succ (hf.trans i.castSucc_le_succ) T Bfloor 0 v
          (gammaFull ⟨i.succ, hf.trans i.castSucc_le_succ, le_rfl⟩ 0)
          (gammaFull ⟨first, le_rfl, hf.trans i.castSucc_le_succ⟩ v) →
    let gamma : (j : Jstage) → ℝ → (H.stage j.val).Carrier :=
      fun j => gammaFull ⟨j.val, j.property.1, j.property.2.trans i.castSucc_le_succ⟩;
    ∀ (lo hi : Jstage → ℝ),
      (∀ j, H.regularizedStageStart T 0 j.val ≤ lo j ∧ lo j ≤ hi j ∧
        hi j ≤ H.regularizedStageEnd T v j.val) →
      hi jf < v →
    ∀ (W : (i : Eevent) → TopologicalSpace.Opens (H.event i.val).incoming.terminalRegularOpen)
      (FC : (i : Eevent) → PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.event i.val).incoming.terminalRegularOpen (H.stage i.val.succ).Carrier ∞)
      (DO : Jstage → Analysis.TimeInterval.RealTimeInterval) (DS : Eevent → Analysis.TimeInterval.RealTimeInterval) (DT : Analysis.TimeInterval.RealTimeInterval)
      (SO : (j : Jstage) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := (H.stage j.val).Carrier))
      (SS : (i : Eevent) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := W i))
      (ST : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := (H.stage first).Carrier))
      (hold : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fun z : W i => z.val.val))
      (hnew : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fun z : W i => FC i z.val))
      (ordinary : (j : Jstage) → P × ℝ → (H.stage j.val).Carrier)
      (survivor : (i : Eevent) → P × ℝ → W i) (tail : P × ℝ → (H.stage first).Carrier),
      (∀ j, IsSolutionOn (SO j) (DO j)) → (∀ i, IsSolutionOn (SS i) (DS i)) → IsSolutionOn ST DT →
      (∀ j t, (SO j).metric t = H.stageMetric j.val t) →
      (∀ t, ST.metric t = H.stageMetric first t) →
      (∀ i z, (H.event i.val).RegularCrossing (z : W i).val.val (FC i z.val)) →
      (∀ i, ∀ r ∈ Ioo (Real.sqrt (T - H.time i.val.succ)) (lo (jo i)),
        (SS i).metric (T - r ^ 2) =
          localPullMetric (H.stageMetric i.val.castSucc (T - r ^ 2))
            (fun z : W i => z.val.val) (hold i)) →
      (∀ i, ∀ r ∈ Ioo (hi (jn i)) (Real.sqrt (T - H.time i.val.succ)),
        (SS i).metric (T - r ^ 2) =
          localPullMetric (H.stageMetric i.val.succ (T - r ^ 2))
            (fun z : W i => FC i z.val) (hnew i)) →
      (∀ j, ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 8 (ordinary j)) →
      (∀ i, ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 8 (survivor i)) →
      ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 8 tail →
    ∀ (V : Set P), IsOpen V → (0 : P) ∈ V →
    ∀ (KO : Jstage → Set ℝ) (KS : Eevent → Set ℝ) (KT : Set ℝ),
      (∀ j, IsOpen (KO j) ∧ IsPreconnected (KO j) ∧ lo j ∈ KO j ∧ hi j ∈ KO j) →
      (∀ i, IsOpen (KS i) ∧ IsPreconnected (KS i) ∧ hi (jn i) ∈ KS i ∧ lo (jo i) ∈ KS i) →
      IsOpen KT ∧ IsPreconnected KT ∧ hi jf ∈ KT ∧ v ∈ KT →
      (∀ j r, r ∈ KO j → T - r ^ 2 ∈ (DO j).regular) →
      (∀ i r, r ∈ KS i → T - r ^ 2 ∈ (DS i).regular) →
      (∀ r ∈ KT, T - r ^ 2 ∈ DT.regular) →
      (∀ z ∈ V, ordinary jl (z, lo jl) = gamma jl (lo jl)) →
      (∀ z ∈ V, ∀ i, ordinary (jo i) (z, lo (jo i)) =
        (survivor i (z, lo (jo i))).val.val) →
      (∀ z ∈ V, ∀ i, ordinary (jn i) (z, hi (jn i)) =
        FC i (survivor i (z, hi (jn i))).val) →
      (∀ z ∈ V, ordinary jf (z, hi jf) = tail (z, hi jf)) →
      (∀ j, EqOn (fun r => ordinary j (0, r)) (gamma j) (Icc (lo j) (hi j))) →
      (∀ i, EqOn (fun r => (survivor i (0, r)).val.val) (gamma (jo i))
        (Icc (Real.sqrt (T - H.time i.val.succ)) (lo (jo i)))) →
      (∀ i, EqOn (fun r => FC i (survivor i (0, r)).val) (gamma (jn i))
        (Icc (hi (jn i)) (Real.sqrt (T - H.time i.val.succ)))) →
      EqOn (fun r => tail (0, r)) (gamma jf) (Icc (hi jf) v) →
    ∀ (Bframe : P ≃L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace),
      (fun z => tail (z, v)) =ᶠ[𝓝 (0 : P)]
        (fun z => expMap (ST.metric (T - v ^ 2)) (gamma jf v)
          (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma jf v) from Bframe z)) →
    let action : P × ℝ → ℝ := fun z =>
      H.stageRegularizedAction last T (gamma jl) 0 (lo jl) +
      (∑ j : Jstage, lRegularizedAction (SO j) T (fun r => ordinary j (z.1, r)) (lo j) (hi j)) +
      (∑ i : Eevent, lRegularizedAction (SS i) T (fun r => survivor i (z.1, r))
        (hi (jn i)) (lo (jo i))) +
      lRegularizedAction ST T (fun r => tail (z.1, r)) (hi jf) z.2;
    ∃ z : (H.event i).old,
      z.val.val = gamma jl 0 ∧
      (H.event i).oldOutput z = gammaFull ⟨i.succ, hf.trans i.castSucc_le_succ, le_rfl⟩ 0 ∧
    ∃ (Jclock : Set ℝ) (U : Set ((H.stage first).Carrier × ℝ))
      (psi : (H.stage first).Carrier × ℝ → P) (F : (H.stage first).Carrier × ℝ → ℝ),
      IsOpen Jclock ∧ v ∈ Jclock ∧ Jclock ⊆ KT ∧
      (∀ w ∈ Jclock, 0 < w ∧ hi jf < w ∧ T - w ^ 2 ∈ H.stageDomain first) ∧
      ContDiffOn ℝ 2 action (V ×ˢ KT) ∧
      IsOpen U ∧ (gamma jf v, v) ∈ U ∧
      ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, P) 2 psi U ∧
      ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 F U ∧
      psi (gamma jf v, v) = 0 ∧
      F (gamma jf v, v) = ∑ j : Jstage, H.stageRegularizedAction j.val T (gamma j)
        (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val) ∧
      H.regularizedCost first last hle T Bfloor 0 v (gamma jl 0) (gamma jf v) =
        (F (gamma jf v, v) : WithTop ℝ) ∧
      F (gamma jf v, v) = ∑ j : Jfull, H.stageRegularizedAction j.val T (gammaFull j)
        (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val) ∧
      H.regularizedCost first i.succ (hf.trans i.castSucc_le_succ) T Bfloor 0 v
        (gammaFull ⟨i.succ, hf.trans i.castSucc_le_succ, le_rfl⟩ 0) (gamma jf v) =
          (F (gamma jf v, v) : WithTop ℝ) ∧
      ∀ x ∈ U, psi x ∈ V ∧ x.2 ∈ Jclock ∧
        tail (psi x, x.2) = x.1 ∧ F x = action (psi x, x.2) ∧
        H.regularizedCost first last hle T Bfloor 0 x.2 (gamma jl 0) x.1 ≤
          (F x : WithTop ℝ) ∧
        H.regularizedCost first i.succ (hf.trans i.castSucc_le_succ) T Bfloor 0 x.2
          (gammaFull ⟨i.succ, hf.trans i.castSucc_le_succ, le_rfl⟩ 0) x.1 ≤
            (F x : WithTop ℝ) := by
  classical
  intro T last hle Jfull Jstage Eevent jo jn jf jl gammaFull hAC hInt hNodes hattain
    gamma lo hi hbounds hiv W FC DO DS DT SO SS ST hold hnew
    ordinary survivor tail hSO hSS hST hmetricO hmetricT hcross hmetricOld hmetricNew
    hOrd hSurv hTail V hV h0 KO KS KT hKO hKS hKT hregO hregS hregT
    hfix hjoinOld hjoinNew hjoinTail hcenterO hcenterOld hcenterNew hcenterTail Bframe hexp action
  have hpastD : T - v ^ 2 ∈ H.stageDomain first := H.mem_stageDomain_of_mem_Ioo hpast
  have hpole : ∃ z : (H.event i).old,
      z.val.val = gamma jl 0 ∧
      (H.event i).oldOutput z = gammaFull ⟨i.succ, hf.trans i.castSucc_le_succ, le_rfl⟩ 0 := by
    simpa only [T, sub_self, Real.sqrt_zero] using hNodes i hf le_rfl
  obtain ⟨z, hzOld, hzNew⟩ := hpole
  obtain ⟨hreal, hExt, hOldAttain⟩ :=
    H.regularizedCost_attained_of_zero_pole_restriction first i hf hv.le hpastD
      gammaFull hAC hInt hNodes hscalar hattain z hzOld hzNew
  have hupper : T ∈ Ioc (H.time last) (H.stageEndTime last) := by
    change H.time i.succ ∈ Ioc (H.time i.castSucc) (H.stageEndTime i.castSucc)
    rw [H.stageEndTime_castSucc]
    exact ⟨H.time_strictMono i.castSucc_lt_succ, le_rfl⟩
  have hupper0 : T - (0 : ℝ) ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) := by
    simpa only [zero_pow two_ne_zero, sub_zero] using
      (show T ∈ Icc (H.time last) (H.stageEndTime last) from ⟨hupper.1.le, hupper.2⟩)
  have hstart : H.regularizedStageStart T 0 last = 0 :=
    H.regularizedStageStart_eq_of_mem_Icc le_rfl hupper0
  have hOldAC (j : Jstage) : Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma j)
      (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val) :=
    hAC ⟨j.val, j.property.1, j.property.2.trans i.castSucc_le_succ⟩
  have hOldInt (j : Jstage) : IntervalIntegrable
      (H.stageRegularizedLagrangian j.val T (gamma j)) volume
      (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val) :=
    hInt ⟨j.val, j.property.1, j.property.2.trans i.castSucc_le_succ⟩
  have hlo0 : 0 ≤ lo jl := by
    simpa only [jl, hstart] using (hbounds jl).1
  have hloEnd : lo jl ≤ H.regularizedStageEnd T v last :=
    (hbounds jl).2.1.trans (hbounds jl).2.2
  have h0end : 0 ≤ H.regularizedStageEnd T v last := Real.sqrt_nonneg _
  have hprefixSubset : uIcc 0 (lo jl) ⊆
      uIcc (H.regularizedStageStart T 0 last) (H.regularizedStageEnd T v last) := by
    rw [hstart, uIcc_of_le hlo0, uIcc_of_le h0end]
    exact Icc_subset_Icc le_rfl hloEnd
  have hprefixAC : Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma jl) 0 (lo jl) :=
    Manifold.absolutelyContinuousOnInterval_mono (hOldAC jl) hprefixSubset
  obtain ⟨Jclock, U, psi, F, hJclock, hvJclock, hJKT, hJdomain, hAction,
      hU, hqU, hpsi, hF, hpsi0, hF0, hOldContact, hbranch⟩ :=
    H.exists_smooth_collar_cost_support first last hle hv hupper hpast Bfloor hscalar
      gamma lo hi hbounds hiv hprefixAC hOldInt hOldAttain
      W FC DO DS DT SO SS ST hold hnew ordinary survivor tail
      hSO hSS hST hmetricO hmetricT hcross hmetricOld hmetricNew hOrd hSurv hTail
      V hV h0 KO KS KT hKO hKS hKT hregO hregS hregT
      hfix hjoinOld hjoinNew hjoinTail hcenterO hcenterOld hcenterNew hcenterTail Bframe hexp
  have hFfull : F (gamma jf v, v) = ∑ j : Jfull,
      H.stageRegularizedAction j.val T (gammaFull j)
        (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val) :=
    hF0.trans hreal.symm
  have hNewContact : H.regularizedCost first i.succ (hf.trans i.castSucc_le_succ) T Bfloor 0 v
      (gammaFull ⟨i.succ, hf.trans i.castSucc_le_succ, le_rfl⟩ 0) (gamma jf v) =
        (F (gamma jf v, v) : WithTop ℝ) :=
    hattain.symm.trans (hExt.trans (hOldAttain.trans hOldContact))
  refine ⟨z, hzOld, hzNew, Jclock, U, psi, F, hJclock, hvJclock, hJKT, hJdomain,
    hAction, hU, hqU, hpsi, hF, hpsi0, hF0, hOldContact, hFfull, hNewContact, ?_⟩
  intro x hx
  obtain ⟨hz, hw, hend, hvalue, hOldBound⟩ := hbranch x hx
  have hcompare := H.regularizedCost_le_of_zero_pole first i hf Bfloor x.2 z x.1
  rw [hzOld, hzNew] at hcompare
  exact ⟨hz, hw, hend, hvalue, hOldBound, hcompare.trans hOldBound⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end

end

section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open _root_.Bundle Set Filter _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow.Perelman
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators Interval

universe u

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_physical_cost_upper_support_of_attained_action_at_closed_pole
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {T B v : ℝ} (hv : 0 < v)
    (hupper : T ∈ Icc (H.time last) (H.stageEndTime last))
    (hpast : T - v ^ 2 ∈ Ioo (H.time first) (H.stageEndTime first))
    (hscalar : ∀ j (t : ℝ), t ∈ H.stageDomain j →
      ∀ x : (H.stage j).Carrier, -B ≤ metricScalarAt (H.stageMetric j t) x)
    (gamma : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (hgammaAC : ∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma j)
      (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val))
    (hgammaInt : ∀ j,
      IntervalIntegrable (H.stageRegularizedLagrangian j.val T (gamma j)) volume
        (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val))
    (hgammaNodes : ∀ (i : Fin H.eventCount)
      (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∃ z : (H.event i).old,
        z.val.val = gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
          (Real.sqrt (T - H.time i.succ)) ∧
        (H.event i).oldOutput z = gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
          (Real.sqrt (T - H.time i.succ)))
    (hmin : H.regularizedExtendedAction first last T B 0 v gamma =
      H.regularizedCost first last hle T B 0 v
        (gamma ⟨last, hle, le_rfl⟩ 0) (gamma ⟨first, le_rfl, hle⟩ v))
    (hC1Atv : ContMDiffAt 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1
      (gamma ⟨first, le_rfl, hle⟩) v)
    (hcross : ∀ (i : Fin H.eventCount)
      (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
      (H.event i).RegularCrossing
        (gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
          (Real.sqrt (T - H.time i.succ)))
        (gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
          (Real.sqrt (T - H.time i.succ))))
    {etaError : ℝ} (hetaError : 0 < etaError) :
    let jf : H.StageInterval first last := ⟨first, le_rfl, hle⟩;
    let jl : H.StageInterval first last := ⟨last, hle, le_rfl⟩;
    let q := gamma jf v;
    let Loriginal := ∑ x : H.StageInterval first last,
      H.stageRegularizedAction x.val T (gamma x)
        (H.regularizedStageStart T 0 x.val) (H.regularizedStageEnd T v x.val);
    let gOriginal := H.stageMetric first (T - v ^ 2);
    let Vorig : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q := DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (gamma jf) v;
    let Roriginal := metricScalarAt gOriginal q;
    ∃ (U : Set ((H.stage first).Carrier × ℝ)) (F : (H.stage first).Carrier × ℝ → ℝ),
      IsOpen U ∧ (q, v) ∈ U ∧
      ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 F U ∧
      F (q, v) = Loriginal ∧
      H.regularizedCost first last hle T B 0 v (gamma jl 0) q = (F (q, v) : WithTop ℝ) ∧
      (∀ z ∈ U, H.regularizedCost first last hle T B 0 z.2 (gamma jl 0) z.1 ≤
        (F z : WithTop ℝ)) ∧
      gradientFun gOriginal (fun y => F (y, v)) q = Vorig ∧
      HasDerivAt (fun w => F (q, w))
        (2 * v ^ 2 * Roriginal - (1 / 2 : ℝ) * gOriginal.inner q Vorig Vorig) v ∧
      laplacian (leviCivitaConnection gOriginal) gOriginal (fun y => F (y, v)) q <
        3 / v - v * Roriginal - Loriginal / (2 * v ^ 2) +
          gOriginal.inner q Vorig Vorig / (4 * v) + etaError / (2 * v) ∧
    let Omega : Set ((H.stage first).Carrier × ℝ) :=
      {z | z.2 < T ∧ z.2 ∈ Ioo (H.time first) (H.stageEndTime first) ∧
        (z.1, Real.sqrt (T - z.2)) ∈ U};
    let Aphys : (H.stage first).Carrier × ℝ → ℝ :=
      fun z => 2 * Real.sqrt (T - z.2) * F (z.1, Real.sqrt (T - z.2));
    IsOpen Omega ∧ (q, T - v ^ 2) ∈ Omega ∧
      ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 Aphys Omega ∧
      Aphys (q, T - v ^ 2) = 2 * v * Loriginal ∧
      (∀ z ∈ Omega, ∃ cost : ℝ,
        H.regularizedCost first last hle T B 0 (Real.sqrt (T - z.2))
          (gamma jl 0) z.1 = (cost : WithTop ℝ) ∧
        2 * Real.sqrt (T - z.2) * cost ≤ Aphys z) ∧
      H.regularizedCost first last hle T B 0
        (Real.sqrt (T - (T - v ^ 2))) (gamma jl 0) q = (Loriginal : WithTop ℝ) ∧
      gradientFun gOriginal (fun y => Aphys (y, T - v ^ 2)) q = (2 * v) • Vorig ∧
      HasDerivAt (fun t => Aphys (q, t))
        (-Loriginal / v - 2 * v ^ 2 * Roriginal + gOriginal.inner q Vorig Vorig / 2)
        (T - v ^ 2) ∧
      laplacian (leviCivitaConnection gOriginal) gOriginal (fun y => Aphys (y, T - v ^ 2)) q =
        2 * v * laplacian (leviCivitaConnection gOriginal) gOriginal (fun y => F (y, v)) q ∧
      -6 - etaError < deriv (fun t => Aphys (q, t)) (T - v ^ 2) -
        laplacian (leviCivitaConnection gOriginal) gOriginal (fun y => Aphys (y, T - v ^ 2)) q := by
  classical
  by_cases hstrict : H.time last < T
  · exact H.exists_physical_cost_upper_support_of_attained_action first last hle hv
      ⟨hstrict, hupper.2⟩ hpast hscalar gamma hgammaAC hgammaInt hgammaNodes hmin
      hC1Atv hcross hetaError
  have hT : T = H.time last := le_antisymm (not_lt.mp hstrict) hupper.1
  have hfirstlt : first < last := lt_of_le_of_ne hle (by
    intro heq
    have htime : H.time first < T := hpast.1.trans_le (sub_le_self T (sq_nonneg v))
    rw [heq, hT] at htime
    exact (lt_irrefl _ htime))
  obtain ⟨i, rfl⟩ : ∃ i : Fin H.eventCount, i.succ = last := by
    have hvlt : first.val < last.val := hfirstlt
    have hlastBound := last.isLt
    refine ⟨⟨last.val - 1, by omega⟩, ?_⟩
    apply Fin.ext
    change last.val - 1 + 1 = last.val
    omega
  subst T
  have hf : first ≤ i.castSucc := by
    change first.val ≤ i.val
    change first.val < i.val + 1 at hfirstlt
    omega
  intro jf jl q Loriginal gOriginal Vorig Roriginal
  let gammaOld : (j : H.StageInterval first i.castSucc) → ℝ → (H.stage j.val).Carrier :=
    fun j => gamma ⟨j.val, j.property.1, j.property.2.trans i.castSucc_le_succ⟩
  obtain ⟨z, hzOld, hzNew⟩ : ∃ z : (H.event i).old,
      z.val.val = gamma ⟨i.castSucc, hf, i.castSucc_le_succ⟩ 0 ∧
      (H.event i).oldOutput z = gamma ⟨i.succ, hle, le_rfl⟩ 0 := by
    simpa only [sub_self, Real.sqrt_zero] using hgammaNodes i hf le_rfl
  have hpastD := H.mem_stageDomain_of_mem_Ioo hpast
  obtain ⟨hreal, hExt, hOldAttain⟩ :=
    H.regularizedCost_attained_of_zero_pole_restriction first i hf hv.le hpastD
      gamma hgammaAC hgammaInt hgammaNodes hscalar hmin z hzOld hzNew
  have hupperOld : H.time i.succ ∈ Ioc (H.time i.castSucc) (H.stageEndTime i.castSucc) := by
    rw [H.stageEndTime_castSucc]
    exact ⟨H.time_strictMono i.castSucc_lt_succ, le_rfl⟩
  have hOldAC (j : H.StageInterval first i.castSucc) :
      Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gammaOld j)
        (H.regularizedStageStart (H.time i.succ) 0 j.val)
        (H.regularizedStageEnd (H.time i.succ) v j.val) :=
    hgammaAC ⟨j.val, j.property.1, j.property.2.trans i.castSucc_le_succ⟩
  have hOldInt (j : H.StageInterval first i.castSucc) : IntervalIntegrable
      (H.stageRegularizedLagrangian j.val (H.time i.succ) (gammaOld j)) volume
        (H.regularizedStageStart (H.time i.succ) 0 j.val)
        (H.regularizedStageEnd (H.time i.succ) v j.val) :=
    hgammaInt ⟨j.val, j.property.1, j.property.2.trans i.castSucc_le_succ⟩
  have hOldNodes : ∀ (k : Fin H.eventCount)
      (hkf : first ≤ k.castSucc) (hkl : k.succ ≤ i.castSucc),
      ∃ z : (H.event k).old,
        z.val.val = gammaOld ⟨k.castSucc, hkf, k.castSucc_le_succ.trans hkl⟩
          (Real.sqrt (H.time i.succ - H.time k.succ)) ∧
        (H.event k).oldOutput z = gammaOld ⟨k.succ, hkf.trans k.castSucc_le_succ, hkl⟩
          (Real.sqrt (H.time i.succ - H.time k.succ)) :=
    fun k hkf hkl => hgammaNodes k hkf (hkl.trans i.castSucc_le_succ)
  have hOldCross : ∀ (k : Fin H.eventCount)
      (hkf : first ≤ k.castSucc) (hkl : k.succ ≤ i.castSucc),
      (H.event k).RegularCrossing
        (gammaOld ⟨k.castSucc, hkf, k.castSucc_le_succ.trans hkl⟩
          (Real.sqrt (H.time i.succ - H.time k.succ)))
        (gammaOld ⟨k.succ, hkf.trans k.castSucc_le_succ, hkl⟩
          (Real.sqrt (H.time i.succ - H.time k.succ))) :=
    fun k hkf hkl => hcross k hkf (hkl.trans i.castSucc_le_succ)
  obtain ⟨U, F, hU, hqU, hF, hFvalue, hOldContact, hOldBound,
      hGradient, hDeriv, hLaplacian, hPhysical⟩ :=
    H.exists_physical_cost_upper_support_of_attained_action first i.castSucc hf hv
      hupperOld hpast hscalar gammaOld hOldAC hOldInt hOldNodes hOldAttain
      hC1Atv hOldCross hetaError
  have hLor : Loriginal = ∑ x : H.StageInterval first i.castSucc,
      H.stageRegularizedAction x.val (H.time i.succ) (gammaOld x)
        (H.regularizedStageStart (H.time i.succ) 0 x.val)
        (H.regularizedStageEnd (H.time i.succ) v x.val) := hreal
  have hFfull : F (q, v) = Loriginal := hFvalue.trans hreal.symm
  have hNewContact : H.regularizedCost first i.succ hle (H.time i.succ) B 0 v
      (gamma jl 0) q = (F (q, v) : WithTop ℝ) :=
    hmin.symm.trans (hExt.trans (hOldAttain.trans hOldContact))
  have hNewBound : ∀ y ∈ U,
      H.regularizedCost first i.succ hle (H.time i.succ) B 0 y.2
        (gamma jl 0) y.1 ≤ (F y : WithTop ℝ) := by
    intro y hy
    have hcompare := H.regularizedCost_le_of_zero_pole first i hf B y.2 z y.1
    rw [hzOld, hzNew] at hcompare
    exact hcompare.trans (hOldBound y hy)
  refine ⟨U, F, hU, hqU, hF, hFfull, hNewContact, hNewBound,
    hGradient, hDeriv, ?_, ?_⟩
  · rw [hLor]
    exact hLaplacian
  intro Omega Aphys
  rcases hPhysical with ⟨hOmega, hqOmega, hAphys, hAvalue, hOldPhysical,
    _hOldPhysicalContact, hAGradient, hADeriv, hALaplacian, hHeat⟩
  refine ⟨hOmega, hqOmega, hAphys, ?_, ?_, ?_, hAGradient, ?_, hALaplacian, hHeat⟩
  · rw [hLor]
    exact hAvalue
  · intro y hy
    obtain ⟨oldCost, hOldCost, hPhysicalBound⟩ := hOldPhysical y hy
    have hcompare := H.regularizedCost_le_of_zero_pole first i hf B
      (Real.sqrt (H.time i.succ - y.2)) z y.1
    rw [hzOld, hzNew, hOldCost] at hcompare
    have hfinite : H.regularizedCost first i.succ hle (H.time i.succ) B 0
        (Real.sqrt (H.time i.succ - y.2)) (gamma jl 0) y.1 ≠ ⊤ := by
      intro htop
      rw [htop] at hcompare
      exact WithTop.not_top_le_coe _ hcompare
    obtain ⟨newCost, hNewCost⟩ := WithTop.ne_top_iff_exists.mp hfinite
    have hcostLe : newCost ≤ oldCost := by
      apply WithTop.coe_le_coe.mp
      simpa only [hNewCost] using hcompare
    refine ⟨newCost, hNewCost.symm, ?_⟩
    exact (mul_le_mul_of_nonneg_left hcostLe
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).trans hPhysicalBound
  · have hsqrt : Real.sqrt (H.time i.succ - (H.time i.succ - v ^ 2)) = v := by
      rw [sub_sub_cancel, Real.sqrt_sq hv.le]
    rw [hsqrt, hNewContact, hFfull]
  · rw [hLor]
    exact hADeriv

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end

end

section

set_option autoImplicit false
noncomputable section

open Set Filter _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow.Perelman
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_physical_cost_support_with_event_local_cap_exclusion_requests_at_closed_poles_with_window_scale_bound
    (a₀ c Rbirth : ℝ) (Cderiv : ℝ≥0)
    (ha₀ : 0 < a₀) (hc : 0 < c)
    (hRbirth : DifferentialGeometry.Geometry.Neck.transitionEnd ≤ Rbirth) :
    ∃ request : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℕ × ℝ,
      (∀ (Aact E rTerm qDeriv ρ : ℝ), 0 ≤ E → 0 < rTerm → 0 < qDeriv → 0 < ρ →
        let req := request Aact E rTerm qDeriv ρ
        0 < req.1 ∧ req.1 ≤ 1 / 2 ∧ 0 < req.2.1 ∧ Rbirth < req.2.1 ∧
          4 ≤ req.2.2.1 ∧ 0 < req.2.2.2) ∧
      (∀ (Aact Ebound rTerm qDeriv ρ : ℝ),
    0 ≤ Ebound → 0 < rTerm → 0 < qDeriv → 0 < ρ →
  let req := request Aact Ebound rTerm qDeriv ρ
  ∀ {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (event : MetricCutCapEvent P Q a s)
    {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {Dbig ζ : ℝ} {m : ℕ},
    req.2.1 ≤ Dbig → req.2.2.1 ≤ m → ζ ≤ req.1 →
    ∀ {b : event.RetainedBoundaryIndex}
      (raw : event.PresentedStaticCap fixed Dbig m ζ b), raw.hasCanonicalWindow →
      ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dbig, ‖x.val‖ < Dbig → ∀ ell : ℝ,
        ell ^ 4 * normSq0S event.outputMetric (raw.window x) 4
          (metricRm04At event.outputMetric (raw.window x)) ≤ 1 →
        raw.neck.scale * ell ^ 2 ≤ 18) ∧
      (∀ (Aact E rTerm qDeriv ρ : ℝ), 0 ≤ E → 0 < rTerm → 0 < qDeriv → 0 < ρ →
        let req := request Aact E rTerm qDeriv ρ
    ∀ (H : ObservedHistory.{u}) (parameters : Surgery.Topology.CutoffParameters)
      (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      (∀ y, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
    ∀ (t : Icc (0 : ℝ) H.horizon)
      (first : Fin (H.eventCount + 1)) (hle : first ≤ H.activeStage t) (v : ℝ),
      0 ≤ v → v ≤ E → t.val - v ^ 2 ∈ H.stageDomain first →
    ∀ (pole : (H.stageAt t).Carrier), H.isParabolicallyRmControlledBall t pole rTerm →
    ∀ gamma : (j : H.StageInterval first (H.activeStage t)) → ℝ → (H.stage j.val).Carrier,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (gamma j)) →
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val t.val (gamma j)) volume
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) →
      gamma ⟨H.activeStage t, hle, le_rfl⟩ 0 = pole →
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ H.activeStage t),
        ∃ z : (H.event j).old,
          z.val.val = gamma ⟨j.castSucc, hf, j.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time j.succ)) ∧
          (H.event j).oldOutput z = gamma ⟨j.succ, hf.trans j.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time j.succ))) →
      (∑ j : H.StageInterval first (H.activeStage t),
        H.stageRegularizedAction j.val t.val (gamma j)
          (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ≤ Aact →
    ∀ (i : Fin H.eventCount) (hf : first ≤ i.succ) (hl : i.succ ≤ H.activeStage t),
      t.val - v ^ 2 ≤ H.time i.succ →
      parameters.recenterConstant ≤ c →
      parameters.delta (H.time i.succ) ≤ req.2.2.2 →
      parameters.neckRadius (H.time i.succ) ≤ ρ →
      (∀ j : Fin H.eventCount, i.succ ≤ j.castSucc → j.succ ≤ H.activeStage t →
        ∀ b, (records j).delta b ≤ req.2.2.2) →
      (∀ j : Fin (H.eventCount + 1), i.succ ≤ j → j ≤ H.activeStage t →
        ∀ y : (H.stage j).Carrier, ∀ s ∈ Ioo (H.time j) (H.stageEndTime j), s ≤ t.val →
          qDeriv < metricScalarAt (H.stageMetric j s) y →
          |derivWithin (fun u => metricScalarAt (H.stageMetric j u) y) (Iic s) s| ≤
            Cderiv * metricScalarAt (H.stageMetric j s) y ^ 2) →
      ∀ (b : (H.event i).RetainedBoundaryIndex) (Dbig ζ : ℝ) (m : ℕ)
        (S : (H.event i).PresentedStaticCap parameters.fixed Dbig m ζ b),
        req.2.1 ≤ Dbig → req.2.2.1 ≤ m → ζ ≤ req.1 → S.hasCanonicalWindow →
        S.neck.scale = ((records i).static b).neck.scale →
        gamma ⟨i.succ, hf, hl⟩ (Real.sqrt (t.val - H.time i.succ)) ∉
          S.window '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dbig | ‖z.val‖ ≤ Rbirth}
      ) ∧
    ∀ (H : ObservedHistory.{u}) (parameters : Surgery.Topology.CutoffParameters)
      (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      parameters.recenterConstant ≤ c →
      (∀ y, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
    ∀ (t : Icc (0 : ℝ) H.horizon)
      (first : Fin (H.eventCount + 1)) (hle : first ≤ H.activeStage t) (v : ℝ),
      0 < v →
      t.val - v ^ 2 ∈ Ioo (H.time first) (H.stageEndTime first) →
    ∀ (p : (H.stageAt t).Carrier)
      (nodeA nodeE nodeR nodeQ nodeRho : Fin H.eventCount → ℝ),
      (∀ (i : Fin H.eventCount) (_hf : first ≤ i.castSucc) (_hl : i.succ ≤ H.activeStage t),
        let req := request (nodeA i) (nodeE i) (nodeR i) (nodeQ i) (nodeRho i)
        0 ≤ nodeE i ∧ 0 < nodeR i ∧ 0 < nodeQ i ∧ 0 < nodeRho i ∧ v ≤ nodeE i ∧
        H.isParabolicallyRmControlledBall t p (nodeR i) ∧
        parameters.delta (H.time i.succ) ≤ req.2.2.2 ∧
        parameters.neckRadius (H.time i.succ) ≤ nodeRho i ∧
        (∀ j : Fin H.eventCount, i.succ ≤ j.castSucc → j.succ ≤ H.activeStage t →
          ∀ b, (records j).delta b ≤ req.2.2.2) ∧
        (∀ j : Fin (H.eventCount + 1), i.succ ≤ j → j ≤ H.activeStage t →
          ∀ y : (H.stage j).Carrier, ∀ s ∈ Ioo (H.time j) (H.stageEndTime j), s ≤ t.val →
            nodeQ i < metricScalarAt (H.stageMetric j s) y →
            |derivWithin (fun u => metricScalarAt (H.stageMetric j u) y) (Iic s) s| ≤
              Cderiv * metricScalarAt (H.stageMetric j s) y ^ 2) ∧
        (∀ b : (H.event i).RetainedBoundaryIndex,
          ∃ (Dbig ζ : ℝ) (m : ℕ)
            (S : (H.event i).PresentedStaticCap parameters.fixed Dbig m ζ b),
            req.2.1 ≤ Dbig ∧ req.2.2.1 ≤ m ∧ ζ ≤ req.1 ∧ S.hasCanonicalWindow ∧
            S.neck.scale = ((records i).static b).neck.scale)) →
    ∀ q : (H.stage first).Carrier,
      H.regularizedCost first (H.activeStage t) hle t.val (3 / a₀) 0 v p q ≠ ⊤ →
      (∀ (i : Fin H.eventCount), first ≤ i.castSucc → i.succ ≤ H.activeStage t →
        H.regularizedCost first (H.activeStage t) hle t.val (3 / a₀) 0 v p q <
          (nodeA i : WithTop ℝ)) →
    ∃ gamma : (j : H.StageInterval first (H.activeStage t)) → ℝ → (H.stage j.val).Carrier,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (gamma j)) ∧
      (∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma j)
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ∧
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val t.val (gamma j)) volume
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ∧
      gamma ⟨H.activeStage t, hle, le_rfl⟩ 0 = p ∧
      gamma ⟨first, le_rfl, hle⟩ v = q ∧
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ H.activeStage t),
        ∃ z : (H.event i).old,
          z.val.val = gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time i.succ)) ∧
          (H.event i).oldOutput z = gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time i.succ))) ∧
      H.regularizedExtendedAction first (H.activeStage t) t.val (3 / a₀) 0 v gamma =
        H.regularizedCost first (H.activeStage t) hle t.val (3 / a₀) 0 v p q ∧
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ H.activeStage t),
        (H.event i).RegularCrossing
          (gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time i.succ)))
          (gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time i.succ)))) ∧
    ∀ etaError : ℝ, 0 < etaError →
    let jf : H.StageInterval first (H.activeStage t) := ⟨first, le_rfl, hle⟩;
    let jl : H.StageInterval first (H.activeStage t) := ⟨H.activeStage t, hle, le_rfl⟩;
    let q := gamma jf v;
    let Loriginal := ∑ x : H.StageInterval first (H.activeStage t),
      H.stageRegularizedAction x.val t.val (gamma x)
        (H.regularizedStageStart t.val 0 x.val) (H.regularizedStageEnd t.val v x.val);
    let gOriginal := H.stageMetric first (t.val - v ^ 2);
    let Vorig : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q := DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (gamma jf) v;
    let Roriginal := metricScalarAt gOriginal q;
    ∃ (U : Set ((H.stage first).Carrier × ℝ)) (F : (H.stage first).Carrier × ℝ → ℝ),
      IsOpen U ∧ (q, v) ∈ U ∧
      ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 F U ∧
      F (q, v) = Loriginal ∧
      H.regularizedCost first (H.activeStage t) hle t.val (3 / a₀) 0 v (gamma jl 0) q = (F (q, v) : WithTop ℝ) ∧
      (∀ z ∈ U, H.regularizedCost first (H.activeStage t) hle t.val (3 / a₀) 0 z.2 (gamma jl 0) z.1 ≤
        (F z : WithTop ℝ)) ∧
      gradientFun gOriginal (fun y => F (y, v)) q = Vorig ∧
      HasDerivAt (fun w => F (q, w))
        (2 * v ^ 2 * Roriginal - (1 / 2 : ℝ) * gOriginal.inner q Vorig Vorig) v ∧
      laplacian (leviCivitaConnection gOriginal) gOriginal (fun y => F (y, v)) q <
        3 / v - v * Roriginal - Loriginal / (2 * v ^ 2) +
          gOriginal.inner q Vorig Vorig / (4 * v) + etaError / (2 * v) ∧
    let Omega : Set ((H.stage first).Carrier × ℝ) :=
      {z | z.2 < t.val ∧ z.2 ∈ Ioo (H.time first) (H.stageEndTime first) ∧
        (z.1, Real.sqrt (t.val - z.2)) ∈ U};
    let Aphys : (H.stage first).Carrier × ℝ → ℝ :=
      fun z => 2 * Real.sqrt (t.val - z.2) * F (z.1, Real.sqrt (t.val - z.2));
    IsOpen Omega ∧ (q, t.val - v ^ 2) ∈ Omega ∧
      ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 Aphys Omega ∧
      Aphys (q, t.val - v ^ 2) = 2 * v * Loriginal ∧
      (∀ z ∈ Omega, ∃ cost : ℝ,
        H.regularizedCost first (H.activeStage t) hle t.val (3 / a₀) 0 (Real.sqrt (t.val - z.2))
          (gamma jl 0) z.1 = (cost : WithTop ℝ) ∧
        2 * Real.sqrt (t.val - z.2) * cost ≤ Aphys z) ∧
      H.regularizedCost first (H.activeStage t) hle t.val (3 / a₀) 0
        (Real.sqrt (t.val - (t.val - v ^ 2))) (gamma jl 0) q = (Loriginal : WithTop ℝ) ∧
      gradientFun gOriginal (fun y => Aphys (y, t.val - v ^ 2)) q = (2 * v) • Vorig ∧
      HasDerivAt (fun t => Aphys (q, t))
        (-Loriginal / v - 2 * v ^ 2 * Roriginal + gOriginal.inner q Vorig Vorig / 2)
        (t.val - v ^ 2) ∧
      laplacian (leviCivitaConnection gOriginal) gOriginal (fun y => Aphys (y, t.val - v ^ 2)) q =
        2 * v * laplacian (leviCivitaConnection gOriginal) gOriginal (fun y => F (y, v)) q ∧
      -6 - etaError < deriv (fun t => Aphys (q, t)) (t.val - v ^ 2) -
        laplacian (leviCivitaConnection gOriginal) gOriginal (fun y => Aphys (y, t.val - v ^ 2)) q := by
  classical
  have hboxes := fun (Aact E rTerm qDeriv ρ : ℝ)
      (h : 0 ≤ E ∧ 0 < rTerm ∧ 0 < qDeriv ∧ 0 < ρ) =>
    exists_uniform_cap_window_exclusion_of_raw_cap_requests_with_window_scale_bound.{u}
      Aact E rTerm qDeriv a₀ ρ c Rbirth Cderiv h.1 h.2.1 h.2.2.1 ha₀ h.2.2.2 hc hRbirth
  choose εreq Rreq mreq δreq hεreq hεhalf hRreq hRbirthReq hmreq hδreq hwindowScale hwindowBarrier using hboxes
  let request : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℕ × ℝ :=
    fun Aact E rTerm qDeriv ρ =>
      if h : 0 ≤ E ∧ 0 < rTerm ∧ 0 < qDeriv ∧ 0 < ρ then
        (εreq Aact E rTerm qDeriv ρ h, Rreq Aact E rTerm qDeriv ρ h,
          mreq Aact E rTerm qDeriv ρ h, δreq Aact E rTerm qDeriv ρ h)
      else (1, 1, 0, 1)
  refine ⟨request, ?_, ?_, ?_, ?_⟩
  · intro Aact E rTerm qDeriv ρ hE hrTerm hqDeriv hρ
    let h : 0 ≤ E ∧ 0 < rTerm ∧ 0 < qDeriv ∧ 0 < ρ := ⟨hE, hrTerm, hqDeriv, hρ⟩
    simpa only [request, dite_eq_left h] using
      And.intro (hεreq Aact E rTerm qDeriv ρ h)
        (And.intro (hεhalf Aact E rTerm qDeriv ρ h)
          (And.intro (hRreq Aact E rTerm qDeriv ρ h)
            (And.intro (hRbirthReq Aact E rTerm qDeriv ρ h)
              (And.intro (hmreq Aact E rTerm qDeriv ρ h)
                (hδreq Aact E rTerm qDeriv ρ h)))))
  · intro Aact Ebound rTerm qDeriv ρ hE hrTerm hqDeriv hρ
    let h : 0 ≤ Ebound ∧ 0 < rTerm ∧ 0 < qDeriv ∧ 0 < ρ := ⟨hE, hrTerm, hqDeriv, hρ⟩
    simp only [request, dite_eq_left h]
    exact @hwindowScale Aact Ebound rTerm qDeriv ρ h
  · intro Aact E rTerm qDeriv ρ hE hrTerm hqDeriv hρ
    let h : 0 ≤ E ∧ 0 < rTerm ∧ 0 < qDeriv ∧ 0 < ρ := ⟨hE, hrTerm, hqDeriv, hρ⟩
    simpa only [request, dite_eq_left h] using
      hwindowBarrier Aact E rTerm qDeriv ρ h
  as_aux_lemma =>
    intro H parameters records hpc hfixed hscalarInitial t first hle v hv hpast
      p nodeA nodeE nodeR nodeQ nodeRho hdata q hfinite hsmall
    have hpreserve :=
      H.fixedHamiltonIveyRegion_and_scalar_lower records ha₀ hfixed hscalarInitial
    have hscalar : ∀ j (s : ℝ), s ∈ H.stageDomain j →
        ∀ x : (H.stage j).Carrier,
          -(3 / a₀) ≤ metricScalarAt (H.stageMetric j s) x := by
      intro j s hs x
      have htime := (H.stageDomain_subset j hs).1
      have hratio : 3 / (a₀ + s) ≤ 3 / a₀ :=
        div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) ha₀
          (le_add_of_nonneg_right htime)
      have hneg : -(3 / a₀) ≤ -3 / (a₀ + s) := by
        simpa only [neg_div] using neg_le_neg hratio
      exact hneg.trans (hpreserve.1 j s hs x).2
    have hupper : t.val - (0 : ℝ) ^ 2 ∈ H.stageDomain (H.activeStage t) := by
      simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero] using H.activeStage_mem t
    have hupperIcc : t.val - (0 : ℝ) ^ 2 ∈
        Icc (H.time (H.activeStage t)) (H.stageEndTime (H.activeStage t)) :=
      ⟨H.time_le_of_mem_stageDomain hupper, H.le_stageEndTime_of_mem_stageDomain hupper⟩
    have hupperSupport : t.val ∈
        Icc (H.time (H.activeStage t)) (H.stageEndTime (H.activeStage t)) := by
      simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero] using hupperIcc
    have hpastDomain : t.val - v ^ 2 ∈ H.stageDomain first :=
      H.mem_stageDomain_of_mem_Ioo hpast
    have hscalarClock (j : H.StageInterval first (H.activeStage t))
        (r : ℝ) (hr : r ∈ Ioo (H.regularizedStageStart t.val 0 j.val)
          (H.regularizedStageEnd t.val v j.val)) (x : (H.stage j.val).Carrier) :
        -(3 / a₀) ≤ metricScalarAt (H.stageMetric j.val (t.val - r ^ 2)) x :=
      hscalar j.val _ (H.mapsTo_regularizedStage_Ioo t.val 0 v j.val hr) x
    have hcost := H.regularizedCost_eq_regularizedC1Cost first (H.activeStage t) hle
      t.val (3 / a₀) 0 v hupper hscalarClock p q
    have hfiniteC1 : H.regularizedC1Cost first (H.activeStage t) hle
        t.val 0 v p q ≠ ⊤ := by
      rw [← hcost]
      exact hfinite
    obtain ⟨gamma, hC1, hInt, hp, hq, hNodes, hSumC1⟩ :=
      H.exists_regularizedC1Cost_minimizer_of_ne_top first (H.activeStage t) hle
        t.val (3 / a₀) 0 v hupper hscalarClock p q hfiniteC1
    have hAC (j : H.StageInterval first (H.activeStage t)) :
        Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma j)
          (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val) :=
      Manifold.absolutelyContinuousOnInterval_of_contMDiffOn (hC1 j).contMDiffOn
    have hSumCost : (((∑ j : H.StageInterval first (H.activeStage t),
        H.stageRegularizedAction j.val t.val (gamma j)
          (H.regularizedStageStart t.val 0 j.val)
          (H.regularizedStageEnd t.val v j.val)) : ℝ) : WithTop ℝ) =
        H.regularizedCost first (H.activeStage t) hle t.val (3 / a₀) 0 v p q :=
      hSumC1.trans hcost.symm
    have hmin : H.regularizedExtendedAction first (H.activeStage t)
        t.val (3 / a₀) 0 v gamma =
        H.regularizedCost first (H.activeStage t) hle t.val (3 / a₀) 0 v p q := by
      have hext := H.regularizedExtendedAction_eq_sum_action first (H.activeStage t)
        (le_refl 0) hv.le hupperIcc hpastDomain gamma hInt (fun j => by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          exact hscalarClock j r hr (gamma j r))
      exact hext.trans hSumCost
    have hcrossAll (i : Fin H.eventCount) (hf : first ≤ i.castSucc)
        (hl : i.succ ≤ H.activeStage t) :
        (H.event i).RegularCrossing
          (gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time i.succ)))
          (gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time i.succ))) := by
      obtain ⟨hE, hrTerm, hqDeriv, hρ, hvE, hball, hδnode, hρnode, hlater, hderiv, hraw⟩ :=
        hdata i hf hl
      let hbox : 0 ≤ nodeE i ∧ 0 < nodeR i ∧ 0 < nodeQ i ∧ 0 < nodeRho i :=
        ⟨hE, hrTerm, hqDeriv, hρ⟩
      simp only [request, dite_eq_left hbox] at hδnode hlater hraw
      have hsmallAction : (∑ j : H.StageInterval first (H.activeStage t),
          H.stageRegularizedAction j.val t.val (gamma j)
            (H.regularizedStageStart t.val 0 j.val)
            (H.regularizedStageEnd t.val v j.val)) < nodeA i := by
        have hh := hsmall i hf hl
        rw [← hSumCost] at hh
        exact WithTop.coe_lt_coe.mp hh
      by_contra hbad
      obtain ⟨b, z, hcap⟩ :=
        ((H.event i).regularCrossing_or_cap_of_admissible_node
          (records i).old_eq_retained (hNodes i hf hl)).resolve_left hbad
      obtain ⟨Dbig, ζ, m, S, hRadius, hm, hζ, hcanonical, hscaleEq⟩ := hraw b
      have hpoint : gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
          (Real.sqrt (t.val - H.time i.succ)) = S.inclusion (S.witness.cap z) :=
        Sum.inl_injective (hcap.symm.trans (S.cap_eq z))
      have hstart : t.val - v ^ 2 < H.time i.succ := by
        let start : Icc (0 : ℝ) H.horizon :=
          ⟨t.val - v ^ 2, H.stageDomain_subset first hpastDomain⟩
        have hactive : H.activeStage start = first :=
          (H.mem_stageDomain_iff start first).mp hpastDomain
        by_contra hn
        have hi : i.succ ≤ first := by
          simpa only [hactive] using H.le_activeStage start i.succ (not_lt.mp hn)
        exact (not_le_of_gt (hf.trans_lt i.castSucc_lt_succ)) hi
      have hcanonicalCopy := hcanonical
      obtain ⟨_, _, _, _, _, _, _, hcapWindow⟩ := hcanonicalCopy
      obtain ⟨xPast, hxPast, hwindowPoint⟩ := hcapWindow z
      exact hwindowBarrier (nodeA i) (nodeE i) (nodeR i) (nodeQ i) (nodeRho i) hbox
        H parameters records hfixed hscalarInitial t first hle v hv.le hvE hpastDomain
        p hball gamma hC1 hInt hp hNodes hsmallAction.le i
        (hf.trans i.castSucc_le_succ) hl hstart.le hpc hδnode hρnode hlater hderiv
        b Dbig ζ m S hRadius hm hζ hcanonical hscaleEq
        ⟨xPast, hxPast.trans hRbirth, hwindowPoint.trans hpoint.symm⟩
    refine ⟨gamma, hC1, hAC, hInt, hp, hq, hNodes, hmin, hcrossAll, ?_⟩
    intro etaError hetaError
    exact H.exists_physical_cost_upper_support_of_attained_action_at_closed_pole first (H.activeStage t) hle
      hv hupperSupport hpast hscalar gamma hAC hInt hNodes
      (by simpa only [hp, hq] using hmin)
      (hC1 ⟨first, le_rfl, hle⟩).contMDiffAt hcrossAll hetaError

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_physical_cost_support_with_event_local_cap_exclusion_requests_at_closed_poles
    (a₀ c Rbirth : ℝ) (Cderiv : ℝ≥0)
    (ha₀ : 0 < a₀) (hc : 0 < c)
    (hRbirth : DifferentialGeometry.Geometry.Neck.transitionEnd ≤ Rbirth) :
    ∃ request : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℕ × ℝ,
      (∀ (Aact E rTerm qDeriv ρ : ℝ), 0 ≤ E → 0 < rTerm → 0 < qDeriv → 0 < ρ →
        let req := request Aact E rTerm qDeriv ρ
        0 < req.1 ∧ req.1 ≤ 1 / 2 ∧ 0 < req.2.1 ∧ Rbirth < req.2.1 ∧
          4 ≤ req.2.2.1 ∧ 0 < req.2.2.2) ∧
      (∀ (Aact E rTerm qDeriv ρ : ℝ), 0 ≤ E → 0 < rTerm → 0 < qDeriv → 0 < ρ →
        let req := request Aact E rTerm qDeriv ρ
    ∀ (H : ObservedHistory.{u}) (parameters : Surgery.Topology.CutoffParameters)
      (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      (∀ y, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
    ∀ (t : Icc (0 : ℝ) H.horizon)
      (first : Fin (H.eventCount + 1)) (hle : first ≤ H.activeStage t) (v : ℝ),
      0 ≤ v → v ≤ E → t.val - v ^ 2 ∈ H.stageDomain first →
    ∀ (pole : (H.stageAt t).Carrier), H.isParabolicallyRmControlledBall t pole rTerm →
    ∀ gamma : (j : H.StageInterval first (H.activeStage t)) → ℝ → (H.stage j.val).Carrier,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (gamma j)) →
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val t.val (gamma j)) volume
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) →
      gamma ⟨H.activeStage t, hle, le_rfl⟩ 0 = pole →
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ H.activeStage t),
        ∃ z : (H.event j).old,
          z.val.val = gamma ⟨j.castSucc, hf, j.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time j.succ)) ∧
          (H.event j).oldOutput z = gamma ⟨j.succ, hf.trans j.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time j.succ))) →
      (∑ j : H.StageInterval first (H.activeStage t),
        H.stageRegularizedAction j.val t.val (gamma j)
          (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ≤ Aact →
    ∀ (i : Fin H.eventCount) (hf : first ≤ i.succ) (hl : i.succ ≤ H.activeStage t),
      t.val - v ^ 2 ≤ H.time i.succ →
      parameters.recenterConstant ≤ c →
      parameters.delta (H.time i.succ) ≤ req.2.2.2 →
      parameters.neckRadius (H.time i.succ) ≤ ρ →
      (∀ j : Fin H.eventCount, i.succ ≤ j.castSucc → j.succ ≤ H.activeStage t →
        ∀ b, (records j).delta b ≤ req.2.2.2) →
      (∀ j : Fin (H.eventCount + 1), i.succ ≤ j → j ≤ H.activeStage t →
        ∀ y : (H.stage j).Carrier, ∀ s ∈ Ioo (H.time j) (H.stageEndTime j), s ≤ t.val →
          qDeriv < metricScalarAt (H.stageMetric j s) y →
          |derivWithin (fun u => metricScalarAt (H.stageMetric j u) y) (Iic s) s| ≤
            Cderiv * metricScalarAt (H.stageMetric j s) y ^ 2) →
      ∀ (b : (H.event i).RetainedBoundaryIndex) (Dbig ζ : ℝ) (m : ℕ)
        (S : (H.event i).PresentedStaticCap parameters.fixed Dbig m ζ b),
        req.2.1 ≤ Dbig → req.2.2.1 ≤ m → ζ ≤ req.1 → S.hasCanonicalWindow →
        S.neck.scale = ((records i).static b).neck.scale →
        gamma ⟨i.succ, hf, hl⟩ (Real.sqrt (t.val - H.time i.succ)) ∉
          S.window '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dbig | ‖z.val‖ ≤ Rbirth}
      ) ∧
    ∀ (H : ObservedHistory.{u}) (parameters : Surgery.Topology.CutoffParameters)
      (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      parameters.recenterConstant ≤ c →
      (∀ y, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
    ∀ (t : Icc (0 : ℝ) H.horizon)
      (first : Fin (H.eventCount + 1)) (hle : first ≤ H.activeStage t) (v : ℝ),
      0 < v →
      t.val - v ^ 2 ∈ Ioo (H.time first) (H.stageEndTime first) →
    ∀ (p : (H.stageAt t).Carrier)
      (nodeA nodeE nodeR nodeQ nodeRho : Fin H.eventCount → ℝ),
      (∀ (i : Fin H.eventCount) (_hf : first ≤ i.castSucc) (_hl : i.succ ≤ H.activeStage t),
        let req := request (nodeA i) (nodeE i) (nodeR i) (nodeQ i) (nodeRho i)
        0 ≤ nodeE i ∧ 0 < nodeR i ∧ 0 < nodeQ i ∧ 0 < nodeRho i ∧ v ≤ nodeE i ∧
        H.isParabolicallyRmControlledBall t p (nodeR i) ∧
        parameters.delta (H.time i.succ) ≤ req.2.2.2 ∧
        parameters.neckRadius (H.time i.succ) ≤ nodeRho i ∧
        (∀ j : Fin H.eventCount, i.succ ≤ j.castSucc → j.succ ≤ H.activeStage t →
          ∀ b, (records j).delta b ≤ req.2.2.2) ∧
        (∀ j : Fin (H.eventCount + 1), i.succ ≤ j → j ≤ H.activeStage t →
          ∀ y : (H.stage j).Carrier, ∀ s ∈ Ioo (H.time j) (H.stageEndTime j), s ≤ t.val →
            nodeQ i < metricScalarAt (H.stageMetric j s) y →
            |derivWithin (fun u => metricScalarAt (H.stageMetric j u) y) (Iic s) s| ≤
              Cderiv * metricScalarAt (H.stageMetric j s) y ^ 2) ∧
        (∀ b : (H.event i).RetainedBoundaryIndex,
          ∃ (Dbig ζ : ℝ) (m : ℕ)
            (S : (H.event i).PresentedStaticCap parameters.fixed Dbig m ζ b),
            req.2.1 ≤ Dbig ∧ req.2.2.1 ≤ m ∧ ζ ≤ req.1 ∧ S.hasCanonicalWindow ∧
            S.neck.scale = ((records i).static b).neck.scale)) →
    ∀ q : (H.stage first).Carrier,
      H.regularizedCost first (H.activeStage t) hle t.val (3 / a₀) 0 v p q ≠ ⊤ →
      (∀ (i : Fin H.eventCount), first ≤ i.castSucc → i.succ ≤ H.activeStage t →
        H.regularizedCost first (H.activeStage t) hle t.val (3 / a₀) 0 v p q <
          (nodeA i : WithTop ℝ)) →
    ∃ gamma : (j : H.StageInterval first (H.activeStage t)) → ℝ → (H.stage j.val).Carrier,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (gamma j)) ∧
      (∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma j)
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ∧
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val t.val (gamma j)) volume
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ∧
      gamma ⟨H.activeStage t, hle, le_rfl⟩ 0 = p ∧
      gamma ⟨first, le_rfl, hle⟩ v = q ∧
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ H.activeStage t),
        ∃ z : (H.event i).old,
          z.val.val = gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time i.succ)) ∧
          (H.event i).oldOutput z = gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time i.succ))) ∧
      H.regularizedExtendedAction first (H.activeStage t) t.val (3 / a₀) 0 v gamma =
        H.regularizedCost first (H.activeStage t) hle t.val (3 / a₀) 0 v p q ∧
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ H.activeStage t),
        (H.event i).RegularCrossing
          (gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time i.succ)))
          (gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time i.succ)))) ∧
    ∀ etaError : ℝ, 0 < etaError →
    let jf : H.StageInterval first (H.activeStage t) := ⟨first, le_rfl, hle⟩;
    let jl : H.StageInterval first (H.activeStage t) := ⟨H.activeStage t, hle, le_rfl⟩;
    let q := gamma jf v;
    let Loriginal := ∑ x : H.StageInterval first (H.activeStage t),
      H.stageRegularizedAction x.val t.val (gamma x)
        (H.regularizedStageStart t.val 0 x.val) (H.regularizedStageEnd t.val v x.val);
    let gOriginal := H.stageMetric first (t.val - v ^ 2);
    let Vorig : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q := DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (gamma jf) v;
    let Roriginal := metricScalarAt gOriginal q;
    ∃ (U : Set ((H.stage first).Carrier × ℝ)) (F : (H.stage first).Carrier × ℝ → ℝ),
      IsOpen U ∧ (q, v) ∈ U ∧
      ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 F U ∧
      F (q, v) = Loriginal ∧
      H.regularizedCost first (H.activeStage t) hle t.val (3 / a₀) 0 v (gamma jl 0) q = (F (q, v) : WithTop ℝ) ∧
      (∀ z ∈ U, H.regularizedCost first (H.activeStage t) hle t.val (3 / a₀) 0 z.2 (gamma jl 0) z.1 ≤
        (F z : WithTop ℝ)) ∧
      gradientFun gOriginal (fun y => F (y, v)) q = Vorig ∧
      HasDerivAt (fun w => F (q, w))
        (2 * v ^ 2 * Roriginal - (1 / 2 : ℝ) * gOriginal.inner q Vorig Vorig) v ∧
      laplacian (leviCivitaConnection gOriginal) gOriginal (fun y => F (y, v)) q <
        3 / v - v * Roriginal - Loriginal / (2 * v ^ 2) +
          gOriginal.inner q Vorig Vorig / (4 * v) + etaError / (2 * v) ∧
    let Omega : Set ((H.stage first).Carrier × ℝ) :=
      {z | z.2 < t.val ∧ z.2 ∈ Ioo (H.time first) (H.stageEndTime first) ∧
        (z.1, Real.sqrt (t.val - z.2)) ∈ U};
    let Aphys : (H.stage first).Carrier × ℝ → ℝ :=
      fun z => 2 * Real.sqrt (t.val - z.2) * F (z.1, Real.sqrt (t.val - z.2));
    IsOpen Omega ∧ (q, t.val - v ^ 2) ∈ Omega ∧
      ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 Aphys Omega ∧
      Aphys (q, t.val - v ^ 2) = 2 * v * Loriginal ∧
      (∀ z ∈ Omega, ∃ cost : ℝ,
        H.regularizedCost first (H.activeStage t) hle t.val (3 / a₀) 0 (Real.sqrt (t.val - z.2))
          (gamma jl 0) z.1 = (cost : WithTop ℝ) ∧
        2 * Real.sqrt (t.val - z.2) * cost ≤ Aphys z) ∧
      H.regularizedCost first (H.activeStage t) hle t.val (3 / a₀) 0
        (Real.sqrt (t.val - (t.val - v ^ 2))) (gamma jl 0) q = (Loriginal : WithTop ℝ) ∧
      gradientFun gOriginal (fun y => Aphys (y, t.val - v ^ 2)) q = (2 * v) • Vorig ∧
      HasDerivAt (fun t => Aphys (q, t))
        (-Loriginal / v - 2 * v ^ 2 * Roriginal + gOriginal.inner q Vorig Vorig / 2)
        (t.val - v ^ 2) ∧
      laplacian (leviCivitaConnection gOriginal) gOriginal (fun y => Aphys (y, t.val - v ^ 2)) q =
        2 * v * laplacian (leviCivitaConnection gOriginal) gOriginal (fun y => F (y, v)) q ∧
      -6 - etaError < deriv (fun t => Aphys (q, t)) (t.val - v ^ 2) -
        laplacian (leviCivitaConnection gOriginal) gOriginal (fun y => Aphys (y, t.val - v ^ 2)) q := by
  obtain ⟨request, hmargin, _hwindowScale, hwindow, hsupport⟩ :=
    exists_physical_cost_support_with_event_local_cap_exclusion_requests_at_closed_poles_with_window_scale_bound.{u}
      a₀ c Rbirth Cderiv ha₀ hc hRbirth
  exact ⟨request, hmargin, hwindow, hsupport⟩

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
private theorem exists_physical_cost_support_with_event_local_cap_exclusion_requests
    (a₀ c Rbirth : ℝ) (Cderiv : ℝ≥0)
    (ha₀ : 0 < a₀) (hc : 0 < c)
    (hRbirth : DifferentialGeometry.Geometry.Neck.transitionEnd ≤ Rbirth) :
    ∃ request : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℕ × ℝ,
      (∀ (Aact E rTerm qDeriv ρ : ℝ), 0 ≤ E → 0 < rTerm → 0 < qDeriv → 0 < ρ →
        let req := request Aact E rTerm qDeriv ρ
        0 < req.1 ∧ req.1 ≤ 1 / 2 ∧ 0 < req.2.1 ∧ Rbirth < req.2.1 ∧
          4 ≤ req.2.2.1 ∧ 0 < req.2.2.2) ∧
      (∀ (Aact E rTerm qDeriv ρ : ℝ), 0 ≤ E → 0 < rTerm → 0 < qDeriv → 0 < ρ →
        let req := request Aact E rTerm qDeriv ρ
    ∀ (H : ObservedHistory.{u}) (parameters : Surgery.Topology.CutoffParameters)
      (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      (∀ y, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
    ∀ (t : Icc (0 : ℝ) H.horizon)
      (first : Fin (H.eventCount + 1)) (hle : first ≤ H.activeStage t) (v : ℝ),
      0 ≤ v → v ≤ E → t.val - v ^ 2 ∈ H.stageDomain first →
    ∀ (pole : (H.stageAt t).Carrier), H.isParabolicallyRmControlledBall t pole rTerm →
    ∀ gamma : (j : H.StageInterval first (H.activeStage t)) → ℝ → (H.stage j.val).Carrier,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (gamma j)) →
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val t.val (gamma j)) volume
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) →
      gamma ⟨H.activeStage t, hle, le_rfl⟩ 0 = pole →
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ H.activeStage t),
        ∃ z : (H.event j).old,
          z.val.val = gamma ⟨j.castSucc, hf, j.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time j.succ)) ∧
          (H.event j).oldOutput z = gamma ⟨j.succ, hf.trans j.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time j.succ))) →
      (∑ j : H.StageInterval first (H.activeStage t),
        H.stageRegularizedAction j.val t.val (gamma j)
          (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ≤ Aact →
    ∀ (i : Fin H.eventCount) (hf : first ≤ i.succ) (hl : i.succ ≤ H.activeStage t),
      t.val - v ^ 2 ≤ H.time i.succ →
      parameters.recenterConstant ≤ c →
      parameters.delta (H.time i.succ) ≤ req.2.2.2 →
      parameters.neckRadius (H.time i.succ) ≤ ρ →
      (∀ j : Fin H.eventCount, i.succ ≤ j.castSucc → j.succ ≤ H.activeStage t →
        ∀ b, (records j).delta b ≤ req.2.2.2) →
      (∀ j : Fin (H.eventCount + 1), i.succ ≤ j → j ≤ H.activeStage t →
        ∀ y : (H.stage j).Carrier, ∀ s ∈ Ioo (H.time j) (H.stageEndTime j), s ≤ t.val →
          qDeriv < metricScalarAt (H.stageMetric j s) y →
          |derivWithin (fun u => metricScalarAt (H.stageMetric j u) y) (Iic s) s| ≤
            Cderiv * metricScalarAt (H.stageMetric j s) y ^ 2) →
      ∀ (b : (H.event i).RetainedBoundaryIndex) (Dbig ζ : ℝ) (m : ℕ)
        (S : (H.event i).PresentedStaticCap parameters.fixed Dbig m ζ b),
        req.2.1 ≤ Dbig → req.2.2.1 ≤ m → ζ ≤ req.1 → S.hasCanonicalWindow →
        S.neck.scale = ((records i).static b).neck.scale →
        gamma ⟨i.succ, hf, hl⟩ (Real.sqrt (t.val - H.time i.succ)) ∉
          S.window '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dbig | ‖z.val‖ ≤ Rbirth}
      ) ∧
    ∀ (H : ObservedHistory.{u}) (parameters : Surgery.Topology.CutoffParameters)
      (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      parameters.recenterConstant ≤ c →
      (∀ y, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
    ∀ (t : Icc (0 : ℝ) H.horizon)
      (first : Fin (H.eventCount + 1)) (hle : first ≤ H.activeStage t) (v : ℝ),
      0 < v → H.time (H.activeStage t) < t.val →
      t.val - v ^ 2 ∈ Ioo (H.time first) (H.stageEndTime first) →
    ∀ (p : (H.stageAt t).Carrier)
      (nodeA nodeE nodeR nodeQ nodeRho : Fin H.eventCount → ℝ),
      (∀ (i : Fin H.eventCount) (_hf : first ≤ i.castSucc) (_hl : i.succ ≤ H.activeStage t),
        let req := request (nodeA i) (nodeE i) (nodeR i) (nodeQ i) (nodeRho i)
        0 ≤ nodeE i ∧ 0 < nodeR i ∧ 0 < nodeQ i ∧ 0 < nodeRho i ∧ v ≤ nodeE i ∧
        H.isParabolicallyRmControlledBall t p (nodeR i) ∧
        parameters.delta (H.time i.succ) ≤ req.2.2.2 ∧
        parameters.neckRadius (H.time i.succ) ≤ nodeRho i ∧
        (∀ j : Fin H.eventCount, i.succ ≤ j.castSucc → j.succ ≤ H.activeStage t →
          ∀ b, (records j).delta b ≤ req.2.2.2) ∧
        (∀ j : Fin (H.eventCount + 1), i.succ ≤ j → j ≤ H.activeStage t →
          ∀ y : (H.stage j).Carrier, ∀ s ∈ Ioo (H.time j) (H.stageEndTime j), s ≤ t.val →
            nodeQ i < metricScalarAt (H.stageMetric j s) y →
            |derivWithin (fun u => metricScalarAt (H.stageMetric j u) y) (Iic s) s| ≤
              Cderiv * metricScalarAt (H.stageMetric j s) y ^ 2) ∧
        (∀ b : (H.event i).RetainedBoundaryIndex,
          ∃ (Dbig ζ : ℝ) (m : ℕ)
            (S : (H.event i).PresentedStaticCap parameters.fixed Dbig m ζ b),
            req.2.1 ≤ Dbig ∧ req.2.2.1 ≤ m ∧ ζ ≤ req.1 ∧ S.hasCanonicalWindow ∧
            S.neck.scale = ((records i).static b).neck.scale)) →
    ∀ q : (H.stage first).Carrier,
      H.regularizedCost first (H.activeStage t) hle t.val (3 / a₀) 0 v p q ≠ ⊤ →
      (∀ (i : Fin H.eventCount), first ≤ i.castSucc → i.succ ≤ H.activeStage t →
        H.regularizedCost first (H.activeStage t) hle t.val (3 / a₀) 0 v p q <
          (nodeA i : WithTop ℝ)) →
    ∃ gamma : (j : H.StageInterval first (H.activeStage t)) → ℝ → (H.stage j.val).Carrier,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (gamma j)) ∧
      (∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma j)
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ∧
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val t.val (gamma j)) volume
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ∧
      gamma ⟨H.activeStage t, hle, le_rfl⟩ 0 = p ∧
      gamma ⟨first, le_rfl, hle⟩ v = q ∧
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ H.activeStage t),
        ∃ z : (H.event i).old,
          z.val.val = gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time i.succ)) ∧
          (H.event i).oldOutput z = gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time i.succ))) ∧
      H.regularizedExtendedAction first (H.activeStage t) t.val (3 / a₀) 0 v gamma =
        H.regularizedCost first (H.activeStage t) hle t.val (3 / a₀) 0 v p q ∧
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ H.activeStage t),
        (H.event i).RegularCrossing
          (gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time i.succ)))
          (gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time i.succ)))) ∧
    ∀ etaError : ℝ, 0 < etaError →
    let jf : H.StageInterval first (H.activeStage t) := ⟨first, le_rfl, hle⟩;
    let jl : H.StageInterval first (H.activeStage t) := ⟨H.activeStage t, hle, le_rfl⟩;
    let q := gamma jf v;
    let Loriginal := ∑ x : H.StageInterval first (H.activeStage t),
      H.stageRegularizedAction x.val t.val (gamma x)
        (H.regularizedStageStart t.val 0 x.val) (H.regularizedStageEnd t.val v x.val);
    let gOriginal := H.stageMetric first (t.val - v ^ 2);
    let Vorig : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q := DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (gamma jf) v;
    let Roriginal := metricScalarAt gOriginal q;
    ∃ (U : Set ((H.stage first).Carrier × ℝ)) (F : (H.stage first).Carrier × ℝ → ℝ),
      IsOpen U ∧ (q, v) ∈ U ∧
      ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 F U ∧
      F (q, v) = Loriginal ∧
      H.regularizedCost first (H.activeStage t) hle t.val (3 / a₀) 0 v (gamma jl 0) q = (F (q, v) : WithTop ℝ) ∧
      (∀ z ∈ U, H.regularizedCost first (H.activeStage t) hle t.val (3 / a₀) 0 z.2 (gamma jl 0) z.1 ≤
        (F z : WithTop ℝ)) ∧
      gradientFun gOriginal (fun y => F (y, v)) q = Vorig ∧
      HasDerivAt (fun w => F (q, w))
        (2 * v ^ 2 * Roriginal - (1 / 2 : ℝ) * gOriginal.inner q Vorig Vorig) v ∧
      laplacian (leviCivitaConnection gOriginal) gOriginal (fun y => F (y, v)) q <
        3 / v - v * Roriginal - Loriginal / (2 * v ^ 2) +
          gOriginal.inner q Vorig Vorig / (4 * v) + etaError / (2 * v) ∧
    let Omega : Set ((H.stage first).Carrier × ℝ) :=
      {z | z.2 < t.val ∧ z.2 ∈ Ioo (H.time first) (H.stageEndTime first) ∧
        (z.1, Real.sqrt (t.val - z.2)) ∈ U};
    let Aphys : (H.stage first).Carrier × ℝ → ℝ :=
      fun z => 2 * Real.sqrt (t.val - z.2) * F (z.1, Real.sqrt (t.val - z.2));
    IsOpen Omega ∧ (q, t.val - v ^ 2) ∈ Omega ∧
      ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 Aphys Omega ∧
      Aphys (q, t.val - v ^ 2) = 2 * v * Loriginal ∧
      (∀ z ∈ Omega, ∃ cost : ℝ,
        H.regularizedCost first (H.activeStage t) hle t.val (3 / a₀) 0 (Real.sqrt (t.val - z.2))
          (gamma jl 0) z.1 = (cost : WithTop ℝ) ∧
        2 * Real.sqrt (t.val - z.2) * cost ≤ Aphys z) ∧
      H.regularizedCost first (H.activeStage t) hle t.val (3 / a₀) 0
        (Real.sqrt (t.val - (t.val - v ^ 2))) (gamma jl 0) q = (Loriginal : WithTop ℝ) ∧
      gradientFun gOriginal (fun y => Aphys (y, t.val - v ^ 2)) q = (2 * v) • Vorig ∧
      HasDerivAt (fun t => Aphys (q, t))
        (-Loriginal / v - 2 * v ^ 2 * Roriginal + gOriginal.inner q Vorig Vorig / 2)
        (t.val - v ^ 2) ∧
      laplacian (leviCivitaConnection gOriginal) gOriginal (fun y => Aphys (y, t.val - v ^ 2)) q =
        2 * v * laplacian (leviCivitaConnection gOriginal) gOriginal (fun y => F (y, v)) q ∧
      -6 - etaError < deriv (fun t => Aphys (q, t)) (t.val - v ^ 2) -
        laplacian (leviCivitaConnection gOriginal) gOriginal (fun y => Aphys (y, t.val - v ^ 2)) q := by
  obtain ⟨request, hrequest, hwindow, hSupport⟩ :=
    exists_physical_cost_support_with_event_local_cap_exclusion_requests_at_closed_poles
      a₀ c Rbirth Cderiv ha₀ hc hRbirth
  refine ⟨request, hrequest, hwindow, ?_⟩
  intro H parameters records hpc hfixed hscalarInitial t first hle v hv _hpole
  exact hSupport H parameters records hpc hfixed hscalarInitial t first hle v hv

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_physical_cost_support_with_event_local_cap_requests
    (a₀ c Rbirth : ℝ) (Cderiv : ℝ≥0)
    (ha₀ : 0 < a₀) (hc : 0 < c)
    (hRbirth : DifferentialGeometry.Geometry.Neck.transitionEnd ≤ Rbirth) :
    ∃ request : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℕ × ℝ,
      (∀ (Aact E rTerm qDeriv ρ : ℝ), 0 ≤ E → 0 < rTerm → 0 < qDeriv → 0 < ρ →
        0 < (request Aact E rTerm qDeriv ρ).1 ∧
        0 < (request Aact E rTerm qDeriv ρ).2.1 ∧
        0 < (request Aact E rTerm qDeriv ρ).2.2.2) ∧
    ∀ (H : ObservedHistory.{u}) (parameters : Surgery.Topology.CutoffParameters)
      (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      parameters.recenterConstant ≤ c →
      (∀ y, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
    ∀ (t : Icc (0 : ℝ) H.horizon)
      (first : Fin (H.eventCount + 1)) (hle : first ≤ H.activeStage t) (v : ℝ),
      0 < v → H.time (H.activeStage t) < t.val →
      t.val - v ^ 2 ∈ Ioo (H.time first) (H.stageEndTime first) →
    ∀ (p : (H.stageAt t).Carrier)
      (nodeA nodeE nodeR nodeQ nodeRho : Fin H.eventCount → ℝ),
      (∀ (i : Fin H.eventCount) (_hf : first ≤ i.castSucc) (_hl : i.succ ≤ H.activeStage t),
        let req := request (nodeA i) (nodeE i) (nodeR i) (nodeQ i) (nodeRho i)
        0 ≤ nodeE i ∧ 0 < nodeR i ∧ 0 < nodeQ i ∧ 0 < nodeRho i ∧ v ≤ nodeE i ∧
        H.isParabolicallyRmControlledBall t p (nodeR i) ∧
        parameters.delta (H.time i.succ) ≤ req.2.2.2 ∧
        parameters.neckRadius (H.time i.succ) ≤ nodeRho i ∧
        (∀ j : Fin H.eventCount, i.succ ≤ j.castSucc → j.succ ≤ H.activeStage t →
          ∀ b, (records j).delta b ≤ req.2.2.2) ∧
        (∀ j : Fin (H.eventCount + 1), i.succ ≤ j → j ≤ H.activeStage t →
          ∀ y : (H.stage j).Carrier, ∀ s ∈ Ioo (H.time j) (H.stageEndTime j), s ≤ t.val →
            nodeQ i < metricScalarAt (H.stageMetric j s) y →
            |derivWithin (fun u => metricScalarAt (H.stageMetric j u) y) (Iic s) s| ≤
              Cderiv * metricScalarAt (H.stageMetric j s) y ^ 2) ∧
        (∀ b : (H.event i).RetainedBoundaryIndex,
          ∃ (Dbig ζ : ℝ) (m : ℕ)
            (S : (H.event i).PresentedStaticCap parameters.fixed Dbig m ζ b),
            req.2.1 ≤ Dbig ∧ req.2.2.1 ≤ m ∧ ζ ≤ req.1 ∧ S.hasCanonicalWindow ∧
            S.neck.scale = ((records i).static b).neck.scale)) →
    ∀ q : (H.stage first).Carrier,
      H.regularizedCost first (H.activeStage t) hle t.val (3 / a₀) 0 v p q ≠ ⊤ →
      (∀ (i : Fin H.eventCount), first ≤ i.castSucc → i.succ ≤ H.activeStage t →
        H.regularizedCost first (H.activeStage t) hle t.val (3 / a₀) 0 v p q <
          (nodeA i : WithTop ℝ)) →
    ∃ gamma : (j : H.StageInterval first (H.activeStage t)) → ℝ → (H.stage j.val).Carrier,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (gamma j)) ∧
      (∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma j)
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ∧
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val t.val (gamma j)) volume
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ∧
      gamma ⟨H.activeStage t, hle, le_rfl⟩ 0 = p ∧
      gamma ⟨first, le_rfl, hle⟩ v = q ∧
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ H.activeStage t),
        ∃ z : (H.event i).old,
          z.val.val = gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time i.succ)) ∧
          (H.event i).oldOutput z = gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time i.succ))) ∧
      H.regularizedExtendedAction first (H.activeStage t) t.val (3 / a₀) 0 v gamma =
        H.regularizedCost first (H.activeStage t) hle t.val (3 / a₀) 0 v p q ∧
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ H.activeStage t),
        (H.event i).RegularCrossing
          (gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time i.succ)))
          (gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time i.succ)))) ∧
    ∀ etaError : ℝ, 0 < etaError →
    let jf : H.StageInterval first (H.activeStage t) := ⟨first, le_rfl, hle⟩;
    let jl : H.StageInterval first (H.activeStage t) := ⟨H.activeStage t, hle, le_rfl⟩;
    let q := gamma jf v;
    let Loriginal := ∑ x : H.StageInterval first (H.activeStage t),
      H.stageRegularizedAction x.val t.val (gamma x)
        (H.regularizedStageStart t.val 0 x.val) (H.regularizedStageEnd t.val v x.val);
    let gOriginal := H.stageMetric first (t.val - v ^ 2);
    let Vorig : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q := DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (gamma jf) v;
    let Roriginal := metricScalarAt gOriginal q;
    ∃ (U : Set ((H.stage first).Carrier × ℝ)) (F : (H.stage first).Carrier × ℝ → ℝ),
      IsOpen U ∧ (q, v) ∈ U ∧
      ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 F U ∧
      F (q, v) = Loriginal ∧
      H.regularizedCost first (H.activeStage t) hle t.val (3 / a₀) 0 v (gamma jl 0) q = (F (q, v) : WithTop ℝ) ∧
      (∀ z ∈ U, H.regularizedCost first (H.activeStage t) hle t.val (3 / a₀) 0 z.2 (gamma jl 0) z.1 ≤
        (F z : WithTop ℝ)) ∧
      gradientFun gOriginal (fun y => F (y, v)) q = Vorig ∧
      HasDerivAt (fun w => F (q, w))
        (2 * v ^ 2 * Roriginal - (1 / 2 : ℝ) * gOriginal.inner q Vorig Vorig) v ∧
      laplacian (leviCivitaConnection gOriginal) gOriginal (fun y => F (y, v)) q <
        3 / v - v * Roriginal - Loriginal / (2 * v ^ 2) +
          gOriginal.inner q Vorig Vorig / (4 * v) + etaError / (2 * v) ∧
    let Omega : Set ((H.stage first).Carrier × ℝ) :=
      {z | z.2 < t.val ∧ z.2 ∈ Ioo (H.time first) (H.stageEndTime first) ∧
        (z.1, Real.sqrt (t.val - z.2)) ∈ U};
    let Aphys : (H.stage first).Carrier × ℝ → ℝ :=
      fun z => 2 * Real.sqrt (t.val - z.2) * F (z.1, Real.sqrt (t.val - z.2));
    IsOpen Omega ∧ (q, t.val - v ^ 2) ∈ Omega ∧
      ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 Aphys Omega ∧
      Aphys (q, t.val - v ^ 2) = 2 * v * Loriginal ∧
      (∀ z ∈ Omega, ∃ cost : ℝ,
        H.regularizedCost first (H.activeStage t) hle t.val (3 / a₀) 0 (Real.sqrt (t.val - z.2))
          (gamma jl 0) z.1 = (cost : WithTop ℝ) ∧
        2 * Real.sqrt (t.val - z.2) * cost ≤ Aphys z) ∧
      H.regularizedCost first (H.activeStage t) hle t.val (3 / a₀) 0
        (Real.sqrt (t.val - (t.val - v ^ 2))) (gamma jl 0) q = (Loriginal : WithTop ℝ) ∧
      gradientFun gOriginal (fun y => Aphys (y, t.val - v ^ 2)) q = (2 * v) • Vorig ∧
      HasDerivAt (fun t => Aphys (q, t))
        (-Loriginal / v - 2 * v ^ 2 * Roriginal + gOriginal.inner q Vorig Vorig / 2)
        (t.val - v ^ 2) ∧
      laplacian (leviCivitaConnection gOriginal) gOriginal (fun y => Aphys (y, t.val - v ^ 2)) q =
        2 * v * laplacian (leviCivitaConnection gOriginal) gOriginal (fun y => F (y, v)) q ∧
      -6 - etaError < deriv (fun t => Aphys (q, t)) (t.val - v ^ 2) -
        laplacian (leviCivitaConnection gOriginal) gOriginal (fun y => Aphys (y, t.val - v ^ 2)) q := by
  obtain ⟨request, hmargin, _hwindow, hsupport⟩ :=
    exists_physical_cost_support_with_event_local_cap_exclusion_requests.{u}
      a₀ c Rbirth Cderiv ha₀ hc hRbirth
  refine ⟨request, ?_, hsupport⟩
  intro Aact E rTerm qDeriv ρ hE hrTerm hqDeriv hρ
  obtain ⟨hε, _hεhalf, hR, _hRbirthR, _hm, hδ⟩ :=
    hmargin Aact E rTerm qDeriv ρ hE hrTerm hqDeriv hρ
  exact ⟨hε, hR, hδ⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end

end

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff Topology BigOperators NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (exists_nonpositive_clock_upper_support)

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric in
theorem exists_distinct_pole_half_clock_support_with_event_local_cap_exclusion_requests_at_closed_poles_with_window_scale_bound
    (a₀ c Rbirth : ℝ) (Cderiv : ℝ≥0)
    (ha₀ : 0 < a₀) (hc : 0 < c)
    (hRbirth : DifferentialGeometry.Geometry.Neck.transitionEnd ≤ Rbirth) :
    ∃ request : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℕ × ℝ,
      (∀ (Aact E rTerm qDeriv ρ : ℝ), 0 ≤ E → 0 < rTerm → 0 < qDeriv → 0 < ρ →
        let req := request Aact E rTerm qDeriv ρ
        0 < req.1 ∧ req.1 ≤ 1 / 2 ∧ 0 < req.2.1 ∧ Rbirth < req.2.1 ∧
          4 ≤ req.2.2.1 ∧ 0 < req.2.2.2) ∧
      (∀ (Aact Ebound rTerm qDeriv ρ : ℝ),
    0 ≤ Ebound → 0 < rTerm → 0 < qDeriv → 0 < ρ →
  let req := request Aact Ebound rTerm qDeriv ρ
  ∀ {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (event : MetricCutCapEvent P Q a s)
    {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {Dbig ζ : ℝ} {m : ℕ},
    req.2.1 ≤ Dbig → req.2.2.1 ≤ m → ζ ≤ req.1 →
    ∀ {b : event.RetainedBoundaryIndex}
      (raw : event.PresentedStaticCap fixed Dbig m ζ b), raw.hasCanonicalWindow →
      ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dbig, ‖x.val‖ < Dbig → ∀ ell : ℝ,
        ell ^ 4 * normSq0S event.outputMetric (raw.window x) 4
          (metricRm04At event.outputMetric (raw.window x)) ≤ 1 →
        raw.neck.scale * ell ^ 2 ≤ 18) ∧
      (∀ (Aact E rTerm qDeriv ρ : ℝ), 0 ≤ E → 0 < rTerm → 0 < qDeriv → 0 < ρ →
        let req := request Aact E rTerm qDeriv ρ
    ∀ (H : ObservedHistory.{u}) (parameters : Surgery.Topology.CutoffParameters)
      (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      (∀ y, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
    ∀ (t : Icc (0 : ℝ) H.horizon)
      (first : Fin (H.eventCount + 1)) (hle : first ≤ H.activeStage t) (v : ℝ),
      0 ≤ v → v ≤ E → t.val - v ^ 2 ∈ H.stageDomain first →
    ∀ (pole : (H.stageAt t).Carrier), H.isParabolicallyRmControlledBall t pole rTerm →
    ∀ gamma : (j : H.StageInterval first (H.activeStage t)) → ℝ → (H.stage j.val).Carrier,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (gamma j)) →
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val t.val (gamma j)) volume
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) →
      gamma ⟨H.activeStage t, hle, le_rfl⟩ 0 = pole →
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ H.activeStage t),
        ∃ z : (H.event j).old,
          z.val.val = gamma ⟨j.castSucc, hf, j.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time j.succ)) ∧
          (H.event j).oldOutput z = gamma ⟨j.succ, hf.trans j.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time j.succ))) →
      (∑ j : H.StageInterval first (H.activeStage t),
        H.stageRegularizedAction j.val t.val (gamma j)
          (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ≤ Aact →
    ∀ (i : Fin H.eventCount) (hf : first ≤ i.succ) (hl : i.succ ≤ H.activeStage t),
      t.val - v ^ 2 ≤ H.time i.succ →
      parameters.recenterConstant ≤ c →
      parameters.delta (H.time i.succ) ≤ req.2.2.2 →
      parameters.neckRadius (H.time i.succ) ≤ ρ →
      (∀ j : Fin H.eventCount, i.succ ≤ j.castSucc → j.succ ≤ H.activeStage t →
        ∀ b, (records j).delta b ≤ req.2.2.2) →
      (∀ j : Fin (H.eventCount + 1), i.succ ≤ j → j ≤ H.activeStage t →
        ∀ y : (H.stage j).Carrier, ∀ s ∈ Ioo (H.time j) (H.stageEndTime j), s ≤ t.val →
          qDeriv < metricScalarAt (H.stageMetric j s) y →
          |derivWithin (fun u => metricScalarAt (H.stageMetric j u) y) (Iic s) s| ≤
            Cderiv * metricScalarAt (H.stageMetric j s) y ^ 2) →
      ∀ (b : (H.event i).RetainedBoundaryIndex) (Dbig ζ : ℝ) (m : ℕ)
        (S : (H.event i).PresentedStaticCap parameters.fixed Dbig m ζ b),
        req.2.1 ≤ Dbig → req.2.2.1 ≤ m → ζ ≤ req.1 → S.hasCanonicalWindow →
        S.neck.scale = ((records i).static b).neck.scale →
        gamma ⟨i.succ, hf, hl⟩ (Real.sqrt (t.val - H.time i.succ)) ∉
          S.window '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dbig | ‖z.val‖ ≤ Rbirth}
      ) ∧
    ∀ (H : ObservedHistory.{u}) (parameters : Surgery.Topology.CutoffParameters)
      (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      parameters.recenterConstant ≤ c →
      (∀ y, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
    ∀ (t : Icc (0 : ℝ) H.horizon) (p x : (H.stageAt t).Carrier) (r A : ℝ),
      0 < r → 1 ≤ A → 2 * r ^ 2 < t.val →
      H.isParabolicallyRmControlledBall t p r →
    ∀ (aSeed : Icc (0 : ℝ) H.horizon) (hSeedTime : aSeed ≤ t),
      (aSeed : ℝ) = t.val - r ^ 2 →
    ∀ seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
      (H.activeStage_mono hSeedTime) p,
    let C := DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.bound
      (2 * A + 160 * DifferentialGeometry.Analysis.Calculus.Cutoff.Profile.derivBound ^ 2 + 3 / 40)
    let D := Real.exp (C / 2 + 32 / Real.sqrt 2) + 1
    ∀ (a : Icc (0 : ℝ) H.horizon) (has : aSeed ≤ a) (hat : a ≤ t) (v : ℝ),
      0 < v → v ^ 2 ≤ r ^ 2 / 2 → (a : ℝ) = t.val - v ^ 2 →
      t.val - v ^ 2 ∈ Ioo (H.time (H.activeStage a)) (H.stageEndTime (H.activeStage a)) →
    let first := H.activeStage a
    let last := H.activeStage t
    let hle := H.activeStage_mono hat
    let O := seedTrace.point first (H.activeStage_mono has) hle
    ∀ (nodeA nodeE nodeR nodeQ nodeRho : Fin H.eventCount → ℝ),
      (∀ (i : Fin H.eventCount) (_hf : first ≤ i.castSucc) (_hl : i.succ ≤ H.activeStage t),
        let req := request (nodeA i) (nodeE i) (nodeR i) (nodeQ i) (nodeRho i)
        0 ≤ nodeE i ∧ 0 < nodeR i ∧ 0 < nodeQ i ∧ 0 < nodeRho i ∧ v ≤ nodeE i ∧
        H.isParabolicallyRmControlledBall t x (nodeR i) ∧
        parameters.delta (H.time i.succ) ≤ req.2.2.2 ∧
        parameters.neckRadius (H.time i.succ) ≤ nodeRho i ∧
        (∀ j : Fin H.eventCount, i.succ ≤ j.castSucc → j.succ ≤ H.activeStage t →
          ∀ b, (records j).delta b ≤ req.2.2.2) ∧
        (∀ j : Fin (H.eventCount + 1), i.succ ≤ j → j ≤ H.activeStage t →
          ∀ y : (H.stage j).Carrier, ∀ s ∈ Ioo (H.time j) (H.stageEndTime j), s ≤ t.val →
            nodeQ i < metricScalarAt (H.stageMetric j s) y →
            |derivWithin (fun u => metricScalarAt (H.stageMetric j u) y) (Iic s) s| ≤
              Cderiv * metricScalarAt (H.stageMetric j s) y ^ 2) ∧
        (∀ b : (H.event i).RetainedBoundaryIndex,
          ∃ (Dbig ζ : ℝ) (m : ℕ)
            (S : (H.event i).PresentedStaticCap parameters.fixed Dbig m ζ b),
            req.2.1 ≤ Dbig ∧ req.2.2.1 ≤ m ∧ ζ ≤ req.1 ∧ S.hasCanonicalWindow ∧
            S.neck.scale = ((records i).static b).neck.scale)) →
      (∀ (i : Fin H.eventCount), first ≤ i.castSucc → i.succ ≤ last →
        D * r ≤ nodeA i) →
    ∀ q : (H.stage first).Carrier,
      (∀ y : (H.stage first).Carrier,
        H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O q ≤
          H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O y) →
      H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O q ≤
        ((2 * r * v * D : ℝ) : WithTop ℝ) →
    ∃ L : ℝ,
      H.regularizedCost first last hle t.val (3 / a₀) 0 v x q = (L : WithTop ℝ) ∧
      L ≤ (D - 1) * r ∧
      (∀ (i : Fin H.eventCount), first ≤ i.castSucc → i.succ ≤ last → L < nodeA i) ∧
      riemannianEDistOf (H.stageMetric first (t.val - v ^ 2)) O q <
        ENNReal.ofReal (r * (A * (1 - 2 * v ^ 2 / r ^ 2) + 1 / 10)) ∧
    ∃ gamma : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (gamma j)) ∧
      (∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma j)
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ∧
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val t.val (gamma j)) volume
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ∧
      gamma ⟨last, hle, le_rfl⟩ 0 = x ∧
    ∃ hEnd : gamma ⟨first, le_rfl, hle⟩ v = q,
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        ∃ z : (H.event i).old,
          z.val.val = gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time i.succ)) ∧
          (H.event i).oldOutput z = gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time i.succ))) ∧
      H.regularizedExtendedAction first last t.val (3 / a₀) 0 v gamma = (L : WithTop ℝ) ∧
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        (H.event i).RegularCrossing
          (gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time i.succ)))
          (gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time i.succ)))) ∧
      let g := H.stageMetric first (t.val - v ^ 2)
      let V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q :=
        Eq.mp (congrArg (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) hEnd)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (gamma ⟨first, le_rfl, hle⟩) v)
      let R := metricScalarAt g q
      ∃ (U : Set ((H.stage first).Carrier × ℝ)) (F : (H.stage first).Carrier × ℝ → ℝ),
        IsOpen U ∧ (q, v) ∈ U ∧
        ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 F U ∧ F (q, v) = L ∧
        (∀ z ∈ U, H.regularizedCost first last hle t.val (3 / a₀) 0 z.2 x z.1 ≤
          (F z : WithTop ℝ)) ∧
        gradientFun g (fun y => F (y, v)) q = V ∧
        HasDerivAt (fun w => F (q, w))
          (2 * v ^ 2 * R - (1 / 2 : ℝ) * g.inner q V V) v ∧
        laplacian (leviCivitaConnection g) g (fun y => F (y, v)) q <
          3 / v - v * R - L / (2 * v ^ 2) + g.inner q V V / (4 * v) + 1 / (2 * v) ∧
        (∀ᶠ y in 𝓝 q, H.regularizedCost first last hle t.val (3 / a₀) 0 v x y ≠ ⊤) ∧
        let t0 := t.val - v ^ 2
        let actualArg : ℝ → (H.stage first).Carrier → ℝ := fun s y =>
          (riemannianEDistOf (H.stageMetric first s) O y).toReal / r -
            A * (1 - 2 * ((t.val - s) / r ^ 2))
        let actualWeighted : ℝ → (H.stage first).Carrier → ℝ := fun s y =>
          DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.value (actualArg s y) *
          (2 * Real.sqrt (t.val - s) *
            (H.regularizedCost first last hle t.val (3 / a₀) 0
              (Real.sqrt (t.val - s)) x y).untopD 0 + 2 * r * Real.sqrt (t.val - s))
        IsLocalMin (actualWeighted t0) q ∧
        ∃ W : (H.stage first).Carrier × ℝ → ℝ,
          W (q, t0) = actualWeighted t0 q ∧
          (∀ᶠ y in 𝓝 q, actualWeighted t0 y ≤ W (y, t0)) ∧
          (∀ᶠ s in 𝓝 t0, actualWeighted s q ≤ W (q, s)) ∧
          IsLocalMin (fun y => W (y, t0)) q ∧
          DifferentiableAt ℝ (fun s => W (q, s)) t0 ∧
          0 ≤ laplacian (leviCivitaConnection g) g (fun y => W (y, t0)) q ∧
          -(C / r ^ 2) * actualWeighted t0 q -
            (7 + r / v) * DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.value (actualArg t0 q) ≤
            deriv (fun s => W (q, s)) t0 -
              laplacian (leviCivitaConnection g) g (fun y => W (y, t0)) q ∧
        let M := H.tracedPhysicalWeightedMinimum aSeed t hSeedTime p x seedTrace (3 / a₀) r A
        let Mstage : ℝ → WithTop ℝ := fun w => sInf (Set.range
          (H.physicalWeightedCost first last hle t.val (3 / a₀) r A w x O))
        let m : ℝ → ℝ := fun w => (M w).untopD 0
        let f : ℝ → ℝ := fun w =>
          Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r) * m w / w
        (∀ᶠ w in 𝓝 v, M w = Mstage w) ∧
        M v = (actualWeighted t0 q : WithTop ℝ) ∧ m v = actualWeighted t0 q ∧
        (∀ᶠ w in 𝓝 v, M w ≠ ⊤ ∧ 0 ≤ m w ∧ m w ≤ W (q, t.val - w ^ 2)) ∧
        ∃ psi : ℝ → ℝ, ∃ d : ℝ,
          psi v = f v ∧ f ≤ᶠ[𝓝[>] v] psi ∧ HasDerivAt psi d v ∧ d ≤ 0 := by
  classical
  obtain ⟨request, hRequests⟩ :=
    exists_physical_cost_support_with_event_local_cap_exclusion_requests_at_closed_poles_with_window_scale_bound a₀ c Rbirth Cderiv ha₀ hc hRbirth
  have hrequest := hRequests.1
  have hwindowScale := hRequests.2.1
  have hwindow := hRequests.2.2.1
  have hSupport := hRequests.2.2.2
  refine ⟨request, hrequest, hwindowScale, hwindow, ?_⟩
  clear hrequest hwindowScale hwindow
  intro H parameters records hrecenter hfixed hscalar t p x r A hr hA hT hseed
    aSeed hSeedTime hSeedClock seedTrace C D a has hat v hv hhalf hclock hpast
    first last hle O nodeA nodeE nodeR nodeQ nodeRho hnode hfit q hminimum hbootstrap
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hvr : v < 3 * r / 4 := by
    apply (sq_lt_sq₀ hv.le (by positivity : 0 ≤ 3 * r / 4)).mp
    nlinarith only [hhalf, hr2]
  have hcube : 2 * v ^ 3 / r ^ 2 ≤ v := by
    apply (div_le_iff₀ hr2).mpr
    have hh := mul_le_mul_of_nonneg_right hhalf hv.le
    nlinarith only [hh]
  have hshifted (L : ℝ)
      (hL : H.regularizedCost first last hle t.val (3 / a₀) 0 v x q = (L : WithTop ℝ)) :
      0 < L + r := by
    have hlow := H.regularizedCost_ge_recent_half_time_of_cutoff_records records ha₀
      hfixed hscalar first last hle hr hv.le hhalf hT x q
    rw [hL] at hlow
    have hh := WithTop.coe_le_coe.mp hlow
    have hneg : -2 * v ^ 3 / r ^ 2 = -(2 * v ^ 3 / r ^ 2) := by ring
    linarith only [hh, hcube, hvr, hr, hneg]
  obtain ⟨hinside, L, hcost, hLbound, hcostD⟩ :=
    H.regularizedCost_lt_action_budget_of_weighted_bootstrap first last hle
      t.val (3 / a₀) r A v D x O q hr hv hshifted hbootstrap
  have hfiniteCost : H.regularizedCost first last hle t.val (3 / a₀) 0 v x q ≠ ⊤ := by
    rw [hcost]
    exact WithTop.coe_ne_top
  have hcostNode (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last) :
      H.regularizedCost first last hle t.val (3 / a₀) 0 v x q < (nodeA i : WithTop ℝ) :=
    hcostD.trans_le (WithTop.coe_le_coe.mpr (hfit i hf hl))
  have hLact (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last) :
      L < nodeA i := by
    have hh := hcostNode i hf hl
    rw [hcost] at hh
    exact WithTop.coe_lt_coe.mp hh
  refine ⟨L, hcost, hLbound, hLact, hinside, ?_⟩
  obtain ⟨gamma, hCurve⟩ :=
    hSupport H parameters records hrecenter hfixed hscalar t first hle v hv hpast
      x nodeA nodeE nodeR nodeQ nodeRho hnode q hfiniteCost hcostNode
  have hgamma := hCurve.1
  have hgammaAC := hCurve.2.1
  have hgammaInt := hCurve.2.2.1
  have hstart := hCurve.2.2.2.1
  obtain ⟨hend, hCurveEnd⟩ := hCurve.2.2.2.2
  have hnodes := hCurveEnd.1
  have hattain := hCurveEnd.2.1
  have hcross := hCurveEnd.2.2.1
  have hSupports := hCurveEnd.2.2.2
  clear hSupport hnode
  refine ⟨gamma, hgamma, hgammaAC, hgammaInt, hstart, hend, hnodes,
    hattain.trans hcost, hcross, ?_⟩
  clear hgamma hgammaAC hgammaInt hnodes hattain hcross
  have hstart' : gamma ⟨last, hle, le_rfl⟩ 0 = x := hstart
  have hend' : gamma ⟨first, le_rfl, hle⟩ v = q := hend
  obtain ⟨U, F, hFData⟩ := hSupports 1 (by norm_num)
  have hU := hFData.1
  have hqU := hFData.2.1
  have hFC2 := hFData.2.2.1
  have hFvalue := hFData.2.2.2.1
  have hcontact := hFData.2.2.2.2.1
  have hupper := hFData.2.2.2.2.2.1
  have hgradient := hFData.2.2.2.2.2.2.1
  have hclockJet := hFData.2.2.2.2.2.2.2.1
  have hlap := hFData.2.2.2.2.2.2.2.2.1
  clear hSupports
  have hqU' : (q, v) ∈ U := by
    have h := hqU
    rw [hend] at h
    exact h
  have hupper' : ∀ z ∈ U,
      H.regularizedCost first last hle t.val (3 / a₀) 0 z.2 x z.1 ≤ (F z : WithTop ℝ) := by
    have h := hupper
    rw [hstart] at h
    exact h
  have hcontact' : H.regularizedCost first last hle t.val (3 / a₀) 0 v x q =
      (F (q, v) : WithTop ℝ) := by
    have h := hcontact
    rw [hstart, hend] at h
    exact h
  have hFcontact : F (q, v) = L :=
    WithTop.coe_injective (hcontact'.symm.trans hcost)
  have hLoriginal : (∑ j : H.StageInterval first last,
      H.stageRegularizedAction j.val t.val (gamma j)
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) = L := by
    have hh : F (gamma ⟨first, le_rfl, hle⟩ v, v) = L := by
      rw [hend]
      exact hFcontact
    exact hFvalue.symm.trans hh
  let g := H.stageMetric first (t.val - v ^ 2)
  have hjetTransport (y : (H.stage first).Carrier)
      (hy : gamma ⟨first, le_rfl, hle⟩ v = y) :
      let Vy : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y :=
        Eq.mp (congrArg (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) hy)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (gamma ⟨first, le_rfl, hle⟩) v)
      gradientFun g (fun z => F (z, v)) y = Vy ∧
      HasDerivAt (fun w => F (y, w))
        (2 * v ^ 2 * metricScalarAt g y - (1 / 2 : ℝ) * g.inner y Vy Vy) v ∧
      laplacian (leviCivitaConnection g) g (fun z => F (z, v)) y <
        3 / v - v * metricScalarAt g y - L / (2 * v ^ 2) +
          g.inner y Vy Vy / (4 * v) + 1 / (2 * v) := by
    subst y
    dsimp only
    refine ⟨hgradient, hclockJet, ?_⟩
    have h := hlap
    rw [hLoriginal] at h
    exact h
  obtain ⟨hgradient', hclockJet', hlap'⟩ := hjetTransport q hend
  obtain ⟨hfinite, hlocalMin⟩ :=
    H.isLocalMin_physical_weighted_of_extended_minimum_and_same_support
      first last hle t.val (3 / a₀) r A hv x O q U F hU hqU' hupper' hinside hminimum
  refine ⟨U, F, hU, hqU', hFC2, hFcontact, hupper', hgradient', hclockJet', hlap', hfinite, ?_⟩
  let trace : Surgery.Topology.BackwardPointTrace H first last hle p :=
    seedTrace.restrictFirst (H.activeStage_mono has) hle
  have hSeedRicci := hseed.ricci_le_on_past_seed_core_on_half_clock H t a hat p r v
    hv hhalf hclock trace
  have hcostCurve := hcontact.trans (congrArg (fun ell : ℝ => (ell : WithTop ℝ)) hFvalue)
  have hroomCurve : 0 < (∑ j : H.StageInterval first last,
      H.stageRegularizedAction j.val t.val (gamma j)
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) + r := by
    rw [hLoriginal]
    exact hshifted L hcost
  have hinsideCurve : riemannianEDistOf (H.stageMetric first (t.val - v ^ 2)) O
      (gamma ⟨first, le_rfl, hle⟩ v) <
      ENNReal.ofReal (r * (A * (1 - 2 * ((t.val - (t.val - v ^ 2)) / r ^ 2)) + 1 / 10)) := by
    simpa only [hend, show t.val - (t.val - v ^ 2) = v ^ 2 by ring, mul_div_assoc]
      using hinside
  obtain ⟨W, hWRest⟩ :=
    H.exists_weighted_physical_history_support_on_half_seed_clock A 3 hA (by norm_num)
      first last hle t.val (3 / a₀) hv hpast gamma U F hU hqU hFC2 hFvalue hcostCurve
      hupper hgradient hclockJet (1 / (2 * v)) hlap r hr hhalf hroomCurve O hSeedRicci
      hinsideCurve (by simpa only [hstart', hend'] using hlocalMin)
  have hWcontact := hWRest.2.1
  have hWspace := hWRest.2.2.1
  have hWtime := hWRest.2.2.2.1
  have hWmin := hWRest.2.2.2.2.1
  have hWdiff := hWRest.2.2.2.2.2.1
  have hWlap := hWRest.2.2.2.2.2.2.1
  have hWheat := hWRest.2.2.2.2.2.2.2
  have herror : 2 * v * (1 / (2 * v)) = 1 := by field_simp [hv.ne']
  simp only [hstart', hend', herror, show (6 : ℝ) + 1 = 7 by norm_num]
    at hWcontact hWspace hWtime hWmin hWdiff hWlap hWheat
  let t0 := t.val - v ^ 2
  let actualArg : ℝ → (H.stage first).Carrier → ℝ := fun s y =>
    (riemannianEDistOf (H.stageMetric first s) O y).toReal / r -
      A * (1 - 2 * ((t.val - s) / r ^ 2))
  let actualWeighted : ℝ → (H.stage first).Carrier → ℝ := fun s y =>
    DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.value (actualArg s y) *
      (2 * Real.sqrt (t.val - s) *
        (H.regularizedCost first last hle t.val (3 / a₀) 0
          (Real.sqrt (t.val - s)) x y).untopD 0 + 2 * r * Real.sqrt (t.val - s))
  have hWheat' : -(C / r ^ 2) * actualWeighted t0 q -
      (7 + r / v) * DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.value (actualArg t0 q) ≤
      deriv (fun s => W (q, s)) t0 -
        laplacian (leviCivitaConnection g) g (fun y => W (y, t0)) q := by
    simpa only [C, add_assoc] using hWheat
  refine ⟨hlocalMin, W, hWcontact, hWspace, hWtime, hWmin, hWdiff, hWlap, hWheat', ?_⟩
  let M := H.tracedPhysicalWeightedMinimum aSeed t hSeedTime p x seedTrace (3 / a₀) r A
  let Mstage : ℝ → WithTop ℝ := fun w => sInf (Set.range
    (H.physicalWeightedCost first last hle t.val (3 / a₀) r A w x O))
  let m : ℝ → ℝ := fun w => (M w).untopD 0
  have hclockCont : ContinuousAt (fun w : ℝ => t.val - w ^ 2) v :=
    continuousAt_const.sub (continuousAt_id.pow 2)
  have hpastNear : ∀ᶠ w in 𝓝 v,
      t.val - w ^ 2 ∈ Ioo (H.time first) (H.stageEndTime first) :=
    hclockCont.eventually (Ioo_mem_nhds hpast.1 hpast.2)
  have hseedMargin : (aSeed : ℝ) < t.val - v ^ 2 := by
    rw [hSeedClock]
    nlinarith only [hhalf, hr2]
  have hseedNear : ∀ᶠ w in 𝓝 v, (aSeed : ℝ) < t.val - w ^ 2 :=
    hclockCont.eventually (Ioi_mem_nhds hseedMargin)
  have hMstage : ∀ᶠ w in 𝓝 v, M w = Mstage w := by
    filter_upwards [hpastNear, hseedNear] with w hpw hsw
    let aw : Icc (0 : ℝ) H.horizon :=
      ⟨t.val - w ^ 2, aSeed.property.1.trans hsw.le,
        (sub_le_self t.val (sq_nonneg w)).trans t.property.2⟩
    have hawt : aw ≤ t := sub_le_self t.val (sq_nonneg w)
    have hawseed : aSeed ≤ aw := hsw.le
    have hawDomain : (aw : ℝ) ∈ H.stageDomain first :=
      H.mem_stageDomain_of_mem_Ioo hpw
    have hstage : H.activeStage aw = first := (H.mem_stageDomain_iff aw first).mp hawDomain
    have hwhole (j : Fin (H.eventCount + 1))
        (hjs : H.activeStage aSeed ≤ j) (hjl : j ≤ last) (hj : j = first) :
        sInf (Set.range (H.physicalWeightedCost j last hjl t.val (3 / a₀) r A w x
          (seedTrace.point j hjs hjl))) = Mstage w := by
      subst j
      rfl
    dsimp only [M, tracedPhysicalWeightedMinimum]
    rw [dite_eq_left hsw.le]
    exact hwhole (H.activeStage aw) (H.activeStage_mono hawseed)
      (H.activeStage_mono hawt) hstage
  have h4v : 4 * v ^ 2 < t.val := by nlinarith only [hhalf, hT]
  have h4Cont : ContinuousAt (fun w : ℝ => 4 * w ^ 2) v :=
    continuousAt_const.mul (continuousAt_id.pow 2)
  have h4Near : ∀ᶠ w in 𝓝 v, 4 * w ^ 2 < t.val :=
    h4Cont.eventually (Iio_mem_nhds h4v)
  have hclockNear : ∀ᶠ w in 𝓝 v, 0 < w ∧ w < 3 * r / 4 := Ioo_mem_nhds hv hvr
  have hnonnegative (w : ℝ) (hw : 0 < w) (hwr : w < 3 * r / 4)
      (h4w : 4 * w ^ 2 < t.val) (y : (H.stage first).Carrier) :
      (0 : WithTop ℝ) ≤ H.physicalWeightedCost first last hle t.val (3 / a₀) r A w x O y := by
    unfold physicalWeightedCost
    dsimp only
    split_ifs with hins
    · have harg : (riemannianEDistOf (H.stageMetric first (t.val - w ^ 2)) O y).toReal / r -
          A * (1 - 2 * w ^ 2 / r ^ 2) < 1 / 10 := by
        have hd := ENNReal.toReal_lt_of_lt_ofReal hins
        apply (sub_lt_iff_lt_add).mpr
        apply (div_lt_iff₀ hr).mpr
        exact hd.trans_eq (by ring)
      have hphi := DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.pos harg
      generalize hc : H.regularizedCost first last hle t.val (3 / a₀) 0 w x y = cost
      cases cost using WithTop.recTopCoe with
      | top => simp only [WithTop.map_top]; exact le_top
      | coe ell =>
        have hlow := H.regularizedCost_ge_neg_clock_of_recent records ha₀ hfixed hscalar
          first last hle t.val w hw h4w x y
        rw [hc] at hlow
        have hlowReal : -w ≤ ell := WithTop.coe_le_coe.mp hlow
        have hroom : 0 ≤ ell + r := by linarith only [hlowReal, hwr, hr]
        have hz : 0 ≤ 2 * w * ell + 2 * r * w := by
          exact (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hw.le)
            hroom).trans_eq (by ring)
        rw [WithTop.map_coe]
        exact WithTop.coe_le_coe.mpr (mul_nonneg hphi.le hz)
    · exact le_top
  have hBdd (w : ℝ) (hw : 0 < w) (hwr : w < 3 * r / 4) (h4w : 4 * w ^ 2 < t.val) :
      BddBelow (Set.range (H.physicalWeightedCost first last hle t.val (3 / a₀) r A w x O)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact hnonnegative w hw hwr h4w y
  have hRange (w : ℝ) : (Set.range
      (H.physicalWeightedCost first last hle t.val (3 / a₀) r A w x O)).Nonempty :=
    ⟨_, Set.mem_range_self q⟩
  have hValue (w : ℝ) (hw : 0 < w)
      (hinsidew : riemannianEDistOf (H.stageMetric first (t.val - w ^ 2)) O q <
        ENNReal.ofReal (r * (A * (1 - 2 * w ^ 2 / r ^ 2) + 1 / 10)))
      (hcostw : H.regularizedCost first last hle t.val (3 / a₀) 0 w x q ≠ ⊤) :
      H.physicalWeightedCost first last hle t.val (3 / a₀) r A w x O q =
        (actualWeighted (t.val - w ^ 2) q : WithTop ℝ) := by
    obtain ⟨ell, hell⟩ := WithTop.ne_top_iff_exists.mp hcostw
    unfold physicalWeightedCost
    rw [ite_eq_left hinsidew, ← hell, WithTop.map_coe]
    apply congrArg (fun z : ℝ => (z : WithTop ℝ))
    simp only [actualWeighted, actualArg,
      show t.val - (t.val - w ^ 2) = w ^ 2 by ring, Real.sqrt_sq hw.le,
      ← hell, WithTop.untopD_coe, mul_div_assoc]
  have hcostne : H.regularizedCost first last hle t.val (3 / a₀) 0 v x q ≠ ⊤ := hfiniteCost
  have hMstagev : Mstage v = (actualWeighted t0 q : WithTop ℝ) := by
    have hupperM : Mstage v ≤ H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O q :=
      csInf_le (hBdd v hv hvr h4v) (Set.mem_range_self q)
    have hlowerM : H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O q ≤ Mstage v := by
      apply le_csInf (hRange v)
      rintro _ ⟨y, rfl⟩
      exact hminimum y
    exact (le_antisymm hupperM hlowerM).trans (hValue v hv hinside hcostne)
  have hMv : M v = (actualWeighted t0 q : WithTop ℝ) :=
    (Filter.EventuallyEq.eq_of_nhds hMstage).trans hMstagev
  have hmv : m v = actualWeighted t0 q := by
    dsimp only [m]
    rw [hMv]
    rfl
  obtain ⟨G, hGmetric⟩ := H.exists_stage_incomingSlab_metric first (hpast.1.trans hpast.2)
  have htG : t0 ∈ (Analysis.TimeInterval.RealTimeInterval.closedOpen (H.time first)
      (H.stageEndTime first) G.lt).regular := hpast
  have hcomplete : RiemannianMetricComplete (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (G.flow.metric t0) :=
    RiemannianMetricComplete.of_compact _
  have hmetricCont := DifferentialGeometry.Geometry.Comparison.continuousAt_riemannianEDistOf
    G.flow.metric
    G.equation.smoothMetric.metricTensor_cont
    ((Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt).regular_mem_nhds htG) hcomplete O q
  have hdistCont : ContinuousAt
      (fun w : ℝ => riemannianEDistOf (H.stageMetric first (t.val - w ^ 2)) O q) v := by
    have hcomp : ContinuousAt
        (fun w : ℝ => riemannianEDistOf (G.flow.metric (t.val - w ^ 2)) O q) v :=
      ContinuousAt.comp
        (g := fun p : ℝ × (H.stage first).Carrier =>
          riemannianEDistOf (G.flow.metric p.1) O p.2)
        (f := fun w : ℝ => (t.val - w ^ 2, q)) (x := v) hmetricCont
        (hclockCont.prodMk continuousAt_const)
    simpa only [hGmetric] using hcomp
  have hthresholdCont : ContinuousAt
      (fun w : ℝ => ENNReal.ofReal (r * (A * (1 - 2 * w ^ 2 / r ^ 2) + 1 / 10))) v := by
    have hreal : ContinuousAt (fun w : ℝ => r * (A * (1 - 2 * w ^ 2 / r ^ 2) + 1 / 10)) v := by
      exact continuousAt_const.mul
        ((continuousAt_const.mul
          (continuousAt_const.sub
            ((continuousAt_const.mul (continuousAt_id.pow 2)).div_const (r ^ 2)))).add
          continuousAt_const)
    exact ENNReal.continuous_ofReal.continuousAt.comp hreal
  have hinsideNear := hdistCont.eventually_lt hthresholdCont hinside
  have hUNear : ∀ᶠ w in 𝓝 v, (q, w) ∈ U :=
    (continuousAt_const.prodMk continuousAt_id).eventually (hU.mem_nhds hqU')
  have hWNear : ∀ᶠ w in 𝓝 v,
      actualWeighted (t.val - w ^ 2) q ≤ W (q, t.val - w ^ 2) :=
    hclockCont.eventually hWtime
  have hNear : ∀ᶠ w in 𝓝 v,
      M w ≠ ⊤ ∧ 0 ≤ m w ∧ m w ≤ W (q, t.val - w ^ 2) := by
    filter_upwards [hinsideNear, hUNear, hclockNear, h4Near, hWNear, hMstage]
      with w hins hUw hw h4w hWw hStage
    have hcostw : H.regularizedCost first last hle t.val (3 / a₀) 0 w x q ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top (hupper' (q, w) hUw)
    have hMupper : M w ≤ (actualWeighted (t.val - w ^ 2) q : WithTop ℝ) := by
      rw [hStage]
      exact (csInf_le (hBdd w hw.1 hw.2 h4w) (Set.mem_range_self q)).trans_eq
        (hValue w hw.1 hins hcostw)
    have hMfin : M w ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hMupper
    have hMnonneg : (0 : WithTop ℝ) ≤ M w := by
      rw [hStage]
      apply le_csInf (hRange w)
      rintro _ ⟨y, rfl⟩
      exact hnonnegative w hw.1 hw.2 h4w y
    obtain ⟨value, hvalue⟩ := WithTop.ne_top_iff_exists.mp hMfin
    have hmw : m w = value := by
      dsimp only [m]
      rw [← hvalue]
      rfl
    rw [← hvalue] at hMnonneg hMupper
    refine ⟨hMfin, ?_, ?_⟩
    · rw [hmw]
      exact WithTop.coe_le_coe.mp hMnonneg
    · rw [hmw]
      exact (WithTop.coe_le_coe.mp hMupper).trans hWw
  have harg : actualArg t0 q < 1 / 10 := by
    have hd := ENNReal.toReal_lt_of_lt_ofReal hinside
    dsimp only [actualArg, t0]
    rw [show t.val - (t.val - v ^ 2) = v ^ 2 by ring]
    apply (sub_lt_iff_lt_add).mpr
    apply (div_lt_iff₀ hr).mpr
    exact hd.trans_eq (by ring)
  have hphi := DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.pos harg
  have hmformula : m v = 2 * v *
      DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.value (actualArg t0 q) * (L + r) := by
    rw [hmv]
    dsimp only [actualWeighted]
    rw [show t.val - t0 = v ^ 2 by dsimp only [t0]; ring, Real.sqrt_sq hv.le, hcost]
    simp only [WithTop.untopD_coe]
    ring
  have hLfloor : -(2 * v ^ 3 / r ^ 2) ≤ L := by
    have hh := H.regularizedCost_ge_recent_half_time_of_cutoff_records records ha₀ hfixed hscalar
      first last hle hr hv.le hhalf hT x q
    rw [hcost] at hh
    exact (le_of_eq (by ring)).trans (WithTop.coe_le_coe.mp hh)
  have hContactW : W (q, t.val - v ^ 2) = m v := hWcontact.trans hmv.symm
  have hUpperW : ∀ᶠ w in 𝓝[>] v, m w ≤ W (q, t.val - w ^ 2) :=
    (hNear.mono fun _ hw => hw.2.2).filter_mono nhdsWithin_le_nhds
  have hHeat : -(C / r ^ 2) * m v -
      (7 + r / v) * DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.value (actualArg t0 q) ≤
      deriv (fun s => W (q, s)) (t.val - v ^ 2) := by
    rw [hmv]
    exact hWheat'.trans (sub_le_self _ hWlap)
  obtain ⟨psi, d, hpsiContact, hpsiUpper, hpsiDeriv, hd⟩ :=
    exists_nonpositive_clock_upper_support t.val r C v L
      (DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.value (actualArg t0 q))
      m (fun s => W (q, s)) hr hv hhalf hphi hLfloor hmformula hContactW hUpperW hWdiff hHeat
  exact ⟨hMstage, hMv, hmv, hNear, psi, d, hpsiContact, hpsiUpper, hpsiDeriv, hd⟩

theorem exists_distinct_pole_half_clock_support_with_event_local_cap_exclusion_requests_at_closed_poles
    (a₀ c Rbirth : ℝ) (Cderiv : ℝ≥0)
    (ha₀ : 0 < a₀) (hc : 0 < c)
    (hRbirth : DifferentialGeometry.Geometry.Neck.transitionEnd ≤ Rbirth) :
    ∃ request : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℕ × ℝ,
      (∀ (Aact E rTerm qDeriv ρ : ℝ), 0 ≤ E → 0 < rTerm → 0 < qDeriv → 0 < ρ →
        let req := request Aact E rTerm qDeriv ρ
        0 < req.1 ∧ req.1 ≤ 1 / 2 ∧ 0 < req.2.1 ∧ Rbirth < req.2.1 ∧
          4 ≤ req.2.2.1 ∧ 0 < req.2.2.2) ∧
      (∀ (Aact E rTerm qDeriv ρ : ℝ), 0 ≤ E → 0 < rTerm → 0 < qDeriv → 0 < ρ →
        let req := request Aact E rTerm qDeriv ρ
    ∀ (H : ObservedHistory.{u}) (parameters : Surgery.Topology.CutoffParameters)
      (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      (∀ y, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
    ∀ (t : Icc (0 : ℝ) H.horizon)
      (first : Fin (H.eventCount + 1)) (hle : first ≤ H.activeStage t) (v : ℝ),
      0 ≤ v → v ≤ E → t.val - v ^ 2 ∈ H.stageDomain first →
    ∀ (pole : (H.stageAt t).Carrier), H.isParabolicallyRmControlledBall t pole rTerm →
    ∀ gamma : (j : H.StageInterval first (H.activeStage t)) → ℝ → (H.stage j.val).Carrier,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (gamma j)) →
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val t.val (gamma j)) volume
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) →
      gamma ⟨H.activeStage t, hle, le_rfl⟩ 0 = pole →
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ H.activeStage t),
        ∃ z : (H.event j).old,
          z.val.val = gamma ⟨j.castSucc, hf, j.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time j.succ)) ∧
          (H.event j).oldOutput z = gamma ⟨j.succ, hf.trans j.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time j.succ))) →
      (∑ j : H.StageInterval first (H.activeStage t),
        H.stageRegularizedAction j.val t.val (gamma j)
          (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ≤ Aact →
    ∀ (i : Fin H.eventCount) (hf : first ≤ i.succ) (hl : i.succ ≤ H.activeStage t),
      t.val - v ^ 2 ≤ H.time i.succ →
      parameters.recenterConstant ≤ c →
      parameters.delta (H.time i.succ) ≤ req.2.2.2 →
      parameters.neckRadius (H.time i.succ) ≤ ρ →
      (∀ j : Fin H.eventCount, i.succ ≤ j.castSucc → j.succ ≤ H.activeStage t →
        ∀ b, (records j).delta b ≤ req.2.2.2) →
      (∀ j : Fin (H.eventCount + 1), i.succ ≤ j → j ≤ H.activeStage t →
        ∀ y : (H.stage j).Carrier, ∀ s ∈ Ioo (H.time j) (H.stageEndTime j), s ≤ t.val →
          qDeriv < metricScalarAt (H.stageMetric j s) y →
          |derivWithin (fun u => metricScalarAt (H.stageMetric j u) y) (Iic s) s| ≤
            Cderiv * metricScalarAt (H.stageMetric j s) y ^ 2) →
      ∀ (b : (H.event i).RetainedBoundaryIndex) (Dbig ζ : ℝ) (m : ℕ)
        (S : (H.event i).PresentedStaticCap parameters.fixed Dbig m ζ b),
        req.2.1 ≤ Dbig → req.2.2.1 ≤ m → ζ ≤ req.1 → S.hasCanonicalWindow →
        S.neck.scale = ((records i).static b).neck.scale →
        gamma ⟨i.succ, hf, hl⟩ (Real.sqrt (t.val - H.time i.succ)) ∉
          S.window '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dbig | ‖z.val‖ ≤ Rbirth}
      ) ∧
    ∀ (H : ObservedHistory.{u}) (parameters : Surgery.Topology.CutoffParameters)
      (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      parameters.recenterConstant ≤ c →
      (∀ y, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
    ∀ (t : Icc (0 : ℝ) H.horizon) (p x : (H.stageAt t).Carrier) (r A : ℝ),
      0 < r → 1 ≤ A → 2 * r ^ 2 < t.val →
      H.isParabolicallyRmControlledBall t p r →
    ∀ (aSeed : Icc (0 : ℝ) H.horizon) (hSeedTime : aSeed ≤ t),
      (aSeed : ℝ) = t.val - r ^ 2 →
    ∀ seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
      (H.activeStage_mono hSeedTime) p,
    let C := DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.bound
      (2 * A + 160 * DifferentialGeometry.Analysis.Calculus.Cutoff.Profile.derivBound ^ 2 + 3 / 40)
    let D := Real.exp (C / 2 + 32 / Real.sqrt 2) + 1
    ∀ (a : Icc (0 : ℝ) H.horizon) (has : aSeed ≤ a) (hat : a ≤ t) (v : ℝ),
      0 < v → v ^ 2 ≤ r ^ 2 / 2 → (a : ℝ) = t.val - v ^ 2 →
      t.val - v ^ 2 ∈ Ioo (H.time (H.activeStage a)) (H.stageEndTime (H.activeStage a)) →
    let first := H.activeStage a
    let last := H.activeStage t
    let hle := H.activeStage_mono hat
    let O := seedTrace.point first (H.activeStage_mono has) hle
    ∀ (nodeA nodeE nodeR nodeQ nodeRho : Fin H.eventCount → ℝ),
      (∀ (i : Fin H.eventCount) (_hf : first ≤ i.castSucc) (_hl : i.succ ≤ H.activeStage t),
        let req := request (nodeA i) (nodeE i) (nodeR i) (nodeQ i) (nodeRho i)
        0 ≤ nodeE i ∧ 0 < nodeR i ∧ 0 < nodeQ i ∧ 0 < nodeRho i ∧ v ≤ nodeE i ∧
        H.isParabolicallyRmControlledBall t x (nodeR i) ∧
        parameters.delta (H.time i.succ) ≤ req.2.2.2 ∧
        parameters.neckRadius (H.time i.succ) ≤ nodeRho i ∧
        (∀ j : Fin H.eventCount, i.succ ≤ j.castSucc → j.succ ≤ H.activeStage t →
          ∀ b, (records j).delta b ≤ req.2.2.2) ∧
        (∀ j : Fin (H.eventCount + 1), i.succ ≤ j → j ≤ H.activeStage t →
          ∀ y : (H.stage j).Carrier, ∀ s ∈ Ioo (H.time j) (H.stageEndTime j), s ≤ t.val →
            nodeQ i < metricScalarAt (H.stageMetric j s) y →
            |derivWithin (fun u => metricScalarAt (H.stageMetric j u) y) (Iic s) s| ≤
              Cderiv * metricScalarAt (H.stageMetric j s) y ^ 2) ∧
        (∀ b : (H.event i).RetainedBoundaryIndex,
          ∃ (Dbig ζ : ℝ) (m : ℕ)
            (S : (H.event i).PresentedStaticCap parameters.fixed Dbig m ζ b),
            req.2.1 ≤ Dbig ∧ req.2.2.1 ≤ m ∧ ζ ≤ req.1 ∧ S.hasCanonicalWindow ∧
            S.neck.scale = ((records i).static b).neck.scale)) →
      (∀ (i : Fin H.eventCount), first ≤ i.castSucc → i.succ ≤ last →
        D * r ≤ nodeA i) →
    ∀ q : (H.stage first).Carrier,
      (∀ y : (H.stage first).Carrier,
        H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O q ≤
          H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O y) →
      H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O q ≤
        ((2 * r * v * D : ℝ) : WithTop ℝ) →
    ∃ L : ℝ,
      H.regularizedCost first last hle t.val (3 / a₀) 0 v x q = (L : WithTop ℝ) ∧
      L ≤ (D - 1) * r ∧
      (∀ (i : Fin H.eventCount), first ≤ i.castSucc → i.succ ≤ last → L < nodeA i) ∧
      riemannianEDistOf (H.stageMetric first (t.val - v ^ 2)) O q <
        ENNReal.ofReal (r * (A * (1 - 2 * v ^ 2 / r ^ 2) + 1 / 10)) ∧
    ∃ gamma : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (gamma j)) ∧
      (∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma j)
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ∧
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val t.val (gamma j)) volume
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ∧
      gamma ⟨last, hle, le_rfl⟩ 0 = x ∧
    ∃ hEnd : gamma ⟨first, le_rfl, hle⟩ v = q,
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        ∃ z : (H.event i).old,
          z.val.val = gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time i.succ)) ∧
          (H.event i).oldOutput z = gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time i.succ))) ∧
      H.regularizedExtendedAction first last t.val (3 / a₀) 0 v gamma = (L : WithTop ℝ) ∧
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        (H.event i).RegularCrossing
          (gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time i.succ)))
          (gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time i.succ)))) ∧
      let g := H.stageMetric first (t.val - v ^ 2)
      let V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q :=
        Eq.mp (congrArg (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) hEnd)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (gamma ⟨first, le_rfl, hle⟩) v)
      let R := metricScalarAt g q
      ∃ (U : Set ((H.stage first).Carrier × ℝ)) (F : (H.stage first).Carrier × ℝ → ℝ),
        IsOpen U ∧ (q, v) ∈ U ∧
        ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 F U ∧ F (q, v) = L ∧
        (∀ z ∈ U, H.regularizedCost first last hle t.val (3 / a₀) 0 z.2 x z.1 ≤
          (F z : WithTop ℝ)) ∧
        gradientFun g (fun y => F (y, v)) q = V ∧
        HasDerivAt (fun w => F (q, w))
          (2 * v ^ 2 * R - (1 / 2 : ℝ) * g.inner q V V) v ∧
        laplacian (leviCivitaConnection g) g (fun y => F (y, v)) q <
          3 / v - v * R - L / (2 * v ^ 2) + g.inner q V V / (4 * v) + 1 / (2 * v) ∧
        (∀ᶠ y in 𝓝 q, H.regularizedCost first last hle t.val (3 / a₀) 0 v x y ≠ ⊤) ∧
        let t0 := t.val - v ^ 2
        let actualArg : ℝ → (H.stage first).Carrier → ℝ := fun s y =>
          (riemannianEDistOf (H.stageMetric first s) O y).toReal / r -
            A * (1 - 2 * ((t.val - s) / r ^ 2))
        let actualWeighted : ℝ → (H.stage first).Carrier → ℝ := fun s y =>
          DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.value (actualArg s y) *
          (2 * Real.sqrt (t.val - s) *
            (H.regularizedCost first last hle t.val (3 / a₀) 0
              (Real.sqrt (t.val - s)) x y).untopD 0 + 2 * r * Real.sqrt (t.val - s))
        IsLocalMin (actualWeighted t0) q ∧
        ∃ W : (H.stage first).Carrier × ℝ → ℝ,
          W (q, t0) = actualWeighted t0 q ∧
          (∀ᶠ y in 𝓝 q, actualWeighted t0 y ≤ W (y, t0)) ∧
          (∀ᶠ s in 𝓝 t0, actualWeighted s q ≤ W (q, s)) ∧
          IsLocalMin (fun y => W (y, t0)) q ∧
          DifferentiableAt ℝ (fun s => W (q, s)) t0 ∧
          0 ≤ laplacian (leviCivitaConnection g) g (fun y => W (y, t0)) q ∧
          -(C / r ^ 2) * actualWeighted t0 q -
            (7 + r / v) * DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.value (actualArg t0 q) ≤
            deriv (fun s => W (q, s)) t0 -
              laplacian (leviCivitaConnection g) g (fun y => W (y, t0)) q ∧
        let M := H.tracedPhysicalWeightedMinimum aSeed t hSeedTime p x seedTrace (3 / a₀) r A
        let Mstage : ℝ → WithTop ℝ := fun w => sInf (Set.range
          (H.physicalWeightedCost first last hle t.val (3 / a₀) r A w x O))
        let m : ℝ → ℝ := fun w => (M w).untopD 0
        let f : ℝ → ℝ := fun w =>
          Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r) * m w / w
        (∀ᶠ w in 𝓝 v, M w = Mstage w) ∧
        M v = (actualWeighted t0 q : WithTop ℝ) ∧ m v = actualWeighted t0 q ∧
        (∀ᶠ w in 𝓝 v, M w ≠ ⊤ ∧ 0 ≤ m w ∧ m w ≤ W (q, t.val - w ^ 2)) ∧
        ∃ psi : ℝ → ℝ, ∃ d : ℝ,
          psi v = f v ∧ f ≤ᶠ[𝓝[>] v] psi ∧ HasDerivAt psi d v ∧ d ≤ 0 := by
  obtain ⟨request, hrequest⟩ :=
    exists_distinct_pole_half_clock_support_with_event_local_cap_exclusion_requests_at_closed_poles_with_window_scale_bound.{u}
      a₀ c Rbirth Cderiv ha₀ hc hRbirth
  exact ⟨request, hrequest.1, hrequest.2.2.1, hrequest.2.2.2⟩

theorem exists_distinct_pole_half_clock_support_with_event_local_cap_exclusion_requests
    (a₀ c Rbirth : ℝ) (Cderiv : ℝ≥0)
    (ha₀ : 0 < a₀) (hc : 0 < c)
    (hRbirth : DifferentialGeometry.Geometry.Neck.transitionEnd ≤ Rbirth) :
    ∃ request : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℕ × ℝ,
      (∀ (Aact E rTerm qDeriv ρ : ℝ), 0 ≤ E → 0 < rTerm → 0 < qDeriv → 0 < ρ →
        let req := request Aact E rTerm qDeriv ρ
        0 < req.1 ∧ req.1 ≤ 1 / 2 ∧ 0 < req.2.1 ∧ Rbirth < req.2.1 ∧
          4 ≤ req.2.2.1 ∧ 0 < req.2.2.2) ∧
      (∀ (Aact E rTerm qDeriv ρ : ℝ), 0 ≤ E → 0 < rTerm → 0 < qDeriv → 0 < ρ →
        let req := request Aact E rTerm qDeriv ρ
    ∀ (H : ObservedHistory.{u}) (parameters : Surgery.Topology.CutoffParameters)
      (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      (∀ y, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
    ∀ (t : Icc (0 : ℝ) H.horizon)
      (first : Fin (H.eventCount + 1)) (hle : first ≤ H.activeStage t) (v : ℝ),
      0 ≤ v → v ≤ E → t.val - v ^ 2 ∈ H.stageDomain first →
    ∀ (pole : (H.stageAt t).Carrier), H.isParabolicallyRmControlledBall t pole rTerm →
    ∀ gamma : (j : H.StageInterval first (H.activeStage t)) → ℝ → (H.stage j.val).Carrier,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (gamma j)) →
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val t.val (gamma j)) volume
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) →
      gamma ⟨H.activeStage t, hle, le_rfl⟩ 0 = pole →
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ H.activeStage t),
        ∃ z : (H.event j).old,
          z.val.val = gamma ⟨j.castSucc, hf, j.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time j.succ)) ∧
          (H.event j).oldOutput z = gamma ⟨j.succ, hf.trans j.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time j.succ))) →
      (∑ j : H.StageInterval first (H.activeStage t),
        H.stageRegularizedAction j.val t.val (gamma j)
          (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ≤ Aact →
    ∀ (i : Fin H.eventCount) (hf : first ≤ i.succ) (hl : i.succ ≤ H.activeStage t),
      t.val - v ^ 2 ≤ H.time i.succ →
      parameters.recenterConstant ≤ c →
      parameters.delta (H.time i.succ) ≤ req.2.2.2 →
      parameters.neckRadius (H.time i.succ) ≤ ρ →
      (∀ j : Fin H.eventCount, i.succ ≤ j.castSucc → j.succ ≤ H.activeStage t →
        ∀ b, (records j).delta b ≤ req.2.2.2) →
      (∀ j : Fin (H.eventCount + 1), i.succ ≤ j → j ≤ H.activeStage t →
        ∀ y : (H.stage j).Carrier, ∀ s ∈ Ioo (H.time j) (H.stageEndTime j), s ≤ t.val →
          qDeriv < metricScalarAt (H.stageMetric j s) y →
          |derivWithin (fun u => metricScalarAt (H.stageMetric j u) y) (Iic s) s| ≤
            Cderiv * metricScalarAt (H.stageMetric j s) y ^ 2) →
      ∀ (b : (H.event i).RetainedBoundaryIndex) (Dbig ζ : ℝ) (m : ℕ)
        (S : (H.event i).PresentedStaticCap parameters.fixed Dbig m ζ b),
        req.2.1 ≤ Dbig → req.2.2.1 ≤ m → ζ ≤ req.1 → S.hasCanonicalWindow →
        S.neck.scale = ((records i).static b).neck.scale →
        gamma ⟨i.succ, hf, hl⟩ (Real.sqrt (t.val - H.time i.succ)) ∉
          S.window '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dbig | ‖z.val‖ ≤ Rbirth}
      ) ∧
    ∀ (H : ObservedHistory.{u}) (parameters : Surgery.Topology.CutoffParameters)
      (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      parameters.recenterConstant ≤ c →
      (∀ y, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
    ∀ (t : Icc (0 : ℝ) H.horizon) (p x : (H.stageAt t).Carrier) (r A : ℝ),
      0 < r → 1 ≤ A → 2 * r ^ 2 < t.val →
      H.isParabolicallyRmControlledBall t p r →
    ∀ (aSeed : Icc (0 : ℝ) H.horizon) (hSeedTime : aSeed ≤ t),
      (aSeed : ℝ) = t.val - r ^ 2 →
    ∀ seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
      (H.activeStage_mono hSeedTime) p,
    let C := DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.bound
      (2 * A + 160 * DifferentialGeometry.Analysis.Calculus.Cutoff.Profile.derivBound ^ 2 + 3 / 40)
    let D := Real.exp (C / 2 + 32 / Real.sqrt 2) + 1
    ∀ (a : Icc (0 : ℝ) H.horizon) (has : aSeed ≤ a) (hat : a ≤ t) (v : ℝ),
      0 < v → v ^ 2 ≤ r ^ 2 / 2 → (a : ℝ) = t.val - v ^ 2 →
      H.time (H.activeStage t) < t.val →
      t.val - v ^ 2 ∈ Ioo (H.time (H.activeStage a)) (H.stageEndTime (H.activeStage a)) →
    let first := H.activeStage a
    let last := H.activeStage t
    let hle := H.activeStage_mono hat
    let O := seedTrace.point first (H.activeStage_mono has) hle
    ∀ (nodeA nodeE nodeR nodeQ nodeRho : Fin H.eventCount → ℝ),
      (∀ (i : Fin H.eventCount) (_hf : first ≤ i.castSucc) (_hl : i.succ ≤ H.activeStage t),
        let req := request (nodeA i) (nodeE i) (nodeR i) (nodeQ i) (nodeRho i)
        0 ≤ nodeE i ∧ 0 < nodeR i ∧ 0 < nodeQ i ∧ 0 < nodeRho i ∧ v ≤ nodeE i ∧
        H.isParabolicallyRmControlledBall t x (nodeR i) ∧
        parameters.delta (H.time i.succ) ≤ req.2.2.2 ∧
        parameters.neckRadius (H.time i.succ) ≤ nodeRho i ∧
        (∀ j : Fin H.eventCount, i.succ ≤ j.castSucc → j.succ ≤ H.activeStage t →
          ∀ b, (records j).delta b ≤ req.2.2.2) ∧
        (∀ j : Fin (H.eventCount + 1), i.succ ≤ j → j ≤ H.activeStage t →
          ∀ y : (H.stage j).Carrier, ∀ s ∈ Ioo (H.time j) (H.stageEndTime j), s ≤ t.val →
            nodeQ i < metricScalarAt (H.stageMetric j s) y →
            |derivWithin (fun u => metricScalarAt (H.stageMetric j u) y) (Iic s) s| ≤
              Cderiv * metricScalarAt (H.stageMetric j s) y ^ 2) ∧
        (∀ b : (H.event i).RetainedBoundaryIndex,
          ∃ (Dbig ζ : ℝ) (m : ℕ)
            (S : (H.event i).PresentedStaticCap parameters.fixed Dbig m ζ b),
            req.2.1 ≤ Dbig ∧ req.2.2.1 ≤ m ∧ ζ ≤ req.1 ∧ S.hasCanonicalWindow ∧
            S.neck.scale = ((records i).static b).neck.scale)) →
      (∀ (i : Fin H.eventCount), first ≤ i.castSucc → i.succ ≤ last →
        D * r ≤ nodeA i) →
    ∀ q : (H.stage first).Carrier,
      (∀ y : (H.stage first).Carrier,
        H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O q ≤
          H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O y) →
      H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O q ≤
        ((2 * r * v * D : ℝ) : WithTop ℝ) →
    ∃ L : ℝ,
      H.regularizedCost first last hle t.val (3 / a₀) 0 v x q = (L : WithTop ℝ) ∧
      L ≤ (D - 1) * r ∧
      (∀ (i : Fin H.eventCount), first ≤ i.castSucc → i.succ ≤ last → L < nodeA i) ∧
      riemannianEDistOf (H.stageMetric first (t.val - v ^ 2)) O q <
        ENNReal.ofReal (r * (A * (1 - 2 * v ^ 2 / r ^ 2) + 1 / 10)) ∧
    ∃ gamma : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (gamma j)) ∧
      (∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma j)
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ∧
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val t.val (gamma j)) volume
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ∧
      gamma ⟨last, hle, le_rfl⟩ 0 = x ∧
    ∃ hEnd : gamma ⟨first, le_rfl, hle⟩ v = q,
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        ∃ z : (H.event i).old,
          z.val.val = gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time i.succ)) ∧
          (H.event i).oldOutput z = gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time i.succ))) ∧
      H.regularizedExtendedAction first last t.val (3 / a₀) 0 v gamma = (L : WithTop ℝ) ∧
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        (H.event i).RegularCrossing
          (gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time i.succ)))
          (gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time i.succ)))) ∧
      let g := H.stageMetric first (t.val - v ^ 2)
      let V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q :=
        Eq.mp (congrArg (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) hEnd)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (gamma ⟨first, le_rfl, hle⟩) v)
      let R := metricScalarAt g q
      ∃ (U : Set ((H.stage first).Carrier × ℝ)) (F : (H.stage first).Carrier × ℝ → ℝ),
        IsOpen U ∧ (q, v) ∈ U ∧
        ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 F U ∧ F (q, v) = L ∧
        (∀ z ∈ U, H.regularizedCost first last hle t.val (3 / a₀) 0 z.2 x z.1 ≤
          (F z : WithTop ℝ)) ∧
        gradientFun g (fun y => F (y, v)) q = V ∧
        HasDerivAt (fun w => F (q, w))
          (2 * v ^ 2 * R - (1 / 2 : ℝ) * g.inner q V V) v ∧
        laplacian (leviCivitaConnection g) g (fun y => F (y, v)) q <
          3 / v - v * R - L / (2 * v ^ 2) + g.inner q V V / (4 * v) + 1 / (2 * v) ∧
        (∀ᶠ y in 𝓝 q, H.regularizedCost first last hle t.val (3 / a₀) 0 v x y ≠ ⊤) ∧
        let t0 := t.val - v ^ 2
        let actualArg : ℝ → (H.stage first).Carrier → ℝ := fun s y =>
          (riemannianEDistOf (H.stageMetric first s) O y).toReal / r -
            A * (1 - 2 * ((t.val - s) / r ^ 2))
        let actualWeighted : ℝ → (H.stage first).Carrier → ℝ := fun s y =>
          DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.value (actualArg s y) *
          (2 * Real.sqrt (t.val - s) *
            (H.regularizedCost first last hle t.val (3 / a₀) 0
              (Real.sqrt (t.val - s)) x y).untopD 0 + 2 * r * Real.sqrt (t.val - s))
        IsLocalMin (actualWeighted t0) q ∧
        ∃ W : (H.stage first).Carrier × ℝ → ℝ,
          W (q, t0) = actualWeighted t0 q ∧
          (∀ᶠ y in 𝓝 q, actualWeighted t0 y ≤ W (y, t0)) ∧
          (∀ᶠ s in 𝓝 t0, actualWeighted s q ≤ W (q, s)) ∧
          IsLocalMin (fun y => W (y, t0)) q ∧
          DifferentiableAt ℝ (fun s => W (q, s)) t0 ∧
          0 ≤ laplacian (leviCivitaConnection g) g (fun y => W (y, t0)) q ∧
          -(C / r ^ 2) * actualWeighted t0 q -
            (7 + r / v) * DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.value (actualArg t0 q) ≤
            deriv (fun s => W (q, s)) t0 -
              laplacian (leviCivitaConnection g) g (fun y => W (y, t0)) q ∧
        let M := H.tracedPhysicalWeightedMinimum aSeed t hSeedTime p x seedTrace (3 / a₀) r A
        let Mstage : ℝ → WithTop ℝ := fun w => sInf (Set.range
          (H.physicalWeightedCost first last hle t.val (3 / a₀) r A w x O))
        let m : ℝ → ℝ := fun w => (M w).untopD 0
        let f : ℝ → ℝ := fun w =>
          Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r) * m w / w
        (∀ᶠ w in 𝓝 v, M w = Mstage w) ∧
        M v = (actualWeighted t0 q : WithTop ℝ) ∧ m v = actualWeighted t0 q ∧
        (∀ᶠ w in 𝓝 v, M w ≠ ⊤ ∧ 0 ≤ m w ∧ m w ≤ W (q, t.val - w ^ 2)) ∧
        ∃ psi : ℝ → ℝ, ∃ d : ℝ,
          psi v = f v ∧ f ≤ᶠ[𝓝[>] v] psi ∧ HasDerivAt psi d v ∧ d ≤ 0 := by
  obtain ⟨request, hRest⟩ :=
    exists_distinct_pole_half_clock_support_with_event_local_cap_exclusion_requests_at_closed_poles
      a₀ c Rbirth Cderiv ha₀ hc hRbirth
  have hrequest := hRest.1
  have hwindow := hRest.2.1
  have hSupport := hRest.2.2
  refine ⟨request, hrequest, hwindow, ?_⟩
  intro H parameters records hrecenter hfixed hscalar t p x r A hr hA hT hseed
    aSeed hSeedTime hSeedClock seedTrace _C _D a has hat v hv hhalf hclock _hpole
  exact hSupport H parameters records hrecenter hfixed hscalar t p x r A hr hA hT hseed
    aSeed hSeedTime hSeedClock seedTrace a has hat v hv hhalf hclock

theorem exists_distinct_pole_half_clock_support_with_event_local_cap_requests
    (a₀ c Rbirth : ℝ) (Cderiv : ℝ≥0)
    (ha₀ : 0 < a₀) (hc : 0 < c)
    (hRbirth : DifferentialGeometry.Geometry.Neck.transitionEnd ≤ Rbirth) :
    ∃ request : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℕ × ℝ,
      (∀ (Aact E rTerm qDeriv ρ : ℝ), 0 ≤ E → 0 < rTerm → 0 < qDeriv → 0 < ρ →
        0 < (request Aact E rTerm qDeriv ρ).1 ∧
        0 < (request Aact E rTerm qDeriv ρ).2.1 ∧
        0 < (request Aact E rTerm qDeriv ρ).2.2.2) ∧
    ∀ (H : ObservedHistory.{u}) (parameters : Surgery.Topology.CutoffParameters)
      (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      parameters.recenterConstant ≤ c →
      (∀ y, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
    ∀ (t : Icc (0 : ℝ) H.horizon) (p x : (H.stageAt t).Carrier) (r A : ℝ),
      0 < r → 1 ≤ A → 2 * r ^ 2 < t.val →
      H.isParabolicallyRmControlledBall t p r →
    ∀ (aSeed : Icc (0 : ℝ) H.horizon) (hSeedTime : aSeed ≤ t),
      (aSeed : ℝ) = t.val - r ^ 2 →
    ∀ seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
      (H.activeStage_mono hSeedTime) p,
    let C := DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.bound
      (2 * A + 160 * DifferentialGeometry.Analysis.Calculus.Cutoff.Profile.derivBound ^ 2 + 3 / 40)
    let D := Real.exp (C / 2 + 32 / Real.sqrt 2) + 1
    ∀ (a : Icc (0 : ℝ) H.horizon) (has : aSeed ≤ a) (hat : a ≤ t) (v : ℝ),
      0 < v → v ^ 2 ≤ r ^ 2 / 2 → (a : ℝ) = t.val - v ^ 2 →
      H.time (H.activeStage t) < t.val →
      t.val - v ^ 2 ∈ Ioo (H.time (H.activeStage a)) (H.stageEndTime (H.activeStage a)) →
    let first := H.activeStage a
    let last := H.activeStage t
    let hle := H.activeStage_mono hat
    let O := seedTrace.point first (H.activeStage_mono has) hle
    ∀ (nodeA nodeE nodeR nodeQ nodeRho : Fin H.eventCount → ℝ),
      (∀ (i : Fin H.eventCount) (_hf : first ≤ i.castSucc) (_hl : i.succ ≤ H.activeStage t),
        let req := request (nodeA i) (nodeE i) (nodeR i) (nodeQ i) (nodeRho i)
        0 ≤ nodeE i ∧ 0 < nodeR i ∧ 0 < nodeQ i ∧ 0 < nodeRho i ∧ v ≤ nodeE i ∧
        H.isParabolicallyRmControlledBall t x (nodeR i) ∧
        parameters.delta (H.time i.succ) ≤ req.2.2.2 ∧
        parameters.neckRadius (H.time i.succ) ≤ nodeRho i ∧
        (∀ j : Fin H.eventCount, i.succ ≤ j.castSucc → j.succ ≤ H.activeStage t →
          ∀ b, (records j).delta b ≤ req.2.2.2) ∧
        (∀ j : Fin (H.eventCount + 1), i.succ ≤ j → j ≤ H.activeStage t →
          ∀ y : (H.stage j).Carrier, ∀ s ∈ Ioo (H.time j) (H.stageEndTime j), s ≤ t.val →
            nodeQ i < metricScalarAt (H.stageMetric j s) y →
            |derivWithin (fun u => metricScalarAt (H.stageMetric j u) y) (Iic s) s| ≤
              Cderiv * metricScalarAt (H.stageMetric j s) y ^ 2) ∧
        (∀ b : (H.event i).RetainedBoundaryIndex,
          ∃ (Dbig ζ : ℝ) (m : ℕ)
            (S : (H.event i).PresentedStaticCap parameters.fixed Dbig m ζ b),
            req.2.1 ≤ Dbig ∧ req.2.2.1 ≤ m ∧ ζ ≤ req.1 ∧ S.hasCanonicalWindow ∧
            S.neck.scale = ((records i).static b).neck.scale)) →
      (∀ (i : Fin H.eventCount), first ≤ i.castSucc → i.succ ≤ last →
        D * r ≤ nodeA i) →
    ∀ q : (H.stage first).Carrier,
      (∀ y : (H.stage first).Carrier,
        H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O q ≤
          H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O y) →
      H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O q ≤
        ((2 * r * v * D : ℝ) : WithTop ℝ) →
    ∃ L : ℝ,
      H.regularizedCost first last hle t.val (3 / a₀) 0 v x q = (L : WithTop ℝ) ∧
      L ≤ (D - 1) * r ∧
      (∀ (i : Fin H.eventCount), first ≤ i.castSucc → i.succ ≤ last → L < nodeA i) ∧
      riemannianEDistOf (H.stageMetric first (t.val - v ^ 2)) O q <
        ENNReal.ofReal (r * (A * (1 - 2 * v ^ 2 / r ^ 2) + 1 / 10)) ∧
    ∃ gamma : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (gamma j)) ∧
      (∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma j)
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ∧
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val t.val (gamma j)) volume
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ∧
      gamma ⟨last, hle, le_rfl⟩ 0 = x ∧
    ∃ hEnd : gamma ⟨first, le_rfl, hle⟩ v = q,
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        ∃ z : (H.event i).old,
          z.val.val = gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time i.succ)) ∧
          (H.event i).oldOutput z = gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time i.succ))) ∧
      H.regularizedExtendedAction first last t.val (3 / a₀) 0 v gamma = (L : WithTop ℝ) ∧
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        (H.event i).RegularCrossing
          (gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time i.succ)))
          (gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time i.succ)))) ∧
      let g := H.stageMetric first (t.val - v ^ 2)
      let V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q :=
        Eq.mp (congrArg (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) hEnd)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (gamma ⟨first, le_rfl, hle⟩) v)
      let R := metricScalarAt g q
      ∃ (U : Set ((H.stage first).Carrier × ℝ)) (F : (H.stage first).Carrier × ℝ → ℝ),
        IsOpen U ∧ (q, v) ∈ U ∧
        ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 F U ∧ F (q, v) = L ∧
        (∀ z ∈ U, H.regularizedCost first last hle t.val (3 / a₀) 0 z.2 x z.1 ≤
          (F z : WithTop ℝ)) ∧
        gradientFun g (fun y => F (y, v)) q = V ∧
        HasDerivAt (fun w => F (q, w))
          (2 * v ^ 2 * R - (1 / 2 : ℝ) * g.inner q V V) v ∧
        laplacian (leviCivitaConnection g) g (fun y => F (y, v)) q <
          3 / v - v * R - L / (2 * v ^ 2) + g.inner q V V / (4 * v) + 1 / (2 * v) ∧
        (∀ᶠ y in 𝓝 q, H.regularizedCost first last hle t.val (3 / a₀) 0 v x y ≠ ⊤) ∧
        let t0 := t.val - v ^ 2
        let actualArg : ℝ → (H.stage first).Carrier → ℝ := fun s y =>
          (riemannianEDistOf (H.stageMetric first s) O y).toReal / r -
            A * (1 - 2 * ((t.val - s) / r ^ 2))
        let actualWeighted : ℝ → (H.stage first).Carrier → ℝ := fun s y =>
          DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.value (actualArg s y) *
          (2 * Real.sqrt (t.val - s) *
            (H.regularizedCost first last hle t.val (3 / a₀) 0
              (Real.sqrt (t.val - s)) x y).untopD 0 + 2 * r * Real.sqrt (t.val - s))
        IsLocalMin (actualWeighted t0) q ∧
        ∃ W : (H.stage first).Carrier × ℝ → ℝ,
          W (q, t0) = actualWeighted t0 q ∧
          (∀ᶠ y in 𝓝 q, actualWeighted t0 y ≤ W (y, t0)) ∧
          (∀ᶠ s in 𝓝 t0, actualWeighted s q ≤ W (q, s)) ∧
          IsLocalMin (fun y => W (y, t0)) q ∧
          DifferentiableAt ℝ (fun s => W (q, s)) t0 ∧
          0 ≤ laplacian (leviCivitaConnection g) g (fun y => W (y, t0)) q ∧
          -(C / r ^ 2) * actualWeighted t0 q -
            (7 + r / v) * DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.value (actualArg t0 q) ≤
            deriv (fun s => W (q, s)) t0 -
              laplacian (leviCivitaConnection g) g (fun y => W (y, t0)) q ∧
        let M := H.tracedPhysicalWeightedMinimum aSeed t hSeedTime p x seedTrace (3 / a₀) r A
        let Mstage : ℝ → WithTop ℝ := fun w => sInf (Set.range
          (H.physicalWeightedCost first last hle t.val (3 / a₀) r A w x O))
        let m : ℝ → ℝ := fun w => (M w).untopD 0
        let f : ℝ → ℝ := fun w =>
          Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r) * m w / w
        (∀ᶠ w in 𝓝 v, M w = Mstage w) ∧
        M v = (actualWeighted t0 q : WithTop ℝ) ∧ m v = actualWeighted t0 q ∧
        (∀ᶠ w in 𝓝 v, M w ≠ ⊤ ∧ 0 ≤ m w ∧ m w ≤ W (q, t.val - w ^ 2)) ∧
        ∃ psi : ℝ → ℝ, ∃ d : ℝ,
          psi v = f v ∧ f ≤ᶠ[𝓝[>] v] psi ∧ HasDerivAt psi d v ∧ d ≤ 0 := by
  obtain ⟨request, hrequests⟩ :=
    exists_distinct_pole_half_clock_support_with_event_local_cap_exclusion_requests.{u}
      a₀ c Rbirth Cderiv ha₀ hc hRbirth
  refine ⟨request, ?_, hrequests.2.2⟩
  intro Aact E rTerm qDeriv ρ hE hrTerm hqDeriv hρ
  obtain ⟨hε, hReqRest⟩ :=
    hrequests.1 Aact E rTerm qDeriv ρ hE hrTerm hqDeriv hρ
  have hR := hReqRest.2.1
  have hδ := hReqRest.2.2.2.2
  exact ⟨hε, hR, hδ⟩

theorem distinct_pole_initializer_receives_event_local_half_clock_support
    (a₀ c Rbirth : ℝ) (Cderiv : ℝ≥0)
    (ha₀ : 0 < a₀) (hc : 0 < c)
    (hRbirth : DifferentialGeometry.Geometry.Neck.transitionEnd ≤ Rbirth)
    (H : ObservedHistory.{u}) (parameters : Surgery.Topology.CutoffParameters)
    (records : ∀ i : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H i parameters)
    (hrecenter : parameters.recenterConstant ≤ c)
    (hfixed : ∀ y, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y)
    (hscalar : ∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y)
    (t : Icc (0 : ℝ) H.horizon) (p x : (H.stageAt t).Carrier) (r rho A E : ℝ)
    (hr : 0 < r) (hA : 1 ≤ A) (hE : 0 < E) (hT : 2 * r ^ 2 < t.val)
    (hseed : H.isParabolicallyRmControlledBall t p r)
    (htest : H.isParabolicallyRmControlledBall t x rho)
    (hpole : H.time (H.activeStage t) < t.val)
    (hdist : riemannianEDistOf (H.stageMetric (H.activeStage t) t) p x <
      ENNReal.ofReal (A * r)) :
    let C := DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.bound
      (2 * A + 160 * DifferentialGeometry.Analysis.Calculus.Cutoff.Profile.derivBound ^ 2 + 3 / 40)
    let D := Real.exp (C / 2 + 32 / Real.sqrt 2) + 1
    ∃ (aSeed : Icc (0 : ℝ) H.horizon) (hSeedTime : aSeed ≤ t),
      (aSeed : ℝ) = t.val - r ^ 2 ∧
      ∃ seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
          (H.activeStage_mono hSeedTime) p,
        seedTrace.isRmControlled (hat := hSeedTime) r ∧
        let M := H.tracedPhysicalWeightedMinimum aSeed t hSeedTime p x seedTrace (3 / a₀) r A
        let m : ℝ → ℝ := fun w => (M w).untopD 0
        let f : ℝ → ℝ := fun w =>
          Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r) * m w / w
        Tendsto (fun w : ℝ => m w / w) (𝓝[>] (0 : ℝ)) (𝓝 (2 * r)) ∧
        ∀ᶠ v in 𝓝[>] (0 : ℝ),
          0 < v ∧ v ≤ E ∧ v ^ 2 ≤ r ^ 2 / 2 ∧ M v ≠ ⊤ ∧
          ∃ (a : Icc (0 : ℝ) H.horizon) (has : aSeed ≤ a) (hat : a ≤ t),
            (a : ℝ) = t.val - v ^ 2 ∧ H.activeStage a = H.activeStage t ∧
            t.val - v ^ 2 ∈ Ioo (H.time (H.activeStage a)) (H.stageEndTime (H.activeStage a)) ∧
            let first := H.activeStage a
            let last := H.activeStage t
            let hle := H.activeStage_mono hat
            let O := seedTrace.point first (H.activeStage_mono has) hle
            ∃ (q : (H.stage first).Carrier) (L : ℝ),
              H.regularizedCost first last hle t.val (3 / a₀) 0 v x q = (L : WithTop ℝ) ∧
              (∀ y : (H.stage first).Carrier,
                H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O q ≤
                  H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O y) ∧
              H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O q ≤
                ((2 * r * v * D : ℝ) : WithTop ℝ) ∧
              ∃ psi : ℝ → ℝ, ∃ d : ℝ,
                psi v = f v ∧ f ≤ᶠ[𝓝[>] v] psi ∧ HasDerivAt psi d v ∧ d ≤ 0 := by
  classical
  intro C D
  obtain ⟨request, _hrequest, hSupport⟩ :=
    exists_distinct_pole_half_clock_support_with_event_local_cap_requests
      a₀ c Rbirth Cderiv ha₀ hc hRbirth
  obtain ⟨_hrSeed, aSeed, hSeedTime, hSeedClock, hTraces⟩ := hseed
  have hpball : p ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p r := by
    change riemannianEDistOf (H.stageMetric (H.activeStage t) t) p p < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  obtain ⟨seedTrace, htrace⟩ := hTraces p hpball
  have hseedAgain : H.isParabolicallyRmControlledBall t p r :=
    ⟨hr, aSeed, hSeedTime, hSeedClock, hTraces⟩
  let M := H.tracedPhysicalWeightedMinimum aSeed t hSeedTime p x seedTrace (3 / a₀) r A
  let m : ℝ → ℝ := fun w => (M w).untopD 0
  let f : ℝ → ℝ := fun w =>
    Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r) * m w / w
  obtain ⟨hInit, hfinite, hlimit⟩ :=
    H.exists_distinct_pole_initial_weighted_minimum_and_limit parameters records ha₀
      hfixed hscalar aSeed t hSeedTime p x r rho A hr hA hSeedClock seedTrace
      htest hT hpole hdist
  obtain ⟨e, he, her, hInitRest⟩ := hInit
  have heage := hInitRest.2.1
  have hminima := hInitRest.2.2.2
  have hD : 1 < D := by
    dsimp only [D]
    linarith only [Real.exp_pos (C / 2 + 32 / Real.sqrt 2)]
  have hgap : 2 * r < 2 * r * D := by
    simpa only [mul_one] using
      mul_lt_mul_of_pos_left hD (mul_pos (by norm_num : (0 : ℝ) < 2) hr)
  have hbootstrapNear : ∀ᶠ v in 𝓝[>] (0 : ℝ), m v / v < 2 * r * D :=
    hlimit.eventually (Iio_mem_nhds hgap)
  have hENear : ∀ᶠ v in 𝓝[>] (0 : ℝ), v < E :=
    nhdsWithin_le_nhds (Iio_mem_nhds hE)
  refine ⟨aSeed, hSeedTime, hSeedClock, seedTrace, htrace, hlimit, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT he, hbootstrapNear, hENear, hfinite]
    with v hv hbootstrapReal hvE hvFinite
  obtain ⟨a, has, hat, hclock, hstage, poleTrace, _hpTrace, _hplateau,
      action, _hC1, _hAC, _hcostSeed, _haction, q, L, value,
      hcost, _hinner, _hLaction, _hLroom, hWvalue, hMvalue, _hvaluePos,
      _hvalueLower, _hvalueUpper, hminimum⟩ := hminima v hv.1 hv.2
  let first := H.activeStage a
  let last := H.activeStage t
  let hle := H.activeStage_mono hat
  let O := seedTrace.point first (H.activeStage_mono has) hle
  have hhalf : v ^ 2 ≤ r ^ 2 / 2 := by
    have hvr : v ≤ r / 4 := hv.2.le.trans her
    have hh := pow_le_pow_left₀ hv.1.le hvr 2
    nlinarith only [hh, sq_nonneg r]
  have hpast : t.val - v ^ 2 ∈ Ioo (H.time first) (H.stageEndTime first) := by
    dsimp only [first]
    rw [hstage]
    constructor
    · have hve := (pow_le_pow_left₀ hv.1.le hv.2.le 2).trans_lt heage
      linarith only [hve]
    · have htEnd := H.le_stageEndTime_of_mem_stageDomain (H.activeStage_mem t)
      nlinarith only [htEnd, sq_pos_of_pos hv.1]
  have hNoNode (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last) : False := by
    have hf' : last ≤ i.castSucc := by simpa only [first, last, hstage] using hf
    exact (not_lt_of_ge (hl.trans hf')) i.castSucc_lt_succ
  have hmv : m v = value := by
    dsimp only [m, M]
    rw [hMvalue]
    rfl
  have hbootstrap : H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O q ≤
      ((2 * r * v * D : ℝ) : WithTop ℝ) := by
    rw [hWvalue]
    apply WithTop.coe_le_coe.mpr
    rw [hmv] at hbootstrapReal
    have hh := (div_lt_iff₀ hv.1).mp hbootstrapReal
    nlinarith only [hh]
  have hclockSupport :=
    hSupport H parameters records hrecenter hfixed hscalar t p x r A hr hA hT hseedAgain
      aSeed hSeedTime hSeedClock seedTrace a has hat v hv.1 hhalf hclock hpole hpast
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (by intro i hf hl; exact (hNoNode i hf hl).elim)
      (by intro i hf hl; exact (hNoNode i hf hl).elim)
      q hminimum hbootstrap
  have hclockSupport := hclockSupport.choose_spec.2.2.2.2
  have hclockSupport := hclockSupport.choose_spec.2.2.2.2
  have hclockSupport := hclockSupport.choose_spec.2.2.2
  have hclockSupport := hclockSupport.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2
  have hclockSupport := hclockSupport.choose_spec.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨psi, d, hpsiContact, hpsiUpper, hpsiDeriv, hd⟩ := hclockSupport
  exact ⟨hv.1, hvE.le, hhalf, hvFinite,
    a, has, hat, hclock, hstage, hpast, q, L, hcost, hminimum, hbootstrap,
    psi, d, hpsiContact, hpsiUpper, hpsiDeriv, hd⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

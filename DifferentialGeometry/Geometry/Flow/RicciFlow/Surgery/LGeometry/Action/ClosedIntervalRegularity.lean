module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.BigOperators.WithTop
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.AbsoluteContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalActionRegularity

open DifferentialGeometry.Topology.Manifold.Background

public section

set_option autoImplicit false
section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

end DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent

end

noncomputable section

open Set Filter Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff Topology Interval BigOperators

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe uOldLimit
variable (H : ObservedHistory.{uOldLimit})

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe uFinal

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe uStageZero
variable (H : ObservedHistory.{uStageZero})

private theorem exists_zero_final_stage_limit
    {last : Fin (H.eventCount + 1)} {T u v : ℝ} (hu : 0 ≤ u)
    (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hcollapsed : H.regularizedStageStart T u last = H.regularizedStageEnd T v last)
    (p : (H.stage last).Carrier) (α : ℕ → ℝ → (H.stage last).Carrier)
    (hα : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ) ThreeModel 1 (α n)
      (Icc (H.regularizedStageStart T u last) (H.regularizedStageEnd T v last)))
    (hstart : ∀ n, α n u = p) :
    H.regularizedStageStart T u last = u ∧ H.regularizedStageEnd T v last = u ∧
      (∀ n, H.stageRegularizedAction last T (α n)
        (H.regularizedStageStart T u last) (H.regularizedStageEnd T v last) = 0) ∧
      ∃ (φ : ℕ → ℕ) (γ : ℝ → (H.stage last).Carrier) (hγ : Continuous γ),
        φ = id ∧ γ = (fun _ => p) ∧ StrictMono φ ∧
        Tendsto (fun n => (⟨fun r => α (φ n) r.val,
          (hα (φ n)).continuousOn.domRestrict⟩ :
            C(Icc (H.regularizedStageStart T u last) (H.regularizedStageEnd T v last),
              (H.stage last).Carrier))) atTop
          (𝓝 ⟨fun r => γ r.val, hγ.comp continuous_subtype_val⟩) ∧
        γ u = p ∧
        Manifold.absolutelyContinuousOnInterval ThreeModel γ
          (H.regularizedStageStart T u last) (H.regularizedStageEnd T v last) ∧
        IntervalIntegrable (H.stageRegularizedLagrangian last T γ) volume
          (H.regularizedStageStart T u last) (H.regularizedStageEnd T v last) ∧
        H.stageRegularizedAction last T γ
          (H.regularizedStageStart T u last) (H.regularizedStageEnd T v last) = 0 := by
  have hs : H.regularizedStageStart T u last = u :=
    H.regularizedStageStart_eq_of_mem_Icc hu
      ⟨H.time_le_of_mem_stageDomain hupper, H.le_stageEndTime_of_mem_stageDomain hupper⟩
  have he : H.regularizedStageEnd T v last = u := hcollapsed.symm.trans hs
  have hzero (α : ℝ → (H.stage last).Carrier) : H.stageRegularizedAction last T α
      (H.regularizedStageStart T u last) (H.regularizedStageEnd T v last) = 0 := by
    simp only [hs, he, stageRegularizedAction, intervalIntegral.integral_same]
  refine ⟨hs, he, fun n => hzero (α n), id, (fun _ => p), continuous_const,
    rfl, rfl, strictMono_id, ?_, rfl, ?_, ?_, hzero _⟩
  · have heq (n : ℕ) :
        (⟨fun r => α (id n) r.val, (hα (id n)).continuousOn.domRestrict⟩ :
          C(Icc (H.regularizedStageStart T u last) (H.regularizedStageEnd T v last),
            (H.stage last).Carrier)) = ⟨fun _ => p, continuous_const⟩ := by
      ext r
      have hr : r.val = u :=
        le_antisymm (r.property.2.trans_eq he) (hs.symm.trans_le r.property.1)
      change α (id n) r.val = p
      simpa only [id_eq, hr] using hstart n
    simpa only [heq] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ =>
        (⟨fun _ => p, continuous_const⟩ :
          C(Icc (H.regularizedStageStart T u last) (H.regularizedStageEnd T v last),
            (H.stage last).Carrier))) atTop (𝓝 _))
  · let : IsManifold ThreeModel 1 (H.stage last).Carrier := IsManifold.of_le (n := ∞) (by decide)
    exact Manifold.absolutelyContinuousOnInterval_of_contMDiffOn contMDiffOn_const
  · rw [hs, he]

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe uStageLimit
variable (H : ObservedHistory.{uStageLimit})

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe uHistoryLimit

theorem exists_subsequence_sum_stageRegularizedAction_le_of_tendsto_action_of_tendsto_endpoint
    (H : ObservedHistory.{uHistoryLimit})
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {T u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hpast : T - v ^ 2 ∈ H.stageDomain first)
    (p : (H.stage last).Carrier) (q : (H.stage first).Carrier)
    (A B ell : ℝ)
    (alpha : ℕ → (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (halpha : ∀ n j, ContMDiffOn 𝓘(ℝ, ℝ) ThreeModel 1 (alpha n j)
      (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)))
    (hint : ∀ n j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (alpha n j))
      volume (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val))
    (hstart : ∀ n, alpha n ⟨last, hle, le_rfl⟩ u = p)
    (hend : Tendsto (fun n => alpha n ⟨first, le_rfl, hle⟩ v) atTop (𝓝 q))
    (hnodes : ∀ n (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∃ z : (H.event i).old,
        z.val.val = alpha n ⟨i.castSucc, hf, i.castSucc_lt_succ.le.trans hl⟩
          (Real.sqrt (T - H.time i.succ)) ∧
        (H.event i).oldOutput z = alpha n ⟨i.succ, hf.trans i.castSucc_lt_succ.le, hl⟩
          (Real.sqrt (T - H.time i.succ)))
    (hscalar : ∀ n j, ∀ r ∈ Ioo (H.regularizedStageStart T u j.val)
      (H.regularizedStageEnd T v j.val),
      -B ≤ metricScalarAt (H.stageMetric j.val (T - r ^ 2)) (alpha n j r))
    (hact : ∀ n, (∑ j : H.StageInterval first last,
      H.stageRegularizedAction j.val T (alpha n j)
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) ≤ A)
    (haction : Tendsto (fun n => ∑ j : H.StageInterval first last,
      H.stageRegularizedAction j.val T (alpha n j)
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val))
      atTop (𝓝 ell)) :
    ∃ (phi : ℕ → ℕ) (gamma : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
      (hgamma : ∀ j, Continuous (gamma j)),
      StrictMono phi ∧
      (∀ j, Tendsto (fun n => (⟨fun r => alpha (phi n) j r.val,
        (halpha (phi n) j).continuousOn.domRestrict⟩ :
        C(Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
          (H.stage j.val).Carrier))) atTop
        (𝓝 ⟨fun r => gamma j r.val, (hgamma j).comp continuous_subtype_val⟩)) ∧
      (∀ j, Manifold.absolutelyContinuousOnInterval ThreeModel (gamma j)
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) ∧
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (gamma j)) volume
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) ∧
      gamma ⟨last, hle, le_rfl⟩ u = p ∧ gamma ⟨first, le_rfl, hle⟩ v = q ∧
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        ∃ z : (H.event i).old,
          z.val.val = gamma ⟨i.castSucc, hf, i.castSucc_lt_succ.le.trans hl⟩
            (Real.sqrt (T - H.time i.succ)) ∧
          (H.event i).oldOutput z = gamma ⟨i.succ, hf.trans i.castSucc_lt_succ.le, hl⟩
            (Real.sqrt (T - H.time i.succ))) ∧
      (∑ j : H.StageInterval first last, H.stageRegularizedAction j.val T (gamma j)
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) ≤ ell := by
  classical
  let C := max B 0
  have hC : 0 ≤ C := le_max_right _ _
  have hscalarC (n : ℕ) (j : H.StageInterval first last) (r : ℝ)
      (hr : r ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) :
      -C ≤ metricScalarAt (H.stageMetric j.val (T - r ^ 2)) (alpha n j r) :=
    (neg_le_neg (le_max_left B 0)).trans (hscalar n j r hr)
  have hupperIcc : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) :=
    ⟨H.time_le_of_mem_stageDomain hupper, H.le_stageEndTime_of_mem_stageDomain hupper⟩
  let a (j : H.StageInterval first last) := H.regularizedStageStart T u j.val
  let b (j : H.StageInterval first last) := H.regularizedStageEnd T v j.val
  let action (n : ℕ) (j : H.StageInterval first last) :=
    H.stageRegularizedAction j.val T (alpha n j) (a j) (b j)
  let lower (j : H.StageInterval first last) := -(2 * C / 3) * ((b j) ^ 3 - (a j) ^ 3)
  let upper (j : H.StageInterval first last) :=
    A + (2 * C / 3) * ((v ^ 3 - u ^ 3) - ((b j) ^ 3 - (a j) ^ 3))
  have hbound (n : ℕ) (j : H.StageInterval first last) :
      lower j ≤ action n j ∧ action n j ≤ upper j :=
    ⟨H.stageRegularizedAction_ge_of_scalar_lower_bound j.val T (alpha n j)
      (H.regularizedStage_bounds hu huv hupperIcc hpast j).2.1 (hscalarC n j) (hint n j),
      H.stageRegularizedAction_le_of_sum_le hu huv hupperIcc hpast
        (alpha n) (hint n) (hscalarC n) (hact n) j⟩
  obtain ⟨psi, values, hpsi, hvalues, hvaluesSum⟩ :=
    Topology.exists_finite_action_vector_limit action lower upper ell hbound haction
  let F (j : H.StageInterval first last) (n : ℕ) :
      C(Icc (a j) (b j), (H.stage j.val).Carrier) :=
    ⟨fun r => alpha (psi n) j r.val, (halpha (psi n) j).continuousOn.domRestrict⟩
  let R (j : H.StageInterval first last)
      (f : C(Icc (a j) (b j), (H.stage j.val).Carrier)) : Prop :=
    ∃ (gamma : ℝ → (H.stage j.val).Carrier) (hgamma : Continuous gamma),
      (⟨fun r => gamma r.val, hgamma.comp continuous_subtype_val⟩ :
        C(Icc (a j) (b j), (H.stage j.val).Carrier)) = f ∧
      Manifold.absolutelyContinuousOnInterval ThreeModel gamma (a j) (b j) ∧
      IntervalIntegrable (H.stageRegularizedLagrangian j.val T gamma) volume (a j) (b j) ∧
      H.stageRegularizedAction j.val T gamma (a j) (b j) ≤ values j
  have hcoordinate (j : H.StageInterval first last) (_hj : j ∈ Finset.univ)
      (chi : ℕ → ℕ) (hchi : StrictMono chi) :
      ∃ (theta : ℕ → ℕ) (f : C(Icc (a j) (b j), (H.stage j.val).Carrier)),
        StrictMono theta ∧ R j f ∧ Tendsto (F j ∘ chi ∘ theta) atTop (𝓝 f) := by
    obtain ⟨theta, gamma, hgamma, htheta, hconv, hAC, hInt, hleAction⟩ :=
      H.exists_subsequence_stageRegularizedAction_le_of_tendsto_action hle j hu huv hupper hpast
        p (upper j) C (values j) hC (fun n => alpha (psi (chi n)))
        (fun n => halpha (psi (chi n))) (fun n => hstart (psi (chi n)))
        (fun n => hnodes (psi (chi n))) (fun n => hint (psi (chi n)) j)
        (fun n => hscalarC (psi (chi n)) j) (fun n => (hbound (psi (chi n)) j).2)
        ((hvalues j).comp hchi.tendsto_atTop)
    exact ⟨theta, ⟨fun r => gamma r.val, hgamma.comp continuous_subtype_val⟩,
      htheta, ⟨gamma, hgamma, rfl, hAC, hInt, hleAction⟩, hconv⟩
  obtain ⟨chi, hchi, hlimits⟩ :=
    Topology.exists_finset_subsequence_limits Finset.univ F R hcoordinate
  choose maps hmapsR hmapsConv using fun j => hlimits j (Finset.mem_univ j)
  choose gamma hgamma hgammaEq hgammaAC hgammaInt hgammaAction using hmapsR
  let phi := psi ∘ chi
  have hconv (j : H.StageInterval first last) :
      Tendsto (fun n => (⟨fun r => alpha (phi n) j r.val,
        (halpha (phi n) j).continuousOn.domRestrict⟩ :
        C(Icc (a j) (b j), (H.stage j.val).Carrier))) atTop
        (𝓝 ⟨fun r => gamma j r.val, (hgamma j).comp continuous_subtype_val⟩) := by
    rw [hgammaEq j]
    exact hmapsConv j
  have heval (j : H.StageInterval first last) (r : ℝ) (hr : r ∈ Icc (a j) (b j)) :
      Tendsto (fun n => alpha (phi n) j r) atTop (𝓝 (gamma j r)) :=
    (continuous_eval_const (⟨r, hr⟩ : Icc (a j) (b j))).continuousAt.tendsto.comp (hconv j)
  let jlast : H.StageInterval first last := ⟨last, hle, le_rfl⟩
  let jfirst : H.StageInterval first last := ⟨first, le_rfl, hle⟩
  have haLast : a jlast = u := H.regularizedStageStart_eq_of_mem_Icc hu hupperIcc
  have hbFirst : b jfirst = v := H.regularizedStageEnd_eq_of_mem_stageDomain (hu.trans huv) hpast
  have huLast : u ∈ Icc (a jlast) (b jlast) :=
    ⟨haLast.le, haLast.symm.trans_le (H.regularizedStage_bounds hu huv hupperIcc hpast jlast).2.1⟩
  have hvFirst : v ∈ Icc (a jfirst) (b jfirst) :=
    ⟨(H.regularizedStage_bounds hu huv hupperIcc hpast jfirst).2.1.trans_eq hbFirst, hbFirst.ge⟩
  refine ⟨phi, gamma, hgamma, hpsi.comp hchi, hconv, hgammaAC, hgammaInt, ?_, ?_, ?_, ?_⟩
  · apply tendsto_nhds_unique (heval jlast u huLast)
    simpa only [jlast, hstart] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => p) atTop (𝓝 p))
  · apply tendsto_nhds_unique (heval jfirst v hvFirst)
    exact hend.comp (hpsi.comp hchi).tendsto_atTop
  · intro i hf hl
    let jo : H.StageInterval first last := ⟨i.castSucc, hf, i.castSucc_lt_succ.le.trans hl⟩
    let jn : H.StageInterval first last := ⟨i.succ, hf.trans i.castSucc_lt_succ.le, hl⟩
    let w := Real.sqrt (T - H.time i.succ)
    have hao : a jo = w := H.regularizedStageStart_castSucc_eq_event_clock hupperIcc i hl
    have hbn : b jn = w := H.regularizedStageEnd_succ_eq_event_clock hpast i hf
    have hwo : w ∈ Icc (a jo) (b jo) := by
      rw [← hao]
      exact ⟨le_rfl, (H.regularizedStage_bounds hu huv hupperIcc hpast jo).2.1⟩
    have hwn : w ∈ Icc (a jn) (b jn) := by
      rw [← hbn]
      exact ⟨(H.regularizedStage_bounds hu huv hupperIcc hpast jn).2.1, le_rfl⟩
    exact (H.event i).exists_old_point_of_tendsto (heval jo w hwo) (heval jn w hwn)
      (Eventually.of_forall fun n => hnodes (phi n) i hf hl)
  · calc
      (∑ j : H.StageInterval first last, H.stageRegularizedAction j.val T (gamma j)
          (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) ≤
          ∑ j, values j := Finset.sum_le_sum (fun j _ => hgammaAction j)
      _ = ell := hvaluesSum

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end

noncomputable section

open Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe uHistoryClosedC1

theorem contMDiffOn_stage_of_regularizedExtendedAction_eq_regularizedCost
    (H : ObservedHistory.{uHistoryClosedC1})
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {T B u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hpast : T - v ^ 2 ∈ H.stageDomain first)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x)
    (gamma : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (hgammaAC : ∀ j, Manifold.absolutelyContinuousOnInterval ThreeModel (gamma j)
      (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val))
    (hgammaInt : ∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (gamma j)) volume
      (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val))
    (hgammaNodes : ∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∃ z : (H.event i).old,
        z.val.val = gamma ⟨i.castSucc, hf, i.castSucc_lt_succ.le.trans hl⟩
          (Real.sqrt (T - H.time i.succ)) ∧
        (H.event i).oldOutput z = gamma ⟨i.succ, hf.trans i.castSucc_lt_succ.le, hl⟩
          (Real.sqrt (T - H.time i.succ)))
    (hmin : H.regularizedExtendedAction first last T B u v gamma =
      H.regularizedCost first last hle T B u v
        (gamma ⟨last, hle, le_rfl⟩ u) (gamma ⟨first, le_rfl, hle⟩ v)) :
    ∀ j : H.StageInterval first last,
      ContMDiffOn 𝓘(ℝ, ℝ) ThreeModel 1 (gamma j)
        (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) := by
  have hupperClosed : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) :=
    ⟨H.time_le_of_mem_stageDomain hupper, H.le_stageEndTime_of_mem_stageDomain hupper⟩
  intro j
  have hbounds := H.regularizedStage_bounds hu huv hupperClosed hpast j
  have hclocks := H.regularizedStage_endpoint_clocks hupperClosed huv hu j
  have hstart0 : 0 ≤ H.regularizedStageStart T u j.val := Real.sqrt_nonneg _
  have hend0 : 0 ≤ H.regularizedStageEnd T v j.val := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hbounds.2.1 with heq | hstrict
  · apply (contMDiffOn_const (c := gamma j (H.regularizedStageStart T u j.val))).congr
    intro r hr
    have hr' : r = H.regularizedStageStart T u j.val :=
      le_antisymm (hr.2.trans_eq heq.symm) hr.1
    rw [hr']
  have hclock (r : ℝ)
      (hr : r ∈ Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) :
      T - r ^ 2 ∈ Icc (H.time j.val) (H.stageEndTime j.val) := by
    have hr0 := hstart0.trans hr.1
    have hsqA := (sq_le_sq₀ hstart0 hr0).mpr hr.1
    have hsqB := (sq_le_sq₀ hr0 hend0).mpr hr.2
    have hA : T - (H.regularizedStageStart T u j.val) ^ 2 ≤ H.stageEndTime j.val := by
      rw [hclocks.1]
      exact min_le_right _ _
    have hB : H.time j.val ≤ T - (H.regularizedStageEnd T v j.val) ^ 2 := by
      rw [hclocks.2]
      exact le_max_right _ _
    exact ⟨hB.trans (sub_le_sub_left hsqB T), (sub_le_sub_left hsqA T).trans hA⟩
  have hminimum
      (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := ThreeModel) (M := (H.stage j.val).Carrier))
      (hlag : ∀ beta : ℝ → (H.stage j.val).Carrier,
        H.stageRegularizedLagrangian j.val T beta = lRegularizedLagrangian S T beta) :
      ∀ beta : ℝ → (H.stage j.val).Carrier,
        Manifold.absolutelyContinuousOnInterval ThreeModel beta
          (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val) →
        IntervalIntegrable (lRegularizedLagrangian S T beta) volume
          (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val) →
        beta (H.regularizedStageStart T u j.val) = gamma j (H.regularizedStageStart T u j.val) →
        beta (H.regularizedStageEnd T v j.val) = gamma j (H.regularizedStageEnd T v j.val) →
        lRegularizedAction S T (gamma j)
          (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val) ≤
        lRegularizedAction S T beta
          (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val) := by
    intro beta hbeta hbetaInt hbetaA hbetaB
    have hh := H.stageRegularizedAction_le_of_regularizedExtendedAction_eq_regularizedCost
      first last hle hu huv hupperClosed hpast hscalar gamma hgammaAC hgammaInt hgammaNodes hmin
      j beta hbeta (by simpa only [hlag] using hbetaInt) hbetaA hbetaB
    simpa only [stageRegularizedAction, lRegularizedAction, hlag] using hh
  rcases j with ⟨k, hk⟩
  cases k using Fin.lastCases with
  | last =>
    have hfinal : H.time (Fin.last H.eventCount) < H.horizon := by
      by_contra hn
      have hcollapse : H.stageEndTime (Fin.last H.eventCount) ≤ H.time (Fin.last H.eventCount) := by
        simpa only [H.stageEndTime_last] using le_of_not_gt hn
      have hendstart : H.regularizedStageEnd T v (Fin.last H.eventCount) ≤
          H.regularizedStageStart T u (Fin.last H.eventCount) := by
        apply Real.sqrt_le_sqrt
        apply sub_le_sub_left
        exact (min_le_right _ _).trans (hcollapse.trans (le_max_right _ _))
      exact (not_le_of_gt hstrict) hendstart
    let S := (H.finalSlab hfinal).flow
    let : TopologicalSpace.MetrizableSpace (H.stage (Fin.last H.eventCount)).Carrier :=
      Manifold.metrizableSpace ThreeModel (H.stage (Fin.last H.eventCount)).Carrier
    let : PseudoMetricSpace (H.stage (Fin.last H.eventCount)).Carrier :=
      TopologicalSpace.pseudoMetrizableSpacePseudoMetric (H.stage (Fin.last H.eventCount)).Carrier
    have hlag (beta : ℝ → (H.stage (Fin.last H.eventCount)).Carrier) :
        H.stageRegularizedLagrangian (Fin.last H.eventCount) T beta =
          lRegularizedLagrangian S T beta :=
      funext (H.stageRegularizedLagrangian_last hfinal T beta)
    have htime (r : ℝ)
        (hr : r ∈ Icc (H.regularizedStageStart T u (Fin.last H.eventCount))
          (H.regularizedStageEnd T v (Fin.last H.eventCount))) :
        T - r ^ 2 ∈ Icc (H.time (Fin.last H.eventCount)) H.horizon := by
      simpa only [H.stageEndTime_last] using hclock r hr
    apply lMinCurve_c1_of_absolutelyContinuousOnInterval_of_jointContMDiffOn_metric
      S (H.finalSlab hfinal).equation T
      (H.regularizedStageStart T u (Fin.last H.eventCount))
      (H.regularizedStageEnd T v (Fin.last H.eventCount)) hstrict
      (gamma ⟨Fin.last H.eventCount, hk⟩) (hgammaAC _)
      (by simpa only [hlag] using hgammaInt ⟨Fin.last H.eventCount, hk⟩)
      (Icc (H.time (Fin.last H.eventCount)) H.horizon) Subset.rfl htime
      (fun r hr => by
        change H.time (Fin.last H.eventCount) < T - r ^ 2 ∧ T - r ^ 2 < H.horizon
        simpa only [H.stageEndTime_last, mem_Ioo] using
          H.mapsTo_regularizedStage_Ioo_Ioo T u v (Fin.last H.eventCount) hr)
      (H.finalSlab hfinal).smoothUpTo.jointContMDiffOn
    intro beta hbeta hbetaA hbetaB
    have hbetaInt : IntervalIntegrable (lRegularizedLagrangian S T beta) volume
        (H.regularizedStageStart T u (Fin.last H.eventCount))
        (H.regularizedStageEnd T v (Fin.last H.eventCount)) := by
      have hc := lRegularizedLagrangian_continuousOn_carrier S (H.finalSlab hfinal).equation beta hbeta
      exact (hc.comp (f := fun r : ℝ => (T, r))
        (continuous_const.prodMk continuous_id).continuousOn htime).intervalIntegrable_of_Icc hstrict.le
    exact hminimum S hlag beta
      (Manifold.absolutelyContinuousOnInterval_of_contMDiffOn hbeta.contMDiffOn)
      hbetaInt hbetaA hbetaB
  | cast i =>
    let G := (H.event i).incoming
    have hlag (beta : ℝ → (H.stage i.castSucc).Carrier) :
        H.stageRegularizedLagrangian i.castSucc T beta = lRegularizedLagrangian G.flow T beta :=
      funext (H.stageRegularizedLagrangian_castSucc i T beta)
    have hint : IntervalIntegrable
        (lRegularizedLagrangian G.flow T (gamma ⟨i.castSucc, hk⟩)) volume
        (H.regularizedStageStart T u i.castSucc) (H.regularizedStageEnd T v i.castSucc) := by
      simpa only [hlag] using hgammaInt ⟨i.castSucc, hk⟩
    by_cases hreach : H.time i.succ ≤ T - u ^ 2
    · let tUpper : Icc (0 : ℝ) H.horizon := ⟨T - u ^ 2, H.stageDomain_subset last hupper⟩
      have hactive : H.activeStage tUpper = last := (H.mem_stageDomain_iff tUpper last).mp hupper
      have hsucc : i.succ ≤ last := by
        simpa only [hactive] using H.le_activeStage tUpper i.succ hreach
      have hstart : H.regularizedStageStart T u i.castSucc = Real.sqrt (T - H.time i.succ) :=
        H.regularizedStageStart_castSucc_eq_event_clock hupperClosed i hsucc
      have hTu : T - (H.regularizedStageStart T u i.castSucc) ^ 2 = H.time i.succ := by
        rw [hclocks.1, H.stageEndTime_castSucc, min_eq_right hreach]
      have ha : H.time i.castSucc ≤ T - (H.regularizedStageEnd T v i.castSucc) ^ 2 := by
        rw [hclocks.2]
        exact le_max_right _ _
      have hterminal : gamma ⟨i.castSucc, hk⟩ (H.regularizedStageStart T u i.castSucc) ∈
          G.terminalRegularOpen := by
        obtain ⟨z, hz, _⟩ := hgammaNodes i hk.1 hsucc
        rw [hstart, ← hz, ← (H.event i).oldTerminal_eq z]
        exact ((H.event i).oldTerminal z).property
      exact (H.event i).terminal.contMDiffOn_one_of_action_minimal hstart0 hstrict hTu ha
        (hgammaAC _) hint hterminal (hminimum G.flow hlag)
    · apply G.contMDiffOn_one_of_action_minimal hstrict _ (hgammaAC _) hint (hminimum G.flow hlag)
      intro r hr
      have hsq := (sq_le_sq₀ hstart0 (hstart0.trans hr.1)).mpr hr.1
      have hstartPhys : T - (H.regularizedStageStart T u i.castSucc) ^ 2 = T - u ^ 2 := by
        rw [hclocks.1, H.stageEndTime_castSucc, min_eq_left (not_le.mp hreach).le]
      have hbefore : T - r ^ 2 < H.time i.succ := by
        exact (sub_le_sub_left hsq T).trans_lt (hstartPhys.trans_lt (not_le.mp hreach))
      exact ⟨(hclock r hr).1, hbefore⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end

noncomputable section

open Set Filter MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem stageRegularizedAction_piecewise_Iic
    (H : ObservedHistory.{u}) (j : Fin (H.eventCount + 1)) (T : ℝ)
    {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (alpha beta : ℝ → (H.stage j).Carrier)
    (halpha : Manifold.absolutelyContinuousOnInterval ThreeModel alpha a c)
    (hbeta : Manifold.absolutelyContinuousOnInterval ThreeModel beta c b)
    (hintAlpha : IntervalIntegrable (H.stageRegularizedLagrangian j T alpha) volume a c)
    (hintBeta : IntervalIntegrable (H.stageRegularizedLagrangian j T beta) volume c b)
    (hnode : alpha c = beta c) :
    let gamma := (Iic c).piecewise alpha beta;
    Manifold.absolutelyContinuousOnInterval ThreeModel gamma a b ∧
      IntervalIntegrable (H.stageRegularizedLagrangian j T gamma) volume a b ∧
      EqOn gamma alpha (Icc a c) ∧ EqOn gamma beta (Icc c b) ∧
      H.stageRegularizedAction j T gamma a b =
        H.stageRegularizedAction j T alpha a c + H.stageRegularizedAction j T beta c b := by
  classical
  let gamma := (Iic c).piecewise alpha beta
  have hleft : EqOn gamma alpha (Icc a c) := fun _ hr => ite_eq_left hr.2
  have hright : EqOn gamma beta (Icc c b) := by
    intro r hr
    rcases hr.1.eq_or_lt with hrc | hrc
    · subst r
      exact (show gamma c = alpha c from by simp [gamma]).trans hnode
    · exact ite_eq_right (not_le.mpr hrc)
  have hlagEq (eta zeta : ℝ → (H.stage j).Carrier) {l r : ℝ} (hlr : l ≤ r)
      (heq : EqOn eta zeta (Icc l r)) :
      EqOn (H.stageRegularizedLagrangian j T eta)
        (H.stageRegularizedLagrangian j T zeta) (uIoo l r) := by
    intro t ht
    rw [uIoo_of_le hlr] at ht
    have hev : eta =ᶠ[𝓝 t] zeta := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact heq (Ioo_subset_Icc_self hs)
    have hval := hev.self_of_nhds
    have hder := hev.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := ThreeModel)
    unfold stageRegularizedLagrangian DifferentialGeometry.Geometry.Metric.Defs.lVelocity
    rw [hder, hval]
    rfl
  have hlagLeft := hlagEq gamma alpha hac hleft
  have hlagRight := hlagEq gamma beta hcb hright
  have hintLeft : IntervalIntegrable (H.stageRegularizedLagrangian j T gamma) volume a c :=
    hintAlpha.congr_uIoo hlagLeft.symm
  have hintRight : IntervalIntegrable (H.stageRegularizedLagrangian j T gamma) volume c b :=
    hintBeta.congr_uIoo hlagRight.symm
  refine ⟨Manifold.absolutelyContinuousOnInterval_piecewise_Iic halpha hbeta hac hcb hnode,
    hintLeft.trans hintRight, hleft, hright, ?_⟩
  unfold stageRegularizedAction
  rw [← intervalIntegral.integral_add_adjacent_intervals hintLeft hintRight,
    intervalIntegral.integral_congr_uIoo hlagLeft, intervalIntegral.integral_congr_uIoo hlagRight]

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end

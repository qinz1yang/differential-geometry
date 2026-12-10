module

public import Mathlib.Algebra.BigOperators.Fin
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.IndexEstimate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.AbsoluteContinuity
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.BigOperators.WithTop
public import DifferentialGeometry.Analysis.Integration.Integral.DominatedConvergenceQuadraticWeight
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.CollarCompetitors
public import DifferentialGeometry.Topology.Manifold.SmoothInterval
public import DifferentialGeometry.Analysis.Combinatorics.FinInterval
public import DifferentialGeometry.Topology.Combinatorics.FiniteInterval
public import DifferentialGeometry.Topology.Combinatorics.FiniteInterleaving
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.SmoothExtension
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.IndexEstimate
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open Set Filter _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators Interval

universe u uPositiveStages

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (exists_positive_regularized_stage_interval exists_smooth_terminal_stage_piece exists_separated_positive_event_collars exists_positive_prefix_survivor_collars exists_reverse_stage_event_equivs exists_strict_collar_endpoint_list exists_ordered_positive_stage_pieces)

theorem exists_ordered_prefix_piece_intervals
    (H : ObservedHistory.{u}) (first cut : Fin (H.eventCount + 1)) (hfc : first ≤ cut)
    {T v b : ℝ} (hcut : T ∈ Ioc (H.time cut) (H.stageEndTime cut))
    (hpast : T - v ^ 2 ∈ Ioo (H.time first) (H.stageEndTime first))
    (hbv : b < v)
    (hmb : (H.regularizedStageStart T 0 first + H.regularizedStageEnd T v first) / 2 < b) :
    let J := H.StageInterval first cut;
    let E := {i : Fin H.eventCount // first ≤ i.castSucc ∧ i.succ ≤ cut};
    let jo (i : E) : J := ⟨i.val.castSucc, i.property.1, i.val.castSucc_le_succ.trans i.property.2⟩;
    let jn (i : E) : J := ⟨i.val.succ, i.property.1.trans i.val.castSucc_le_succ, i.property.2⟩;
    let jf : J := ⟨first, le_rfl, hfc⟩;
    let jl : J := ⟨cut, hfc, le_rfl⟩;
    let N := cut.val - first.val;
    ∀ c0 d0 : E → ℝ,
      (∀ i, H.regularizedStageStart T 0 i.val.succ < c0 i ∧
        c0 i < Real.sqrt (T - H.time i.val.succ) ∧
        Real.sqrt (T - H.time i.val.succ) < d0 i ∧
        d0 i < H.regularizedStageEnd T v i.val.castSucc) →
    ∃ (j : Fin (N + 1) ≃ J) (e : Fin N ≃ E) (c d : E → ℝ) (a0 : ℝ),
      j 0 = jl ∧ j (Fin.last N) = jf ∧
      (∀ k, j k.castSucc = jn (e k) ∧ j k.succ = jo (e k)) ∧
      0 < a0 ∧ a0 < b ∧
      (∀ i, a0 < c i ∧ c i < Real.sqrt (T - H.time i.val.succ) ∧
        Real.sqrt (T - H.time i.val.succ) < d i ∧ d i < b ∧
        Icc (c i) (d i) ⊆ Ioo (c0 i) (d0 i)) ∧
      H.regularizedStageStart T 0 cut = 0 ∧ H.regularizedStageEnd T v first = v ∧
      ∀ a ∈ Ioo 0 a0,
        ∃ (lo hi : J → ℝ) (s : Fin (2 * N + 3) → ℝ),
          StrictMono s ∧ s 0 = a ∧ s (Fin.last (2 * N + 2)) = v ∧
          s ⟨2 * N + 1, by omega⟩ = b ∧
          (∀ k, s ⟨2 * k.val, by omega⟩ = lo (j k) ∧
            s ⟨2 * k.val + 1, by omega⟩ = hi (j k)) ∧
          (∀ k, s ⟨2 * k.val + 1, by omega⟩ = c (e k) ∧
            s ⟨2 * k.val + 2, by omega⟩ = d (e k)) ∧
          lo jl = a ∧ hi jf = b ∧
          (∀ i, hi (jn i) = c i ∧ lo (jo i) = d i) ∧
          (∀ x : J, H.regularizedStageStart T 0 x.val < lo x ∧ lo x < hi x ∧
            hi x < H.regularizedStageEnd T v x.val) := by
  classical
  intro J E jo jn jf jl N c0 d0 hcollar
  let EP := {i : Fin H.eventCount //
    first ≤ i.castSucc ∧ i.succ ≤ cut ∧ 0 < Real.sqrt (T - H.time i.succ)}
  have hw (i : E) : 0 < Real.sqrt (T - H.time i.val.succ) :=
    Real.sqrt_pos.mpr (sub_pos.mpr ((H.time_strictMono.monotone i.property.2).trans_lt hcut.1))
  let ep : E ≃ EP :=
    { toFun := fun i => ⟨i.val, i.property.1, i.property.2, hw i⟩
      invFun := fun i => ⟨i.val, i.property.1, i.property.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨pos, hfp, hpc, hchar, _, hstart, hend, _, _, j, eP, cP, dP, a0,
      _, _, hj0, hjLast, hjEvent, ha0, ha0b, hcP, _, _, hpieces⟩ :=
    H.exists_ordered_positive_stage_pieces first cut hfc ⟨hcut.1.le, hcut.2⟩ hpast hbv hmb
      (fun i => c0 (ep.symm i)) (fun i => d0 (ep.symm i))
      (fun i => hcollar (ep.symm i))
  have hpos : pos = cut := hchar.mpr hcut.1
  subst pos
  let e : Fin N ≃ E := eP.trans ep.symm
  let c : E → ℝ := fun i => cP (ep i)
  let d : E → ℝ := fun i => dP (ep i)
  have hce (k : Fin N) : c (e k) = cP (eP k) := ep.apply_symm_apply (eP k) ▸ rfl
  have hde (k : Fin N) : d (e k) = dP (eP k) := ep.apply_symm_apply (eP k) ▸ rfl
  have hj0' : j 0 = jl := Subtype.ext hj0
  have hjLast' : j (Fin.last N) = jf := Subtype.ext hjLast
  have hjEvent' (k : Fin N) : j k.castSucc = jn (e k) ∧ j k.succ = jo (e k) :=
    ⟨Subtype.ext (hjEvent k).1.symm, Subtype.ext (hjEvent k).2.symm⟩
  refine ⟨j, e, c, d, a0, hj0', hjLast', hjEvent', ha0, ha0b, ?_, hstart, hend, ?_⟩
  · intro i
    have hi := hcP (ep i)
    simp only [ep.symm_apply_apply] at hi
    exact ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.2.2.2, hi.2.2.2.1⟩
  · intro a ha
    obtain ⟨s, hs, hs0, hsv, hsb, hscd, hgap⟩ := hpieces a ha
    let lo : J → ℝ := fun x => s ⟨2 * (j.symm x).val, by have hh := (j.symm x).isLt; omega⟩
    let hi : J → ℝ := fun x => s ⟨2 * (j.symm x).val + 1, by have hh := (j.symm x).isLt; omega⟩
    have hleft (k : Fin (N + 1)) : s ⟨2 * k.val, by omega⟩ = lo (j k) := by
      simp only [lo, j.symm_apply_apply]
    have hright (k : Fin (N + 1)) : s ⟨2 * k.val + 1, by omega⟩ = hi (j k) := by
      simp only [hi, j.symm_apply_apply]
    have hcd (k : Fin N) : s ⟨2 * k.val + 1, by omega⟩ = c (e k) ∧
        s ⟨2 * k.val + 2, by omega⟩ = d (e k) :=
      ⟨(hscd k).1.trans (hce k).symm, (hscd k).2.trans (hde k).symm⟩
    refine ⟨lo, hi, s, hs, hs0, hsv, hsb, fun k => ⟨hleft k, hright k⟩,
      hcd, ?_, ?_, ?_, ?_⟩
    · rw [← hj0', ← hleft]
      exact hs0
    · rw [← hjLast', ← hright]
      exact hsb
    · intro i
      obtain ⟨k, rfl⟩ := e.surjective i
      constructor
      · rw [← (hjEvent' k).1, ← hright]
        exact (hcd k).1
      · rw [← (hjEvent' k).2, ← hleft]
        have hidx : (⟨2 * k.succ.val, by omega⟩ : Fin (2 * N + 3)) =
            ⟨2 * k.val + 2, by omega⟩ := Fin.ext (by simp only [Fin.val_succ]; omega)
        rw [hidx]
        exact (hcd k).2
    · intro x
      obtain ⟨k, rfl⟩ := j.surjective x
      rw [← hleft, ← hright]
      exact ⟨(hgap k).1, hs (by change 2 * k.val < 2 * k.val + 1; omega), (hgap k).2⟩

theorem exists_physical_collar_reserve_of_attained_action
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {T B v : ℝ} (hv : 0 < v)
    (hupper : T ∈ Ioc (H.time last) (H.stageEndTime last))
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
          (Real.sqrt (T - H.time i.succ)))) :
    let J := H.StageInterval first last;
    let E := {i : Fin H.eventCount // first ≤ i.castSucc ∧ i.succ ≤ last};
    let jo (i : E) : J := ⟨i.val.castSucc, i.property.1,
      i.val.castSucc_le_succ.trans i.property.2⟩;
    let jn (i : E) : J := ⟨i.val.succ,
      i.property.1.trans i.val.castSucc_le_succ, i.property.2⟩;
    let jf : J := ⟨first, le_rfl, hle⟩;
    let jl : J := ⟨last, hle, le_rfl⟩;
    let N := last.val - first.val;
    ∃ (DT : Analysis.TimeInterval.RealTimeInterval)
      (ST : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := (H.stage first).Carrier))
      (b lowT highT : ℝ) (alphaT : ℝ → (H.stage first).Carrier),
      IsSolutionOn ST DT ∧
      (∀ t, ST.metric t = H.stageMetric first t) ∧
      0 < b ∧ b < v ∧
      (H.regularizedStageStart T 0 first + H.regularizedStageEnd T v first) / 2 < b ∧
      lowT < b ∧ v < highT ∧
      (∀ r ∈ Ioo lowT highT, T - r ^ 2 ∈ DT.regular) ∧
      ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ alphaT ∧
      IsLRegularizedGeodesicOn ST DT T alphaT (Icc b v) ∧
      EqOn alphaT (gamma jf) (Icc b v) ∧
      alphaT =ᶠ[𝓝 b] gamma jf ∧
      alphaT v = gamma jf v ∧
      DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) alphaT v =
        DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (gamma jf) v ∧
      lRegularizedAction ST T alphaT b v =
        H.stageRegularizedAction first T (gamma jf) b v ∧
      ∃ (C D : E → ℝ) (hCs : ∀ i, C i < H.time i.val.succ)
        (hsD : ∀ i, H.time i.val.succ < D i)
        (W : (i : E) → TopologicalSpace.Opens (H.event i.val).incoming.terminalRegularOpen)
        (FC : (i : E) → PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          (H.event i.val).incoming.terminalRegularOpen (H.stage i.val.succ).Carrier ∞)
        (SS : (i : E) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := W i))
        (hold : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
          (fun z : W i => z.val.val))
        (hnew : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
          (fun z : W i => FC i z.val))
        (c0 d0 : E → ℝ) (eta : (i : E) → ℝ → W i),
        (∀ i,
          0 < Real.sqrt (T - H.time i.val.succ) ∧
          Real.sqrt (T - H.time i.val.succ) < v ∧
          H.time i.val.castSucc < C i ∧ D i < H.stageEndTime i.val.succ ∧
          (FC i).source = W i ∧ IsSolutionOn (SS i) (Analysis.TimeInterval.RealTimeInterval.closed (C i) (D i) ((hCs i).trans (hsD i)).le) ∧
          (∀ z : W i, (H.event i.val).RegularCrossing z.val.val (FC i z.val)) ∧
          (∀ t ∈ Ico (C i) (H.time i.val.succ), (SS i).metric t =
            localPullMetric (H.stageMetric i.val.castSucc t)
              (fun z : W i => z.val.val) (hold i)) ∧
          (∀ t ∈ Icc (H.time i.val.succ) (D i), (SS i).metric t =
            localPullMetric (H.stageMetric i.val.succ t)
              (fun z : W i => FC i z.val) (hnew i)) ∧
          (SS i).metric (H.time i.val.succ) =
            (H.event i.val).terminal.metric.restrictOpen (W i) ∧
          0 < c0 i ∧ c0 i < Real.sqrt (T - H.time i.val.succ) ∧
          Real.sqrt (T - H.time i.val.succ) < d0 i ∧ d0 i < v ∧
          H.regularizedStageStart T 0 i.val.succ < c0 i ∧
          d0 i < H.regularizedStageEnd T v i.val.castSucc ∧
          (∀ r ∈ Icc (c0 i) (d0 i), T - r ^ 2 ∈ Ioo (C i) (D i)) ∧
          Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (eta i) (c0 i) (d0 i) ∧
          ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (eta i) (Icc (c0 i) (d0 i)) ∧
          IsLRegularizedGeodesicOn (SS i) (Analysis.TimeInterval.RealTimeInterval.closed (C i) (D i) ((hCs i).trans (hsD i)).le) T (eta i) (Ioo (c0 i) (d0 i)) ∧
          EqOn ((fun z : W i => FC i z.val) ∘ eta i) (gamma (jn i))
            (Icc (c0 i) (Real.sqrt (T - H.time i.val.succ))) ∧
          EqOn ((fun z : W i => z.val.val) ∘ eta i) (gamma (jo i))
            (Icc (Real.sqrt (T - H.time i.val.succ)) (d0 i)) ∧
          IntervalIntegrable (lRegularizedLagrangian (SS i) T (eta i))
            volume (c0 i) (d0 i) ∧
          lRegularizedAction (SS i) T (eta i) (c0 i) (d0 i) =
            H.stageRegularizedAction i.val.succ T (gamma (jn i)) (c0 i)
              (Real.sqrt (T - H.time i.val.succ)) +
            H.stageRegularizedAction i.val.castSucc T (gamma (jo i))
              (Real.sqrt (T - H.time i.val.succ)) (d0 i)) ∧
        ∃ (j : Fin (N + 1) ≃ J) (e : Fin N ≃ E)
          (c d : E → ℝ) (a0 : ℝ),
          j 0 = jl ∧ j (Fin.last N) = jf ∧
          (∀ k, j k.castSucc = jn (e k) ∧ j k.succ = jo (e k)) ∧
          0 < a0 ∧ a0 < b ∧
          (∀ i, a0 < c i ∧ c i < Real.sqrt (T - H.time i.val.succ) ∧
            Real.sqrt (T - H.time i.val.succ) < d i ∧ d i < b ∧
            Icc (c i) (d i) ⊆ Ioo (c0 i) (d0 i)) ∧
          H.regularizedStageStart T 0 last = 0 ∧
          H.regularizedStageEnd T v first = v ∧
          (∀ x : J, H.regularizedStageStart T 0 x.val <
            H.regularizedStageEnd T v x.val) ∧
          ∀ a ∈ Ioo 0 a0,
            ∃ (lo hi : J → ℝ) (s : Fin (2 * N + 3) → ℝ),
              StrictMono s ∧ s 0 = a ∧ s (Fin.last (2 * N + 2)) = v ∧
              s ⟨2 * N + 1, by omega⟩ = b ∧
              (∀ k, s ⟨2 * k.val, by omega⟩ = lo (j k) ∧
                s ⟨2 * k.val + 1, by omega⟩ = hi (j k)) ∧
              (∀ k, s ⟨2 * k.val + 1, by omega⟩ = c (e k) ∧
                s ⟨2 * k.val + 2, by omega⟩ = d (e k)) ∧
              lo jl = a ∧ hi jf = b ∧
              (∀ i, hi (jn i) = c i ∧ lo (jo i) = d i) ∧
              (∀ x : J, H.regularizedStageStart T 0 x.val < lo x ∧ lo x < hi x ∧
                hi x < H.regularizedStageEnd T v x.val) ∧
              T - a ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) ∧
              (∀ x : J, H.regularizedStageStart T a x.val ≤ lo x ∧ lo x ≤ hi x ∧
                hi x ≤ H.regularizedStageEnd T v x.val) ∧
              Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma jl) 0 a := by
  classical
  intro J E jo jn jf jl N
  have hupperClosed : T ∈ Icc (H.time last) (H.stageEndTime last) :=
    ⟨hupper.1.le, hupper.2⟩
  have hscalarClock : ∀ j : J,
      ∀ r ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val),
      ∀ x : (H.stage j.val).Carrier,
        -B ≤ metricScalarAt (H.stageMetric j.val (T - r ^ 2)) x := by
    intro j r hr x
    exact hscalar j.val (T - r ^ 2) (H.mapsTo_regularizedStage_Ioo T 0 v j.val hr) x
  obtain ⟨DT, ST, hST, hmetricT, _, _, _, cTail, b, lowT, highT,
      _, hmaxb, hbv, hb0, hlowT, hhighT, hregT,
      alphaT, hsmoothT, hgeoT, hcenterT, hgermT, hvalueT, hvelocityT, hactionT⟩ :=
    H.exists_smooth_terminal_stage_piece first last hle hv hupperClosed hpast hscalarClock
      gamma hgammaAC hgammaInt hgammaNodes hmin hC1Atv
  have hmb :
      (H.regularizedStageStart T 0 first + H.regularizedStageEnd T v first) / 2 < b :=
    (le_max_right cTail _).trans_lt hmaxb
  obtain ⟨C, D, hCs, hsD, W, FC, SS, hold, hnew, c0, d0, eta, hphysical, _⟩ :=
    H.exists_positive_prefix_survivor_collars first last hle hv hupperClosed hpast
      hscalarClock gamma hgammaAC hgammaInt hgammaNodes hmin last le_rfl hupper
      b ⟨hb0, hbv⟩ hmb hcross
  have hclips (i : E) :
      H.regularizedStageStart T 0 i.val.succ < c0 i ∧
      c0 i < Real.sqrt (T - H.time i.val.succ) ∧
      Real.sqrt (T - H.time i.val.succ) < d0 i ∧
      d0 i < H.regularizedStageEnd T v i.val.castSucc := by
    rcases hphysical i with ⟨_, _, _, _, _, _, _, _, _, _, _,
      hcw, hwd, _, hclipNew, hclipOld, _⟩
    exact ⟨hclipNew, hcw, hwd, hclipOld⟩
  obtain ⟨j, e, c, d, a0, hj0, hjLast, hjEvent, ha0, ha0b,
      hcollar, hstart, hend, hpieces⟩ :=
    H.exists_ordered_prefix_piece_intervals first last hle hupper hpast hbv hmb
      c0 d0 hclips
  obtain ⟨lastPos, _, _, hchar, _, _, _, hpositive, _⟩ :=
    H.exists_positive_regularized_stage_interval first last hle hv hupperClosed hpast
  have hlastPos : lastPos = last := hchar.mpr hupper.1
  have hpositiveOriginal (x : J) :
      H.regularizedStageStart T 0 x.val < H.regularizedStageEnd T v x.val := by
    apply hpositive x.val x.property.1
    simpa only [hlastPos] using x.property.2
  refine ⟨DT, ST, b, lowT, highT, alphaT, hST, hmetricT, hb0, hbv, hmb,
    hlowT, hhighT, hregT, hsmoothT, hgeoT, hcenterT, hgermT, hvalueT, hvelocityT, hactionT,
    C, D, hCs, hsD, W, FC, SS, hold, hnew, c0, d0, eta, hphysical,
    j, e, c, d, a0, hj0, hjLast, hjEvent, ha0, ha0b, hcollar, hstart, hend,
    hpositiveOriginal, ?_⟩
  intro a ha
  obtain ⟨lo, hi, s, hs, hs0, hsv, hsb, hsO, hsS, hlo, hhi, hjoin, hgap⟩ := hpieces a ha
  have haInterval :
      a ∈ Ioo (H.regularizedStageStart T 0 last) (H.regularizedStageEnd T v last) := by
    rw [← hlo]
    exact ⟨(hgap jl).1, (hgap jl).2.1.trans (hgap jl).2.2⟩
  have haClock : T - a ^ 2 ∈ H.stageDomain last :=
    H.mapsTo_regularizedStage_Ioo T 0 v last haInterval
  have hupperCut : T - a ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) :=
    ⟨H.time_le_of_mem_stageDomain haClock, H.le_stageEndTime_of_mem_stageDomain haClock⟩
  have haLo (x : J) : a ≤ lo x := by
    obtain ⟨k, rfl⟩ := j.surjective x
    rw [← (hsO k).1, ← hs0]
    exact hs.monotone (Fin.zero_le _)
  have hboundsCut (x : J) :
      H.regularizedStageStart T a x.val ≤ lo x ∧ lo x ≤ hi x ∧
        hi x ≤ H.regularizedStageEnd T v x.val := by
    refine ⟨?_, (hgap x).2.1.le, (hgap x).2.2.le⟩
    rw [H.regularizedStageStart_eq_max_zero T ha.1.le]
    exact max_le (haLo x) (hgap x).1.le
  have hprefixSubset : uIcc (0 : ℝ) a ⊆
      uIcc (H.regularizedStageStart T 0 last) (H.regularizedStageEnd T v last) := by
    rw [hstart, uIcc_of_le ha.1.le, uIcc_of_le (ha.1.le.trans haInterval.2.le)]
    exact Icc_subset_Icc le_rfl haInterval.2.le
  have hprefixAC : Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma jl) 0 a :=
    Manifold.absolutelyContinuousOnInterval_mono (hgammaAC jl) hprefixSubset
  exact ⟨lo, hi, s, hs, hs0, hsv, hsb, hsO, hsS, hlo, hhi, hjoin, hgap,
    hupperCut, hboundsCut, hprefixAC⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

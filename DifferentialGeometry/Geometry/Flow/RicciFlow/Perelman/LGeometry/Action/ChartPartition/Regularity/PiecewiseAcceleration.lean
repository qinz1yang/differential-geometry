module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Chart.CarrierLocalMinimality
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Chart.LocalMinimality
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Chart.MinimizerEquation

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Filter Set
open scoped ContDiff _root_.Manifold _root_.Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

omit [CompactSpace M] in
theorem lRegularizedAction_minimizer_acceleration_eq_on_chart_piece_interior
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (T a b : Real) {m : Nat} (t : Fin (m + 1) → Real)
    (ht : StrictMono t) (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b)
    (p : Fin m → M) (gamma : Real → M) (hgamma : Continuous gamma)
    (u : (i : Fin m) → timeH1 E (partitionIntervalLength t i))
    (hsrc : ∀ i, MapsTo gamma
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source)
    (hrep : ∀ i, EqOn (u i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular)
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b) :
    ∀ (i : Fin m) (s : Real), s ∈ Ioo (t i.castSucc) (t i.succ) →
      covDerivAlong (I := I) (S.metric (T - s ^ 2))
          gamma (fun q ↦ DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma q) s =
        lRegularizedAccel S T s (gamma s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma s) := by
  classical
  let hSc : ScalarContinuousOn (I := I) (M := M) S D := ⟨hS.scalarCont⟩
  intro i s hs
  have hpos : t i.castSucc < t i.succ := ht Fin.castSucc_lt_succ
  have hL : 0 < partitionIntervalLength t i := by
    simpa only [partitionIntervalLength] using sub_pos.mpr hpos
  have hleft : a ≤ t i.castSucc := by
    rw [← ht0]
    exact ht.monotone (Fin.zero_le _)
  have hright : t i.succ ≤ b := by
    rw [← htlast]
    exact ht.monotone (Fin.le_last _)
  have hshift : MapsTo (fun r : Real ↦ t i.castSucc + r)
      (Icc (0 : Real) (partitionIntervalLength t i))
      (Icc (t i.castSucc) (t i.succ)) := by
    intro r hr
    change r ∈ Icc (0 : Real) (t i.succ - t i.castSucc) at hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hregi : ∀ r ∈ Icc (0 : Real) (partitionIntervalLength t i),
      T - (t i.castSucc + r) ^ 2 ∈ D.regular := by
    intro r hr
    exact hreg (t i.castSucc + r)
      ⟨hleft.trans (hshift hr).1, (hshift hr).2.trans hright⟩
  have hchart : MapsTo (u i).toFun (Icc (0 : Real) (partitionIntervalLength t i))
      (interior (extChartAt I (p i)).target) := by
    rw [(isOpen_extChartAt_target (I := I) (p i)).interior_eq]
    intro r hr
    rw [hrep i hr]
    exact (extChartAt I (p i)).map_source (by
      simpa only [extChartAt_source] using hsrc i (hshift hr))
  have hlocal : IsLocalMinOn
      (lChartAction S D T (t i.castSucc) (p i))
      (Analysis.Calculus.Variation.EulerLagrange.sameTimeEnds (u i)) (u i) :=
    lChartAction_isLocalMinOn_of_lRegularizedAction_minimizer S hS.smoothMetric hSc T a b t ht.monotone
      ht0 htlast p gamma hgamma u hsrc hrep hreg hmin i hpos
  let r : Real := s - t i.castSucc
  have hr : r ∈ Ioo (0 : Real) (partitionIntervalLength t i) := by
    dsimp only [r, partitionIntervalLength]
    constructor <;> linarith [hs.1, hs.2]
  let alpha : Real → M := fun q ↦
    (extChartAt I (p i)).symm ((u i).toFun (q - t i.castSucc))
  have hacc := lChartAction_minimizer_acceleration_eq (I := I) S hS T (t i.castSucc)
    (p i) hL (u i) hregi hchart hlocal r hr
  have hsadd : t i.castSucc + r = s := by
    dsimp only [r]
    ring
  have heqOn : EqOn gamma alpha (Ioo (t i.castSucc) (t i.succ)) := by
    intro q hq
    have hqr : q - t i.castSucc ∈ Icc (0 : Real) (partitionIntervalLength t i) := by
      dsimp only [partitionIntervalLength]
      constructor <;> linarith [hq.1, hq.2]
    have hqsrc : gamma q ∈ (extChartAt I (p i)).source := by
      simpa only [extChartAt_source] using
        hsrc i ⟨hq.1.le, hq.2.le⟩
    have hinv := (extChartAt I (p i)).left_inv hqsrc
    dsimp only [alpha]
    rw [hrep i hqr]
    have hsum : t i.castSucc + (q - t i.castSucc) = q := by ring
    simpa only [hsum] using hinv.symm
  have heq : gamma =ᶠ[nhds s] alpha :=
    heqOn.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs)
  have hvel : ∀ᶠ q in nhds s,
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma q : E) =
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha q : E) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with q hq
    have hqeq : gamma =ᶠ[nhds q] alpha :=
      heqOn.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hq)
    exact congrArg (fun L : Real →L[Real] E ↦ L (1 : Real))
      (Filter.EventuallyEq.mfderiv_eq
        (I := modelWithCornersSelf Real Real) (I' := I) hqeq)
  have hcov :=
    DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.covDerivAlong_congr_curve
      (I := I) (S.metric (T - s ^ 2))
      (fun q ↦ DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma q)
      (fun q ↦ DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha q) heq hvel
  change
    (covDerivAlong (I := I) (S.metric (T - s ^ 2)) gamma
        (fun q ↦ DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma q) s : E) =
      (lRegularizedAccel S T s (gamma s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma s) : E)
  rw [hcov, heq.self_of_nhds, hvel.self_of_nhds, ← hsadd]
  exact congrArg (fun v : TangentSpace I (alpha (t i.castSucc + r)) ↦ (v : E)) hacc

end DifferentialGeometry.RicciFlow.Perelman

end
section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Filter Set
open scoped ContDiff _root_.Manifold _root_.Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}
omit [CompactSpace M] in
theorem lRegularizedAction_minimizer_acceleration_eq_on_chart_piece_interior_of_spatial_derivatives
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (T a b : Real) {m : Nat} (t : Fin (m + 1) → Real)
    (ht : StrictMono t) (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b)
    (p : Fin m → M) (gamma : Real → M) (hgamma : Continuous gamma)
    (u : (i : Fin m) → timeH1 E (partitionIntervalLength t i))
    (hsrc : ∀ i, MapsTo gamma
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source)
    (hrep : ∀ i, EqOn (u i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (J : Set Real) (hJ : J ⊆ D.carrier)
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J)
    (hreg : ∀ s ∈ Ioo a b, T - s ^ 2 ∈ D.regular)
    (hGramFd : ∀ i, ContinuousOn (fun z : Real × E => fderiv Real
      (fun y : E => Operator.Family.Gram.chartGramOp (I := I) (S.family D) (p i) (z.1, y)) z.2)
      (J ×ˢ interior (extChartAt I (p i)).target))
    (hScalFd : ∀ i, ContinuousOn (fun z : Real × E => fderiv Real
      (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) (p i) (S.scalar z.1)) z.2)
      (J ×ˢ interior (extChartAt I (p i)).target))
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b)
    (i : Fin m) (s : Real) (hs : s ∈ Ioo (t i.castSucc) (t i.succ)) :
      covDerivAlong (I := I) (S.metric (T - s ^ 2))
          gamma (fun q ↦ DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma q) s =
        lRegularizedAccel S T s (gamma s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma s) := by
  classical
  let hSc : ScalarContinuousOn (I := I) (M := M) S D := ⟨hS.scalarCont⟩
  have hpos : t i.castSucc < t i.succ :=
    ht Fin.castSucc_lt_succ
  have hL : 0 < partitionIntervalLength t i := by
    simpa only [partitionIntervalLength] using sub_pos.mpr hpos
  have hleft : a ≤ t i.castSucc := by
    rw [← ht0]
    exact ht.monotone (Fin.zero_le _)
  have hright : t i.succ ≤ b := by
    rw [← htlast]
    exact ht.monotone (Fin.le_last _)
  have hshift : MapsTo (fun r : Real ↦ t i.castSucc + r)
      (Icc (0 : Real) (partitionIntervalLength t i))
      (Icc (t i.castSucc) (t i.succ)) := by
    intro r hr
    change r ∈ Icc (0 : Real) (t i.succ - t i.castSucc) at hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have htimei : ∀ r ∈ Icc (0 : Real) (partitionIntervalLength t i),
      T - (t i.castSucc + r) ^ 2 ∈ J := by
    intro r hr
    exact htime (t i.castSucc + r)
      ⟨hleft.trans (hshift hr).1, (hshift hr).2.trans hright⟩
  have hregi : ∀ r ∈ Ioo (0 : Real) (partitionIntervalLength t i),
      T - (t i.castSucc + r) ^ 2 ∈ D.regular := by
    intro r hr
    apply hreg
    change r ∈ Ioo (0 : Real) (t i.succ - t i.castSucc) at hr
    constructor <;> linarith [hr.1, hr.2]
  have hchart : MapsTo (u i).toFun (Icc (0 : Real) (partitionIntervalLength t i))
      (interior (extChartAt I (p i)).target) := by
    rw [(isOpen_extChartAt_target (I := I) (p i)).interior_eq]
    intro r hr
    rw [hrep i hr]
    exact (extChartAt I (p i)).map_source (by
      simpa only [extChartAt_source] using hsrc i (hshift hr))
  have hlocal : IsLocalMinOn
      (lChartAction S D T (t i.castSucc) (p i))
      (Analysis.Calculus.Variation.EulerLagrange.sameTimeEnds (u i)) (u i) :=
    lChartAction_isLocalMinOn_of_lRegularizedAction_minimizer_of_carrier S hS.smoothMetric hSc T a b t ht.monotone
      ht0 htlast p gamma hgamma u hsrc hrep (fun s hs => hJ (htime s hs)) hmin i hpos
  let r : Real := s - t i.castSucc
  have hr : r ∈ Ioo (0 : Real) (partitionIntervalLength t i) := by
    dsimp only [r, partitionIntervalLength]
    constructor <;> linarith [hs.1, hs.2]
  let alpha : Real → M := fun q ↦
    (extChartAt I (p i)).symm ((u i).toFun (q - t i.castSucc))
  have hacc := lChartAction_minimizer_acceleration_eq_of_spatial_derivatives (I := I) S hS T (t i.castSucc)
    (p i) hL (u i) hJ htimei hregi (hGramFd i) (hScalFd i) hchart hlocal r hr
  have hsadd : t i.castSucc + r = s := by
    dsimp only [r]
    ring
  have heqOn : EqOn gamma alpha (Ioo (t i.castSucc) (t i.succ)) := by
    intro q hq
    have hqr : q - t i.castSucc ∈ Icc (0 : Real) (partitionIntervalLength t i) := by
      dsimp only [partitionIntervalLength]
      constructor <;> linarith [hq.1, hq.2]
    have hqsrc : gamma q ∈ (extChartAt I (p i)).source := by
      simpa only [extChartAt_source] using
        hsrc i ⟨hq.1.le, hq.2.le⟩
    have hinv := (extChartAt I (p i)).left_inv hqsrc
    dsimp only [alpha]
    rw [hrep i hqr]
    have hsum : t i.castSucc + (q - t i.castSucc) = q := by ring
    simpa only [hsum] using hinv.symm
  have heq : gamma =ᶠ[nhds s] alpha :=
    heqOn.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs)
  have hvel : ∀ᶠ q in nhds s,
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma q : E) =
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha q : E) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with q hq
    have hqeq : gamma =ᶠ[nhds q] alpha :=
      heqOn.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hq)
    exact congrArg (fun L : Real →L[Real] E ↦ L (1 : Real))
      (Filter.EventuallyEq.mfderiv_eq
        (I := modelWithCornersSelf Real Real) (I' := I) hqeq)
  have hcov :=
    DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.covDerivAlong_congr_curve
      (I := I) (S.metric (T - s ^ 2))
      (fun q ↦ DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma q)
      (fun q ↦ DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha q) heq hvel
  change
    (covDerivAlong (I := I) (S.metric (T - s ^ 2)) gamma
        (fun q ↦ DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma q) s : E) =
      (lRegularizedAccel S T s (gamma s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma s) : E)
  rw [hcov, heq.self_of_nhds, hvel.self_of_nhds, ← hsadd]
  exact congrArg (fun v : TangentSpace I (alpha (t i.castSucc + r)) ↦ (v : E)) hacc
end DifferentialGeometry.RicciFlow.Perelman

end

end

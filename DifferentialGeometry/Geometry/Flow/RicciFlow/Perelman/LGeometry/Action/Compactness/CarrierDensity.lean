module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Chart.CarrierAction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.ChartPartition.Construction.Sobolev
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Defs
public import DifferentialGeometry.Geometry.Operator.Family.Gram.CarrierStrongConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Compactness.ActionDensity

public section

noncomputable section

open DifferentialGeometry.Analysis.Parabolic

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Filter Function MeasureTheory Set
open scoped ContDiff _root_.Manifold _root_.Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [UniformSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

omit [I.Boundaryless] [CompactSpace M] in
theorem lAction_chart_lim_of_carrier
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hMet : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D (S.family D).metric)
    (hSc : ScalarContinuousOn (I := I) (M := M) S D)
    (T a b : Real) {m : Nat} (t : Fin (m + 1) → Real)
    (htmono : Monotone t) (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b)
    (p : Fin m → M) (alpha : Nat → Real → M) (gamma : Real → M)
    (u : (i : Fin m) → Nat → timeH1 E (partitionIntervalLength t i))
    (uLim : (i : Fin m) → timeH1 E (partitionIntervalLength t i))
    (hsrc : ∀ i n, MapsTo (alpha n)
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source)
    (hrep : ∀ i n, EqOn (u i n).toFun
      (fun r ↦ extChartAt I (p i) (alpha n (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (hsrcLim : ∀ i, MapsTo gamma
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source)
    (hrepLim : ∀ i, EqOn (uLim i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (K : Fin m → Set E) (hKc : ∀ i, IsCompact (K i))
    (hKchart : ∀ i, K i ⊆ interior (extChartAt I (p i)).target)
    (huK : ∀ i n (r : Icc (0 : Real) (partitionIntervalLength t i)),
      (u i n).toFun r.1 ∈ K i)
    (huLimK : ∀ i (r : Icc (0 : Real) (partitionIntervalLength t i)),
      (uLim i).toFun r.1 ∈ K i)
    (hu : ∀ i, TendstoUniformly
      (fun n (r : Icc (0 : Real) (partitionIntervalLength t i)) ↦ (u i n).toFun r.1)
      (fun r ↦ (uLim i).toFun r.1) atTop)
    (hdu : ∀ i, Tendsto (fun n ↦ (u i n).deriv) atTop
      (nhds (uLim i).deriv))
    (halpha : ∀ n, ContinuousOn (alpha n) (Icc a b))
    (huniform : TendstoUniformly
      (fun n (s : Icc a b) ↦ alpha n s.1)
      (fun s ↦ gamma s.1) atTop)
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.carrier) :
    Tendsto (fun n ↦ lRegularizedAction S T (alpha n) a b) atTop
      (nhds (lRegularizedAction S T gamma a b)) := by
  classical
  have hab : a ≤ b := by
    rw [← ht0, ← htlast]
    exact htmono (Fin.zero_le _)
  have hleft (i : Fin m) : a ≤ t i.castSucc := by
    rw [← ht0]
    exact htmono (Fin.zero_le _)
  have hseg (i : Fin m) : t i.castSucc ≤ t i.succ :=
    htmono Fin.castSucc_lt_succ.le
  have hright (i : Fin m) : t i.succ ≤ b := by
    rw [← htlast]
    exact htmono (Fin.le_last _)
  have hpieceSub (i : Fin m) :
      Icc (t i.castSucc) (t i.succ) ⊆ Icc a b :=
    Icc_subset_Icc (hleft i) (hright i)
  let kin : Fin m → Nat → Real := fun i n ↦
    ∫ r in (0 : Real)..partitionIntervalLength t i, (1 / 2 : Real) * inner Real
      (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) (p i)
        (T - (t i.castSucc + r) ^ 2, (u i n).toFun r) ((u i n).deriv r))
      ((u i n).deriv r)
  let kinLim : Fin m → Real := fun i ↦
    ∫ r in (0 : Real)..partitionIntervalLength t i, (1 / 2 : Real) * inner Real
      (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) (p i)
        (T - (t i.castSucc + r) ^ 2, (uLim i).toFun r) ((uLim i).deriv r))
      ((uLim i).deriv r)
  let pot : Fin m → Nat → Real := fun i n ↦
    ∫ s in (t i.castSucc)..(t i.succ),
      2 * s ^ 2 * S.scalar (T - s ^ 2) (alpha n s)
  let potLim : Fin m → Real := fun i ↦
    ∫ s in (t i.castSucc)..(t i.succ),
      2 * s ^ 2 * S.scalar (T - s ^ 2) (gamma s)
  have hkin (i : Fin m) : Tendsto (kin i) atTop (nhds (kinLim i)) := by
    have hL : 0 ≤ partitionIntervalLength t i := sub_nonneg.mpr (hseg i)
    have htc : ContinuousOn
        (fun r : Real ↦ T - (t i.castSucc + r) ^ 2)
        (Icc (0 : Real) (partitionIntervalLength t i)) :=
      (continuous_const.sub ((continuous_const.add continuous_id).pow 2)).continuousOn
    have htreg : MapsTo (fun r : Real ↦ T - (t i.castSucc + r) ^ 2)
        (Icc (0 : Real) (partitionIntervalLength t i)) D.carrier := by
      intro r hr
      apply hreg (t i.castSucc + r)
      have hr2 : r ≤ t i.succ - t i.castSucc := by
        simpa only [partitionIntervalLength] using hr.2
      exact ⟨by linarith [hleft i, hr.1], by
        linarith [hr2, hright i]⟩
    simpa only [kin, kinLim] using
      DifferentialGeometry.Geometry.Operator.Family.Gram.chartKin_tendsto_of_carrier (I := I) hMet (p i) hL
        (fun r : Real ↦ T - (t i.castSucc + r) ^ 2) htc htreg
        (hKc i) (fun z hz => interior_subset (hKchart i hz)) (u i) (uLim i) (huK i) (huLimK i)
        (hu i) (hdu i)
  have hpot (i : Fin m) : Tendsto (pot i) atTop (nhds (potLim i)) := by
    have hcarrier : ∀ s ∈ Icc (t i.castSucc) (t i.succ),
        T - s ^ 2 ∈ D.carrier := fun s hs ↦
      hreg s (hpieceSub i hs)
    have hconv : TendstoUniformly
        (fun n (s : Icc (t i.castSucc) (t i.succ)) ↦ alpha n s.1)
        (fun s ↦ gamma s.1) atTop := by
      let incl : Icc (t i.castSucc) (t i.succ) → Icc a b :=
        fun s ↦ ⟨s.1, hpieceSub i s.2⟩
      convert huniform.comp incl using 1
      · funext n s
        rfl
      · funext s
        rfl
    let Q : Set M := (extChartAt I (p i)).symm '' K i
    have hQc : IsCompact Q :=
      (hKc i).image_of_continuousOn
        ((continuousOn_extChartAt_symm (I := I) (p i)).mono
          (fun z hz ↦ interior_subset (hKchart i hz)))
    have hval : ∀ n s, s ∈ Icc (t i.castSucc) (t i.succ) → alpha n s ∈ Q := by
      intro n s hs
      have hr : s - t i.castSucc ∈ Icc (0 : Real) (partitionIntervalLength t i) := by
        constructor
        · linarith [hs.1]
        · simp only [partitionIntervalLength]
          linarith [hs.2]
      refine ⟨extChartAt I (p i) (alpha n s), ?_, ?_⟩
      · have hcoord := huK i n ⟨s - t i.castSucc, hr⟩
        rw [hrep i n hr] at hcoord
        have hshift : t i.castSucc + (s - t i.castSucc) = s := by ring
        simpa only [hshift] using hcoord
      · apply (extChartAt I (p i)).left_inv
        rw [extChartAt_source]
        exact hsrc i n hs
    simpa only [pot, potLim] using
      lScalar_tendsto_compact (I := I) S hSc T (t i.castSucc) (t i.succ)
        (hseg i) hcarrier Q hQc alpha gamma
        (fun n ↦ (halpha n).mono (hpieceSub i)) hval hconv
  have hsum : Tendsto
      (fun n ↦ ∑ i : Fin m, (kin i n + pot i n)) atTop
      (nhds (∑ i : Fin m, (kinLim i + potLim i))) := by
    exact tendsto_finsetSum Finset.univ fun i _ ↦ (hkin i).add (hpot i)
  have hact (n : Nat) : lRegularizedAction S T (alpha n) a b =
      ∑ i : Fin m, (kin i n + pot i n) := by
    simpa only [kin, pot] using
      lRegularizedAction_chart_of_carrier S hMet hSc T a b t htmono ht0 htlast p (alpha n)
        (fun i ↦ u i n) (fun i ↦ hsrc i n) (fun i ↦ hrep i n) hreg
  have hlim : lRegularizedAction S T gamma a b =
      ∑ i : Fin m, (kinLim i + potLim i) := by
    simpa only [kinLim, potLim] using
      lRegularizedAction_chart_of_carrier S hMet hSc T a b t htmono ht0 htlast p gamma uLim
        hsrcLim hrepLim hreg
  rw [show (fun n ↦ lRegularizedAction S T (alpha n) a b) =
      (fun n ↦ ∑ i : Fin m, (kin i n + pot i n)) by
        funext n
        exact hact n,
    hlim]
  exact hsum

omit [I.Boundaryless] [CompactSpace M] in
theorem lAction_h1_lim_of_carrier
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hMet : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D (S.family D).metric)
    (hSc : ScalarContinuousOn (I := I) (M := M) S D)
    (T a b : Real) {m : Nat} (t : Fin (m + 1) → Real)
    (htmono : Monotone t) (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b)
    (p : Fin m → M) (alpha : Nat → Real → M) (gamma : Real → M)
    (u : (i : Fin m) → Nat → timeH1 E (partitionIntervalLength t i))
    (uLim : (i : Fin m) → timeH1 E (partitionIntervalLength t i))
    (hsrc : ∀ i n, MapsTo (alpha n)
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source)
    (hrep : ∀ i n, EqOn (u i n).toFun
      (fun r ↦ extChartAt I (p i) (alpha n (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (hsrcLim : ∀ i, MapsTo gamma
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source)
    (hrepLim : ∀ i, EqOn (uLim i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (K : Fin m → Set E) (hKc : ∀ i, IsCompact (K i))
    (hKchart : ∀ i, K i ⊆ interior (extChartAt I (p i)).target)
    (huK : ∀ i n (r : Icc (0 : Real) (partitionIntervalLength t i)),
      (u i n).toFun r.1 ∈ K i)
    (huLimK : ∀ i (r : Icc (0 : Real) (partitionIntervalLength t i)),
      (uLim i).toFun r.1 ∈ K i)
    (hu : ∀ i, Tendsto (u i) atTop (nhds (uLim i)))
    (halpha : ∀ n, ContinuousOn (alpha n) (Icc a b))
    (huniform : TendstoUniformly
      (fun n (s : Icc a b) ↦ alpha n s.1)
      (fun s ↦ gamma s.1) atTop)
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.carrier) :
    Tendsto (fun n ↦ lRegularizedAction S T (alpha n) a b) atTop
      (nhds (lRegularizedAction S T gamma a b)) := by
  exact lAction_chart_lim_of_carrier S hMet hSc T a b t htmono ht0 htlast p alpha gamma
    u uLim hsrc hrep hsrcLim hrepLim K hKc hKchart huK huLimK
    (fun i ↦ timeH1_tendstoUniformly (u i) (uLim i) (hu i))
    (fun i ↦ tendsto_deriv_of_tendsto_timeH1 (u i) (uLim i) (hu i))
    halpha huniform hreg

omit [CompactSpace M] in
theorem lAction_c1_dense_const_nhds_endpoints_of_carrier
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hMet : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D (S.family D).metric)
    (hSc : ScalarContinuousOn (I := I) (M := M) S D)
    (T a b : Real) {m : Nat} (t : Fin (m + 1) → Real)
    (htmono : Monotone t) (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b)
    (p : Fin m → M) (gamma : Real → M)
    (uLim : (i : Fin m) → timeH1 E (partitionIntervalLength t i))
    (hsrcLim : ∀ i, MapsTo gamma
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source)
    (hrepLim : ∀ i, EqOn (uLim i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.carrier) :
    ∃ alpha : Nat → Real → M,
      ∃ u : (i : Fin m) → Nat → timeH1 E (partitionIntervalLength t i),
        (∀ n, ContMDiff (modelWithCornersSelf Real Real) I 1 (alpha n)) ∧
          (∀ n, alpha n a = gamma a) ∧
          (∀ n, alpha n b = gamma b) ∧
          (∀ i n, MapsTo (alpha n)
            (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source) ∧
          (∀ i n, EqOn (u i n).toFun
            (fun r ↦ extChartAt I (p i) (alpha n (t i.castSucc + r)))
            (Icc (0 : Real) (partitionIntervalLength t i))) ∧
          (∀ i, Tendsto (u i) atTop (nhds (uLim i))) ∧
          TendstoUniformly
            (fun n (s : Icc a b) ↦ alpha n s.1)
            (fun s ↦ gamma s.1) atTop ∧
          Tendsto (fun n ↦ lRegularizedAction S T (alpha n) a b) atTop
            (nhds (lRegularizedAction S T gamma a b)) ∧
          (∀ n, alpha n =ᶠ[𝓝 a] fun _ ↦ gamma a) ∧
          (∀ n, alpha n =ᶠ[𝓝 b] fun _ ↦ gamma b) := by
  classical
  have hseg (i : Fin m) : 0 ≤ partitionIntervalLength t i :=
    sub_nonneg.mpr (htmono Fin.castSucc_lt_succ.le)
  have hshift (i : Fin m) : MapsTo (fun r : Real ↦ t i.castSucc + r)
      (Icc (0 : Real) (partitionIntervalLength t i))
      (Icc (t i.castSucc) (t i.succ)) := by
    intro r hr
    change r ∈ Icc (0 : Real) (t i.succ - t i.castSucc) at hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have htar (i : Fin m) (r : Icc (0 : Real) (partitionIntervalLength t i)) :
      (uLim i).toFun r.1 ∈ (extChartAt I (p i)).target := by
    rw [hrepLim i r.2]
    exact (extChartAt I (p i)).map_source (by
      simpa only [extChartAt_source] using hsrcLim i (hshift i r.2))
  obtain ⟨K, hKc, hKtar, huLimInt⟩ :=
    exists_compact_chart_buffers p (fun i ↦ partitionIntervalLength t i) uLim htar
  have hKchart (i : Fin m) :
      K i ⊆ interior (extChartAt I (p i)).target := by
    rw [(isOpen_extChartAt_target (I := I) (p i)).interior_eq]
    exact hKtar i
  have huLimK (i : Fin m) (r : Icc (0 : Real) (partitionIntervalLength t i)) :
      (uLim i).toFun r.1 ∈ K i :=
    interior_subset (huLimInt i r)
  choose w v hvC1 hwv hv0 hvL hvg0 hvgL hw using fun i ↦
    exists_contDiff_one_approximation_flat_at_endpoints (hseg i) (uLim i)
  have hvlim (i : Fin m) : TendstoUniformly
      (fun n (r : Icc (0 : Real) (partitionIntervalLength t i)) ↦ v i n r.1)
      (fun r ↦ (uLim i).toFun r.1) atTop := by
    exact (tendstoUniformly_congr
      (F := fun n (r : Icc (0 : Real) (partitionIntervalLength t i)) ↦ (w i n).toFun r.1)
      (F' := fun n r ↦ v i n r.1)
      (Eventually.of_forall fun n ↦ funext fun r ↦ hwv i n r.2)).mp
        (timeH1_tendstoUniformly (w i) (uLim i) (hw i))
  have hfc (i : Fin m) : IsCompact
      (range fun r : Icc (0 : Real) (partitionIntervalLength t i) ↦ (uLim i).toFun r.1) :=
    isCompact_range (uLim i).continuousOn_toFun.domRestrict
  have hev (i : Fin m) : ∀ᶠ n in atTop,
      ∀ r : Icc (0 : Real) (partitionIntervalLength t i), v i n r.1 ∈ K i :=
    DifferentialGeometry.Topology.eventually_forall_mem_of_tendstoUniformly_of_isCompact_range
      (fun r : Icc (0 : Real) (partitionIntervalLength t i) ↦ (uLim i).toFun r.1)
      (fun n r ↦ v i n r.1) (K i) (hfc i) (huLimInt i) (hvlim i)
  have hall : ∀ᶠ n in atTop, ∀ i,
      ∀ r : Icc (0 : Real) (partitionIntervalLength t i), v i n r.1 ∈ K i :=
    Filter.eventually_all.mpr hev
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hall
  have hvK (i : Fin m) (n : Nat)
      (r : Icc (0 : Real) (partitionIntervalLength t i)) : v i (n + N) r.1 ∈ K i :=
    hN (n + N) (Nat.le_add_left N n) i r
  have hvlimTail (i : Fin m) : TendstoUniformly
      (fun n (r : Icc (0 : Real) (partitionIntervalLength t i)) ↦ v i (n + N) r.1)
      (fun r ↦ (uLim i).toFun r.1) atTop := by
    intro U hU
    exact (tendsto_add_atTop_nat N).eventually (hvlim i U hU)
  obtain ⟨alpha, halpha, halpha0, halphaL, hrepV, hsrc, huniform, hflatLeft, hflatRight⟩ :=
    exists_c1_of_flat_const_nhds_endpoints a b t htmono ht0 htlast p gamma uLim hsrcLim hrepLim
      K hKc hKtar (fun i n ↦ v i (n + N))
      (fun i n ↦ hvC1 i (n + N))
      (fun i n ↦ (hvg0 i (n + N)).trans
        (Eventually.of_forall fun _ ↦ (hv0 i (n + N)).symm))
      (fun i n ↦ (hvgL i (n + N)).trans
        (Eventually.of_forall fun _ ↦ (hvL i (n + N)).symm))
      (fun i n ↦ hv0 i (n + N))
      (fun i n ↦ hvL i (n + N)) hvK huLimK hvlimTail
  let u : (i : Fin m) → Nat → timeH1 E (partitionIntervalLength t i) :=
    fun i n ↦ w i (n + N)
  have hrep (i : Fin m) (n : Nat) : EqOn (u i n).toFun
      (fun r ↦ extChartAt I (p i) (alpha n (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)) :=
    (hwv i (n + N)).trans (hrepV i n)
  have huK (i : Fin m) (n : Nat)
      (r : Icc (0 : Real) (partitionIntervalLength t i)) : (u i n).toFun r.1 ∈ K i := by
    rw [hwv i (n + N) r.2]
    exact hvK i n r
  have hulim (i : Fin m) : Tendsto (u i) atTop (nhds (uLim i)) := by
    exact (hw i).comp (tendsto_add_atTop_nat N)
  have hact : Tendsto (fun n ↦ lRegularizedAction S T (alpha n) a b) atTop
      (nhds (lRegularizedAction S T gamma a b)) :=
    lAction_h1_lim_of_carrier S hMet hSc T a b t htmono ht0 htlast p alpha gamma
      u uLim hsrc hrep hsrcLim hrepLim K hKc hKchart huK huLimK hulim
      (fun n ↦ (halpha n).continuous.continuousOn) huniform hreg
  exact ⟨alpha, u, halpha, halpha0, halphaL, hsrc, hrep, hulim, huniform, hact, hflatLeft, hflatRight⟩

omit [CompactSpace M] in
theorem lAction_c1_dense_of_carrier
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hMet : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D (S.family D).metric)
    (hSc : ScalarContinuousOn (I := I) (M := M) S D)
    (T a b : Real) {m : Nat} (t : Fin (m + 1) → Real)
    (htmono : Monotone t) (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b)
    (p : Fin m → M) (gamma : Real → M)
    (uLim : (i : Fin m) → timeH1 E (partitionIntervalLength t i))
    (hsrcLim : ∀ i, MapsTo gamma
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source)
    (hrepLim : ∀ i, EqOn (uLim i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.carrier) :
    ∃ alpha : Nat → Real → M,
      ∃ u : (i : Fin m) → Nat → timeH1 E (partitionIntervalLength t i),
        (∀ n, ContMDiff (modelWithCornersSelf Real Real) I 1 (alpha n)) ∧
          (∀ n, alpha n a = gamma a) ∧
          (∀ n, alpha n b = gamma b) ∧
          (∀ i n, MapsTo (alpha n)
            (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source) ∧
          (∀ i n, EqOn (u i n).toFun
            (fun r ↦ extChartAt I (p i) (alpha n (t i.castSucc + r)))
            (Icc (0 : Real) (partitionIntervalLength t i))) ∧
          (∀ i, Tendsto (u i) atTop (nhds (uLim i))) ∧
          TendstoUniformly
            (fun n (s : Icc a b) ↦ alpha n s.1)
            (fun s ↦ gamma s.1) atTop ∧
          Tendsto (fun n ↦ lRegularizedAction S T (alpha n) a b) atTop
            (nhds (lRegularizedAction S T gamma a b)) := by
  obtain ⟨alpha, u, halpha, ha, hb, hsrc, hrep, hu, huniform, hact, _, _⟩ :=
    lAction_c1_dense_const_nhds_endpoints_of_carrier S hMet hSc T a b t htmono ht0 htlast
      p gamma uLim hsrcLim hrepLim hreg
  exact ⟨alpha, u, halpha, ha, hb, hsrc, hrep, hu, huniform, hact⟩

omit [CompactSpace M] in
theorem lRegularizedCostC1_le_action_of_chartH1_of_carrier
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hMet : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D (S.family D).metric)
    (hSc : ScalarContinuousOn (I := I) (M := M) S D)
    (T a b : Real) {m : Nat} (t : Fin (m + 1) → Real)
    (htmono : Monotone t) (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b)
    (p : Fin m → M) (gamma : Real → M)
    (uLim : (i : Fin m) → timeH1 E (partitionIntervalLength t i))
    (hsrcLim : ∀ i, MapsTo gamma
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source)
    (hrepLim : ∀ i, EqOn (uLim i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.carrier)
    (hscalar : ∀ s ∈ Icc a b, ∀ z : M, 0 ≤ S.scalar (T - s ^ 2) z) :
    lRegularizedCostC1 S T a b (gamma a) (gamma b) ≤ lRegularizedAction S T gamma a b := by
  have hab : a ≤ b := by
    rw [← ht0, ← htlast]
    exact htmono (Fin.zero_le _)
  have hbdd : BddBelow {r : ℝ | ∃ alpha : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 alpha ∧ alpha a = gamma a ∧ alpha b = gamma b ∧
      lRegularizedAction S T alpha a b = r} := by
    refine ⟨0, ?_⟩
    rintro r ⟨alpha, _, _, _, rfl⟩
    apply intervalIntegral.integral_nonneg hab
    intro s hs
    change 0 ≤ (1 / 2 : ℝ) * (S.metric (T - s ^ 2)).inner (alpha s)
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s) +
      2 * s ^ 2 * S.scalar (T - s ^ 2) (alpha s)
    exact add_nonneg (mul_nonneg (by norm_num)
      (lRegularizedSpeedSq_nonneg S T alpha s))
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg s)) (hscalar s hs (alpha s)))
  obtain ⟨alpha, _, halpha, hstart, hend, _, _, _, _, haction⟩ :=
    lAction_c1_dense_of_carrier S hMet hSc T a b t htmono ht0 htlast p gamma uLim
      hsrcLim hrepLim hreg
  apply ge_of_tendsto haction
  exact Eventually.of_forall fun n =>
    lRegularizedCostC1_le_bdd S T a b (gamma a) (gamma b) hbdd
      (alpha n) (halpha n) (hstart n) (hend n)

end DifferentialGeometry.RicciFlow.Perelman

end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Analysis.Parabolic

open Filter MeasureTheory Set
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace.PseudoMetrizableSpace M] {D : Analysis.TimeInterval.RealTimeInterval}

theorem exists_lRegularizedAction_c1_approx_const_nhds_endpoints
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hMet : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D (S.family D).metric)
    (hSc : ScalarContinuousOn (I := I) (M := M) S D)
    (T a b : ℝ) (hab : a ≤ b) (γ : ℝ → M)
    (hγ : Manifold.absolutelyContinuousOnInterval I γ a b)
    (hint : IntervalIntegrable (lRegularizedLagrangian S T γ) volume a b)
    (hclock : ∀ t ∈ Icc a b, T - t ^ 2 ∈ D.carrier) :
    ∃ α : ℕ → ℝ → M,
      (∀ n, ContMDiff 𝓘(ℝ, ℝ) I 1 (α n)) ∧
      (∀ n, α n a = γ a) ∧ (∀ n, α n b = γ b) ∧
      Tendsto (fun n ↦ lRegularizedAction S T (α n) a b) atTop
        (𝓝 (lRegularizedAction S T γ a b)) ∧
      (∀ n, α n =ᶠ[𝓝 a] fun _ ↦ γ a) ∧
      (∀ n, α n =ᶠ[𝓝 b] fun _ ↦ γ b) := by
  let : UniformSpace M := TopologicalSpace.pseudoMetrizableSpaceUniformity M
  obtain ⟨m, t, p, u, ht0, htmono, htlast, hsrc, hrep, _⟩ :=
    exists_timeH1_chart_partition_of_absolutelyContinuousOnInterval S hMet hSc T a b hab γ hγ hint hclock
  obtain ⟨α, _, hα, ha, hb, _, _, _, _, hlim, hflatLeft, hflatRight⟩ :=
    lAction_c1_dense_const_nhds_endpoints_of_carrier S hMet hSc T a b t htmono ht0 htlast p γ u hsrc hrep hclock
  exact ⟨α, hα, ha, hb, hlim, hflatLeft, hflatRight⟩

theorem exists_lRegularizedAction_c1_approx_of_absolutelyContinuousOnInterval
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hMet : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D (S.family D).metric)
    (hSc : ScalarContinuousOn (I := I) (M := M) S D)
    (T a b : ℝ) (hab : a ≤ b) (γ : ℝ → M)
    (hγ : Manifold.absolutelyContinuousOnInterval I γ a b)
    (hint : IntervalIntegrable (lRegularizedLagrangian S T γ) volume a b)
    (hclock : ∀ t ∈ Icc a b, T - t ^ 2 ∈ D.carrier) :
    ∃ α : ℕ → ℝ → M,
      (∀ n, ContMDiff 𝓘(ℝ, ℝ) I 1 (α n)) ∧
      (∀ n, α n a = γ a) ∧ (∀ n, α n b = γ b) ∧
      Tendsto (fun n ↦ lRegularizedAction S T (α n) a b) atTop
        (𝓝 (lRegularizedAction S T γ a b)) := by
  obtain ⟨α, hα, ha, hb, hlim, _, _⟩ :=
    exists_lRegularizedAction_c1_approx_const_nhds_endpoints S hMet hSc T a b hab γ hγ hint hclock
  exact ⟨α, hα, ha, hb, hlim⟩

theorem exists_lRegularizedAction_c1_lt_const_nhds_endpoints
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hMet : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D (S.family D).metric)
    (hSc : ScalarContinuousOn (I := I) (M := M) S D)
    (T a b : ℝ) (hab : a ≤ b) (γ : ℝ → M)
    (hγ : Manifold.absolutelyContinuousOnInterval I γ a b)
    (hint : IntervalIntegrable (lRegularizedLagrangian S T γ) volume a b)
    (hclock : ∀ t ∈ Icc a b, T - t ^ 2 ∈ D.carrier) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 α ∧ α a = γ a ∧ α b = γ b ∧
      lRegularizedAction S T α a b < lRegularizedAction S T γ a b + ε ∧
      (α =ᶠ[𝓝 a] fun _ ↦ γ a) ∧ (α =ᶠ[𝓝 b] fun _ ↦ γ b) := by
  obtain ⟨α, hα, ha, hb, hlim, hflatLeft, hflatRight⟩ :=
    exists_lRegularizedAction_c1_approx_const_nhds_endpoints S hMet hSc T a b hab γ hγ hint hclock
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
  exact ⟨α n, hα n, ha n, hb n, hn, hflatLeft n, hflatRight n⟩

theorem exists_lRegularizedAction_c1_lt_of_absolutelyContinuousOnInterval
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hMet : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D (S.family D).metric)
    (hSc : ScalarContinuousOn (I := I) (M := M) S D)
    (T a b : ℝ) (hab : a ≤ b) (γ : ℝ → M)
    (hγ : Manifold.absolutelyContinuousOnInterval I γ a b)
    (hint : IntervalIntegrable (lRegularizedLagrangian S T γ) volume a b)
    (hclock : ∀ t ∈ Icc a b, T - t ^ 2 ∈ D.carrier) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 α ∧ α a = γ a ∧ α b = γ b ∧
      lRegularizedAction S T α a b < lRegularizedAction S T γ a b + ε := by
  obtain ⟨α, hα, ha, hb, hact, _, _⟩ :=
    exists_lRegularizedAction_c1_lt_const_nhds_endpoints S hMet hSc T a b hab γ hγ hint hclock hε
  exact ⟨α, hα, ha, hb, hact⟩

end DifferentialGeometry.RicciFlow.Perelman

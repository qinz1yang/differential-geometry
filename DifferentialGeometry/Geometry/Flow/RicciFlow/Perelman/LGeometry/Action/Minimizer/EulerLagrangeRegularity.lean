module

public import DifferentialGeometry.Analysis.Calculus.Manifold.AbsolutelyContinuous
public import DifferentialGeometry.Analysis.Calculus.Variation.SubintervalRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.ChartPartition.Regularity.Interior
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Minimizer.RegularizedC1Attainment
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.Congruence

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open Filter Function Set
open scoped ContDiff _root_.Manifold _root_.Topology


universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {D : Analysis.TimeInterval.RealTimeInterval}

section Prefix

variable {M : Type u} [UniformSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M]

omit [CompactSpace M] in
theorem lRegularized_prefix_min
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hMet : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D (S.family D).metric)
    (hSc : ScalarContinuousOn (I := I) (M := M) S D)
    (T a c b : Real) (hac : a < c) (hcb : c < b)
    (gamma : Real → M)
    (hgamma : ContMDiffOn (modelWithCornersSelf Real Real) I 1 gamma
      (Icc a b))
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular)
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b) :
    ∀ delta : Real → M,
      ContMDiffOn (modelWithCornersSelf Real Real) I 1 delta (Icc a c) →
      delta a = gamma a → delta c = gamma c →
      lRegularizedAction S T gamma a c ≤ lRegularizedAction S T delta a c := by
  intro delta hdelta hda hdc
  have hgammaTail : ContMDiffOn (modelWithCornersSelf Real Real) I 1 gamma
      (Icc c b) := hgamma.mono (by
    intro s hs
    exact ⟨hac.le.trans hs.1, hs.2⟩)
  obtain ⟨eta, m, t, p, u, hetaDelta, hetaGamma, htmono, ht0, htlast,
      _hc, hsrc, hrep⟩ :=
    DifferentialGeometry.Analysis.Parabolic.TimeSobolev.exists_chartH1_join (I := I) a c b hac hcb delta gamma
      hdelta hgammaTail hdc
  obtain ⟨alpha, _w, halpha, halphaa, halphab, _hsrcAlpha, _hrepAlpha,
      _hw, _huniform, haction⟩ :=
    lAction_c1_dense (I := I) S hMet hSc T a b t htmono ht0 htlast p eta u
      hsrc hrep hreg
  have hetaA : eta a = gamma a :=
    (hetaDelta ⟨le_rfl, hac.le⟩).trans hda
  have hetaB : eta b = gamma b := hetaGamma ⟨hcb.le, le_rfl⟩
  have hwhole : lRegularizedAction S T gamma a b ≤ lRegularizedAction S T eta a b := by
    apply ge_of_tendsto haction
    exact Eventually.of_forall fun n ↦
      hmin (alpha n) (halpha n) ((halphaa n).trans hetaA)
        ((halphab n).trans hetaB)
  have hregAC : ∀ s ∈ Icc a c, T - s ^ 2 ∈ D.regular := by
    intro s hs
    exact hreg s ⟨hs.1, hs.2.trans hcb.le⟩
  have hregCB : ∀ s ∈ Icc c b, T - s ^ 2 ∈ D.regular := by
    intro s hs
    exact hreg s ⟨hac.le.trans hs.1, hs.2⟩
  have hgammaHead : ContMDiffOn (modelWithCornersSelf Real Real) I 1 gamma
      (Icc a c) := hgamma.mono (by
    intro s hs
    exact ⟨hs.1, hs.2.trans hcb.le⟩)
  have hetaHead : ContMDiffOn (modelWithCornersSelf Real Real) I 1 eta
      (Icc a c) := hdelta.congr fun s hs ↦ hetaDelta hs
  have hetaTail : ContMDiffOn (modelWithCornersSelf Real Real) I 1 eta
      (Icc c b) := hgammaTail.congr fun s hs ↦ hetaGamma hs
  have hgammaIntAC :=
    intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one (I := I) S hMet hSc T a c hac.le gamma hgammaHead hregAC
  have hgammaIntCB :=
    intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one (I := I) S hMet hSc T c b hcb.le gamma hgammaTail hregCB
  have hetaIntAC :=
    intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one (I := I) S hMet hSc T a c hac.le eta hetaHead hregAC
  have hetaIntCB :=
    intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one (I := I) S hMet hSc T c b hcb.le eta hetaTail hregCB
  have hgammaAdd :=
    lRegularizedAction_add (I := I) S T gamma a c b hgammaIntAC hgammaIntCB
  have hetaAdd := lRegularizedAction_add (I := I) S T eta a c b hetaIntAC hetaIntCB
  have hetaAC : lRegularizedAction S T eta a c = lRegularizedAction S T delta a c := by
    apply lRegularizedAction_congr (I := I) S T
    intro s hs
    have hs' : s ∈ Ioo a c := by
      simpa only [uIoo_of_le hac.le] using hs
    exact hetaDelta ⟨hs'.1.le, hs'.2.le⟩
  have hetaCB : lRegularizedAction S T eta c b = lRegularizedAction S T gamma c b := by
    apply lRegularizedAction_congr (I := I) S T
    intro s hs
    have hs' : s ∈ Ioo c b := by
      simpa only [uIoo_of_le hcb.le] using hs
    exact hetaGamma ⟨hs'.1.le, hs'.2.le⟩
  rw [← hgammaAdd, ← hetaAdd, hetaAC, hetaCB] at hwhole
  linarith

end Prefix

section Compact

variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

theorem lRegularizedCostC1_eq_on
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T t0 t1 a b : Real) (hab : a < b)
    (htime : Icc t0 t1 ⊆ D.carrier)
    (hback : ∀ s ∈ Icc a b, T - s ^ 2 ∈ Icc t0 t1)
    (x y : M) (gamma : Real → M)
    (hgamma : ContMDiffOn (modelWithCornersSelf Real Real) I 1 gamma
      (Icc a b))
    (hga : gamma a = x) (hgb : gamma b = y)
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular)
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta a = x → delta b = y →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b) :
    lRegularizedAction S T gamma a b = lRegularizedCostC1 S T a b x y := by
  let c : Real := (a + b) / 2
  have hac : a < c := by
    simp only [c]
    linarith
  have hcb : c < b := by
    simp only [c]
    linarith
  have hgammaHead : ContMDiffOn (modelWithCornersSelf Real Real) I 1 gamma
      (Icc a c) := hgamma.mono (by
    intro s hs
    exact ⟨hs.1, hs.2.trans hcb.le⟩)
  have hgammaTail : ContMDiffOn (modelWithCornersSelf Real Real) I 1 gamma
      (Icc c b) := hgamma.mono (by
    intro s hs
    exact ⟨hac.le.trans hs.1, hs.2⟩)
  obtain ⟨eta, m, t, p, u, hetaHead, hetaTail, htmono, ht0, htlast,
      _hc, hsrc, hrep⟩ :=
    DifferentialGeometry.Analysis.Parabolic.TimeSobolev.exists_chartH1_join (I := I) a c b hac hcb gamma gamma
      hgammaHead hgammaTail rfl
  have hMet : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D (S.family D).metric :=
    hS.smoothMetric
  have hSc : ScalarContinuousOn (I := I) (M := M) S D := ⟨hS.scalarCont⟩
  obtain ⟨alpha, _w, halpha, halphaa, halphab, _hsrcAlpha, _hrepAlpha,
      _hw, _huniform, haction⟩ :=
    lAction_c1_dense (I := I) S hMet hSc T a b t htmono ht0 htlast p eta u
      hsrc hrep hreg
  have hetaA : eta a = x := (hetaHead ⟨le_rfl, hac.le⟩).trans hga
  have hetaB : eta b = y := (hetaTail ⟨hcb.le, le_rfl⟩).trans hgb
  have hetaEq : lRegularizedAction S T eta a b = lRegularizedAction S T gamma a b := by
    apply lRegularizedAction_congr (I := I) S T
    intro s hs
    have hs' : s ∈ Ioo a b := by
      simpa only [uIoo_of_le hab.le] using hs
    by_cases hsc : s ≤ c
    · exact hetaHead ⟨hs'.1.le, hsc⟩
    · exact hetaTail ⟨(lt_of_not_ge hsc).le, hs'.2.le⟩
  have hcostGamma : lRegularizedCostC1 S T a b x y ≤ lRegularizedAction S T gamma a b := by
    rw [← hetaEq]
    apply ge_of_tendsto haction
    exact Eventually.of_forall fun n ↦
      lRegularizedCostC1_le (I := I) S hS T t0 t1 a b hab.le htime hback x y
        (alpha n) (halpha n) ((halphaa n).trans hetaA)
        ((halphab n).trans hetaB) hreg
  have hcosts : {r : Real | ∃ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta ∧
        delta a = x ∧ delta b = y ∧ lRegularizedAction S T delta a b = r}.Nonempty := by
    refine ⟨lRegularizedAction S T (alpha 0) a b, alpha 0, halpha 0,
      (halphaa 0).trans hetaA, (halphab 0).trans hetaB, rfl⟩
  have hgammaCost : lRegularizedAction S T gamma a b ≤ lRegularizedCostC1 S T a b x y := by
    change lRegularizedAction S T gamma a b ≤ sInf {r : Real | ∃ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta ∧
        delta a = x ∧ delta b = y ∧ lRegularizedAction S T delta a b = r}
    apply le_csInf hcosts
    intro r hr
    obtain ⟨delta, hdelta, hda, hdb, rfl⟩ := hr
    exact hmin delta hdelta hda hdb
  exact le_antisymm hgammaCost hcostGamma

end Compact

end DifferentialGeometry.RicciFlow.Perelman

end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open Set Filter MeasureTheory
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {D : Analysis.TimeInterval.RealTimeInterval}

theorem lRegularizedAction_minimal_on_subinterval_of_absolutelyContinuousOnInterval
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T a c d b : ℝ)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (gamma : ℝ → M) (hgamma : Manifold.absolutelyContinuousOnInterval I gamma a b)
    (hint : IntervalIntegrable (lRegularizedLagrangian S T gamma) volume a b)
    (hmin : ∀ eta : ℝ → M, Manifold.absolutelyContinuousOnInterval I eta a b →
      IntervalIntegrable (lRegularizedLagrangian S T eta) volume a b →
      eta a = gamma a → eta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T eta a b) :
    ∀ delta : ℝ → M, Manifold.absolutelyContinuousOnInterval I delta c d →
      IntervalIntegrable (lRegularizedLagrangian S T delta) volume c d →
      delta c = gamma c → delta d = gamma d →
      lRegularizedAction S T gamma c d ≤ lRegularizedAction S T delta c d := by
  classical
  intro delta hdelta hdeltaInt hdeltaC hdeltaD
  have hab : a ≤ b := hac.trans (hcd.trans hdb)
  refine DifferentialGeometry.Analysis.Calculus.isMinOn_subinterval_of_isMinOn
    (F := fun eta s t => lRegularizedAction S T eta s t)
    (Adm := fun eta s t => Manifold.absolutelyContinuousOnInterval I eta s t ∧
      IntervalIntegrable (lRegularizedLagrangian S T eta) volume s t)
    (gamma := gamma) ?_ ?_ ?_ ?_ ?_ ⟨hgamma, hint⟩ hac hcd hdb
    delta ⟨hdelta, hdeltaInt⟩ hdeltaC hdeltaD
  · intro eta s t u v h st tu uv
    have hsu : s ≤ u := st.trans tu
    have hsv : s ≤ v := hsu.trans uv
    refine ⟨Manifold.absolutelyContinuousOnInterval_mono h.1 ?_,
      h.2.mono_set ?_⟩
    · rw [uIcc_of_le tu, uIcc_of_le hsv]
      exact Icc_subset_Icc st uv
    · rw [uIcc_of_le tu, uIcc_of_le hsv]
      exact Icc_subset_Icc st uv
  · intro eta s t u h st tu
    exact lRegularizedAction_add S T eta s t u
      (h.2.mono_set (by
        rw [uIcc_of_le st, uIcc_of_le (st.trans tu)]
        exact Icc_subset_Icc le_rfl tu))
      (h.2.mono_set (by
        rw [uIcc_of_le tu, uIcc_of_le (st.trans tu)]
        exact Icc_subset_Icc st le_rfl))
  · intro eta delta s e has hse heta hdelta hnode
    refine ⟨Manifold.absolutelyContinuousOnInterval_piecewise_Iic
      heta.1 hdelta.1 has hse hnode, ?_⟩
    let eta' : Real → M := (Iic s).piecewise eta delta
    have hae : a ≤ e := has.trans hse
    have hlag {alpha beta : Real → M} {u v : Real} (huv : u ≤ v)
        (heq : EqOn alpha beta (Icc u v)) :
        EqOn (lRegularizedLagrangian S T alpha)
          (lRegularizedLagrangian S T beta) (uIoo u v) := by
      intro r hr
      rw [uIoo_of_le huv] at hr
      have hn : alpha =ᶠ[𝓝 r] beta := by
        filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
        exact heq (Ioo_subset_Icc_self hx)
      have hv := hn.self_of_nhds
      have hder := hn.mfderiv_eq (I := 𝓘(Real, Real)) (I' := I)
      unfold lRegularizedLagrangian DifferentialGeometry.Geometry.Metric.Defs.lVelocity
      rw [hv, hder]
      rfl
    have heqLeft : EqOn eta' eta (Icc a s) := by
      intro r hr
      exact piecewise_eq_of_mem (Iic s) eta delta
        (mem_Iic.mpr hr.2)
    have heqRight : EqOn eta' delta (Icc s e) := by
      intro r hr
      rcases hr.1.eq_or_lt with hrs | hrs
      · subst r
        exact (piecewise_eq_of_mem (Iic s) eta delta
          (mem_Iic.mpr le_rfl)).trans hnode
      · exact piecewise_eq_of_notMem (Iic s) eta delta
          (by
            intro hr
            exact (not_le.mpr hrs) hr)
    have hlagLeft := hlag has heqLeft
    have hlagRight := hlag hse heqRight
    rw [intervalIntegrable_iff]
    have hunion : uIoc a e = uIoc a s ∪ uIoc s e := by
      rw [uIoc_of_le has, uIoc_of_le hse, uIoc_of_le hae]
      ext r
      simp only [mem_union, mem_Ioc]
      constructor
      · rintro ⟨har, hre⟩
        by_cases hrs : r ≤ s
        · exact Or.inl ⟨har, hrs⟩
        · exact Or.inr ⟨lt_of_not_ge hrs, hre⟩
      · rintro (⟨har, hrs⟩ | ⟨hsr, hre⟩)
        · exact ⟨har, hrs.trans hse⟩
        · exact ⟨has.trans_lt hsr, hre⟩
    rw [hunion]
    apply IntegrableOn.union
    · refine (intervalIntegrable_iff.mp heta.2).congr_fun_ae ?_
      rw [uIoc_of_le has, ← restrict_Ioo_eq_restrict_Ioc]
      apply ae_restrict_of_forall_mem measurableSet_Ioo
      intro r hr
      exact hlagLeft.symm (by simpa only [uIoo_of_le has] using hr)
    · refine (intervalIntegrable_iff.mp hdelta.2).congr_fun_ae ?_
      rw [uIoc_of_le hse, ← restrict_Ioo_eq_restrict_Ioc]
      apply ae_restrict_of_forall_mem measurableSet_Ioo
      intro r hr
      exact hlagRight.symm (by simpa only [uIoo_of_le hse] using hr)
  · intro eta delta s t heq
    exact lRegularizedAction_congr S T eta delta s t heq
  · intro eta heta hetaA hetaB
    exact hmin eta heta.1 heta.2 hetaA hetaB

end DifferentialGeometry.RicciFlow.Perelman

end

open DifferentialGeometry.Analysis.Parabolic

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Function Set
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
theorem lMinCurve_regularity
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T a b : Real) (hab : a < b) {m : Nat} (t : Fin (m + 1) → Real)
    (htmono : Monotone t) (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b) (p : Fin m → M)
    (gamma : Real → M) (hgamma : Continuous gamma)
    (u : (i : Fin m) → timeH1 E (partitionIntervalLength t i))
    (hsrc : ∀ i, MapsTo gamma (Icc (t i.castSucc) (t i.succ))
      (chartAt H (p i)).source)
    (hrep : ∀ i, EqOn (u i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular)
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b) :
    ∀ s ∈ Ioo a b,
      MDifferentiableAt (modelWithCornersSelf Real Real) I gamma s ∧
      DifferentiableAt Real
        (chartRepAt (I := I) gamma
          (fun r ↦ DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma r) s) s ∧
      covDerivAlong (I := I) (S.metric (T - s ^ 2)) gamma
          (fun r ↦ DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma r) s =
        lRegularizedAccel S T s (gamma s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma s) := by
  classical
  obtain ⟨k, s, _q, p', u', hs, _hq, hs0, hslast, _hseg, _hp,
      hsrc', hrep'⟩ := exists_strict_chart_partition (I := I) t htmono p u gamma hsrc hrep
  have hs0a : s 0 = a := hs0.trans ht0
  have hslastb : s (Fin.last k) = b := hslast.trans htlast
  have hk : 0 < k := by
    cases k with
    | zero =>
        exfalso
        apply hab.ne
        exact hs0a.symm.trans ((congrArg s (Fin.ext (by simp))).trans hslastb)
    | succ k => omega
  exact lRegularizedAction_minimizer_differentiable_and_acceleration_eq_on_interior (I := I) S hS T a b s hs hs0a hslastb p'
    gamma hgamma u' hsrc' hrep' hreg hmin

end DifferentialGeometry.RicciFlow.Perelman

end
section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Analysis.Parabolic

open _root_.Bundle Function Set
open scoped ContDiff _root_.Manifold _root_.Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

omit [CompactSpace M] in
theorem lMinCurve_regularizedGeodesicOn_of_spatial_derivatives
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T a b : Real) {m : Nat} (t : Fin (m + 1) → Real)
    (htmono : Monotone t) (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b) (p : Fin m → M)
    (gamma : Real → M) (hgamma : Continuous gamma)
    (u : (i : Fin m) → timeH1 E (partitionIntervalLength t i))
    (hsrc : ∀ i, MapsTo gamma (Icc (t i.castSucc) (t i.succ))
      (chartAt H (p i)).source)
    (hrep : ∀ i, EqOn (u i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (U : Set Real) (hU : U ⊆ D.carrier)
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ U)
    (hreg : ∀ s ∈ Ioo a b, T - s ^ 2 ∈ D.regular)
    (hGramFd : ∀ p : M, ContinuousOn (fun z : Real × E => fderiv Real
      (fun y : E => Operator.Family.Gram.chartGramOp (I := I) (S.family D) p (z.1, y)) z.2)
      (U ×ˢ interior (extChartAt I p).target))
    (hScalFd : ∀ p : M, ContinuousOn (fun z : Real × E => fderiv Real
      (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) p (S.scalar z.1)) z.2)
      (U ×ˢ interior (extChartAt I p).target))
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b) :
    IsLRegularizedGeodesicOn S D T gamma (Ioo a b) := by
  classical
  obtain ⟨k, s, _q, p', u', hs, _hq, hs0, hslast, _hseg, _hp,
      hsrc', hrep'⟩ := exists_strict_chart_partition (I := I) t htmono p u gamma hsrc hrep
  have hs0a : s 0 = a := hs0.trans ht0
  have hslastb : s (Fin.last k) = b := hslast.trans htlast
  intro r hr
  refine ⟨hreg r hr, ?_⟩
  exact lRegularizedAction_minimizer_differentiable_and_acceleration_eq_on_interior_of_spatial_derivatives
    (I := I) S hS T a b s hs hs0a hslastb p' gamma hgamma u' hsrc' hrep'
    U hU htime hreg (fun i => hGramFd (p' i)) (fun i => hScalFd (p' i)) hmin r hr

end DifferentialGeometry.RicciFlow.Perelman

end

end
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Analysis.Parabolic

open Set Filter MeasureTheory
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [TopologicalSpace.PseudoMetrizableSpace M] {D : Analysis.TimeInterval.RealTimeInterval}

theorem lMinCurve_regularizedGeodesicOn_of_absolutelyContinuousOnInterval_of_spatial_derivatives
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (T a b : ℝ) (gamma : ℝ → M)
    (hgamma : Manifold.absolutelyContinuousOnInterval I gamma a b)
    (hint : IntervalIntegrable (lRegularizedLagrangian S T gamma) volume a b)
    (U : Set ℝ) (hU : U ⊆ D.carrier)
    (htime : ∀ r ∈ Icc a b, T - r ^ 2 ∈ U)
    (hreg : ∀ r ∈ Ioo a b, T - r ^ 2 ∈ D.regular)
    (hGramFd : ∀ p : M, ContinuousOn (fun z : ℝ × E => fderiv ℝ
      (fun y : E => DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p (z.1, y)) z.2)
      (U ×ˢ interior (extChartAt I p).target))
    (hScalFd : ∀ p : M, ContinuousOn (fun z : ℝ × E => fderiv ℝ
      (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) p (S.scalar z.1)) z.2)
      (U ×ˢ interior (extChartAt I p).target))
    (hmin : ∀ delta : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b) :
    IsLRegularizedGeodesicOn S D T gamma (Ioo a b) := by
  by_cases hab : a < b
  swap
  · intro r hr
    exact (hab (hr.1.trans hr.2)).elim
  let : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  let f : C(Icc a b, M) :=
    ⟨fun r => gamma r.val, (hgamma.1.mono Icc_subset_uIcc).domRestrict⟩
  let eta : ℝ → M := IccExtend hab.le f
  have heta : Continuous eta := (continuous_IccExtend_iff (h := hab.le)).mpr f.continuous
  have heq : EqOn eta gamma (Icc a b) := fun r hr => IccExtend_of_mem hab.le f hr
  have hetaAC : Manifold.absolutelyContinuousOnInterval I eta a b :=
    Manifold.absolutelyContinuousOnInterval_congr hgamma (by
      simpa only [uIcc_of_le hab.le] using heq.symm)
  have hlag : EqOn (lRegularizedLagrangian S T gamma)
      (lRegularizedLagrangian S T eta) (uIoo a b) := by
    intro r hr
    rw [uIoo_of_le hab.le] at hr
    have hn : gamma =ᶠ[𝓝 r] eta := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
      exact (heq (Ioo_subset_Icc_self hx)).symm
    have hv := hn.self_of_nhds
    have hder := hn.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := I)
    rw [hv] at hder
    unfold lRegularizedLagrangian DifferentialGeometry.Geometry.Metric.Defs.lVelocity
    rw [hv, hder]
    with_unfolding_all rfl
  have hetaInt := hint.congr_uIoo hlag
  obtain ⟨m, t, p, u, ht0, htmono, htlast, hsrc, hrep, _⟩ :=
    exists_timeH1_chart_partition_of_absolutelyContinuousOnInterval S hS.smoothMetric
      ⟨hS.scalarCont⟩ T a b hab.le eta hetaAC hetaInt (fun r hr => hU (htime r hr))
  have hact : lRegularizedAction S T eta a b = lRegularizedAction S T gamma a b :=
    lRegularizedAction_congr S T eta gamma a b (by
      intro r hr
      exact heq (Ioo_subset_Icc_self (by simpa only [uIoo_of_le hab.le] using hr)))
  have hminEta : ∀ delta : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 delta →
      delta a = eta a → delta b = eta b →
      lRegularizedAction S T eta a b ≤ lRegularizedAction S T delta a b := by
    intro delta hdelta ha hb
    rw [hact]
    exact hmin delta hdelta (ha.trans (heq ⟨le_rfl, hab.le⟩))
      (hb.trans (heq ⟨hab.le, le_rfl⟩))
  have hgeo := lMinCurve_regularizedGeodesicOn_of_spatial_derivatives
    S hS T a b t htmono ht0 htlast p eta heta u hsrc hrep
    U hU htime hreg hGramFd hScalFd hminEta
  apply hgeo.congr_of_eventuallyEq
  intro r hr
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
  exact (heq (Ioo_subset_Icc_self hx)).symm

end DifferentialGeometry.RicciFlow.Perelman

end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Analysis.Parabolic

open Set MeasureTheory
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [TopologicalSpace.PseudoMetrizableSpace M] {D : Analysis.TimeInterval.RealTimeInterval}

theorem lMinCurve_regularizedGeodesicOn_of_absolutelyContinuousOnInterval
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (T a b : ℝ) (gamma : ℝ → M)
    (hgamma : Manifold.absolutelyContinuousOnInterval I gamma a b)
    (hint : IntervalIntegrable (lRegularizedLagrangian S T gamma) volume a b)
    (hreg : ∀ r ∈ Icc a b, T - r ^ 2 ∈ D.regular)
    (hmin : ∀ delta : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b) :
    IsLRegularizedGeodesicOn S D T gamma (Ioo a b) := by
  apply lMinCurve_regularizedGeodesicOn_of_absolutelyContinuousOnInterval_of_spatial_derivatives
    S hS T a b gamma hgamma hint D.regular D.regular_subset hreg
    (fun r hr => hreg r (Ioo_subset_Icc_self hr)) _ _ hmin
  · intro p
    have hs := DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp_smooth hS.smoothMetric p
      (K := interior (extChartAt I p).target) Subset.rfl
    have hfd := hs.continuousOn_fderiv_of_isOpen
      (D.regular_isOpen.prod isOpen_interior) (by simp)
    have hc := ((ContinuousLinearMap.compL ℝ E (ℝ × E) (E →L[ℝ] E)).flip
      (ContinuousLinearMap.inr ℝ ℝ E)).continuous.comp_continuousOn hfd
    exact hc.congr fun z hz =>
      DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp_spatial_fderiv_eq (S.family D) hS.smoothMetric p hz.1 hz.2
  · intro p
    exact (chartScalCov_smooth S hS p).continuousOn.congr fun z hz =>
      (chartScalCov_eq S hS p hz.1 hz.2).symm

end DifferentialGeometry.RicciFlow.Perelman

namespace DifferentialGeometry.RicciFlow.Perelman

open Set MeasureTheory
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [TopologicalSpace.PseudoMetrizableSpace M] {D : Analysis.TimeInterval.RealTimeInterval}

theorem lMinCurve_regularizedGeodesicOn_of_absolutelyContinuousOnInterval_of_minimal
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (T a b : ℝ) (gamma : ℝ → M)
    (hgamma : Manifold.absolutelyContinuousOnInterval I gamma a b)
    (hint : IntervalIntegrable (lRegularizedLagrangian S T gamma) volume a b)
    (hreg : ∀ r ∈ Ioo a b, T - r ^ 2 ∈ D.regular)
    (hmin : ∀ delta : ℝ → M,
      Manifold.absolutelyContinuousOnInterval I delta a b →
      IntervalIntegrable (lRegularizedLagrangian S T delta) volume a b →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b) :
    IsLRegularizedGeodesicOn S D T gamma (Ioo a b) := by
  let : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  intro r hr
  obtain ⟨c, hac, hcr⟩ := exists_between hr.1
  obtain ⟨d, hrd, hdb⟩ := exists_between hr.2
  have hcd : c < d := hcr.trans hrd
  have hsub : uIcc c d ⊆ uIcc a b := by
    rw [uIcc_of_le hcd.le, uIcc_of_le (hr.1.trans hr.2).le]
    exact Icc_subset_Icc hac.le hdb.le
  have hgammaCD := Manifold.absolutelyContinuousOnInterval_mono hgamma hsub
  have hintCD := hint.mono_set hsub
  have hregCD (t : ℝ) (ht : t ∈ Icc c d) : T - t ^ 2 ∈ D.regular :=
    hreg t ⟨hac.trans_le ht.1, ht.2.trans_lt hdb⟩
  have hminCD := lRegularizedAction_minimal_on_subinterval_of_absolutelyContinuousOnInterval
    S T a c d b hac.le hcd.le hdb.le gamma hgamma hint hmin
  have hgeo := lMinCurve_regularizedGeodesicOn_of_absolutelyContinuousOnInterval
    S hS T c d gamma hgammaCD hintCD hregCD (by
      intro delta hdelta hdeltaC hdeltaD
      apply hminCD delta
        (Manifold.absolutelyContinuousOnInterval_of_contMDiffOn hdelta.contMDiffOn)
        _ hdeltaC hdeltaD
      exact intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one
        S hS.smoothMetric ⟨hS.scalarCont⟩ T c d hcd.le delta hdelta.contMDiffOn hregCD)
  exact hgeo r ⟨hcr, hrd⟩

end DifferentialGeometry.RicciFlow.Perelman

end

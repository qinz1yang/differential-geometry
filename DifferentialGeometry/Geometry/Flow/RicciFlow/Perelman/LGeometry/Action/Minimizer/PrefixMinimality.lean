module

public import DifferentialGeometry.Analysis.Calculus.Manifold.AbsolutelyContinuous
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.ChartPartition.Construction.TwoPieceSplicing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Minimizer.RegularizedC1Attainment
public import DifferentialGeometry.Analysis.Calculus.Variations.Restriction

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open Filter Function Set
open scoped ContDiff _root_.Manifold _root_.Topology

open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {D : RealTimeInterval}

section Prefix

variable {M : Type u} [UniformSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M]

omit [CompactSpace M] in
theorem lRegularized_prefix_min
    (S : SolutionOn (I := I) (M := M) D)
    (hMet : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric)
    (hSc : ScalarContinuousOn (I := I) (M := M) S)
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
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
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
  have hMet : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric :=
    hS.smoothMetric
  have hSc : ScalarContinuousOn (I := I) (M := M) S := ⟨hS.scalarCont⟩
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
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {D : RealTimeInterval}

theorem lRegularizedAction_minimal_on_subinterval_of_absolutelyContinuousOnInterval
    (S : SolutionOn (I := I) (M := M) D) (T a c d b : ℝ)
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
      unfold lRegularizedLagrangian lVelocity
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

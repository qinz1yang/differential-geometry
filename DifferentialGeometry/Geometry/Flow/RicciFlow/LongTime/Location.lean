module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroGlueSliceTransfer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RmSurvivor
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TerminalPath
public import DifferentialGeometry.Geometry.Metric.PathApproximation
public import DifferentialGeometry.Geometry.Metric.Distance.Path
public import DifferentialGeometry.Analysis.Order.FirstExit

public section
section x_descaf_design_110_12

set_option autoImplicit false

noncomputable section

open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
   DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem slab_path_length {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)
    {Kb ℓ R : ℝ} (hK : 0 ≤ Kb) (hℓ : 0 ≤ ℓ)
    (hroom : Real.exp (9 * Kb * (s - a)) * ℓ < R)
    {γ : ℝ → P.Carrier} (hγ : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 γ)
    (hRm : ∀ t ∈ Ico a s, ∀ x ∈ riemannianBallOf (G.flow.metric t) (γ 0) R,
      Real.sqrt (normSq0S (G.flow.metric t) x 4 (G.flow.rm04 t x)) ≤ Kb)
    (h0 : metricPathELength (G.flow.metric a) γ 0 1 ≤ ENNReal.ofReal ℓ) :
    ∀ t ∈ Ico a s, metricPathELength (G.flow.metric t) γ 0 1 ≤
      ENNReal.ofReal (Real.exp (9 * Kb * (s - a)) * ℓ) := by
  have hB1 : 1 ≤ Real.exp (9 * Kb * (s - a)) :=
    Real.one_le_exp (mul_nonneg (by positivity) (sub_nonneg.mpr G.lt.le))
  have hℓR : ℓ < R := (le_mul_of_one_le_left hℓ hB1).trans_lt hroom
  have hR : 0 < R := hℓ.trans_lt hℓR
  let f : ℝ → ℝ≥0∞ := fun t => metricPathELength (G.flow.metric t) γ 0 1
  have hmem : ∀ t, f t < ENNReal.ofReal R → ∀ z ∈ Icc (0 : ℝ) 1,
      γ z ∈ riemannianBallOf (G.flow.metric t) (γ 0) R :=
    fun t hshort z hz => path_mem_riemannianBallOf (G.flow.metric t) hγ hshort hz
  intro t ht
  have hcarr : ∀ b ∈ Ico a s, Icc a b ⊆ (Analysis.TimeInterval.RealTimeInterval.closedOpen a s G.lt).carrier :=
    fun b hb x hx => ⟨hx.1, hx.2.trans_lt hb.2⟩
  have hreg : ∀ b ∈ Ico a s, Ioo a b ⊆ (Analysis.TimeInterval.RealTimeInterval.closedOpen a s G.lt).regular :=
    fun b hb x hx => ⟨hx.1, hx.2.trans_le hb.2.le⟩
  have hc : ContinuousOn f (Icc a t) :=
    continuousOn_pathLength G.flow G.equation (hcarr t ht) hγ
  have hboost : ∀ v ∈ Icc a t, (∀ w ∈ Ico a v, f w < ENNReal.ofReal R) →
      f v ≤ ENNReal.ofReal (Real.exp (9 * Kb * (s - a)) * ℓ) := by
    intro v hv hstay
    have hvs : v < s := hv.2.trans_lt ht.2
    have hle : ∀ w ∈ Ico a v, f w ≤ ENNReal.ofReal (Real.exp (9 * Kb * (v - a)) * ℓ) := by
      intro w hw
      have hws : w ∈ Ico a s := ⟨hw.1, hw.2.trans hvs⟩
      have hb : metricPathELength (G.flow.metric w) γ 0 1 ≤
          ENNReal.ofReal (Real.exp (9 * Kb * |w - a|)) *
            metricPathELength (G.flow.metric a) γ 0 1 := by
        apply DifferentialGeometry.metricPathELength_le_of_inner_le (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
          (g := G.flow.metric w) (h := G.flow.metric a) (γ := γ)
          (L := Real.exp (9 * Kb * |w - a|)) (Real.exp_pos _).le
        intro z hz V
        have hcurv : ∀ t ∈ Icc a w,
            normSq0S (G.flow.metric t) (γ z) 4 (G.flow.rm04 t (γ z)) ≤ Kb ^ 2 := by
          intro t ht
          exact (Real.sqrt_le_iff.mp (hRm t ⟨ht.1, ht.2.trans_lt hws.2⟩ (γ z)
            (hmem t (hstay t ⟨ht.1, ht.2.trans_lt hw.2⟩) z ⟨hz.1.le, hz.2.le⟩))).2
        have hm := (metric_inner_exp_bounds_of_curvature_bound (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) G.flow
          G.equation (hcarr w hws) (hreg w hws) (γ z) hcurv
          ⟨hw.1, le_rfl⟩ ⟨le_rfl, hw.1⟩ V).2
        rw [Real.sqrt_sq hK] at hm
        norm_num [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace] at hm
        have heq : Real.exp (18 * Kb * |w - a|) =
            Real.exp (9 * Kb * |w - a|) ^ 2 := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
        rwa [heq] at hm
      have he : Real.exp (9 * Kb * |w - a|) ≤ Real.exp (9 * Kb * (v - a)) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hw.1)]
        exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hK (sub_nonneg.mpr hw.2.le)])
      have h1 := mul_le_mul' (ENNReal.ofReal_le_ofReal he) h0
      exact (hb.trans h1).trans_eq (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
    have hcl : f v ≤ ENNReal.ofReal (Real.exp (9 * Kb * (v - a)) * ℓ) := by
      rcases eq_or_lt_of_le hv.1 with hva | hva
      · subst hva
        simpa [f] using h0
      · have hcv : ContinuousOn f (closure (Ico a v)) := by
          rw [closure_Ico hva.ne]
          exact hc.mono (Icc_subset_Icc le_rfl hv.2)
        exact le_on_closure hle hcv continuousOn_const (by
          rw [closure_Ico hva.ne]
          exact ⟨hva.le, le_rfl⟩)
    refine hcl.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hK (sub_nonneg.mpr hvs.le)])) hℓ
  have hinit : f a < ENNReal.ofReal R := h0.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hℓR)
  have hLR : ENNReal.ofReal (Real.exp (9 * Kb * (s - a)) * ℓ) < ENNReal.ofReal R :=
    (ENNReal.ofReal_lt_ofReal_iff hR).mpr hroom
  exact hboost t ⟨ht.1, le_rfl⟩ (fun w hw =>
    DifferentialGeometry.Analysis.Order.compact_forward_first_exit hc hLR hinit hboost w ⟨hw.1, hw.2.le⟩)

theorem slab_forward_ball {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)
    (L : G.TerminalLimitMetric) {u w : P.Carrier} {Kb ℓ R : ℝ} (hK : 0 ≤ Kb) (hℓ : 0 ≤ ℓ)
    (hroom : Real.exp (9 * Kb * (s - a)) * ℓ < R)
    (hRm : ∀ t ∈ Ico a s, ∀ x ∈ riemannianBallOf (G.flow.metric t) u R,
      Real.sqrt (normSq0S (G.flow.metric t) x 4 (G.flow.rm04 t x)) ≤ Kb)
    (hw : riemannianEDistOf (G.flow.metric a) u w < ENNReal.ofReal ℓ) :
    ∃ u' w' : G.terminalRegularOpen, u'.val = u ∧ w'.val = w ∧
      riemannianEDistOf L.metric u' w' ≤
        ENNReal.ofReal (Real.exp (9 * Kb * (s - a)) * ℓ) := by
  have hcpos : 0 < Real.exp (9 * Kb * (s - a)) := Real.exp_pos _
  have hℓR : ℓ < R / Real.exp (9 * Kb * (s - a)) := by
    rw [lt_div_iff₀ hcpos]
    simpa only [mul_comm] using hroom
  obtain ⟨ρ, hℓρ, hρR⟩ := exists_between hℓR
  have hρ0 : 0 ≤ ρ := hℓ.trans hℓρ.le
  have hρroom : Real.exp (9 * Kb * (s - a)) * ρ < R := by
    rw [lt_div_iff₀ hcpos] at hρR
    simpa only [mul_comm] using hρR
  have hR : 0 < R := (mul_nonneg hcpos.le hρ0).trans_lt hρroom
  have key : ∀ y ∈ riemannianBallOf (G.flow.metric a) u ρ, ∀ t ∈ Ico a s,
      Real.sqrt (normSq0S (G.flow.metric t) y 4 (G.flow.rm04 t y)) ≤ Kb := by
    intro y hy t ht
    obtain ⟨γ, h0, h1, hγ, -, hlen⟩ := exists_clipped_path (G.flow.metric a) hy
    have hbound := slab_path_length G hK hρ0 hρroom hγ (by rw [h0]; exact hRm) hlen.le t ht
    have hmem := path_mem_riemannianBallOf (G.flow.metric t) hγ (z := 1) (R := R)
      (hbound.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hρroom))
      ⟨zero_le_one, le_rfl⟩
    rw [h0, h1] at hmem
    exact hRm t ht y hmem
  have hUreg : ∀ y ∈ riemannianBallOf (G.flow.metric a) u ρ, y ∈ G.terminalRegularRegion :=
    fun y hy => mem_terminalRegularRegion_of_bound G
      (Geometry.Metric.isOpen_riemannianBallOf (G.flow.metric a) u ρ) hy ⟨le_rfl, G.lt⟩
      (fun y' hy' t ht => key y' hy' t ht)
  obtain ⟨γ, h0, h1, hγ, hclip, hlen⟩ := exists_clipped_path (G.flow.metric a) hw
  have hγU : ∀ z, γ z ∈ riemannianBallOf (G.flow.metric a) u ρ := by
    intro z
    have hmem := path_mem_riemannianBallOf (G.flow.metric a) hγ
      (hlen.trans_le (ENNReal.ofReal_le_ofReal hℓρ.le))
      (projIcc (0 : ℝ) 1 zero_le_one z).2
    rw [hclip z, ← h0]
    exact hmem
  let η : ℝ → G.terminalRegularOpen := fun z => ⟨γ z, hUreg _ (hγU z)⟩
  have hη : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 η :=
    (DifferentialGeometry.Manifold.contMDiff_subtypeVal_comp_iff G.terminalRegularOpen η).mp hγ
  let S := terminalPathSolution L
  have hS := terminalPathSolution_isSolution L
  have hcont : ContinuousOn (fun t => metricPathELength (S.metric t) η 0 1) (Icc a s) :=
    continuousOn_pathLength S hS (fun t ht => ht) hη
  have hbefore : ∀ t ∈ Ico a s, metricPathELength (S.metric t) η 0 1 ≤
      ENNReal.ofReal (Real.exp (9 * Kb * (s - a)) * ℓ) := by
    intro t ht
    change metricPathELength (L.extendedMetric t) η 0 1 ≤ _
    rw [L.extendedMetric_before ht.2, metricPathELength_restrictOpen _ _ _ hη]
    exact slab_path_length G hK hℓ hroom hγ (by rw [h0]; exact hRm) hlen.le t ht
  have hterm : metricPathELength (S.metric s) η 0 1 ≤
      ENNReal.ofReal (Real.exp (9 * Kb * (s - a)) * ℓ) := by
    have hcl : closure (Ico a s) = Icc a s := closure_Ico G.lt.ne
    exact le_on_closure hbefore (hcl ▸ hcont) continuousOn_const
      (by rw [hcl]; exact ⟨G.lt.le, le_rfl⟩)
  refine ⟨η 0, η 1, h0, h1, ?_⟩
  calc riemannianEDistOf L.metric (η 0) (η 1)
      ≤ metricPathELength L.metric η 0 1 :=
        edistOf_le_metricPathELength L.metric zero_le_one hη.contMDiffOn
    _ = metricPathELength (S.metric s) η 0 1 := by
        change _ = metricPathELength (L.extendedMetric s) η 0 1
        rw [L.extendedMetric_terminal]
    _ ≤ _ := hterm

end DifferentialGeometry.RicciFlow.LongTime
end
end x_descaf_design_110_12

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

theorem location (s : RegularSlice F.observation) {p q : s.stage.Carrier}
    {ρ Kb Abar a : ℝ} (hK : 0 ≤ Kb) (ha : 0 < a)
    (hae : a * Real.exp (9 * Kb * (s.time - (sliceHistory F s).time
      (Fin.last (sliceHistory F s).eventCount))) < Abar) (hAρ : Abar ≤ ρ)
    (hq : q ∈ riemannianBallOf s.metric p ρ)
    (htube : ∀ t ∈ Icc ((sliceHistory F s).time (Fin.last (sliceHistory F s).eventCount)) s.time,
      ∀ x ∈ riemannianBallOf ((sliceSlab F s).flow.metric t) q Abar,
        Real.sqrt (normSq0S ((sliceSlab F s).flow.metric t) x 4
          ((sliceSlab F s).flow.rm04 t x)) ≤ Kb)
    (y : s.stage.Carrier)
    (hy : riemannianEDistOf ((sliceHistory F s).initialMetric (Fin.last (sliceHistory F s).eventCount))
      q y < ENNReal.ofReal a) :
    y ∈ riemannianBallOf s.metric p (2 * ρ) := by
  let G := (sliceSlab F s).restrictIncoming le_rfl (sliceSlab F s).lt le_rfl
  let L := (sliceSlab F s).endpointTerminalLimitMetric
    ((sliceHistory F s).stage (Fin.last (sliceHistory F s).eventCount))
  have hne := hy.ne_top
  set d : ℝ := (riemannianEDistOf ((sliceHistory F s).initialMetric
      (Fin.last (sliceHistory F s).eventCount)) q y).toReal with hd
  have hdlt : d < a := ENNReal.toReal_lt_of_lt_ofReal hy
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  set ℓ : ℝ := (d + a) / 2 with hℓ
  have hℓ0 : 0 ≤ ℓ := by rw [hℓ]; linarith
  have hℓa : ℓ < a := by rw [hℓ]; linarith
  have hdℓ : riemannianEDistOf ((sliceHistory F s).initialMetric
      (Fin.last (sliceHistory F s).eventCount)) q y < ENNReal.ofReal ℓ := by
    rw [← ENNReal.ofReal_toReal hne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by rw [hℓ]; linarith)).2 (by rw [hℓ]; linarith)
  have hc := Real.exp_pos (9 * Kb * (s.time - (sliceHistory F s).time
      (Fin.last (sliceHistory F s).eventCount)))
  have hroom : Real.exp (9 * Kb * (s.time - (sliceHistory F s).time
      (Fin.last (sliceHistory F s).eventCount))) * ℓ < Abar :=
    calc _ < Real.exp (9 * Kb * (s.time - (sliceHistory F s).time
          (Fin.last (sliceHistory F s).eventCount))) * a := mul_lt_mul_of_pos_left hℓa hc
      _ = a * _ := mul_comm _ _
      _ < Abar := hae
  have hw : riemannianEDistOf (G.flow.metric ((sliceHistory F s).time
      (Fin.last (sliceHistory F s).eventCount))) q y < ENNReal.ofReal ℓ := by
    have h0 := sliceSlab_initial F s
    change riemannianEDistOf ((sliceSlab F s).flow.metric _) q y < _
    rw [h0]; exact hdℓ
  obtain ⟨u', w', hu', hw', hdd⟩ := slab_forward_ball G L hK hℓ0 hroom
    (fun t ht x hx => htube t ⟨ht.1, ht.2.le⟩ x hx) hw
  have hLm : L.metric = s.metric.restrictOpen G.terminalRegularOpen := by
    change ((sliceSlab F s).flow.metric s.time).restrictOpen _ = _
    rw [sliceSlab_metric_time F s]
    rfl
  have hle := riemannianEDistOf_le_restrictOpen s.metric G.terminalRegularOpen u' w'
  rw [← hLm] at hle
  have h1 : riemannianEDistOf s.metric q y ≤ ENNReal.ofReal ρ := by
    have : riemannianEDistOf s.metric u'.val w'.val ≤ ENNReal.ofReal Abar :=
      hle.trans (hdd.trans (ENNReal.ofReal_le_ofReal (hroom.le)))
    rw [hu', hw'] at this
    exact this.trans (ENNReal.ofReal_le_ofReal hAρ)
  have htri := riemannianEDistOf_triangle s.metric p q y
  have hsum : riemannianEDistOf s.metric p y < ENNReal.ofReal ρ + ENNReal.ofReal ρ :=
    htri.trans_lt (ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1) hq h1)
  have hρ : 0 ≤ ρ := by
    have h0 : 0 ≤ Real.exp (9 * Kb * (s.time - (sliceHistory F s).time
      (Fin.last (sliceHistory F s).eventCount))) * ℓ := by positivity
    linarith only [h0, hroom, hAρ]
  change riemannianEDistOf s.metric p y < ENNReal.ofReal (2 * ρ)
  rwa [two_mul, ENNReal.ofReal_add hρ hρ]

end DifferentialGeometry.RicciFlow.LongTime

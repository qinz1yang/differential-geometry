module

public import DifferentialGeometry.Analysis.Order.FirstExit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ComponentRicciDistance
public import DifferentialGeometry.Geometry.Metric.ConnectedComponentDistance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TerminalPath

public section

section

set_option autoImplicit false

noncomputable section

open Set Manifold TopologicalSpace DifferentialGeometry
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Comparison
  DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions
  DifferentialGeometry.RicciFlow DifferentialGeometry.Topology.Manifold.Background
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem continuousOn_dist_component
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : SolutionBasic.SolutionFamily (I := ThreeModel) (M := M))
    (hS : IsSolutionOn S D) {v0 v1 : ℝ} (hcar : Icc v0 v1 ⊆ D.carrier)
    (hcomplete : ∀ v ∈ Icc v0 v1, RiemannianMetricComplete (S.metric v))
    (x y : M) (hy : y ∈ connectedComponent x) :
    ContinuousOn (fun v => (riemannianEDistOf (S.metric v) x y).toReal) (Icc v0 v1) := by
  let U := connectedComponentOpen (I := ThreeModel) x
  let : ConnectedSpace U := connectedComponentOpen_connectedSpace (I := ThreeModel) x
  let : SigmaCompactSpace U :=
    (show IsClosed (U : Set M) from isClosed_connectedComponent).sigmaCompactSpace
  let : NeZero (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := ⟨by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]⟩
  let xU : U := ⟨x, mem_connectedComponent⟩
  let yU : U := ⟨y, hy⟩
  let S' := solutionOnRestrictOpen S U
  have hS' : IsSolutionOn S' D := isSolutionOn_restrictOpen S hS U
  have hcomp (v : ℝ) (hv : v ∈ Icc v0 v1) : RiemannianMetricComplete (S'.metric v) :=
    riemannianMetricComplete_restrictOpen_connCompOpen (S.metric v) x (hcomplete v hv)
  have hd (v : ℝ) (p q : U) :
      riemannianEDistOf (S'.metric v) p q = riemannianEDistOf (S.metric v) p.val q.val :=
    edistOf_restrictOpen_connCompOpen (S.metric v) x p q
  have hc := continuousOn_riemannianEDistOf S'.metric ordConnected_Icc
    (hS'.smoothMetric.metricTensor_cont.mono hcar) hcomp xU
  have hc' : ContinuousOn (fun v => riemannianEDistOf (S'.metric v) xU yU) (Icc v0 v1) :=
    hc.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hv => ⟨hv, mem_univ _⟩)
  have hcR : ContinuousOn (fun v => (riemannianEDistOf (S'.metric v) xU yU).toReal)
      (Icc v0 v1) := by
    intro v hv
    exact (ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top (S'.metric v) xU yU)).comp_continuousWithinAt
      (f := fun r => riemannianEDistOf (S'.metric r) xU yU) (hc' v hv)
  simpa only [hd] using hcR

theorem dist_boot_slab
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : SolutionBasic.SolutionFamily (I := ThreeModel) (M := M))
    (hS : IsSolutionOn S D) {a v0 v1 C R0 : ℝ} (hC : 0 < C) (hav0 : a ≤ v0)
    (hv01 : v0 ≤ v1) (hcar : Icc v0 v1 ⊆ D.carrier) (hreg : Ioc v0 v1 ⊆ D.regular)
    (hcomplete : ∀ v ∈ Icc v0 v1, RiemannianMetricComplete (S.metric v))
    (x y : M) (hy : y ∈ connectedComponent x)
    (hmargin : (riemannianEDistOf (S.metric v1) x y).toReal +
      16 * Real.sqrt (C / 3) * Real.sqrt (v1 - a) + Real.sqrt (3 * (v1 - a) / C) < R0)
    (hRic : ∀ v ∈ Ioc v0 v1, ∀ z : M, ∀ w : TangentSpace ThreeModel z,
      riemannianEDistOf (S.metric v) x z < ENNReal.ofReal R0 →
      ricciTensor (S.metric v) z w w ≤ C / (v - a) * (S.metric v).inner z w w) :
    ∀ v ∈ Icc v0 v1,
      (riemannianEDistOf (S.metric v) x y).toReal +
          16 * Real.sqrt (C / 3) * Real.sqrt (v - a) ≤
        (riemannianEDistOf (S.metric v1) x y).toReal +
          16 * Real.sqrt (C / 3) * Real.sqrt (v1 - a) := by
  let d : ℝ → ℝ := fun v => (riemannianEDistOf (S.metric v) x y).toReal
  let r : ℝ → ℝ := fun v => Real.sqrt (3 * (v - a) / C)
  let Q : ℝ → Prop := fun v =>
    d v + 16 * Real.sqrt (C / 3) * Real.sqrt (v - a) ≤
      d v1 + 16 * Real.sqrt (C / 3) * Real.sqrt (v1 - a)
  have hd0 : ∀ v, 0 ≤ d v := fun v => ENNReal.toReal_nonneg
  have hcont : ContinuousOn d (Icc v0 v1) :=
    continuousOn_dist_component S hS hcar hcomplete x y hy
  have hcQ : ContinuousOn (fun v => d v + 16 * Real.sqrt (C / 3) * Real.sqrt (v - a))
      (Icc v0 v1) := hcont.add (by fun_prop : Continuous
        fun v : ℝ => 16 * Real.sqrt (C / 3) * Real.sqrt (v - a)).continuousOn
  have hcg : ContinuousOn (fun v => d v + r v) (Icc v0 v1) :=
    hcont.add (by fun_prop : Continuous fun v : ℝ => r v).continuousOn
  have hrmono : ∀ v, v ≤ v1 → r v ≤ r v1 := fun v hv => by
    apply Real.sqrt_le_sqrt
    have := div_le_div_of_nonneg_right (by linarith : 3 * (v - a) ≤ 3 * (v1 - a)) hC.le
    exact this
  have hcover : ∀ v ∈ Ioc v0 v1, d v + r v < R0 → ∀ z : M, ∀ w : TangentSpace ThreeModel z,
      (riemannianEDistOf (S.metric v) x z < ENNReal.ofReal (r v) ∨
        riemannianEDistOf (S.metric v) y z < ENNReal.ofReal (r v)) →
      ricciTensor (S.metric v) z w w ≤ C / (v - a) * (S.metric v).inner z w w := by
    intro v hv hlt z w hz
    have hr0 : 0 ≤ r v := Real.sqrt_nonneg _
    have hR0 : 0 < R0 := by linarith [hd0 v]
    apply hRic v hv z w
    rcases hz with hz | hz
    · exact hz.trans_le (ENNReal.ofReal_le_ofReal (by linarith [hd0 v]))
    · have hfin := DifferentialGeometry.riemannianEDistOf_ne_top_of_mem_connectedComponent (S.metric v) x y hy
      have h1 : riemannianEDistOf (S.metric v) x z ≤
          riemannianEDistOf (S.metric v) x y + riemannianEDistOf (S.metric v) y z :=
        riemannianEDistOf_triangle _ x y z
      have h2 : riemannianEDistOf (S.metric v) x y + riemannianEDistOf (S.metric v) y z <
          riemannianEDistOf (S.metric v) x y + ENNReal.ofReal (r v) :=
        ENNReal.add_lt_add_left hfin hz
      have h3 : riemannianEDistOf (S.metric v) x y + ENNReal.ofReal (r v) =
          ENNReal.ofReal (d v + r v) := by
        rw [ENNReal.ofReal_add (hd0 v) hr0]
        congr 1
        exact (ENNReal.ofReal_toReal hfin).symm
      rw [h3] at h2
      exact (h1.trans_lt h2).trans ((ENNReal.ofReal_lt_ofReal_iff hR0).mpr hlt)
  have hstep : ∀ u ∈ Ioc v0 v1, (∀ v ∈ Icc u v1, Q v) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ Icc v0 v1, u - δ ≤ v → Q v := by
    intro u hu hQ
    have hpt : ∀ v ∈ Icc u v1, d v + r v < R0 := by
      intro v hv
      have h1 := hQ v hv
      have h2 := hrmono v hv.2
      have h3 : 0 ≤ 16 * Real.sqrt (C / 3) * Real.sqrt (v - a) := by positivity
      simp only [Q] at h1
      have : d v + r v ≤ d v1 + 16 * Real.sqrt (C / 3) * Real.sqrt (v1 - a) + r v1 := by
        linarith
      exact this.trans_lt hmargin
    have humem : u ∈ Icc v0 v1 := ⟨hu.1.le, hu.2⟩
    have hev : ∀ᶠ v in 𝓝[Icc v0 v1] u, d v + r v < R0 :=
      (hcg u humem).eventually (Iio_mem_nhds (hpt u ⟨le_rfl, hu.2⟩))
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
    refine ⟨ε, hε, ?_⟩
    intro v hv hvu
    rcases le_or_gt u v with huv | huv
    · exact hQ v ⟨huv, hv.2⟩
    · have hall : ∀ v' ∈ Ioc v v1, d v' + r v' < R0 := by
        intro v' hv'
        rcases le_or_gt u v' with h | h
        · exact hpt v' ⟨h, hv'.2⟩
        · have hmem : v' ∈ Metric.ball u ε ∩ Icc v0 v1 := by
            refine ⟨?_, ⟨hv.1.trans hv'.1.le, hv'.2⟩⟩
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith [hv'.1]
          exact hsub hmem
      have hav : a ≤ v := hav0.trans hv.1
      exact dist_le_of_ricci_inv_time_component S hS hC hav hv.2
        (fun z hz => hcar ⟨hv.1.trans hz.1, hz.2⟩) (fun z hz => hreg ⟨hv.1.trans_lt hz.1, hz.2⟩)
        (fun z hz => hcomplete z ⟨hv.1.trans hz.1, hz.2⟩) x y hy
        (fun v' hv' z w hz => hcover v' ⟨hv.1.trans_lt hv'.1, hv'.2⟩ (hall v' hv') z w hz)
  exact DifferentialGeometry.Analysis.Order.downward_bootstrap hv01 Q
    (hcQ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) le_rfl hstep

end DifferentialGeometry.RicciFlow.LongTime
end
end

set_option autoImplicit false

noncomputable section

open Set Filter Manifold Bundle TopologicalSpace DifferentialGeometry
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Comparison
  DifferentialGeometry.Geometry.Metric DifferentialGeometry.RicciFlow
  DifferentialGeometry.Topology.Manifold.Background
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem incoming_dist_boot_terminal
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {b e a c C R0 ℓ : ℝ}
    (G : P.IncomingSlab b e) (L : G.TerminalLimitMetric)
    (hbc : b ≤ c) (hce : c < e) (hac : a ≤ c) (hC : 0 < C) (hℓ : 0 ≤ ℓ)
    (x y : G.terminalRegularOpen)
    (hterminal : riemannianEDistOf L.metric x y ≤ ENNReal.ofReal ℓ)
    (hmargin : ℓ + 16 * Real.sqrt (C / 3) * Real.sqrt (e - a) + Real.sqrt (3 * (e - a) / C) < R0)
    (hRic : ∀ v ∈ Ioo c e, ∀ z : P.Carrier, ∀ w : TangentSpace ThreeModel z,
      riemannianEDistOf (G.flow.metric v) x.val z < ENNReal.ofReal R0 →
      ricciTensor (G.flow.metric v) z w w ≤
        C / (v - a) * (G.flow.metric v).inner z w w) :
    riemannianEDistOf (G.flow.metric c) x.val y.val ≤
      ENNReal.ofReal (ℓ + 16 * Real.sqrt (C / 3) *
        (Real.sqrt (e - a) - Real.sqrt (c - a))) := by
  have happrox (ℓ' : ℝ) (hℓ' : ℓ < ℓ')
      (hℓR : ℓ' + 16 * Real.sqrt (C / 3) * Real.sqrt (e - a) + Real.sqrt (3 * (e - a) / C) ≤ R0) :
      (riemannianEDistOf (G.flow.metric c) x.val y.val).toReal +
          16 * Real.sqrt (C / 3) * Real.sqrt (c - a) ≤
        ℓ' + 16 * Real.sqrt (C / 3) * Real.sqrt (e - a) ∧
      riemannianEDistOf (G.flow.metric c) x.val y.val ≠ ⊤ := by
    let : RiemannianBundle (TangentSpace ThreeModel : G.terminalRegularOpen → Type _) :=
      ⟨L.metric.toRiemannianMetric⟩
    have hlt : riemannianEDist ThreeModel x y < ENNReal.ofReal ℓ' :=
      hterminal.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hℓ.trans_lt hℓ')).mpr hℓ')
    obtain ⟨γ, hγ0, hγ1, hγ, hlen, _, _⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt hlt zero_lt_one
    have hlen' : metricPathELength L.metric γ 0 1 < ENNReal.ofReal ℓ' := hlen
    let γ' : ℝ → P.Carrier := Subtype.val ∘ γ
    have hγ' : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ' :=
      (contMDiff_subtype_val (n := 1)).comp hγ
    have hdist (v : ℝ) : riemannianEDistOf (G.flow.metric v) x.val y.val ≤
        metricPathELength (G.flow.metric v) γ' 0 1 := by
      have hh := edistOf_le_metricPathELength (G.flow.metric v) zero_le_one hγ'.contMDiffOn
      simpa only [γ', Function.comp_apply, hγ0, hγ1] using hh
    have hlenfin (v : ℝ) : metricPathELength (G.flow.metric v) γ' 0 1 ≠ ⊤ := by
      rw [DifferentialGeometry.Geometry.pathLength_eq_ofReal_arcLength _ hγ']
      exact ENNReal.ofReal_ne_top
    have hfin (v : ℝ) : riemannianEDistOf (G.flow.metric v) x.val y.val ≠ ⊤ :=
      ne_top_of_le_ne_top (hlenfin v) (hdist v)
    have hyc : y.val ∈ connectedComponent x.val := by
      apply edistOf_ball_subset_connCompOpen (G.flow.metric c) x.val
        ((riemannianEDistOf (G.flow.metric c) x.val y.val).toReal + 1)
      exact (ENNReal.lt_ofReal_iff_toReal_lt (hfin c)).mpr (by linarith)
    let S := terminalPathSolution L
    have hS := terminalPathSolution_isSolution L
    have hcont := continuousOn_pathLength S hS
      (a := c) (b := e) (fun _ hv => ⟨hbc.trans hv.1, hv.2⟩) hγ
    have hcR : ContinuousOn (fun v => (metricPathELength (S.metric v) γ 0 1).toReal +
        16 * Real.sqrt (C / 3) * Real.sqrt (v - a)) (Icc c e) := by
      apply ContinuousOn.add
      · intro v hv
        have hfin' : metricPathELength (S.metric v) γ 0 1 ≠ ⊤ := by
          rw [DifferentialGeometry.Geometry.pathLength_eq_ofReal_arcLength _ hγ]
          exact ENNReal.ofReal_ne_top
        exact (ENNReal.continuousAt_toReal hfin').comp_continuousWithinAt
          (f := fun z => metricPathELength (S.metric z) γ 0 1) (hcont v hv)
      · fun_prop
    have hterminalmetric : S.metric e = L.metric := L.extendedMetric_terminal
    have hF : ContinuousOn (fun v => (metricPathELength (S.metric v) γ 0 1).toReal +
        16 * Real.sqrt (C / 3) * Real.sqrt (v - a) + Real.sqrt (3 * (v - a) / C)) (Icc c e) :=
      hcR.add (by fun_prop : Continuous fun v : ℝ => Real.sqrt (3 * (v - a) / C)).continuousOn
    have hFe : (metricPathELength (S.metric e) γ 0 1).toReal +
        16 * Real.sqrt (C / 3) * Real.sqrt (e - a) + Real.sqrt (3 * (e - a) / C) < R0 := by
      rw [hterminalmetric]
      have := ENNReal.toReal_lt_of_lt_ofReal hlen'
      linarith
    have hev : ∀ᶠ v in 𝓝[Icc c e] e, (metricPathELength (S.metric v) γ 0 1).toReal +
        16 * Real.sqrt (C / 3) * Real.sqrt (v - a) + Real.sqrt (3 * (v - a) / C) < R0 :=
      (hF e ⟨hce.le, le_rfl⟩).eventually (Iio_mem_nhds hFe)
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
    have hc'e : max c (e - ε) < e := max_lt hce (by linarith)
    have hbound : ∀ v ∈ Ioo (max c (e - ε)) e,
        (riemannianEDistOf (G.flow.metric c) x.val y.val).toReal +
            16 * Real.sqrt (C / 3) * Real.sqrt (c - a) ≤
          (metricPathELength (S.metric v) γ 0 1).toReal +
            16 * Real.sqrt (C / 3) * Real.sqrt (v - a) := by
      intro v hv
      have hvc : c < v := (le_max_left _ _).trans_lt hv.1
      have hve : e - ε < v := (le_max_right _ _).trans_lt hv.1
      have hFv := hsub (show v ∈ Metric.ball e ε ∩ Icc c e from
        ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hv.2],
          ⟨hvc.le, hv.2.le⟩⟩)
      have hmetric : S.metric v = (G.flow.metric v).restrictOpen G.terminalRegularOpen :=
        L.extendedMetric_before hv.2
      have hlenv : metricPathELength (S.metric v) γ 0 1 =
          metricPathELength (G.flow.metric v) γ' 0 1 := by
        rw [hmetric, metricPathELength_restrictOpen _ _ _ hγ]
      have hdv : (riemannianEDistOf (G.flow.metric v) x.val y.val).toReal ≤
          (metricPathELength (S.metric v) γ 0 1).toReal := by
        rw [hlenv]
        exact ENNReal.toReal_mono (hlenv ▸ hlenfin v) (hdist v)
      have hmarg : (riemannianEDistOf (G.flow.metric v) x.val y.val).toReal +
          16 * Real.sqrt (C / 3) * Real.sqrt (v - a) + Real.sqrt (3 * (v - a) / C) < R0 := by
        have : (metricPathELength (S.metric v) γ 0 1).toReal +
          16 * Real.sqrt (C / 3) * Real.sqrt (v - a) + Real.sqrt (3 * (v - a) / C) < R0 := hFv
        linarith
      have hh := dist_boot_slab G.flow G.equation hC hac hvc.le
        (fun z hz => ⟨hbc.trans hz.1, hz.2.trans_lt hv.2⟩)
        (fun z hz => ⟨hbc.trans_lt hz.1, hz.2.trans_lt hv.2⟩)
        (fun _ _ => RiemannianMetricComplete.of_compact _) x.val y.val hyc hmarg
        (fun v' hv' z w hz => hRic v' ⟨hv'.1, hv'.2.trans_lt hv.2⟩ z w hz)
        c ⟨le_rfl, hvc.le⟩
      linarith
    have hclosed := le_on_closure hbound continuousOn_const
      (by rw [closure_Ioo hc'e.ne]; exact hcR.mono (Icc_subset_Icc_left (le_max_left _ _)))
      (x := e) (by rw [closure_Ioo hc'e.ne]; exact ⟨hc'e.le, le_rfl⟩)
    rw [hterminalmetric] at hclosed
    exact ⟨hclosed.trans (add_le_add (ENNReal.toReal_lt_of_lt_ofReal hlen').le le_rfl), hfin c⟩
  set ε0 : ℝ := R0 - (ℓ + 16 * Real.sqrt (C / 3) * Real.sqrt (e - a) + Real.sqrt (3 * (e - a) / C))
    with hε0
  have hε0pos : 0 < ε0 := by rw [hε0]; linarith
  have hfin := (happrox (ℓ + ε0 / 2) (by linarith) (by rw [hε0]; linarith)).2
  have hreal : (riemannianEDistOf (G.flow.metric c) x.val y.val).toReal ≤
      ℓ + 16 * Real.sqrt (C / 3) * (Real.sqrt (e - a) - Real.sqrt (c - a)) := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hh := (happrox (ℓ + min ε (ε0 / 2)) (by have := lt_min hε (by linarith : 0 < ε0 / 2); linarith)
      (by have := min_le_right ε (ε0 / 2); rw [hε0] at *; linarith)).1
    have := min_le_left ε (ε0 / 2)
    linarith
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal hreal

end DifferentialGeometry.RicciFlow.LongTime

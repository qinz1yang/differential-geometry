module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildComparisonCompactSupport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildTerminalDistance
public import DifferentialGeometry.Geometry.Metric.CurveVariation.Comparison
public import DifferentialGeometry.Geometry.Metric.CurveVariation.Restriction

@[expose] public section

noncomputable section
open Set Bundle Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace GeometricCutoffRecord

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)

def LocalLengthComparison
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c) : Prop :=
  ∃ s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ), ∃ ell : ℝ → ℝ,
    (∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s) ∧
    Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1) ∧
    ∀ c, ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x ∈ (Kc c).support.region,
      ∃ U ∈ 𝓝 x, ∀ (a b : ℝ) (γ : ℝ → (G.Parent c).Carrier),
        a ≤ b → ContinuousOn γ (Icc a b) → MapsTo γ (Icc a b) U →
        Geometry.Metric.CurveVariation.riemannianCurveLength ((H.stage i.castSucc).componentMetric
          ((H.event i).incoming.flow.base.metric s)
          (G.transition.childParent c)) γ a b ≠ ⊤ →
        Geometry.Metric.CurveVariation.riemannianCurveLength
          ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
          (fun t => (Kc c).canonicalWholeParentMap (γ t)) a b ≤
        ENNReal.ofReal (ell s) * Geometry.Metric.CurveVariation.riemannianCurveLength
          ((H.stage i.castSucc).componentMetric
            ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) γ a b

theorem local_length_comparison
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c) :
    G.LocalLengthComparison Kc := by
  obtain ⟨K, hK, hsupport, d, hd, ell, hell, htend, hquad⟩ :=
    G.exists_compact_comparison_support_quad_modulus Kc
  refine ⟨d, hd, ell, hell, htend, ?_⟩
  intro c s hs x hx
  obtain ⟨V, hV, hterm, hcollapseV, -⟩ := (Kc c).rfs_whole_parent_map_localTerminalLengthControl x hx
  let U : Set (G.Parent c).Carrier :=
    Subtype.val ⁻¹' (Subtype.val '' interior K)
  have hU : IsOpen U :=
    ((H.event i).incoming.terminalRegularRegion_isOpen.isOpenMap_subtype_val
      (interior K) isOpen_interior).preimage continuous_subtype_val
  have hxU : x ∈ U := ⟨⟨x.1, (Kc c).support_terminal x hx⟩, hsupport c x hx, rfl⟩
  refine ⟨U ∩ V, Filter.inter_mem (hU.mem_nhds hxU) hV, ?_⟩
  intro a b γ hab hγ hmap hfin
  let γT : ℝ → (H.event i).incoming.terminalRegularOpen := fun t =>
    ⟨(γ (projIcc a b hab t)).1,
      hterm (γ (projIcc a b hab t)) (hmap (projIcc a b hab t).property).2⟩
  have hγT : Continuous γT := by
    apply Continuous.subtype_mk
    exact ((continuous_subtype_val.comp_continuousOn hγ).domRestrict).comp
      continuous_projIcc
  have hγeq (t : ℝ) (ht : t ∈ Icc a b) : (γT t).1 = (γ t).1 := by
    simp only [γT, projIcc_of_mem, ht]
  have hγK : MapsTo γT (Icc a b) (interior K) := by
    intro t ht
    obtain ⟨z, hz, heq⟩ := (hmap ht).1
    have heq' : γT t = z := Subtype.ext ((hγeq t ht).trans heq.symm)
    exact heq' ▸ hz
  have hlength : Geometry.Metric.CurveVariation.riemannianCurveLength
      ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
      (fun t => (Kc c).canonicalWholeParentMap (γ t)) a b ≤
        Geometry.Metric.CurveVariation.riemannianCurveLength (H.event i).terminal.metric γT a b := by
    unfold Geometry.Metric.CurveVariation.riemannianCurveLength
    apply iSup_le
    intro p
    refine (Finset.sum_le_sum fun j hj => ?_).trans
      (le_iSup (f := fun q : ℕ × {v : ℕ → ℝ // Monotone v ∧ ∀ j, v j ∈ Icc a b} =>
        ∑ j ∈ Finset.range q.1,
          riemannianEDistOf (H.event i).terminal.metric
            (γT (q.2.1 (j + 1))) (γT (q.2.1 j))) p)
    have ht₁ := p.2.2.2 (j + 1)
    have ht₀ := p.2.2.2 j
    have hb := hcollapseV (γ (p.2.1 (j + 1))) (hmap ht₁).2
      (γ (p.2.1 j)) (hmap ht₀).2
      (hterm _ (hmap ht₁).2) (hterm _ (hmap ht₀).2)
    rw [(H.stage i.succ).edistOf_componentMetric]
    convert hb using 1
    congr 1 <;> apply Subtype.ext <;>
      simp only [γT, projIcc_of_mem, ht₀, ht₁]
  have hmetric : Geometry.Metric.CurveVariation.riemannianCurveLength (H.event i).terminal.metric γT a b ≤
      ENNReal.ofReal (ell s) * Geometry.Metric.CurveVariation.riemannianCurveLength
        (((H.event i).incoming.flow.base.metric s).restrictOpen
          (H.event i).incoming.terminalRegularOpen) γT a b := by
    have hb := DifferentialGeometry.Geometry.riemannianCurveVariation_le_of_quad_on
      (((H.event i).incoming.flow.base.metric s).restrictOpen
        (H.event i).incoming.terminalRegularOpen) (H.event i).terminal.metric
      (⟨interior K, isOpen_interior⟩ : TopologicalSpace.Opens
        (H.event i).incoming.terminalRegularOpen)
      (c := (ell s) ^ 2) (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one (hell s hs)))
      (fun y hy v => hquad s hs y (interior_subset hy) v)
      hγT.continuousOn hγK
    simpa only [Geometry.Metric.CurveVariation.riemannianCurveLength, DifferentialGeometry.Geometry.riemannianCurveVariation,
      Real.sqrt_sq (zero_le_one.trans (hell s hs))] using hb
  have hincoming : Geometry.Metric.CurveVariation.riemannianCurveLength
      (((H.event i).incoming.flow.base.metric s).restrictOpen
        (H.event i).incoming.terminalRegularOpen) γT a b =
      Geometry.Metric.CurveVariation.riemannianCurveLength ((H.stage i.castSucc).componentMetric
        ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) γ a b := by
    change DifferentialGeometry.Geometry.riemannianCurveVariation
      (((H.event i).incoming.flow.base.metric s).restrictOpen
        (H.event i).incoming.terminalRegularOpen) γT a b =
      DifferentialGeometry.Geometry.riemannianCurveVariation ((H.stage i.castSucc).componentMetric
        ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) γ a b
    rw [DifferentialGeometry.Geometry.riemannianCurveVariation_restrictOpen _ _ _ _ _ hγT.continuousOn]
    have hcongr := DifferentialGeometry.Geometry.riemannianCurveVariation_congr ((H.event i).incoming.flow.base.metric s)
      (show EqOn (Subtype.val ∘ γT) (Subtype.val ∘ γ) (Icc a b) from hγeq)
    rw [hcongr]
    unfold DifferentialGeometry.Geometry.riemannianCurveVariation
    simp only [OrientedThreeStage.edistOf_componentMetric]
    rfl
  exact hlength.trans (by simpa only [hincoming] using hmetric)

theorem child_comparison_metric
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c) :
    ∃ f : (c : ConnectedComponents (H.stage i.succ).Carrier) →
        C((G.Parent c).Carrier, (G.Child c).Carrier),
      (∀ c, f c = (Kc c).canonicalWholeParentMap) ∧
      ∃ s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ), ∃ ell : ℝ → ℝ,
        (∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s) ∧
        Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1) ∧
        ∀ c, ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x y : (G.Parent c).Carrier,
          riemannianEDistOf ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
            (f c x) (f c y) ≤ ENNReal.ofReal (ell s) *
            riemannianEDistOf ((H.stage i.castSucc).componentMetric
              ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) x y := by
  obtain ⟨s₀, hs₀, ell, hell, htend, hloc⟩ := G.local_length_comparison Kc
  refine ⟨fun c => (Kc c).canonicalWholeParentMap, fun c => rfl, s₀, hs₀, ell, hell, htend, ?_⟩
  intro c s hs x y
  let gs : SmoothRiemannianMetric ThreeModel (G.Parent c).Carrier :=
    (H.stage i.castSucc).componentMetric ((H.event i).incoming.flow.base.metric s)
      (G.transition.childParent c)
  let hc : SmoothRiemannianMetric ThreeModel (G.Child c).Carrier :=
    (H.stage i.succ).componentMetric (H.event i).outputMetric c
  have hL : (0 : ℝ) ≤ ell s := le_trans zero_le_one (hell s hs)
  have hlocFull : ∀ x : (G.Parent c).Carrier, ∃ U ∈ 𝓝 x,
      ∀ (a b : ℝ) (γ : ℝ → (G.Parent c).Carrier),
        a ≤ b → ContinuousOn γ (Icc a b) → MapsTo γ (Icc a b) U →
        Geometry.Metric.CurveVariation.riemannianCurveLength gs γ a b ≠ ⊤ →
        Geometry.Metric.CurveVariation.riemannianCurveLength hc (fun t => (Kc c).canonicalWholeParentMap (γ t)) a b ≤
          ENNReal.ofReal (ell s) * Geometry.Metric.CurveVariation.riemannianCurveLength gs γ a b := by
    intro x
    by_cases hx : x ∈ (Kc c).support.region
    · obtain ⟨U, hU, hU'⟩ := hloc c s hs x hx
      exact ⟨U, hU, hU'⟩
    · obtain ⟨U, hU, hconst⟩ := (Kc c).rfs_whole_parent_map_locallyConstant_of_notMem hx
      refine ⟨U, hU, fun a b γ hab hγ hmap hfin => ?_⟩
      have hone : ∀ t ∈ Icc a b, (fun t => (Kc c).canonicalWholeParentMap (γ t)) t =
          (Kc c).canonicalWholeParentMap x :=
        fun t ht => hconst (γ t) (hmap ht)
      have hzero := DifferentialGeometry.Geometry.Metric.CurveVariation.riemannianCurveLength_eq_zero_of_apply_eq_const (g := hc)
        (γ := fun t => (Kc c).canonicalWholeParentMap (γ t))
        (a := a) (b := b) (q := (Kc c).canonicalWholeParentMap x) hone
      rw [hzero]
      exact bot_le
  let : SecondCountableTopology (G.Parent c).Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace (G.Parent c).Carrier
  let : SecondCountableTopology (G.Child c).Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace (G.Child c).Carrier
  by_cases hfin : riemannianEDistOf gs x y = ⊤
  · rw [hfin, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr
      (lt_of_lt_of_le (zero_lt_one : (0 : ℝ) < 1) (hell s hs))))]
    exact le_top
  · have hlocCoe : ∀ x : (G.Parent c).Carrier, ∃ U ∈ 𝓝 x,
        ∀ (a b : ℝ) (γ : ℝ → (G.Parent c).Carrier),
          a ≤ b → ContinuousOn γ (Icc a b) → MapsTo γ (Icc a b) U →
          Geometry.Metric.CurveVariation.riemannianCurveLength gs γ a b ≠ ⊤ →
          Geometry.Metric.CurveVariation.riemannianCurveLength hc (fun t => (Kc c).canonicalWholeParentMap (γ t)) a b ≤
            ↑(NNReal.mk (ell s) hL) * Geometry.Metric.CurveVariation.riemannianCurveLength gs γ a b :=
      fun x => by
        obtain ⟨U, hU, hU'⟩ := hlocFull x
        exact ⟨U, hU, fun a b γ hab hγ hmap hfin => by
          simpa only [ENNReal.ofReal_eq_coe_nnreal hL] using hU' a b γ hab hγ hmap hfin⟩
    have h := Geometry.Metric.CurveVariation.rfs_local_to_global_length_of_ne_top gs hc
      ((Kc c).canonicalWholeParentMap) (NNReal.mk (ell s) hL) hlocCoe hfin
    rwa [ENNReal.ofReal_eq_coe_nnreal hL]

end GeometricCutoffRecord

end DifferentialGeometry.RicciFlow.Surgery.Topology

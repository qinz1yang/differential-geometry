module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventTransition
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.WholeComponentDisjoint
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.IncomingSpatialNeck

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature
open Perelman.CanonicalNeighborhood.FiniteHorn

universe u

namespace GeometricCutoffRecord

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {pp : CutoffParameters}

theorem cutTubeDisjoint_of_wholeComponent (Rc : GeometricCutoffRecord H i pp)
    {eps η C1w C2w : ℝ} (heps : eps < 1 / 11) (hdelta : ∀ j, Rc.delta j ≤ eps)
    (hsmall : eps * (10 * C1w * Real.sqrt C2w) ≤ 1)
    {p' : (H.stage i.castSucc).Carrier} {v : ℕ → ℝ}
    (hvt : Tendsto v atTop (𝓝[<] H.time i.succ))
    (hW : ∃ᶠ n in atTop, ∃ W : Geometry.Neck.SpatialCanonicalWitness
      ((H.event i).incoming.flow.base.metric (v n)) η C1w C2w p',
      (∃ wh d sc, W.alternative = Geometry.Neck.SpatialCanonicalAlternative.positive wh d sc) ∨ ∃ wh R, W.alternative = Geometry.Neck.SpatialCanonicalAlternative.round wh R) :
    ∀ j, Disjoint (connectedComponent p')
      (Set.range ((H.event i).transition.trace.tubes.tube j)) := by
  intro j
  have hev := hvt.eventually (Rc.eventually_exists_spatialNeck heps hdelta)
  obtain ⟨n, ⟨W, hW⟩, hnk⟩ := (hW.and_eventually hev).exists
  obtain ⟨nk, -, hmap⟩ := hnk j
  have hi : (11 : ℝ) < eps⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) nk.eps_pos]
    linarith
  refine (Geometry.Neck.disjoint_slab_of_wholeComponent W
    (Geometry.Neck.domain_eq_component_of_posOrRound W hW) nk hsmall).mono_right ?_
  rintro _ ⟨z, rfl⟩
  refine ⟨(z.1, z.2.val), ⟨mem_univ _, ?_, ?_⟩, hmap z⟩ <;> linarith [z.2.2.1, z.2.2.2]

end GeometricCutoffRecord

namespace ObservedHistory

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {pp : CutoffParameters}

theorem htrans_event_record (Rc : GeometricCutoffRecord H i pp) {eps : ℝ}
    (heps : eps < 1 / 11) (hdelta : ∀ j, Rc.delta j ≤ eps)
    {p : (H.stage i.castSucc).Carrier} {q : (H.stage i.succ).Carrier}
    (hcross : (H.event i).RegularCrossing p q)
    {ε C1f C2f m : ℝ} {kk : ℕ} (D : (H.event i).BufferedFootprintData p q ε C1f C2f m kk)
    {η₁ C1₁ C2₁ C1 C2 : ℝ} (hε : 0 < ε) (hη₁ : 0 < η₁)
    (hη : 13000 * η₁ ≤ Geometry.Neck.neckModelTolerance (ε / 2))
    (hsmall : η₁ ≤ Geometry.Metric.backgroundJetSmallness ThreeSpace ⌈ε⁻¹⌉₊) (hC1₁ : 1 ≤ C1₁) (hC2₁ : 1 ≤ C2₁)
    (hC1f : max C1₁ 9 + Real.sqrt C2₁ ≤ C1f) (hC2f : 1200 * C2₁ ≤ C2f) (hm : m ≤ 1 / 20)
    (hm' : m ≤ 1 / (10 * C1₁ * Real.sqrt C2₁)) (h1 : 2 * C1f ≤ C1) (h2 : 1000 * C2f ≤ C2)
    (hδ : eps * (10 * C1₁ * Real.sqrt C2₁) ≤ 1)
    (hnot : ¬ ∃ W : Geometry.Neck.SpatialCanonicalWitness (H.event i).outputMetric ε C1 C2 q,
      W.capTubeHasNeckChart ε) :
    ∃ᶠ n in atTop, ¬ ∃ W : Geometry.Neck.SpatialCanonicalWitness
      ((H.event i).incoming.flow.base.metric (D.v n)) η₁ C1₁ C2₁ p, W.capTubeHasNeckChart η₁ := by
  have hlt : Geometry.Neck.neckModelTolerance (ε / 2) < 1 / 11 := by
    have := Geometry.Neck.neckModelTolerance_le (ε / 2)
    linarith [D.ηout_lt]
  have hA := MetricCutCapEvent.frequently_not_fineMargin D
    (le_refl (Geometry.Neck.neckModelTolerance (ε / 2))) h1 h2 hnot
  intro hev
  have hev' : ∀ᶠ n in atTop, ∃ W : Geometry.Neck.SpatialCanonicalWitness
      ((H.event i).incoming.flow.base.metric (D.v n)) η₁ C1₁ C2₁ p, W.capTubeHasNeckChart η₁ :=
    hev.mono fun n hn => not_not.mp hn
  have hposround : ∃ᶠ n in atTop, ∃ W : Geometry.Neck.SpatialCanonicalWitness
      ((H.event i).incoming.flow.base.metric (D.v n)) η₁ C1₁ C2₁ p,
      (∃ wh d sc, W.alternative = Geometry.Neck.SpatialCanonicalAlternative.positive wh d sc) ∨ ∃ wh R, W.alternative = Geometry.Neck.SpatialCanonicalAlternative.round wh R := by
    refine (hA.and_eventually hev').mono fun n ⟨hbad, W, hW⟩ => ⟨W, ?_⟩
    exact Geometry.Neck.alt_posOrRound_of_not_fineMarginGood
      (g := (H.event i).incoming.flow.base.metric (D.v n)) hη (by linarith) hC1f hC2f hm hm'
      hbad W hW
  have hvt : Tendsto D.v atTop (𝓝[<] H.time i.succ) :=
    tendsto_nhdsWithin_iff.mpr ⟨D.v_tendsto, Eventually.of_forall fun n => (D.v_mem n).2⟩
  have htube := Rc.cutTubeDisjoint_of_wholeComponent heps hdelta hδ hvt hposround
  exact MetricCutCapEvent.htrans_event hcross htube D hε hη₁ hη hsmall hC1₁ hC2₁ hC1f hC2f
    hm hm' h1 h2 hnot hev

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

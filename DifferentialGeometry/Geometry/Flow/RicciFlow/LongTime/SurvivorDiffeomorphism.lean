module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TerminalMetricComparison

public section

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}

theorem image_old_subset_terminalRegularOpen (E : MetricCutCapEvent P Q a s) :
    Subtype.val '' E.old ⊆ (E.incoming.terminalRegularOpen : Set P.Carrier) := by
  rintro _ ⟨z, hz, rfl⟩
  exact E.oldTerminal_eq ⟨z, hz⟩ ▸ (E.oldTerminal ⟨z, hz⟩).property

theorem exists_survivorJ (E : MetricCutCapEvent P Q a s) {p : P.Carrier} {q : Q.Carrier}
    (hcross : E.RegularCrossing p q) :
    ∃ J : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier Q.Carrier ∞,
      J.source = interior (Subtype.val '' E.old) ∧ J p = q ∧
      (∀ x ∈ J.source, E.RegularCrossing x (J x)) ∧
      ∀ (x : P.Carrier) (hx : x ∈ E.incoming.terminalRegularOpen), x ∈ J.source →
        ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
          E.outputMetric.inner (J x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x v)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x w) = E.terminal.metric.inner ⟨x, hx⟩ v w := by
  have hp : p ∈ E.incoming.terminalRegularOpen := hcross.mem_terminalRegularRegion E
  obtain ⟨F, hsrc, -, hFp, -, hcrossF, hmetric⟩ :=
    RegularCrossing.exists_survivor_partialDiffeomorph E (p := ⟨p, hp⟩) hcross
  let iΩ := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel
    E.incoming.terminalRegularOpen ⟨⟨p, hp⟩⟩
  let J := iΩ.symm.trans F
  obtain ⟨hJsource, hJapply⟩ :=
    DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_symm_trans DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      E.incoming.terminalRegularOpen ⟨⟨p, hp⟩⟩ F
  have hJsrc : J.source = interior (Subtype.val '' E.old) := by
    rw [hJsource, hsrc]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, E.image_old_subset_terminalRegularOpen (interior_subset hx)⟩, hx, rfl⟩
  have hxTerminal {x : P.Carrier} (hx : x ∈ J.source) :
      x ∈ E.incoming.terminalRegularOpen :=
    E.image_old_subset_terminalRegularOpen (interior_subset (hJsrc ▸ hx))
  have hxF {x : P.Carrier} (hx : x ∈ J.source) :
      (⟨x, hxTerminal hx⟩ : E.incoming.terminalRegularOpen) ∈ F.source := by
    have hx' : x ∈ Subtype.val '' F.source := by
      rw [← hJsource]
      exact hx
    obtain ⟨y, hy, hyx⟩ := hx'
    have hyx' : y = (⟨x, hxTerminal hx⟩ : E.incoming.terminalRegularOpen) :=
      Subtype.ext hyx
    rwa [hyx'] at hy
  refine ⟨J, hJsrc, (hJapply ⟨p, hp⟩).trans hFp, ?_, ?_⟩
  · intro x hxJ
    rw [hJapply ⟨x, hxTerminal hxJ⟩]
    exact hcrossF _ (hxF hxJ)
  · intro x hx hxJ v w
    have hfun : (fun y : E.incoming.terminalRegularOpen => J y) =
        (F : E.incoming.terminalRegularOpen → Q.Carrier) :=
      funext fun y => hJapply y
    have hres := DifferentialGeometry.mfderiv_restrict_open (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (J := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (J : P.Carrier → Q.Carrier) E.incoming.terminalRegularOpen ⟨x, hx⟩
    rw [hfun] at hres
    have hd : mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (J : P.Carrier → Q.Carrier) x =
        mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F : E.incoming.terminalRegularOpen → Q.Carrier) ⟨x, hx⟩ :=
      hres.symm
    rw [hd, hJapply ⟨x, hx⟩]
    exact hmetric ⟨x, hx⟩ (hxF hxJ) v w

theorem nonempty_footprintData_of_crossing {E : MetricCutCapEvent P Q a s} {p : P.Carrier}
    {q : Q.Carrier} {ηout C1 C2 m : ℝ} {k : ℕ} (hη : ηout < 1 / 11) (hC1 : 1 ≤ C1)
    (hC2 : 1 ≤ C2) (hm0 : 0 < m) (hm1 : m ≤ 1 / 2) (hk : max 2 ⌈ηout⁻¹⌉₊ ≤ k)
    (hcross : E.RegularCrossing p q) (U : Opens P.Carrier) {K : Set P.Carrier}
    (hK : IsCompact K) (hUK : (U : Set P.Carrier) ⊆ K)
    (hKold : K ⊆ interior (Subtype.val '' E.old))
    (v : ℕ → ℝ) (hv : ∀ n, v n ∈ Ioo a s) (hvt : Tendsto v atTop (𝓝 s))
    (hQ : 0 < metricScalarAt E.outputMetric q)
    (hfoot : ∀ᶠ n in atTop,
      riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (E.incoming.flow.metric (v n)) p
        ((8 * C1 + 3 * ((ηout / 2)⁻¹ + 7) * Real.sqrt C2) /
          Real.sqrt (metricScalarAt (E.incoming.flow.metric (v n)) p)) ⊆ U) :
    Nonempty (E.BufferedFootprintData p q ηout C1 C2 m k) := by
  obtain ⟨J, hJsrc, hJ, -, hiso⟩ := E.exists_survivorJ hcross
  have hKJ : K ⊆ J.source := hJsrc ▸ hKold
  have hKΩ : K ⊆ E.incoming.terminalRegularOpen :=
    hKold.trans (interior_subset.trans E.image_old_subset_terminalRegularOpen)
  exact ⟨BufferedFootprintData.ofTerminal hη hC1 hC2 hm0 hm1 hk hcross J hJ U hK
    hUK hKJ hKΩ (fun x hx hxK => hiso x hx (hKJ hxK)) v hv hvt hQ hfoot⟩



end DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent

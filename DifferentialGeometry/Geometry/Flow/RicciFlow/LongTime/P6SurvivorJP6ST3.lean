import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TerminalMetricComparison
import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SurvivorChartMetric

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace MetricCutCapEvent

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ}

theorem image_old_subset_terminalRegularOpen (E : MetricCutCapEvent P Q a s) :
    Subtype.val '' E.old ⊆ (E.incoming.terminalRegularOpen : Set P.Carrier) := by
  rintro _ ⟨z, hz, rfl⟩
  exact E.oldTerminal_eq ⟨z, hz⟩ ▸ (E.oldTerminal ⟨z, hz⟩).property

theorem exists_survivorJ (E : MetricCutCapEvent P Q a s) {p : P.Carrier} {q : Q.Carrier}
    (hcross : E.RegularCrossing p q) :
    ∃ J : PartialDiffeomorph ThreeModel ThreeModel P.Carrier Q.Carrier ∞,
      J.source = interior (Subtype.val '' E.old) ∧ J p = q ∧
      (∀ x ∈ J.source, E.RegularCrossing x (J x)) ∧
      ∀ (x : P.Carrier) (hx : x ∈ E.incoming.terminalRegularOpen), x ∈ J.source →
        ∀ v w : TangentSpace ThreeModel x,
          E.outputMetric.inner (J x) (mfderiv ThreeModel ThreeModel J x v)
            (mfderiv ThreeModel ThreeModel J x w) = E.terminal.metric.inner ⟨x, hx⟩ v w := by
  have hp : p ∈ E.incoming.terminalRegularOpen := hcross.mem_terminalRegularRegion E
  obtain ⟨F, hsrc, -, hFp, -, hcrossF, hmetric⟩ :=
    RegularCrossing.exists_survivor_partialDiffeomorph E (p := ⟨p, hp⟩) hcross
  let iΩ := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph ThreeModel
    E.incoming.terminalRegularOpen ⟨⟨p, hp⟩⟩
  let J := iΩ.symm.trans F
  have hsymm (x : P.Carrier) (hx : x ∈ E.incoming.terminalRegularOpen) :
      iΩ.symm x = ⟨x, hx⟩ :=
    DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_symm_apply _ _ _ hx
  have happ (x : P.Carrier) (hx : x ∈ E.incoming.terminalRegularOpen) :
      J x = F ⟨x, hx⟩ := by
    change F (iΩ.symm x) = F ⟨x, hx⟩
    rw [hsymm x hx]
  have hmem (x : P.Carrier) : x ∈ J.source ↔
      ∃ hx : x ∈ E.incoming.terminalRegularOpen,
        (⟨x, hx⟩ : E.incoming.terminalRegularOpen) ∈ F.source := by
    change (x ∈ iΩ.target ∧ iΩ.symm x ∈ F.source) ↔ _
    rw [DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target]
    constructor
    · rintro ⟨hx, hxF⟩
      exact ⟨hx, hsymm x hx ▸ hxF⟩
    · rintro ⟨hx, hxF⟩
      exact ⟨hx, (hsymm x hx).symm ▸ hxF⟩
  have hJsrc : J.source = interior (Subtype.val '' E.old) := by
    ext x
    rw [hmem]
    constructor
    · rintro ⟨hx, hxF⟩
      rw [hsrc] at hxF
      exact hxF
    · intro hx
      refine ⟨E.image_old_subset_terminalRegularOpen (interior_subset hx), ?_⟩
      rw [hsrc]
      exact hx
  refine ⟨J, hJsrc, (happ p hp).trans hFp, ?_, ?_⟩
  · intro x hxJ
    obtain ⟨hx, hxF⟩ := (hmem x).mp hxJ
    rw [happ x hx]
    exact hcrossF _ hxF
  · intro x hx hxJ v w
    obtain ⟨hx', hxF⟩ := (hmem x).mp hxJ
    have hfun : (fun y : E.incoming.terminalRegularOpen => J y) =
        (F : E.incoming.terminalRegularOpen → Q.Carrier) :=
      funext fun y => happ y.val y.property
    have hres := DifferentialGeometry.mfderiv_restrict_open (I := ThreeModel) (J := ThreeModel)
      (J : P.Carrier → Q.Carrier) E.incoming.terminalRegularOpen ⟨x, hx⟩
    rw [hfun] at hres
    have hd : mfderiv ThreeModel ThreeModel (J : P.Carrier → Q.Carrier) x =
        mfderiv ThreeModel ThreeModel (F : E.incoming.terminalRegularOpen → Q.Carrier) ⟨x, hx⟩ :=
      hres.symm
    rw [hd, happ x hx]
    exact hmetric ⟨x, hx'⟩ hxF v w

theorem nonempty_footprintData_of_crossing {E : MetricCutCapEvent P Q a s} {p : P.Carrier}
    {q : Q.Carrier} {ηout C1 C2 m : ℝ} {k : ℕ} (hη : ηout < 1 / 11) (hC1 : 1 ≤ C1)
    (hC2 : 1 ≤ C2) (hm0 : 0 < m) (hm1 : m ≤ 1 / 2) (hk : max 2 ⌈ηout⁻¹⌉₊ ≤ k)
    (hcross : E.RegularCrossing p q) (U : Opens P.Carrier) {K : Set P.Carrier}
    (hK : IsCompact K) (hUK : (U : Set P.Carrier) ⊆ K)
    (hKold : K ⊆ interior (Subtype.val '' E.old))
    (v : ℕ → ℝ) (hv : ∀ n, v n ∈ Ioo a s) (hvt : Tendsto v atTop (𝓝 s))
    (hQ : 0 < metricScalarAt E.outputMetric q)
    (hfoot : ∀ᶠ n in atTop,
      riemannianClosedBallOf (I := I3) (E.incoming.flow.base.metric (v n)) p
        ((8 * C1 + 3 * ((ηout / 2)⁻¹ + 7) * Real.sqrt C2) /
          Real.sqrt (metricScalarAt (E.incoming.flow.base.metric (v n)) p)) ⊆ U) :
    Nonempty (E.BufferedFootprintData p q ηout C1 C2 m k) := by
  obtain ⟨J, hJsrc, hJ, -, hiso⟩ := E.exists_survivorJ hcross
  have hKJ : K ⊆ J.source := hJsrc ▸ hKold
  have hKΩ : K ⊆ E.incoming.terminalRegularOpen :=
    hKold.trans (interior_subset.trans E.image_old_subset_terminalRegularOpen)
  exact ⟨BufferedFootprintData.ofTerminal hη hC1 hC2 hm0 hm1 hk hcross J hJ U hK
    hUK hKJ hKΩ (fun x hx hxK => hiso x hx (hKJ hxK)) v hv hvt hQ hfoot⟩

end MetricCutCapEvent

end DifferentialGeometry.RicciFlow.Surgery.Topology

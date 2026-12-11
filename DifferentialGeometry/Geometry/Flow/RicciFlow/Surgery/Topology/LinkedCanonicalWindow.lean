module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapWindows
public import DifferentialGeometry.Geometry.Metric.EmbeddingComposition
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness.Defs
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

open DifferentialGeometry.Geometry.Neck.StandardCap

set_option autoImplicit false
noncomputable section

open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.RicciFlow.Surgery.StandardCap
open scoped Manifold ContDiff Topology ENNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry.Neck.normalizedDatum

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {δ : ℝ}

theorem eq_lowerOrder_of_map_eq {x₀ : M} {j k : ℕ} (d : normalizedDatum g x₀ δ j)
    (dH : normalizedDatum g x₀ δ k) (hjk : j ≤ k) (hmap : d.map = dH.map)
    (hside : d.retainedSide = dH.retainedSide) : d = dH.lowerOrder hjk := by
  cases d
  cases dH
  cases hmap
  cases hside
  rfl

theorem offsetPoint_congr {x₀ x₀' : M} {j k : ℕ} (d : normalizedDatum g x₀ δ j)
    (d' : normalizedDatum g x₀' δ k) (hmap : d.map = d'.map) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    d.offsetPoint hσ = d'.offsetPoint hσ := by
  unfold offsetPoint
  rw [hmap]

theorem recenteringMap_congr {x₀ x₀' : M} {j k : ℕ} (d : normalizedDatum g x₀ δ j)
    (d' : normalizedDatum g x₀' δ k) (hmap : d.map = d'.map) {ε σ : ℝ} (hσ : σ ^ 2 = 1)
    (hfit : ε⁻¹ + 1 ≤ δ⁻¹) :
    d.recenteringMap hσ hfit = d'.recenteringMap hσ hfit := by
  unfold recenteringMap
  rw [hmap]

end DifferentialGeometry.Geometry.Neck.normalizedDatum

namespace DifferentialGeometry.RicciFlow.Surgery.StandardCap.CanonicalStaticInsertionWitness

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {δ : ℝ}

theorem exists_raiseOrder {x₀ : M} {j k : ℕ} (dH : normalizedDatum g x₀ δ k) (hjk : j ≤ k)
    {A : ℝ} {hA : 0 < A} {D : ℝ} (hD : 0 < D) {m : ℕ} {ε : ℝ}
    (w : CanonicalStaticInsertionWitness (dH.lowerOrder hjk) A hA D m ε) :
    ∃ w' : CanonicalStaticInsertionWitness dH A hA D m ε, w'.windowMetric = w.windowMetric := by
  have htip : collapseTip A ∈ Ioo (-δ⁻¹) (-2 * A - transitionEnd) :=
    w.properties.profileTip_eq ▸ w.properties.profileTip_location
  have hclose := w.properties.window_close
  rw [w.properties.outMetric_eq] at hclose
  let w' := canonicalStaticInsertionWitness dH A hA D hD m ε w.properties.cut_fit
    w.properties.window_fit htip (by
      convert hclose using 3
      unfold modelWindowPullback
      congr 1
      exact w.properties.windowMap_eq.symm)
  refine ⟨w', ?_⟩
  unfold windowMetric
  congr 1
  · rw [w'.properties.outMetric_eq, w.properties.outMetric_eq]
    rfl
  · rw [w'.properties.windowMap_eq, w.properties.windowMap_eq]

theorem exists_transfer {x₀ x₀' : M} {j k : ℕ} (d : normalizedDatum g x₀ δ j)
    (d' : normalizedDatum g x₀' δ k) (hx : x₀ = x₀') (hjk : j ≤ k) (hmap : d.map = d'.map)
    (hside : d.retainedSide = d'.retainedSide) {A : ℝ} {hA : 0 < A} {D : ℝ} (hD : 0 < D)
    {m : ℕ} {ε : ℝ} (w : CanonicalStaticInsertionWitness d A hA D m ε) :
    ∃ w' : CanonicalStaticInsertionWitness d' A hA D m ε, w'.windowMetric = w.windowMetric := by
  subst hx
  have he := normalizedDatum.eq_lowerOrder_of_map_eq d d' hjk hmap hside
  subst he
  exact exists_raiseOrder d' hjk hD w

end DifferentialGeometry.RicciFlow.Surgery.StandardCap.CanonicalStaticInsertionWitness

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M}

theorem exists_linked_upgrade {x : M} {δ c : ℝ} {j₀ k K : ℕ}
    (d₀ : normalizedDatum g x δ j₀) (dH : normalizedDatum g x δ K) (hH : dH.map = d₀.map)
    {σ : ℝ} (hσ : σ ^ 2 = 1) (hfit : (c * δ)⁻¹ + 1 ≤ δ⁻¹)
    (dCap : normalizedDatum g (d₀.offsetPoint hσ) (c * δ) k)
    (hcap : dCap.map = d₀.recenteringMap hσ hfit) (hside : dCap.retainedSide = true) (hkK : k ≤ K)
    (dR : normalizedDatum g (dH.offsetPoint hσ) (c * δ) K)
    (hR : dR.map = dH.recenteringMap hσ hfit) (hRside : dR.retainedSide = true)
    {A : ℝ} {hA : 0 < A} {D : ℝ} (hD : 0 < D) {m : ℕ} {ε : ℝ}
    (w : CanonicalStaticInsertionWitness dCap A hA D m ε) :
    ∃ (dU : normalizedDatum g (d₀.offsetPoint hσ) (c * δ) K)
      (wU : CanonicalStaticInsertionWitness dU A hA D m ε), wU.windowMetric = w.windowMetric := by
  have hx : dH.offsetPoint hσ = d₀.offsetPoint hσ :=
    normalizedDatum.offsetPoint_congr dH d₀ hH hσ
  have hmap : dCap.map = dR.map := by
    rw [hcap, hR, normalizedDatum.recenteringMap_congr dH d₀ hH hσ hfit]
  obtain ⟨wU, hwU⟩ := CanonicalStaticInsertionWitness.exists_transfer dCap dR hx.symm hkK
    hmap (hside.trans hRside.symm) hD w
  clear hmap hR hRside
  revert dR
  rw [hx]
  intro dR wU hwU
  exact ⟨dR, wU, hwU⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

theorem two_floor_inv_mul_le {c δ : ℝ} {K : ℕ} (hc : 1 ≤ c) (hδ : 0 < δ)
    (hK : 2 * ⌊δ⁻¹⌋₊ + 4 ≤ K) : 2 * ⌊(c * δ)⁻¹⌋₊ ≤ K := by
  have hle : (c * δ)⁻¹ ≤ δ⁻¹ :=
    inv_anti₀ hδ (le_mul_of_one_le_left hδ.le hc)
  have hf := Nat.floor_mono hle
  omega

namespace MetricCutCapEvent.PresentedStaticCap

universe u

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
  {fixed : StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}

def _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.hasLinkedCanonicalWindow (S : E.PresentedStaticCap fixed D m ε b) : Prop :=
  ∃ (x₀ : E.incoming.terminalRegularOpen) (δ' : ℝ) (k : ℕ)
    (d : normalizedDatum E.terminal.metric x₀ δ' k)
    (w : StandardCap.CanonicalStaticInsertionWitness d fixed.collarLength fixed.collar_pos D m ε),
    metricScalarAt E.terminal.metric x₀ = S.neck.scale ∧
    (∀ x (v z : TangentSpace Background.ThreeModel x), w.windowMetric.inner x v z =
      S.neck.scale * E.outputMetric.inner (S.window x)
        (mfderiv Background.ThreeModel Background.ThreeModel S.window x v)
        (mfderiv Background.ThreeModel Background.ThreeModel S.window x z)) ∧
    (∀ z : ThreeBall, ∃ x : StaticCap.standardCapWindow D,
      ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd ∧
      S.window x = S.inclusion (S.witness.cap z)) ∧
    δ' ≤ S.delta ∧ 2 * ⌊δ'⁻¹⌋₊ ≤ k

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.hasLinkedCanonicalWindow.hasCanonicalWindow {S : E.PresentedStaticCap fixed D m ε b}
    (h : S.hasLinkedCanonicalWindow) : S.hasCanonicalWindow := by
  obtain ⟨x₀, δ', k, d, w, h1, h2, h3, -, -⟩ := h
  exact ⟨x₀, δ', k, d, w, h1, h2, h3⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.hasLinkedCanonicalWindow_of_terminal_window (S : E.PresentedStaticCap fixed D m ε b)
    (G : P.IncomingSlab a s) (L : G.TerminalLimitMetric)
    (hG : E.incoming = G) (hL : HEq E.terminal L)
    {x₀ : G.terminalRegularOpen} {δ : ℝ} {k : ℕ}
    (d : normalizedDatum L.metric x₀ δ k)
    (w : CanonicalStaticInsertionWitness d fixed.collarLength fixed.collar_pos D m ε)
    (hscale : S.neck.scale = metricScalarAt L.metric x₀)
    (hmetric : ∀ x v z, w.windowMetric.inner x v z = S.neck.scale *
      E.outputMetric.inner (S.window x) (mfderiv Background.ThreeModel Background.ThreeModel S.window x v)
        (mfderiv Background.ThreeModel Background.ThreeModel S.window x z))
    (hmark : ∀ z : ThreeBall, ∃ x : StaticCap.standardCapWindow D, ‖x.val‖ ≤ transitionEnd ∧
      S.window x = S.inclusion (S.witness.cap z))
    (hδS : δ ≤ S.delta) (hk : 2 * ⌊δ⁻¹⌋₊ ≤ k) : S.hasLinkedCanonicalWindow := by
  cases hG
  cases eq_of_heq hL
  exact ⟨x₀, δ, k, d, w, hscale.symm, hmetric, hmark, hδS, hk⟩

end MetricCutCapEvent.PresentedStaticCap

section

universe u

attribute [local instance] threeBallChartedSpace threeBall_isManifold

private theorem s10_window_inner_of_map_metric_eq
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold Background.ThreeModel ∞ M]
    (g h : SmoothRiemannianMetric Background.ThreeModel M) (hmetric : g = h)
    {D q r : ℝ} (hq : q = r)
    (gW gW' : SmoothRiemannianMetric Background.ThreeModel (StaticCap.standardCapWindow D)) (hW : gW = gW')
    (J K : StaticCap.standardCapWindow D → M) (hJ : J = K)
    (hinner : ∀ x v z, gW'.inner x v z = r * h.inner (K x)
      (mfderiv Background.ThreeModel Background.ThreeModel K x v) (mfderiv Background.ThreeModel Background.ThreeModel K x z)) :
    ∀ x v z, gW.inner x v z = q * g.inner (J x)
      (mfderiv Background.ThreeModel Background.ThreeModel J x v) (mfderiv Background.ThreeModel Background.ThreeModel J x z) := by
  cases hmetric
  cases hq
  cases hW
  cases hJ
  exact hinner

private theorem hasLinkedCanonicalWindow_of_terminal_window_metric_congr_C12X
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
    {fixed : StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
    (S : E.PresentedStaticCap fixed D m ε b)
    (G : P.IncomingSlab a s) (L : G.TerminalLimitMetric)
    (hG : E.incoming = G) (hL : HEq E.terminal L)
    {x₀ : G.terminalRegularOpen} {δ : ℝ} {k : ℕ}
    (d : normalizedDatum L.metric x₀ δ k)
    (w : CanonicalStaticInsertionWitness d fixed.collarLength fixed.collar_pos D m ε)
    (gRet : SmoothRiemannianMetric Background.ThreeModel Q.Carrier)
    (gWindow : SmoothRiemannianMetric Background.ThreeModel (StaticCap.standardCapWindow D))
    (J : StaticCap.standardCapWindow D → Q.Carrier)
    (hOutput : E.outputMetric = gRet) (hWindow : w.windowMetric = gWindow)
    (hScale : S.neck.scale = metricScalarAt L.metric x₀)
    (hMap : (S.window : StaticCap.standardCapWindow D → Q.Carrier) = J)
    (hInner : ∀ x v z, gWindow.inner x v z = metricScalarAt L.metric x₀ *
      gRet.inner (J x) (mfderiv Background.ThreeModel Background.ThreeModel J x v)
        (mfderiv Background.ThreeModel Background.ThreeModel J x z))
    (hMark : ∀ z : ThreeBall, ∃ x : StaticCap.standardCapWindow D, ‖x.val‖ ≤ transitionEnd ∧
      S.window x = S.inclusion (S.witness.cap z))
    (hδS : δ ≤ S.delta) (hk : 2 * ⌊δ⁻¹⌋₊ ≤ k) : S.hasLinkedCanonicalWindow := by
  have hmetric := s10_window_inner_of_map_metric_eq E.outputMetric gRet hOutput hScale
    w.windowMetric gWindow hWindow S.window J hMap hInner
  exact EventData.MetricCutCapEvent.PresentedStaticCap.hasLinkedCanonicalWindow_of_terminal_window
    S G L hG hL d w hScale hmetric hMark hδS hk

open DifferentialGeometry.Geometry.Metric in
private theorem hasLinkedCanonicalWindow_of_terminal_witness_isometry_C12X
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
    {fixed : StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
    (S : E.PresentedStaticCap fixed D m ε b)
    (G : P.IncomingSlab a s) (L : G.TerminalLimitMetric)
    (hG : E.incoming = G) (hL : HEq E.terminal L)
    {x₀ : G.terminalRegularOpen} {δ : ℝ} {j k : ℕ}
    (d : normalizedDatum L.metric x₀ δ j) (dU : normalizedDatum L.metric x₀ δ k)
    (w : CanonicalStaticInsertionWitness d fixed.collarLength fixed.collar_pos D m ε)
    (wU : CanonicalStaticInsertionWitness dU fixed.collarLength fixed.collar_pos D m ε) :
    letI : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (InsertionQuotient (inv_pos.mpr d.precision_pos)) :=
      DifferentialGeometry.Topology.Manifold.Attachment.radialCapAttachmentChartedSpace
        transitionEnd_pos (inv_pos.mpr d.precision_pos)
    letI : IsManifold Background.ThreeModel ∞ (InsertionQuotient (inv_pos.mpr d.precision_pos)) :=
      DifferentialGeometry.Topology.Manifold.Attachment.radialCapAttachment_isManifold
        transitionEnd_pos (inv_pos.mpr d.precision_pos)
    ∀ (gRet : SmoothRiemannianMetric Background.ThreeModel Q.Carrier)
      (F : InsertionQuotient (inv_pos.mpr d.precision_pos) → Q.Carrier),
      IsLocalDiffeomorph Background.ThreeModel Background.ThreeModel ∞ F →
      (∀ x v z, gRet.inner (F x)
        (mfderiv Background.ThreeModel Background.ThreeModel F x v) (mfderiv Background.ThreeModel Background.ThreeModel F x z) =
          w.data.outMetric.inner x v z) →
      E.outputMetric = gRet → wU.windowMetric = w.windowMetric →
      S.neck.scale = metricScalarAt L.metric x₀ →
      (∀ x, S.window x = F (w.window x)) →
      (∀ z : ThreeBall, ∃ x : StaticCap.standardCapWindow D, ‖x.val‖ ≤ transitionEnd ∧
        S.window x = S.inclusion (S.witness.cap z)) →
      δ ≤ S.delta → 2 * ⌊δ⁻¹⌋₊ ≤ k → S.hasLinkedCanonicalWindow := by
  let : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (InsertionQuotient (inv_pos.mpr d.precision_pos)) :=
    DifferentialGeometry.Topology.Manifold.Attachment.radialCapAttachmentChartedSpace
      transitionEnd_pos (inv_pos.mpr d.precision_pos)
  let : IsManifold Background.ThreeModel ∞ (InsertionQuotient (inv_pos.mpr d.precision_pos)) :=
    DifferentialGeometry.Topology.Manifold.Attachment.radialCapAttachment_isManifold
      transitionEnd_pos (inv_pos.mpr d.precision_pos)
  intro gRet F hF hIso hOutput hWindow hScale hMap hMark hδS hk
  have hInner : ∀ x v z, w.windowMetric.inner x v z = metricScalarAt L.metric x₀ *
      gRet.inner ((F ∘ w.window) x) (mfderiv Background.ThreeModel Background.ThreeModel (F ∘ w.window) x v)
        (mfderiv Background.ThreeModel Background.ThreeModel (F ∘ w.window) x z) := by
    intro x v z
    exact (w.window_inner x v z).trans
      (congrArg (fun r => metricScalarAt L.metric x₀ * r)
        (metric_inner_comp_of_isometry w.data.outMetric gRet F hF.contMDiff hIso
          w.window w.window_smooth.contMDiff x v z).symm)
  exact hasLinkedCanonicalWindow_of_terminal_window_metric_congr_C12X
    S G L hG hL dU wU gRet w.windowMetric (F ∘ w.window) hOutput hWindow hScale
    (funext hMap) hInner hMark hδS hk

theorem hasLinkedCanonicalWindow_of_finite_metric
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold Background.ThreeModel ∞ M] [T2Space M] [CompactSpace M]
    (orientation : SmoothOrientation Background.ThreeModel M)
    {ι : Type} [Finite ι] {precision : ι → ℝ}
    (hδ : ∀ j, 0 < precision j)
    (f : ∀ j : ι, bufferedCylinder (precision j) → M)
    (hf : ∀ j, _root_.Topology.IsOpenEmbedding (f j))
    (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
    (hs : ∀ j, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) Background.ThreeModel ∞ (f j))
    (R : Set (ConnectedComponents (cutCore f)))
    {t₀ t₁ : ℝ} {fixed : StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ} :
    letI : LocallyPathConnectedSpace M :=
      originalModel_locallyPathConnected Background.ThreeModel finrank_threeSpace_eq_three
    let Q := FiniteCapQuotient transitionEnd_pos hδ f
      (fun j => (hf j).injective) hdisj
    let Ret := finiteCapRetained transitionEnd_pos hδ f hf hdisj R
    let Bidx := {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
    letI : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q :=
      finiteCapChartedSpace Background.ThreeModel finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj
    letI : IsManifold Background.ThreeModel ∞ Q :=
      finiteCapQuotient_isManifold finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj hs
    letI : T2Space Q := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
    letI : CompactSpace Q := finiteCapQuotient_compactSpace transitionEnd_pos hδ f hf hdisj
    letI : CompactSpace Ret :=
      (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).1
    ∀ (oRet : SmoothOrientation Background.ThreeModel Ret)
      (G : (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation M orientation).IncomingSlab t₀ t₁)
      (L : G.TerminalLimitMetric)
      (E : EventData.MetricCutCapEvent (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation M orientation)
        (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Ret oRet) t₀ t₁),
      E.incoming = G → HEq E.terminal L →
      ∀ (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R)
          {x : M | x ∈ G.terminalRegularRegion})
        (c : ℝ) (hc : 4 ≤ c) (x₀ : ι → G.terminalRegularOpen) (order : ι → ℕ)
        (d₀ : ∀ i, normalizedDatum L.metric (x₀ i) (precision i) (order i))
        (hOriginal : ∀ i, f i = neckAmbientMap G.terminalRegularOpen (d₀ i))
        (k' : Bidx → ℕ)
        (hrec : ∀ b : Bidx, (c * precision b.val.1)⁻¹ + 1 ≤ (precision b.val.1)⁻¹)
        (d : ∀ b : Bidx, normalizedDatum L.metric
          ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) (c * precision b.val.1) (k' b))
        (hmap : ∀ b : Bidx, (d b).map =
          (d₀ b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b))
        (hside : ∀ b : Bidx, (d b).retainedSide = true)
        (w : ∀ b : Bidx,
          CanonicalStaticInsertionWitness (d b) fixed.collarLength fixed.collar_pos D m ε)
        (K : Bidx → ℕ)
        (dU : ∀ b : Bidx, normalizedDatum L.metric
          ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) (c * precision b.val.1) (K b))
        (wU : ∀ b : Bidx,
          CanonicalStaticInsertionWitness (dU b) fixed.collarLength fixed.collar_pos D m ε),
        (∀ b, (wU b).windowMetric = (w b).windowMetric) →
        (∀ b, 2 * ⌊(c * precision b.val.1)⁻¹⌋₊ ≤ K b) →
        E.outputMetric = finiteFullPreparedMetric Background.ThreeModel hδ f hf hdisj hs
          G.terminalRegularOpen L.metric R hRet c hc x₀ order d₀
          hOriginal hrec d hmap hside w →
        ∀ (e : E.RetainedBoundaryIndex ≃ Bidx)
          (S : ∀ b : E.RetainedBoundaryIndex, E.PresentedStaticCap fixed D m ε b),
          (∀ b, c * precision (e b).val.1 ≤ (S b).delta) →
          (∀ b, (S b).neck.scale = metricScalarAt L.metric
            ((d₀ (e b).val.1).offsetPoint (cuttingSign_sq (e b).val.2))) →
          (∀ b z, (S b).window z =
            finiteFullWitnessMap Background.ThreeModel finrank_threeSpace_eq_three transitionEnd_pos
              hδ f hf hdisj hs R c hc (e b) ((w (e b)).window z)) →
          (∀ b (z : ThreeBall), ∃ u : StaticCap.standardCapWindow D, ‖u.val‖ ≤ transitionEnd ∧
            (S b).window u = (S b).inclusion ((S b).witness.cap z)) →
          ∀ b, (S b).hasLinkedCanonicalWindow := by
  intros Q Ret Bidx oRet G L E hG hL hRet c hc x₀ order d₀ hOriginal k' hrec d hmap hside w K dU wU hwU hK
    hOutput e S hSδ hscale hwindow hcap b
  exact hasLinkedCanonicalWindow_of_terminal_witness_isometry_C12X
    (S b) G L hG hL (d (e b)) (dU (e b)) (w (e b)) (wU (e b))
    (finiteFullPreparedMetric Background.ThreeModel hδ f hf hdisj hs
      G.terminalRegularOpen L.metric R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w)
    (finiteFullWitnessMap Background.ThreeModel finrank_threeSpace_eq_three transitionEnd_pos
      hδ f hf hdisj hs R c hc (e b))
    (isLocalDiffeomorph_finiteFullWitnessMap Background.ThreeModel finrank_threeSpace_eq_three transitionEnd_pos
      hδ f hf hdisj hs R c hc (e b))
    (finiteFullPreparedMetric_witness_inner Background.ThreeModel hδ f hf hdisj hs
      G.terminalRegularOpen L.metric R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w (e b))
    hOutput (hwU (e b)) (hscale b) (hwindow b) (hcap b) (hSδ b) (hK (e b))

theorem hasLinkedCanonicalWindow_of_finite_metric_stage
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
    {ι : Type} [Finite ι] {precision : ι → ℝ}
    (hδ : ∀ j, 0 < precision j)
    (f : ∀ j : ι, bufferedCylinder (precision j) → P.Carrier)
    (hf : ∀ j, _root_.Topology.IsOpenEmbedding (f j))
    (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
    (hs : ∀ j, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) Background.ThreeModel ∞ (f j))
    (R : Set (ConnectedComponents (cutCore f)))
    {t₀ t₁ : ℝ} {fixed : StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ} :
    letI : LocallyPathConnectedSpace P.Carrier :=
      originalModel_locallyPathConnected Background.ThreeModel finrank_threeSpace_eq_three
    let Q := FiniteCapQuotient transitionEnd_pos hδ f
      (fun j => (hf j).injective) hdisj
    let Ret := finiteCapRetained transitionEnd_pos hδ f hf hdisj R
    let Bidx := {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
    letI : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q :=
      finiteCapChartedSpace Background.ThreeModel finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj
    letI : IsManifold Background.ThreeModel ∞ Q :=
      finiteCapQuotient_isManifold finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj hs
    letI : T2Space Q := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
    letI : CompactSpace Q := finiteCapQuotient_compactSpace transitionEnd_pos hδ f hf hdisj
    letI : CompactSpace Ret :=
      (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).1
    ∀ (oRet : SmoothOrientation Background.ThreeModel Ret)
      (G : P.IncomingSlab t₀ t₁)
      (L : G.TerminalLimitMetric)
      (E : EventData.MetricCutCapEvent P
        (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Ret oRet) t₀ t₁),
      E.incoming = G → HEq E.terminal L →
      ∀ (hRet : MapsTo (Subtype.val : cutCore f → P.Carrier) (retainedCore f R)
          {x : P.Carrier | x ∈ G.terminalRegularRegion})
        (c : ℝ) (hc : 4 ≤ c) (x₀ : ι → G.terminalRegularOpen) (order : ι → ℕ)
        (d₀ : ∀ i, normalizedDatum L.metric (x₀ i) (precision i) (order i))
        (hOriginal : ∀ i, f i = neckAmbientMap G.terminalRegularOpen (d₀ i))
        (k' : Bidx → ℕ)
        (hrec : ∀ b : Bidx, (c * precision b.val.1)⁻¹ + 1 ≤ (precision b.val.1)⁻¹)
        (d : ∀ b : Bidx, normalizedDatum L.metric
          ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) (c * precision b.val.1) (k' b))
        (hmap : ∀ b : Bidx, (d b).map =
          (d₀ b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b))
        (hside : ∀ b : Bidx, (d b).retainedSide = true)
        (w : ∀ b : Bidx,
          CanonicalStaticInsertionWitness (d b) fixed.collarLength fixed.collar_pos D m ε)
        (K : Bidx → ℕ)
        (dU : ∀ b : Bidx, normalizedDatum L.metric
          ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) (c * precision b.val.1) (K b))
        (wU : ∀ b : Bidx,
          CanonicalStaticInsertionWitness (dU b) fixed.collarLength fixed.collar_pos D m ε),
        (∀ b, (wU b).windowMetric = (w b).windowMetric) →
        (∀ b, 2 * ⌊(c * precision b.val.1)⁻¹⌋₊ ≤ K b) →
        E.outputMetric = finiteFullPreparedMetric Background.ThreeModel hδ f hf hdisj hs
          G.terminalRegularOpen L.metric R hRet c hc x₀ order d₀
          hOriginal hrec d hmap hside w →
        ∀ (e : E.RetainedBoundaryIndex ≃ Bidx)
          (S : ∀ b : E.RetainedBoundaryIndex, E.PresentedStaticCap fixed D m ε b),
          (∀ b, c * precision (e b).val.1 ≤ (S b).delta) →
          (∀ b, (S b).neck.scale = metricScalarAt L.metric
            ((d₀ (e b).val.1).offsetPoint (cuttingSign_sq (e b).val.2))) →
          (∀ b z, (S b).window z =
            finiteFullWitnessMap Background.ThreeModel finrank_threeSpace_eq_three transitionEnd_pos
              hδ f hf hdisj hs R c hc (e b) ((w (e b)).window z)) →
          (∀ b (z : ThreeBall), ∃ u : StaticCap.standardCapWindow D, ‖u.val‖ ≤ transitionEnd ∧
            (S b).window u = (S b).inclusion ((S b).witness.cap z)) →
          ∀ b, (S b).hasLinkedCanonicalWindow := by
  revert f
  rw [← P.ofSmoothOrientation_smoothOrientation]
  intro f hf hdisj hs R
  exact hasLinkedCanonicalWindow_of_finite_metric P.smoothOrientation hδ f hf hdisj hs R

end

end DifferentialGeometry.RicciFlow.Surgery.Topology

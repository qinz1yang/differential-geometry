module

public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import Batteries.Tactic.OpenPrivate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.HornCutoffRecord
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.FinitePresentedStaticCapRadialCoordinates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.LinkedCanonicalWindow
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.HornCutoffRecord
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

open DifferentialGeometry.Topology.Manifold.Background

@[expose] public section

open DifferentialGeometry.RicciFlow.Surgery.Contract (PreparedCutoffEventGeometry orientedRotatedNeck exists_original_backward_transfer exists_geometricCutoffRecord_of_preparedEventGeometry)
open DifferentialGeometry.RicciFlow.Surgery.Contract.PreparedCutoffEventGeometry (toRetained neck static old_eq_retained tube_eq)

noncomputable section

open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.RicciFlow.Surgery.StandardCap
open scoped Manifold ContDiff Topology ENNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Contract
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

section
universe u

private theorem PreparedCutoffEventGeometry.exists_of_retainedCoreEvent_heq_with_radial_coordinates
    {P Q P' Q' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s a' s' : ℝ}
    {E : EventData.MetricCutCapEvent P Q a s} {p : Surgery.Topology.CutoffParameters} {δ r : ℝ} {k : ℕ}
    (F : PreparedCutoffEventGeometry E p δ r k)
    (E' : Surgery.Topology.RetainedCoreEvent P' Q' a' s')
    (hP : P' = P) (hQ : Q' = Q) (ha : a' = a) (hs : s' = s)
    (hE : HEq E' (E.toRetainedCoreEvent (PreparedCutoffEventGeometry.old_eq_retained F))) :
    ∃ F' : PreparedCutoffEventGeometry E'.toMetricCutCapEvent p δ r k,
      ∃ e : E'.transition.trace.tubes.Index ≃ E.transition.trace.tubes.Index,
        (∀ j, HEq ((PreparedCutoffEventGeometry.neck F') j) ((PreparedCutoffEventGeometry.neck F) (e j))) ∧
        ∃ eB : E'.toMetricCutCapEvent.RetainedBoundaryIndex ≃ E.RetainedBoundaryIndex,
          (∀ b, HEq b.val (eB b).val) ∧
          (∀ b, HEq ((PreparedCutoffEventGeometry.static F') b).neck ((PreparedCutoffEventGeometry.static F) (eB b)).neck) ∧
          (∀ b, ((PreparedCutoffEventGeometry.static F') b).neck.scale = ((PreparedCutoffEventGeometry.static F) (eB b)).neck.scale) ∧
          (∀ b, HEq ((PreparedCutoffEventGeometry.static F') b).witness ((PreparedCutoffEventGeometry.static F) (eB b)).witness) ∧
          (∀ b, HEq ((PreparedCutoffEventGeometry.static F') b).inclusion ((PreparedCutoffEventGeometry.static F) (eB b)).inclusion) ∧
          (∀ b z, HEq (((PreparedCutoffEventGeometry.static F') b).inclusion (((PreparedCutoffEventGeometry.static F') b).witness.window z))
            (((PreparedCutoffEventGeometry.static F) (eB b)).inclusion (((PreparedCutoffEventGeometry.static F) (eB b)).witness.window z))) ∧
          (∀ b z, HEq (((PreparedCutoffEventGeometry.static F') b).inclusion (((PreparedCutoffEventGeometry.static F') b).witness.cap z))
            (((PreparedCutoffEventGeometry.static F) (eB b)).inclusion (((PreparedCutoffEventGeometry.static F) (eB b)).witness.cap z))) ∧
          (((∀ b, ((PreparedCutoffEventGeometry.static F) b).hasCanonicalWindow) →
            ∀ b, ((PreparedCutoffEventGeometry.static F') b).hasCanonicalWindow) ∧
            ((∀ b, ((PreparedCutoffEventGeometry.static F) b).hasLinkedCanonicalWindow) →
            ∀ b, ((PreparedCutoffEventGeometry.static F') b).hasLinkedCanonicalWindow)) ∧
          ((∀ b, ((PreparedCutoffEventGeometry.static F) b).witness.HasRadialCoordinates) →
            ∀ b, ((PreparedCutoffEventGeometry.static F') b).witness.HasRadialCoordinates) := by
  cases hP
  cases hQ
  cases ha
  cases hs
  cases eq_of_heq hE
  exact ⟨(PreparedCutoffEventGeometry.toRetained F), Equiv.refl _, (fun _ => HEq.rfl), Equiv.refl _,
    (fun _ => HEq.rfl), (fun _ => HEq.rfl), (fun _ => rfl), (fun _ => HEq.rfl),
    (fun _ => HEq.rfl), (fun _ _ => HEq.rfl), (fun _ _ => HEq.rfl),
    ⟨fun h => h, fun h => h⟩, fun h => h⟩

end

section

universe u

attribute [local instance] threeBallChartedSpace threeBall_isManifold

open DifferentialGeometry.RicciFlow.Surgery.Topology (terminal_data_transport)

universe v

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
def finitePresentedStaticCapsOfStageWithRadialCoordinates
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
    {ι : Type} [Fintype ι] {precision : ι → ℝ}
    (hδ : ∀ j, 0 < precision j) (hδ1 : ∀ j, precision j < 1)
    (f : ∀ j : ι, bufferedCylinder (precision j) → P.Carrier)
    (hf : ∀ j, _root_.Topology.IsOpenEmbedding (f j))
    (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
    (hs : ∀ j, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ThreeModel ∞ (f j))
    (R : Set (ConnectedComponents (cutCore f)))
    (hnontrivial : Nonempty ι ∨ Nonempty (retainedCore f Rᶜ))
    {t₀ t₁ : ℝ} {fixed : StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ} (hD : 0 < D) :
    letI : LocallyPathConnectedSpace P.Carrier :=
      originalModel_locallyPathConnected ThreeModel finrank_threeSpace_eq_three
    let Q := FiniteCapQuotient transitionEnd_pos hδ f
      (fun j => (hf j).injective) hdisj
    let Ret := finiteCapRetained transitionEnd_pos hδ f hf hdisj R
    let Disc := finiteCapDiscarded transitionEnd_pos hδ f hf hdisj R
    let Bidx := {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
    letI : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q :=
      finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj
    letI : IsManifold ThreeModel ∞ Q :=
      finiteCapQuotient_isManifold finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj hs
    letI : T2Space Q := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
    letI : CompactSpace Q := finiteCapQuotient_compactSpace transitionEnd_pos hδ f hf hdisj
    letI : CompactSpace Ret :=
      (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).1
    letI : CompactSpace Disc :=
      (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).2
    ∀ (oQ : SmoothOrientation ThreeModel Q) (oRet : SmoothOrientation ThreeModel Ret)
      (oDisc : SmoothOrientation ThreeModel Disc)
      (G : P.IncomingSlab t₀ t₁)
      (L : G.TerminalLimitMetric)
      (E : EventData.MetricCutCapEvent P
        (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Ret oRet) t₀ t₁)
      (A : (ι × Bool) → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
      (B : (ι × Bool) → ThreeBall ≃ₜ ThreeBall)
      (a : (ι × Bool) → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)
      (hboundary : ∀ b y, B b (sphereToThreeBall y) = sphereToThreeBall (a b y)),
      (∀ b x, (B b x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = A b x) →
      E.discarded = DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Disc oDisc →
      E.capped = DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Q oQ →
      HEq E.transition.trace
        ((DifferentialGeometry.Topology.ThreeManifold.CutCapTopology.ofBufferedFiniteCaps transitionEnd_pos hδ hδ1 f hf hdisj R hnontrivial).reparametrizeCaps B (fun b => (a b).toHomeomorph) hboundary) →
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
          CanonicalStaticInsertionWitness (d b) fixed.collarLength fixed.collar_pos D m ε),
        E.outputMetric = finiteFullPreparedMetric ThreeModel hδ f hf hdisj hs
          G.terminalRegularOpen L.metric R hRet c hc x₀ order d₀
          hOriginal hrec d hmap hside w →
        Σ e : E.RetainedBoundaryIndex ≃ Bidx,
          {S : ∀ b : E.RetainedBoundaryIndex, E.PresentedStaticCap fixed D m ε b //
            (∀ b, HEq b.val (e b).val) ∧
            ∀ b, (S b).delta = c * precision (e b).val.1 ∧
              (S b).order = k' (e b) ∧
              HEq (S b).neck (d (e b)).oriented.toNormalizedNeck ∧
              (S b).witness.HasRadialCoordinates ∧
              ∀ u : StaticCap.standardCapWindow D,
                (S b).inclusion ((S b).witness.window u) =
                  finiteFullWitnessMap ThreeModel (by simp) transitionEnd_pos
                    hδ f hf hdisj hs R c hc (e b) ((w (e b)).window u)} := by
  revert f
  rw [← P.ofSmoothOrientation_smoothOrientation]
  intro f hf hdisj hs R hnontrivial
  dsimp only
  intro oQ oRet oDisc G L E A B a hboundary hB hDisc hCap htrace hG hL
    hRet c hc x₀ order d₀ hOriginal k' hrec d hmap hside w hOutput
  let caps : Σ e : E.RetainedBoundaryIndex ≃ {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R},
      {S : ∀ b : E.RetainedBoundaryIndex, E.PresentedStaticCap fixed D m ε b //
        (∀ b, HEq b.val (e b).val) ∧
        ∀ b, (S b).delta = c * precision (e b).val.1 ∧
          (S b).order = k' (e b) ∧
          HEq (S b).neck (d (e b)).oriented.toNormalizedNeck ∧
          ∀ u : StaticCap.standardCapWindow D,
            (S b).inclusion ((S b).witness.window u) =
              finiteFullWitnessMap ThreeModel (by simp) transitionEnd_pos
                hδ f hf hdisj hs R c hc (e b) ((w (e b)).window u)} :=
    Surgery.Topology.finitePresentedStaticCapsOfTerminalWithRadialCoordinates
      hδ hδ1 f hf hdisj hs R P.smoothOrientation hnontrivial hD
      oQ oRet oDisc G L E A B a hboundary hB hDisc hCap htrace hG hL
      hRet c hc x₀ order d₀ hOriginal k' hrec d hmap hside w hOutput
  have hcoordinates : ∀ b, (caps.2.1 b).witness.HasRadialCoordinates :=
    Surgery.Topology.finitePresentedStaticCapsOfTerminal_hasRadialCoordinates
      hδ hδ1 f hf hdisj hs R P.smoothOrientation hnontrivial hD
      oQ oRet oDisc G L E A B a hboundary hB hDisc hCap htrace hG hL
      hRet c hc x₀ order d₀ hOriginal k' hrec d hmap hside w hOutput
  exact ⟨caps.1, ⟨caps.2.1, caps.2.2.1, fun b =>
    ⟨(caps.2.2.2 b).1, (caps.2.2.2 b).2.1, (caps.2.2.2 b).2.2.1, hcoordinates b,
      (caps.2.2.2 b).2.2.2⟩⟩⟩

end

section

universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
private theorem exists_geometricCutoffRecord_of_original_backward_necks_with_radial_coordinates
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {H : Surgery.Topology.RetainedCoreHistory.{u}} {i : Fin H.eventCount}
    {a s : ℝ} (E : EventData.MetricCutCapEvent P Q a s)
    (hP : H.stage i.castSucc = P) (hQ : H.stage i.succ = Q)
    (ha : H.time i.castSucc = a) (hs : H.time i.succ = s)
    {p : Surgery.Topology.CutoffParameters} {δ r : ℝ} {k : ℕ}
    (F : PreparedCutoffEventGeometry E p δ r k)
    (hE : HEq (H.coreEvent i) (E.toRetainedCoreEvent (PreparedCutoffEventGeometry.old_eq_retained F)))
    (hδ : δ ≤ p.delta s)
    (hk : max (p.modelOrder + 6) (2 * ⌊δ⁻¹⌋₊ + 4) ≤ k)
    (hr : r < (p.delta s) ^ 2 * p.neckRadius s)
    {n : ℕ} (δOriginal : Fin n → ℝ) (kOriginal : Fin n → ℕ)
    (N : ∀ j, StaticCap.NormalizedNeck E.terminal.metric (δOriginal j) (kOriginal j))
    (hδOrig : ∀ j, δOriginal j ≤ δ) (hδ1 : δ < 1)
    (rotation : Fin n → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
    (hmark : ∀ j, DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) (rotation j)
      spherePoint = (N j).sphereMark) (side : Fin n → Bool)
    (horder : ∀ j, k ≤ kOriginal j)
    (e : Fin n ≃ E.transition.trace.tubes.Index)
    (hneck : ∀ j, (PreparedCutoffEventGeometry.neck F) (e j) = DifferentialGeometry.RicciFlow.Surgery.Contract.orientedRotatedNeck (N j) (hδOrig j) hδ1
      (rotation j) (hmark j) (side j) (horder j)) :
    ∃ (NH : ∀ j, StaticCap.NormalizedNeck (H.toHistory.event i).terminal.metric (δOriginal j) (kOriginal j))
      (hmarkH : ∀ j, DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) (rotation j)
        spherePoint = (NH j).sphereMark)
      (Nrecord : (H.toHistory.event i).transition.trace.tubes.Index →
        StaticCap.NormalizedNeck (H.toHistory.event i).terminal.metric δ k)
      (eOriginal : Fin n ≃ (H.toHistory.event i).transition.trace.tubes.Index),
      HEq NH N ∧ (∀ j, (NH j).scale = (N j).scale) ∧
      (∀ j, Nrecord (eOriginal j) = DifferentialGeometry.RicciFlow.Surgery.Contract.orientedRotatedNeck (NH j) (hδOrig j) hδ1
        (rotation j) (hmarkH j) (side j) (horder j)) ∧
      (∀ j (z : DifferentialGeometry.Topology.ThreeManifold.TubeDomain) (hz : (z.1, z.2.val) ∈ StaticCap.neckBuffer δ),
        (H.toHistory.event i).transition.trace.tubes.tube j z =
          ((Nrecord j).chart ⟨(z.1, z.2.val), hz⟩).val) ∧
      ((∀ j, Nonempty (Surgery.Topology.IncomingBackwardNeck H.toHistory i (Nrecord j) r)) →
        ∃ G : Surgery.Topology.GeometricCutoffRecord H.toHistory i p,
          G.delta = (fun _ => δ) ∧ G.order = (fun _ => k) ∧
          HEq G.neck Nrecord ∧ (∀ j, (G.neck j).scale = (r ^ 2)⁻¹) ∧
          ∃ eB : (H.toHistory.event i).RetainedBoundaryIndex ≃ E.RetainedBoundaryIndex,
            (∀ b, HEq b.val (eB b).val) ∧
            (∀ b, HEq (G.static b).neck ((PreparedCutoffEventGeometry.static F) (eB b)).neck) ∧
            (∀ b, (G.static b).neck.scale = ((PreparedCutoffEventGeometry.static F) (eB b)).neck.scale) ∧
            (∀ b, HEq (G.static b).witness ((PreparedCutoffEventGeometry.static F) (eB b)).witness) ∧
            (∀ b, HEq (G.static b).inclusion ((PreparedCutoffEventGeometry.static F) (eB b)).inclusion) ∧
            (∀ b z, HEq ((G.static b).inclusion ((G.static b).witness.window z))
              (((PreparedCutoffEventGeometry.static F) (eB b)).inclusion (((PreparedCutoffEventGeometry.static F) (eB b)).witness.window z))) ∧
            (∀ b z, HEq ((G.static b).inclusion ((G.static b).witness.cap z))
              (((PreparedCutoffEventGeometry.static F) (eB b)).inclusion (((PreparedCutoffEventGeometry.static F) (eB b)).witness.cap z))) ∧
            (((∀ b, ((PreparedCutoffEventGeometry.static F) b).hasCanonicalWindow) →
              ∀ b, (G.static b).hasCanonicalWindow) ∧
              ((∀ b, ((PreparedCutoffEventGeometry.static F) b).hasLinkedCanonicalWindow) →
              ∀ b, (G.static b).hasLinkedCanonicalWindow)) ∧
            ((∀ b, ((PreparedCutoffEventGeometry.static F) b).witness.HasRadialCoordinates) →
              ∀ b, (G.static b).witness.HasRadialCoordinates)) := by
  obtain ⟨NH, NHhigh, hNH, hNHpoint, hNHscale, hmarkH, hhighDef,
    hNHhigh, hNHhighpoint, hback⟩ := exists_original_backward_transfer
    E hP hQ ha hs (PreparedCutoffEventGeometry.old_eq_retained F) hE N hδOrig hδ1 rotation hmark side horder
  obtain ⟨FH, er, hNr, eB, hlabel, hcapNeck, hcapScale, hwitness, hinclusion, hwindow, hcap, hcanonical, hcoordinates⟩ :=
    PreparedCutoffEventGeometry.exists_of_retainedCoreEvent_heq_with_radial_coordinates F (H.coreEvent i) hP hQ ha hs hE
  let eOriginal := e.trans er.symm
  have hrecord (j) : (PreparedCutoffEventGeometry.neck FH) j = NHhigh (e.symm (er j)) := by
    let z := e.symm (er j)
    exact eq_of_heq ((hNr j).trans ((heq_of_eq
      ((congrArg (PreparedCutoffEventGeometry.neck F)
        (e.apply_symm_apply (er j))).symm.trans (hneck z))).trans
      (hNHhighpoint z).symm))
  exact ⟨NH, hmarkH, (PreparedCutoffEventGeometry.neck FH), eOriginal, hNH, hNHscale,
    (fun j => by
      have hind : e.symm (er (eOriginal j)) = j :=
        (congrArg e.symm (er.apply_symm_apply (e j))).trans (e.symm_apply_apply j)
      exact (hrecord (eOriginal j)).trans ((congrArg NHhigh hind).trans (hhighDef j))),
    (PreparedCutoffEventGeometry.tube_eq FH), fun hB => by
    obtain ⟨G, hδG, hkG, hNG, hscaleG, hstatic⟩ := exists_geometricCutoffRecord_of_preparedEventGeometry FH
      (by simpa only [hs] using hδ) hk (by simpa only [hs] using hr)
      (fun j => Classical.choice (hB j))
    exact ⟨G, hδG, hkG, hNG, hscaleG, eB, hlabel,
      hstatic.symm ▸
        ⟨hcapNeck, hcapScale, hwitness, hinclusion, hwindow, hcap, hcanonical, hcoordinates⟩⟩⟩

end

end DifferentialGeometry.RicciFlow.Surgery.Contract

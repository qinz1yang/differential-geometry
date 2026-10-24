import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.PreparedObservationData
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.PreparedNativeCertificateDataPort
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff NNReal ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery
universe u

private local instance {P : OrientedThreeStage.{u}} {a s : ℝ}
    (G : P.IncomingSlab a s) : SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
      G.terminalRegularOpen.isOpen)

def PreparedClassProviderWithNative
    (certificate : RetainedCoreHistory.{u} → Prop)
    (fixed : StaticCapScaffold) (recenter : ℝ) : Prop :=
    ∀ (P : OrientedThreeStage.{u}) (g : P.Metric) (B : ℝ), 0 < B →
    ∃ ε κ : ℝ, 0 < ε ∧ ε < 1 / 11 ∧ 0 < κ ∧
    ∀ (δcap ρcap εcapRequest DcapRequest : ℝ) (mcapRequest : ℕ),
      0 < δcap → 0 < ρcap → 0 < εcapRequest → 0 < DcapRequest →
    ∃ (p₀ : CutoffParameters) (δb ρb : ℝ),
      p₀.fixed = fixed ∧ p₀.recenterConstant = recenter ∧
      0 < δb ∧ δb ≤ δcap ∧ 0 < ρb ∧ ρb ≤ ρcap ∧
      p₀.modelAccuracy ≤ εcapRequest ∧ DcapRequest ≤ p₀.modelRadius ∧
      mcapRequest ≤ p₀.modelOrder ∧
      StandardCap.transitionEnd < p₀.modelRadius + 1 ∧
      p₀.recenterConstant * δb ≤ 1 / 2 ∧
      (∀ (L : RetainedCoreHistory.{u}) (_IL : InitialIdentification P g L.toHistory)
        (pL : CutoffParameters)
        (R : ∀ i : Fin L.eventCount, GeometricCutoffRecord L.toHistory i pL),
        L.horizon ≤ B → L.IsCanonicalCutoffRecordFamily p₀ δb ρb R →
        L.NoncollapsedBefore κ ε L.horizon) ∧
      PreparedGeometricObservationExtensionWithNative certificate P g B ε κ p₀ δb ρb

theorem PreparedGeometricObservationExtensionWithNative.forget
    {certificate : RetainedCoreHistory.{u} → Prop}
    {P : OrientedThreeStage.{u}} {g : P.Metric} {B ε κ : ℝ}
    {p₀ : CutoffParameters} {δb ρb : ℝ}
    (h : PreparedGeometricObservationExtensionWithNative certificate P g B ε κ p₀ δb ρb) :
    PreparedGeometricObservationExtension P g B ε κ p₀ δb ρb := by
  intro H IH p old nativeProjectionx1 nativeProjectionx2 nativeProjectionx3
  have nativeProjectionh4 := @h H IH p old nativeProjectionx1 nativeProjectionx2 nativeProjectionx3
  obtain ⟨εK, κK, κJ, nativeProjectionh5⟩ := nativeProjectionh4
  refine ⟨εK, κK, κJ, ?_⟩
  obtain ⟨nativeProjectionfield6, nativeProjectionfield7, nativeProjectionfield8,
    nativeProjectionfield9, nativeProjectionh10⟩ := nativeProjectionh5
  refine ⟨nativeProjectionfield6, nativeProjectionfield7, nativeProjectionfield8,
    nativeProjectionfield9, ?_⟩
  intro δcut ρcut εcut Dcut mcut nativeProjectionx11 nativeProjectionx12 nativeProjectionx13
    nativeProjectionx14
  have nativeProjectionh15 := @nativeProjectionh10 δcut ρcut εcut Dcut mcut nativeProjectionx11
    nativeProjectionx12 nativeProjectionx13 nativeProjectionx14
  obtain ⟨K, IK, pB, pF, δbound, ρbound, v, fine, nativeProjectionh16⟩ := nativeProjectionh15
  refine ⟨K, IK, pB, pF, δbound, ρbound, v, fine, ?_⟩
  obtain ⟨nativeProjectionfield17, nativeProjectionfield18, nativeProjectionh19⟩ :=
    nativeProjectionh16
  refine ⟨nativeProjectionfield17, nativeProjectionfield18, ?_⟩
  exact nativeProjectionh19.2

theorem PreparedGeometricObservationExtension.withTrue
    {P : OrientedThreeStage.{u}} {g : P.Metric} {B ε κ : ℝ}
    {p₀ : CutoffParameters} {δb ρb : ℝ}
    (h : PreparedGeometricObservationExtension P g B ε κ p₀ δb ρb) :
    PreparedGeometricObservationExtensionWithNative (fun _ => True)
      P g B ε κ p₀ δb ρb := by
  intro H IH p old nativeProjectionx1 nativeProjectionx2 nativeProjectionx3
  have nativeProjectionh4 := @h H IH p old nativeProjectionx1 nativeProjectionx2 nativeProjectionx3
  obtain ⟨εK, κK, κJ, nativeProjectionh5⟩ := nativeProjectionh4
  refine ⟨εK, κK, κJ, ?_⟩
  obtain ⟨nativeProjectionfield6, nativeProjectionfield7, nativeProjectionfield8,
    nativeProjectionfield9, nativeProjectionh10⟩ := nativeProjectionh5
  refine ⟨nativeProjectionfield6, nativeProjectionfield7, nativeProjectionfield8,
    nativeProjectionfield9, ?_⟩
  intro δcut ρcut εcut Dcut mcut nativeProjectionx11 nativeProjectionx12 nativeProjectionx13
    nativeProjectionx14
  have nativeProjectionh15 := @nativeProjectionh10 δcut ρcut εcut Dcut mcut nativeProjectionx11
    nativeProjectionx12 nativeProjectionx13 nativeProjectionx14
  obtain ⟨K, IK, pB, pF, δbound, ρbound, v, fine, nativeProjectionh16⟩ := nativeProjectionh15
  refine ⟨K, IK, pB, pF, δbound, ρbound, v, fine, ?_⟩
  obtain ⟨nativeProjectionfield17, nativeProjectionfield18, nativeProjectionh19⟩ :=
    nativeProjectionh16
  refine ⟨nativeProjectionfield17, nativeProjectionfield18, ?_⟩
  refine ⟨True.intro, ?_⟩
  exact nativeProjectionh19

theorem PreparedClassProviderWithNative.of_weak
    {fixed : StaticCapScaffold} {recenter : ℝ}
    (h :
    ∀ (P : OrientedThreeStage.{u}) (g : P.Metric) (B : ℝ), 0 < B →
    ∃ ε κ : ℝ, 0 < ε ∧ ε < 1 / 11 ∧ 0 < κ ∧
    ∀ (δcap ρcap εcapRequest DcapRequest : ℝ) (mcapRequest : ℕ),
      0 < δcap → 0 < ρcap → 0 < εcapRequest → 0 < DcapRequest →
    ∃ (p₀ : CutoffParameters) (δb ρb : ℝ),
      p₀.fixed = fixed ∧ p₀.recenterConstant = recenter ∧
      0 < δb ∧ δb ≤ δcap ∧ 0 < ρb ∧ ρb ≤ ρcap ∧
      p₀.modelAccuracy ≤ εcapRequest ∧ DcapRequest ≤ p₀.modelRadius ∧
      mcapRequest ≤ p₀.modelOrder ∧
      StandardCap.transitionEnd < p₀.modelRadius + 1 ∧
      p₀.recenterConstant * δb ≤ 1 / 2 ∧
      (∀ (L : RetainedCoreHistory.{u}) (_IL : InitialIdentification P g L.toHistory)
        (pL : CutoffParameters)
        (R : ∀ i : Fin L.eventCount, GeometricCutoffRecord L.toHistory i pL),
        L.horizon ≤ B → L.IsCanonicalCutoffRecordFamily p₀ δb ρb R →
        L.NoncollapsedBefore κ ε L.horizon) ∧
      PreparedGeometricObservationExtension P g B ε κ p₀ δb ρb) :
    PreparedClassProviderWithNative.{u} (fun _ => True) fixed recenter := by
  intro P g B nativeProjectionx1
  have nativeProjectionh2 := @h P g B nativeProjectionx1
  obtain ⟨ε, κ, nativeProjectionh3⟩ := nativeProjectionh2
  refine ⟨ε, κ, ?_⟩
  obtain ⟨nativeProjectionfield4, nativeProjectionfield5, nativeProjectionfield6,
    nativeProjectionh7⟩ := nativeProjectionh3
  refine ⟨nativeProjectionfield4, nativeProjectionfield5, nativeProjectionfield6, ?_⟩
  intro δcap ρcap εcapRequest DcapRequest mcapRequest nativeProjectionx8 nativeProjectionx9
    nativeProjectionx10 nativeProjectionx11
  have nativeProjectionh12 := @nativeProjectionh7 δcap ρcap εcapRequest DcapRequest mcapRequest
    nativeProjectionx8 nativeProjectionx9 nativeProjectionx10 nativeProjectionx11
  obtain ⟨p₀, δb, ρb, nativeProjectionh13⟩ := nativeProjectionh12
  refine ⟨p₀, δb, ρb, ?_⟩
  obtain ⟨nativeProjectionfield14, nativeProjectionfield15, nativeProjectionfield16,
    nativeProjectionfield17, nativeProjectionfield18, nativeProjectionfield19,
    nativeProjectionfield20, nativeProjectionfield21, nativeProjectionfield22,
    nativeProjectionfield23, nativeProjectionfield24, nativeProjectionfield25, nativeProjectionh26⟩
    := nativeProjectionh13
  refine ⟨nativeProjectionfield14, nativeProjectionfield15, nativeProjectionfield16,
    nativeProjectionfield17, nativeProjectionfield18, nativeProjectionfield19,
    nativeProjectionfield20, nativeProjectionfield21, nativeProjectionfield22,
    nativeProjectionfield23, nativeProjectionfield24, nativeProjectionfield25, ?_⟩
  exact PreparedGeometricObservationExtension.withTrue nativeProjectionh26

theorem PreparedClassProviderWithNative.forget
    {certificate : RetainedCoreHistory.{u} → Prop}
    {fixed : StaticCapScaffold} {recenter : ℝ}
    (h : PreparedClassProviderWithNative certificate fixed recenter) :
    ∀ (P : OrientedThreeStage.{u}) (g : P.Metric) (B : ℝ), 0 < B →
    ∃ ε κ : ℝ, 0 < ε ∧ ε < 1 / 11 ∧ 0 < κ ∧
    ∀ (δcap ρcap εcapRequest DcapRequest : ℝ) (mcapRequest : ℕ),
      0 < δcap → 0 < ρcap → 0 < εcapRequest → 0 < DcapRequest →
    ∃ (p₀ : CutoffParameters) (δb ρb : ℝ),
      p₀.fixed = fixed ∧ p₀.recenterConstant = recenter ∧
      0 < δb ∧ δb ≤ δcap ∧ 0 < ρb ∧ ρb ≤ ρcap ∧
      p₀.modelAccuracy ≤ εcapRequest ∧ DcapRequest ≤ p₀.modelRadius ∧
      mcapRequest ≤ p₀.modelOrder ∧
      StandardCap.transitionEnd < p₀.modelRadius + 1 ∧
      p₀.recenterConstant * δb ≤ 1 / 2 ∧
      (∀ (L : RetainedCoreHistory.{u}) (_IL : InitialIdentification P g L.toHistory)
        (pL : CutoffParameters)
        (R : ∀ i : Fin L.eventCount, GeometricCutoffRecord L.toHistory i pL),
        L.horizon ≤ B → L.IsCanonicalCutoffRecordFamily p₀ δb ρb R →
        L.NoncollapsedBefore κ ε L.horizon) ∧
      PreparedGeometricObservationExtension P g B ε κ p₀ δb ρb := by
  intro P g B nativeProjectionx1
  have nativeProjectionh2 := @h P g B nativeProjectionx1
  obtain ⟨ε, κ, nativeProjectionh3⟩ := nativeProjectionh2
  refine ⟨ε, κ, ?_⟩
  obtain ⟨nativeProjectionfield4, nativeProjectionfield5, nativeProjectionfield6,
    nativeProjectionh7⟩ := nativeProjectionh3
  refine ⟨nativeProjectionfield4, nativeProjectionfield5, nativeProjectionfield6, ?_⟩
  intro δcap ρcap εcapRequest DcapRequest mcapRequest nativeProjectionx8 nativeProjectionx9
    nativeProjectionx10 nativeProjectionx11
  have nativeProjectionh12 := @nativeProjectionh7 δcap ρcap εcapRequest DcapRequest mcapRequest
    nativeProjectionx8 nativeProjectionx9 nativeProjectionx10 nativeProjectionx11
  obtain ⟨p₀, δb, ρb, nativeProjectionh13⟩ := nativeProjectionh12
  refine ⟨p₀, δb, ρb, ?_⟩
  obtain ⟨nativeProjectionfield14, nativeProjectionfield15, nativeProjectionfield16,
    nativeProjectionfield17, nativeProjectionfield18, nativeProjectionfield19,
    nativeProjectionfield20, nativeProjectionfield21, nativeProjectionfield22,
    nativeProjectionfield23, nativeProjectionfield24, nativeProjectionfield25, nativeProjectionh26⟩
    := nativeProjectionh13
  refine ⟨nativeProjectionfield14, nativeProjectionfield15, nativeProjectionfield16,
    nativeProjectionfield17, nativeProjectionfield18, nativeProjectionfield19,
    nativeProjectionfield20, nativeProjectionfield21, nativeProjectionfield22,
    nativeProjectionfield23, nativeProjectionfield24, nativeProjectionfield25, ?_⟩
  exact PreparedGeometricObservationExtensionWithNative.forget nativeProjectionh26

end DifferentialGeometry.RicciFlow.Surgery

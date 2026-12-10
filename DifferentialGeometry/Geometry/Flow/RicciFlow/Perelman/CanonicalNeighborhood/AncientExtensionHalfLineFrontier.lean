module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.AncientExtensionLimitInputs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedTerminalComparison

open DifferentialGeometry.Analysis.TimeInterval

public section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

universe u

private theorem subsequenceMaps_strictMono_congr {X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel}
    {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {f : ℕ → ℕ}
    (F : Convergence.PointedRiemannianConvergenceMaps X P f) {k : ℕ → ℕ}
    (hk₁ hk₂ : StrictMono k) :
    subsequenceMaps F k hk₁ = subsequenceMaps F k hk₂ := by
  cases Subsingleton.elim hk₁ hk₂
  rfl

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

private theorem convergesOn_subsequenceMaps_of_eq {X : Compactness.Foundations.FlowSequence.{u}}
    {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {f : ℕ → ℕ}
    (F : Convergence.PointedRiemannianConvergenceMaps (X.atTime 0) P f) {k₁ k₂ : ℕ → ℕ}
    (hk₁ : StrictMono k₁) (hk₂ : StrictMono k₂) (h : k₁ = k₂)
    {D : RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)} :
    Compactness.Limits.ConvergesOn (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.subsequenceMaps F k₁ hk₁) S D →
      Compactness.Limits.ConvergesOn (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.subsequenceMaps F k₂ hk₂) S D := by
  cases h
  intro hc
  rwa [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.subsequenceMaps_strictMono_congr F hk₁ hk₂]

theorem ancientExtension_nonempty_iff_halfLineAncientLimitFrontier {eps kappa sigma : ℝ}
    {Phi : ℝ → ℝ} {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : RealTimeInterval} (B : BackwardExtension L J) :
    Nonempty (AncientExtension B) ↔ HalfLineAncientLimitFrontier B := by
  constructor
  · rintro ⟨E⟩
    refine ⟨fun s => E.extension.solution.metric s,
      ⟨?_, ?_, E.diagonal, E.strictMono, ?_⟩, E.extension.isSolution, E.ancient⟩
    · exact E.extension.terminal
    · exact E.agrees
    · exact convergesOn_subsequenceMaps_of_eq (X := X.toFlowSequence) L.maps
        E.extension.strictMono
        (B.strictMono.comp E.strictMono) E.maps_agree E.extension.convergence
  · intro h
    exact ancientExtension_nonempty_of_halfLineAncientLimitFrontier B h

theorem ancient_extension_iff_halfLineAncientExtensionFrontier {kappa sigma : ℝ}
    {Phi : ℝ → ℝ} :
    (∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
        (delta : ℝ) (hd : 0 < delta)
        (B : BackwardExtension L (RealTimeInterval.closed (-delta) 0 (by linarith))),
          Nonempty (AncientExtension B)) ↔
      HalfLineAncientExtensionFrontier.{u} kappa sigma Phi := by
  constructor
  · rintro ⟨epsStar, hpos, hmain⟩
    refine ⟨epsStar, hpos, fun eps heps hle X L delta hd B =>
      (ancientExtension_nonempty_iff_halfLineAncientLimitFrontier B).mp
        (hmain eps heps hle X L delta hd B)⟩
  · intro h
    exact ancient_extension_of_halfLineAncientLimitFrontier h

theorem halfLineAncientLimitFrontier_of_windowedTerminalComparison {eps kappa sigma : ℝ}
    {Phi : ℝ → ℝ} {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : RealTimeInterval} {B : BackwardExtension L J}
    (hconv : WindowedTerminalComparison B ancientTimeInterval B.solution.metric)
    (hancient : HalfLineExtensionAncient B) :
    HalfLineAncientLimitFrontier B :=
  halfLineAncientLimitFrontier_of_exists_ancient
    (halfLineExtensionExists_of_windowedTerminalComparison B hconv) hancient

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

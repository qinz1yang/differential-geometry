module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeCutCapPresentationData
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeSeifertNormalizationStage

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
universe u
namespace DifferentialGeometry.Topology.ThreeManifold.Seifert.RelativeNormalization.MixedStage

variable {Q : ConnectedClosedOrientedManifold.{u} 3} (σ : MixedStage Q)

def fixedCapPresentation (ψ : σ.toTorus.Side →
    (Torus ≃ₘ⟮torusModel, torusModel⟯ Torus)) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    TorusPresentation (NoCuts.carrier Q) :=
  (σ.toTorus.reparam ψ).shrink hδ hδ1

def FixedCapData (ψ : σ.toTorus.Side →
    (Torus ≃ₘ⟮torusModel, torusModel⟯ Torus)) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {P : ClosedOrientedManifold.{u} 3}
    (X : SphericalCutCapTransition Q.toClosedOrientedManifold P)
    (j : Fin σ.toTorus.pairing.count) (b : Bool) : Type _ :=
  ControlledCapPresentation (σ.fixedCapPresentation ψ hδ hδ1) X j σ.prot
    {σ.seamPiece j b, σ.hostPiece j b} σ.frozen σ.kind

end DifferentialGeometry.Topology.ThreeManifold.Seifert.RelativeNormalization.MixedStage

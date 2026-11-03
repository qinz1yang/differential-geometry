module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeSeifertNormalizationLedger
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeSeifertNormalizationStage

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert.RelativeNormalization

local macro "OIso " A:term:max ppSpace B:term:max : term =>
  `(Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
    (ConnectedClosedOrientedManifold.toClosedOrientedManifold $A)
    (ConnectedClosedOrientedManifold.toClosedOrientedManifold $B)))

structure FrozenLedger {Q Q' : ConnectedClosedOrientedManifold.{u} 3}
    (κ : Q.Carrier → Q'.Carrier → Prop) (σ : MixedStage Q) (i : Fin σ.toTorus.components.count)
    (σ' : MixedStage Q') (i' : Fin σ'.toTorus.components.count) where
  diffeo : (componentCarrier σ.toTorus.cutCarrier σ.toTorus.components i).Carrier ≃ₘ⟮
    (componentCarrier σ.toTorus.cutCarrier σ.toTorus.components i).model,
    (componentCarrier σ'.toTorus.cutCarrier σ'.toTorus.components i').model⟯
    (componentCarrier σ'.toTorus.cutCarrier σ'.toTorus.components i').Carrier
  oriented : diffeo.preservesOrientation
    (componentCarrier σ.toTorus.cutCarrier σ.toTorus.components i).orientation
    (componentCarrier σ'.toTorus.cutCarrier σ'.toTorus.components i').orientation
  map : ∀ x, κ (σ.toTorus.cutMap x.val) (σ'.toTorus.cutMap (diffeo x).val)

def MixedMergeAbsorbExpansion : Prop :=
  ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (σ : MixedStage Q)
    (j : Fin σ.toTorus.pairing.count) (b : Bool), σ.IsMergeSeam j b ∨ σ.IsAbsorbSeam j b →
      ∃ (σ' : MixedStage Q) (e : σ.ProtSeam ≃ σ'.ProtSeam) (f : σ.Frozen ≃ σ'.Frozen),
        σ'.innerCount + 1 = σ.innerCount ∧
        (∀ k, Nonempty (CollarLedger Eq (σ.toTorus.seam k.1) (σ'.toTorus.seam (e k).1))) ∧
        ∀ i, Nonempty (FrozenLedger Eq σ i.1 σ' (f i).1)

def MixedSplit : Prop :=
  ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (σ : MixedStage Q)
    (j : Fin σ.toTorus.pairing.count) (b : Bool), σ.IsSplitSeam j b →
      ∃ (P : ClosedOrientedManifold.{u} 3)
        (X : SphericalCutCapTransition Q.toClosedOrientedManifold P)
        (τ : ∀ c : ConnectedComponents X.capped.Carrier, MixedStage (X.capped.component c))
        (e : σ.ProtSeam ≃ Σ c, (τ c).ProtSeam) (f : σ.Frozen ≃ Σ c, (τ c).Frozen),
        Subsingleton X.tubes.Index ∧ Nonempty X.tubes.Index ∧
        (∀ k ∈ σ.prot, Disjoint (range (σ.toTorus.seamTorus k)) X.tubes.surgeryRegion) ∧
        (∀ c, (τ c).innerCount < σ.innerCount) ∧
        (∀ k, Nonempty (CollarLedger (coreTrack X (e k).1) (σ.toTorus.seam k.1)
          ((τ (e k).1).toTorus.seam (e k).2.1))) ∧
        ∀ i, Nonempty (FrozenLedger (coreTrack X (f i).1) σ i.1 (τ (f i).1) (f i).2.1)

def OrientedSingleSphere : Prop :=
  ∀ (M : ConnectedClosedOrientedManifold.{u} 3) (P : ClosedOrientedManifold.{u} 3)
    (X : SphericalCutCapTransition M.toClosedOrientedManifold P) (a : X.tubes.Index),
    Subsingleton X.tubes.Index →
      (X.cutCapVertex a false ≠ X.cutCapVertex a true →
        OIso (connectedSum (X.capped.component (X.cutCapVertex a false))
          (X.capped.component (X.cutCapVertex a true))) M) ∧
      (X.cutCapVertex a false = X.cutCapVertex a true →
        OIso (connectedSum (X.capped.component (X.cutCapVertex a false))
          sphereTwoTimesCircleLift.ulift.{0, u}) M)

end DifferentialGeometry.Topology.ThreeManifold.Seifert.RelativeNormalization

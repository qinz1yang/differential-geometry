module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.HopfSphere
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedBelow
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.NormalizeTerminal
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.SplitMove
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierDiffeomorphTransport

@[expose] public section

set_option autoImplicit false

noncomputable section
open Metric
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

attribute [local instance] uliftChartedSpace isManifold_ulift

def sphereTwoTimesCircleUliftProduct :
    (sphereTwoTimesCircleLift.ulift.{0, u}).Carrier ≃ₘ⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      (SphereTwoLift.{u} × Circle) :=
  (ClosedOrientedManifold.uliftDiffeomorph.{0, u}
      sphereTwoTimesCircleLift.toClosedOrientedManifold).symm.trans
    (sphereTwoTimesCircleModelCopy.equiv.symm.trans
      ((uliftDiffeomorph (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwoLift.{u}).prodCongr
        sphereOneDiffeomorphCircle))

def sphereTwoTimesCircleUliftRawGraphPresentation :
    Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier sphereTwoTimesCircleLift.ulift.{0, u}) :=
  Geometrization.GraphPresentation.RawGraphPresentation.ofClosedCircleFibration _
    (Geometrization.GraphPresentation.CircleFibration.ofProductDiffeomorph sphereTwoSurfaceLift.{u}
      ((Manifold.topOpensDiffeomorph (I := 𝓡 3) sphereTwoTimesCircleLift.ulift.{0, u}.Carrier).trans
        sphereTwoTimesCircleUliftProduct))

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

open ElementaryPresentation

namespace TerminalPresentation

def sphereTwoTimesCircle : TerminalPresentation sphereTwoTimesCircleLift.ulift.{0, u} where
  raw := sphereTwoTimesCircleUliftRawGraphPresentation
  factor := seifertFactor_sphereTwoTimesCircle

theorem nonempty_sphereTwoTimesCircle_opposite :
    Nonempty (TerminalPresentation sphereTwoTimesCircleLift.ulift.{0, u}.opposite) := by
  obtain ⟨G⟩ := Geometrization.nonempty_rawGraphPresentation_of_carrierDiffeomorph
    (W' := Geometrization.carrier sphereTwoTimesCircleLift.ulift.{0, u}.opposite)
    sphereTwoTimesCircleUliftRawGraphPresentation (Diffeomorph.refl (𝓡 3) _ ∞)
  exact ⟨⟨G, seifertFactor_sphereTwoTimesCircle_opposite⟩⟩

end TerminalPresentation

theorem terminalBelow_of_complexity_lt {n : ℕ} {A : ConnectedClosedOrientedManifold.{u} 3}
    (E : ElementaryPresentation (Geometrization.carrier A)) (h : E.complexity < n) :
    TerminalBelow n A ∧ TerminalBelow n A.opposite := by
  obtain ⟨E', hE'⟩ := E.exists_of_diffeomorph (N := A.opposite)
    (Diffeomorph.refl (𝓡 3) A.Carrier ∞)
  exact ⟨Or.inr ⟨E, h⟩, Or.inr ⟨E', hE'.trans_lt h⟩⟩

theorem exists_terminalBelow_split_of_diffeomorph {n : ℕ}
    {Q A B : ConnectedClosedOrientedManifold.{u} 3}
    (d : Q.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (connectedSum A B).Carrier)
    (hA : TerminalBelow n A ∧ TerminalBelow n A.opposite)
    (hB : TerminalBelow n B ∧ TerminalBelow n B.opposite) :
    ∃ A' B' : ConnectedClosedOrientedManifold.{u} 3,
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (connectedSum A' B').toClosedOrientedManifold Q.toClosedOrientedManifold) ∧
      TerminalBelow n A' ∧ TerminalBelow n B' := by
  rcases orientedDiffeomorph_or_opposite_of_diffeomorph Q (connectedSum A B) d with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact ⟨A, B, ⟨e.symm⟩, hA.1, hB.1⟩
  · obtain ⟨c⟩ := connectedSum_opposite A B
    exact ⟨A.opposite, B.opposite, ⟨(e.trans c).symm⟩, hA.2, hB.2⟩

theorem moveSplitTerminalRaw_of_fibreFillingSphereSurgery (h : FibreFillingSphereSurgery.{u}) :
    MoveSplitTerminalRaw.{u} := by
  intro Q E j b hs
  rcases h Q E j b hs with ⟨A, B, EA, EB, ⟨d⟩, hc⟩ | ⟨A, EA, ⟨d⟩, hc⟩
  · exact exists_terminalBelow_split_of_diffeomorph d
      (terminalBelow_of_complexity_lt EA (by omega))
      (terminalBelow_of_complexity_lt EB (by omega))
  · exact exists_terminalBelow_split_of_diffeomorph d
      (terminalBelow_of_complexity_lt EA (by omega))
      ⟨Or.inl ⟨TerminalPresentation.sphereTwoTimesCircle⟩,
        Or.inl TerminalPresentation.nonempty_sphereTwoTimesCircle_opposite⟩

theorem fibreFillingSphereSurgery_of_sideData
    (hN4 : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3)
      (E : ElementaryPresentation (Geometrization.carrier Q)) {j : Fin E.toTorus.pairing.count}
      {b : Bool} (h : E.IsSplitSeam j b) (hlin : E.IsLinearSeam j)
      {T : SphericalTubeSystem Q.toClosedOrientedManifold}
      (_ : T = E.splitSeamTube j b h hlin) {N : ClosedOrientedManifold.{u} 3}
      (K : SphericalCapping Q.toClosedOrientedManifold N T) (a : T.Index),
        ∃ δ₀ > (0 : ℝ), ∀ δ₂, 0 < δ₂ → δ₂ ≤ δ₀ → Nonempty (E.SideData h K a δ₂)) :
    FibreFillingSphereSurgery.{u} := by
  intro Q E₀ j b h₀
  set E := E₀.linearize torusMappingClassLinear_holds
  have h : E.IsSplitSeam j b := (E₀.isSplitSeam_linearize torusMappingClassLinear_holds j b).mpr h₀
  have hlin : E.IsLinearSeam j := E₀.hasLinearSeams_linearize torusMappingClassLinear_holds j
  obtain ⟨P, X, a, hsub, hX, -, hdich⟩ := E.exists_splitSeamSurgery j b h hlin
  have := hsub
  obtain ⟨δ₁, hδ₁, hcond⟩ := E.exists_cappedConditions h hlin hX a
  obtain ⟨δ₀, hδ₀, hside⟩ := hN4 Q E h hlin hX X.capping a
  obtain ⟨D⟩ := hside (min δ₁ δ₀) (lt_min hδ₁ hδ₀) (min_le_right _ _)
  have hC := hcond (min δ₁ δ₀) (lt_min hδ₁ hδ₀) (min_le_left _ _)
  have hE :=
    DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.exists_capped_elementary_of_side_data
      E h X a D hC
  rcases hdich with ⟨hne, hd⟩ | ⟨heq, hd⟩
  · obtain ⟨EA, EB, hc⟩ := hE.1 hne
    exact Or.inl ⟨_, _, EA, EB, hd, hc⟩
  · obtain ⟨EA, hc⟩ := hE.2 heq
    exact Or.inr ⟨_, EA, hd, hc⟩

theorem moveSplitTerminalRaw_of_sideData
    (hN4 : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3)
      (E : ElementaryPresentation (Geometrization.carrier Q)) {j : Fin E.toTorus.pairing.count}
      {b : Bool} (h : E.IsSplitSeam j b) (hlin : E.IsLinearSeam j)
      {T : SphericalTubeSystem Q.toClosedOrientedManifold}
      (_ : T = E.splitSeamTube j b h hlin) {N : ClosedOrientedManifold.{u} 3}
      (K : SphericalCapping Q.toClosedOrientedManifold N T) (a : T.Index),
        ∃ δ₀ > (0 : ℝ), ∀ δ₂, 0 < δ₂ → δ₂ ≤ δ₀ → Nonempty (E.SideData h K a δ₂)) :
    MoveSplitTerminalRaw.{u} :=
  moveSplitTerminalRaw_of_fibreFillingSphereSurgery (fibreFillingSphereSurgery_of_sideData hN4)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

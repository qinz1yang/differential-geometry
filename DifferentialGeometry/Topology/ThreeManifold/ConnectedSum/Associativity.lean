module

public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.FiniteCongruence
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.OrientedCongruence

@[expose] public section

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology

universe u

namespace DifferentialGeometry.Topology

local macro "OIso " A:term:max ppSpace B:term:max : term =>
  `(Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
    (ConnectedClosedOrientedManifold.toClosedOrientedManifold $A)
    (ConnectedClosedOrientedManifold.toClosedOrientedManifold $B)))

private theorem oIso_trans {A B C : ConnectedClosedOrientedManifold.{u} 3}
    (h₁ : OIso A B) (h₂ : OIso B C) : OIso A C :=
  h₁.elim fun f => h₂.elim fun g => ⟨f.trans g⟩

private theorem oIso_symm {A B : ConnectedClosedOrientedManifold.{u} 3} (h : OIso A B) :
    OIso B A :=
  h.elim fun f => ⟨f.symm⟩

theorem finiteConnectedSum_map_flatten (Ls : List (List (ConnectedClosedOrientedManifold.{u} 3))) :
    OIso (finiteConnectedSum (Ls.map finiteConnectedSum)) (finiteConnectedSum Ls.flatten) := by
  induction Ls with
  | nil => exact ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩
  | cons l Ls ih =>
    have h₁ : OIso (finiteConnectedSum ((l :: Ls).map finiteConnectedSum))
        (connectedSum (finiteConnectedSum l) (finiteConnectedSum (Ls.map finiteConnectedSum))) :=
      finiteConnectedSum_append_orientedDiffeomorph [finiteConnectedSum l] (Ls.map finiteConnectedSum)
    have h₂ : OIso
        (connectedSum (finiteConnectedSum l) (finiteConnectedSum (Ls.map finiteConnectedSum)))
        (connectedSum (finiteConnectedSum l) (finiteConnectedSum Ls.flatten)) :=
      ih.elim fun g => nonempty_orientedDiffeomorph_connectedSum_of_orientedDiffeomorph
        (ClosedOrientedManifold.OrientedDiffeomorph.refl _) g
    have h₃ : OIso (finiteConnectedSum (l ++ Ls.flatten))
        (connectedSum (finiteConnectedSum l) (finiteConnectedSum Ls.flatten)) :=
      finiteConnectedSum_append_orientedDiffeomorph l Ls.flatten
    exact oIso_trans (oIso_trans h₁ h₂) (oIso_symm h₃)

end DifferentialGeometry.Topology

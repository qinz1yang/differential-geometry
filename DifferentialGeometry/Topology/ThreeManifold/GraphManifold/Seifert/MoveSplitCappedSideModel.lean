module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedCollarAdapter
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedSideModelGermSmooth

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation


universe u

variable {Q : ConnectedClosedOrientedManifold.{u} 3} {E : ElementaryPresentation (Geometrization.carrier Q)}
  {j : Fin E.toTorus.pairing.count} {b : Bool} {h : E.IsSplitSeam j b} {hlin : E.IsLinearSeam j}
  {N : ClosedOrientedManifold.{u} 3}
  {K : SphericalCapping Q.toClosedOrientedManifold N (E.splitSeamTube j b h hlin)}

def sideDataGerm (S : ∀ t, E.SideCap h hlin K t) : E.SideDataGerm h K () where
  η _ := 1 / 3
  η_pos _ := by norm_num
  δ_star := 1
  δ_star_pos := one_pos
  port t := sidePort (E.hostSide h) t
  port_ne t := sidePort_ne _ t
  port_false_ne_true := sidePort_false_ne_true _
  holonomy _ := E.sideHol h hlin
  solid := germSolid S
  smooth := contMDiff_germSolid S
  mfderiv_bijective := bijective_mfderiv_germSolid S
  injective := germSolid_injective S
  collar t p s hs hs3 := germSolid_collar S t p s hs hs3
  cap_mem t w := germSolid_cap_mem S t w
  core_mem _ hy hc := germSolid_core_mem S hy hc
  image t q := germSolid_image S t q
  boundary_of_eq q q' he := germSolid_boundary_of_eq S q q' he

variable (E) (h)

theorem exists_sideData (hlin : E.IsLinearSeam j)
    {T : SphericalTubeSystem Q.toClosedOrientedManifold} (hT : T = E.splitSeamTube j b h hlin)
    {N : ClosedOrientedManifold.{u} 3} (K : SphericalCapping Q.toClosedOrientedManifold N T)
    (a : T.Index) :
    ∃ δ₀ > (0 : ℝ), ∀ δ₂, 0 < δ₂ → δ₂ ≤ δ₀ → Nonempty (E.SideData h K a δ₂) := by
  subst hT
  exact exists_sideData_of_collarGerm
    (sideDataGerm fun t => Classical.choice (E.nonempty_sideCap h hlin K t))

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation

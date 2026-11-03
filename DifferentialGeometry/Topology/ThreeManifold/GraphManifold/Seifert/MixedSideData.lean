module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MixedSideDataAdapter
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MixedSideDataGerm

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert.RelativeNormalization

namespace MixedStage

open SplitTube

variable {Q : ConnectedClosedOrientedManifold.{u} 3} {σ : MixedStage Q}
  {j : Fin σ.toTorus.pairing.count} {b : Bool} {h : σ.IsSplitSeam j b} {SD : σ.SplitData h}
  {hlin : σ.IsLinearSeam j} {N : ClosedOrientedManifold.{u} 3}
  {K : SphericalCapping Q.toClosedOrientedManifold N (σ.splitSeamTube SD hlin)}

def sideDataGerm (S : ∀ t, σ.SideCap h SD hlin K t) : σ.SideDataGerm SD K () where
  η _ := 1 / 3
  η_pos _ := by norm_num
  δ_star := 1
  δ_star_pos := one_pos
  port t := sidePort (σ.hostSide h) t
  port_ne t := sidePort_ne _ t
  port_false_ne_true := sidePort_false_ne_true _
  holonomy _ := σ.sideHol h SD hlin
  solid := germSolid S
  smooth := contMDiff_germSolid S
  mfderiv_bijective := bijective_mfderiv_germSolid S
  injective := germSolid_injective S
  collar t p s hs hs3 := germSolid_collar S t p s hs hs3
  cap_mem t w := germSolid_cap_mem S t w
  core_mem _ hy hc := germSolid_core_mem S hy hc
  image t q := germSolid_image S t q
  boundary_of_eq q q' he := germSolid_boundary_of_eq S q q' he

end MixedStage

theorem existsMixedSideData : ExistsMixedSideData.{u} := by
  intro Q σ j b h SD hlin T hT N K a
  subst hT
  exact MixedStage.exists_sideData_of_collarGerm
    (MixedStage.sideDataGerm fun t => Classical.choice (σ.nonempty_sideCap h SD hlin K t))

end DifferentialGeometry.Topology.ThreeManifold.Seifert.RelativeNormalization

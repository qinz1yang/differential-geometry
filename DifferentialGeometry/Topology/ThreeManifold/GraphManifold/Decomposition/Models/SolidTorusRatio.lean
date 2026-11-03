module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBall
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusRadialBlend
public import DifferentialGeometry.Analysis.Calculus.DefiningFunction

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance ratioCarrierChartedSpace : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance ratio_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

attribute [local instance] DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc
  DifferentialGeometry.Topology.Handle.closedCellIsManifold

def ratioP (q : ℂ) : ℝ := lamMix q * (kap - q.re)

def ratioL (p : Wc.Carrier) : ℝ := ratioP (sphereSecond p.val)

theorem contDiff_ratioP : ContDiff ℝ ∞ ratioP := by
  unfold ratioP
  exact contDiff_lamMix.mul (contDiff_const.sub Complex.reCLM.contDiff)

theorem contMDiff_lamMixW :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun p : Wc.Carrier => lamMix (sphereSecond p.val)) :=
  (contDiff_lamMix.contMDiff.comp contMDiff_sphereSecond).comp contMDiff_solidTorus_val

theorem contMDiff_ratioL : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ ratioL :=
  (contDiff_ratioP.contMDiff.comp contMDiff_sphereSecond).comp contMDiff_solidTorus_val

theorem ratioL_eq_mul :
    ratioL = (fun p : Wc.Carrier => lamMix (sphereSecond p.val)) * ratioBall := by
  funext p
  rfl

theorem ratioL_eq_zero_iff_ratioBall_eq_zero {p : Wc.Carrier} : ratioL p = 0 ↔ ratioBall p = 0 := by
  have h := (mul_pos_preserves_zero_sublevel_regular contMDiff_ratioBall
    contMDiff_lamMixW (fun p => lamMix_pos (sphereSecond p.val))).2.1
  have hp := congrArg (fun S : Set Wc.Carrier => p ∈ S) h
  simpa [ratioL_eq_mul] using hp

theorem ratioL_le_zero_iff_ratioBall_le_zero {p : Wc.Carrier} : ratioL p ≤ 0 ↔ ratioBall p ≤ 0 := by
  have h := (mul_pos_preserves_zero_sublevel_regular contMDiff_ratioBall
    contMDiff_lamMixW (fun p => lamMix_pos (sphereSecond p.val))).1
  have hp := congrArg (fun S : Set Wc.Carrier => p ∈ S) h
  simpa [ratioL_eq_mul] using hp

theorem ratioL_regular (p : Wc.Carrier) (hp : ratioL p = 0) :
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) ratioL p ≠ 0 := by
  have hg : ratioBall p = 0 := ratioL_eq_zero_iff_ratioBall_eq_zero.1 hp
  have h := (mul_pos_preserves_zero_sublevel_regular contMDiff_ratioBall
    contMDiff_lamMixW (fun p => lamMix_pos (sphereSecond p.val))).2.2 p hg
  rw [ratioL_eq_mul]
  change mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ)
    (fun y => lamMix (sphereSecond y.val) * ratioBall y) p ≠ 0
  exact h.mpr (ratioBall_regular p hg)

def ballZeroDomainsL : ZeroDomains Wc where
  count := 1
  piece _ := capPiece
  disjoint i j h := absurd (Subsingleton.elim i j) h
  ratio _ := ratioL
  near _ := ballNear
  near_interior _ := ballNear_interior
  ratio_smooth _ := contMDiff_ratioL
  ratio_regular _ p hp := ratioL_regular p hp
  zero_subset_near _ _ hp :=
    cliffordHeight_lt_of_ratio ((ratioBall_eq_zero_iff.1 (ratioL_eq_zero_iff_ratioBall_eq_zero.1 hp)).ge)
  boundary_eq _ := by
    rw [pieceBoundary_capPiece]
    exact Set.ext fun _ => ratioL_eq_zero_iff_ratioBall_eq_zero.symm
  range_eq _ := by
    rw [range_capPiece]
    exact Set.ext fun _ => ratioL_le_zero_iff_ratioBall_le_zero.symm
  model _ := Sum.inl (.ball (Diffeomorph.refl (𝓡∂ 3) (ClosedCell 3) ∞))

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus

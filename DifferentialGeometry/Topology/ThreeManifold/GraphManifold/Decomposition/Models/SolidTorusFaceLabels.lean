module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusFibreResiduals
public import DifferentialGeometry.Geometry.Collapse.MetricRank.PlanarFourPoints

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance faceLabelsCarrierChartedSpace : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance faceLabels_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

abbrev Lab : Type := CircleFaceLabel rows.slimPieces.ResidualFace
  rows.edge.EdgeBaseComponent

def labBall : Lab := .horizontal ballRes

def labCusp : Lab := .horizontal cuspRes

def labVert : Lab := .vertical cbaseComp

def phiL : Lab → rows.circle.Base → ℝ
  | .horizontal (.inl ⟨.inl _, _⟩) => phiBall
  | .horizontal (.inl ⟨.inr _, _⟩) => phiCusp
  | .horizontal (.inr _) => phiBall
  | .vertical _ => phiVert

theorem phiL_ball : phiL labBall = phiBall := rfl

theorem phiL_cusp : phiL labCusp = phiCusp := rfl

theorem phiL_vert : phiL labVert = phiVert := rfl

theorem lab_cases (f : Lab) : f = labBall ∨ f = labCusp ∨ f = labVert := by
  cases f with
  | horizontal F =>
    rcases res_cases F with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  | vertical C =>
    right
    right
    have := actualComponent_eq C
    subst this
    rfl

theorem contMDiff_phiL (f : Lab) : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (phiL f) := by
  rcases lab_cases f with rfl | rfl | rfl
  · rw [phiL_ball]
    exact contMDiff_phi contDiff_gBall
  · rw [phiL_cusp]
    exact contMDiff_phi contDiff_gCusp
  · rw [phiL_vert]
    exact contMDiff_phi contDiff_gVert

theorem fibre_subset_circleFaceSet_iff_phiL_eq_zero {f : Lab} {c : rows.circle.Base}
    (hc : c ∈ rows.circle.cbase) :
    rows.circle.fibre c ⊆ circleFaceSet rows.slimPieces rows.edge f ↔
      phiL f c = 0 := by
  rcases lab_cases f with rfl | rfl | rfl
  · rw [phiL_ball]
    exact fibre_subset_residualSet_ballRes_iff
  · rw [phiL_cusp]
    exact fibre_subset_residualSet_cuspRes_iff
  · rw [phiL_vert]
    exact fibre_subset_wholeVertical_iff hc cbaseComp

theorem norm_v_pos (c : rows.circle.Base) : (1 / 2 : ℝ) < ‖vOf c‖ ^ 2 := c.val.property

theorem mfderiv_phiCusp (c : rows.circle.Base) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) phiCusp c = -(2 • innerSL ℝ (vOf c)) :=
  mfderiv_planar c (hasFDerivAt_gCusp _)

theorem mfderiv_phiVert (c : rows.circle.Base) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) phiVert c = 2 • innerSL ℝ (vOf c) :=
  mfderiv_planar c (hasFDerivAt_gVert _)

theorem mfderiv_phiBall (c : rows.circle.Base) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) phiBall c = reL :=
  mfderiv_planar c (hasFDerivAt_gBall _)

theorem eval2 (v w : EuclideanSpace ℝ (Fin 2)) :
    ((2 : ℕ) • innerSL ℝ v) w = 2 * (v 0 * w 0 + v 1 * w 1) := by
  rw [two_nsmul, add_apply, innerSL_apply_apply, DifferentialGeometry.MetricGeometry.inner_fin_two]
  ring

theorem mfderiv_phiCusp_ne (c : rows.circle.Base) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) phiCusp c ≠ 0 := by
  rw [mfderiv_phiCusp]
  intro h
  have h1 : (-((2 : ℕ) • innerSL ℝ (vOf c))) (vOf c) =
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (vOf c) := DFunLike.congr_fun h (vOf c)
  rw [neg_apply, zero_apply, eval2] at h1
  have := norm_v_pos c
  have hn : ‖vOf c‖ ^ 2 = vOf c 0 * vOf c 0 + vOf c 1 * vOf c 1 := by
    rw [← real_inner_self_eq_norm_sq, DifferentialGeometry.MetricGeometry.inner_fin_two]
  nlinarith

theorem mfderiv_phiVert_ne (c : rows.circle.Base) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) phiVert c ≠ 0 := by
  rw [mfderiv_phiVert]
  intro h
  have h1 : ((2 : ℕ) • innerSL ℝ (vOf c)) (vOf c) =
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (vOf c) := DFunLike.congr_fun h (vOf c)
  rw [zero_apply, eval2] at h1
  have := norm_v_pos c
  have hn : ‖vOf c‖ ^ 2 = vOf c 0 * vOf c 0 + vOf c 1 * vOf c 1 := by
    rw [← real_inner_self_eq_norm_sq, DifferentialGeometry.MetricGeometry.inner_fin_two]
  nlinarith

theorem mfderiv_phiBall_ne (c : rows.circle.Base) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) phiBall c ≠ 0 := by
  rw [mfderiv_phiBall]
  intro h
  have h1 : reL (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) :=
    DFunLike.congr_fun h _
  rw [reL_apply, zero_apply] at h1
  simp at h1

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus

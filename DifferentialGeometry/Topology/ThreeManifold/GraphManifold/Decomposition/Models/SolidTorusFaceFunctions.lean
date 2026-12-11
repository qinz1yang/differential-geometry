module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusRows

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance faceFunctionsCarrierCharts : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance faceFunctions_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

def vOf (c : SolidTorusRows.rows.circle.Base) : EuclideanSpace ℝ (Fin 2) := c.val.val.val

theorem qOf_eq (c : SolidTorusRows.rows.circle.Base) : SolidTorusEdgeBase.qOfBase c.1 = SolidTorus.modelPlaneComplex (vOf c) :=
  rfl

theorem norm_q_sq (c : SolidTorusRows.rows.circle.Base) : ‖SolidTorusEdgeBase.qOfBase c.1‖ ^ 2 = ‖vOf c‖ ^ 2 := by
  rw [qOf_eq, LinearIsometryEquiv.norm_map]

def reL : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  Complex.reCLM.comp SolidTorus.modelPlaneComplex.toContinuousLinearEquiv.toContinuousLinearMap

theorem reL_apply (w : EuclideanSpace ℝ (Fin 2)) : reL w = w 0 := by
  simp [reL, SolidTorus.modelPlaneComplex]

def gCusp (z : EuclideanSpace ℝ (Fin 2)) : ℝ := 5 / 8 - ‖z‖ ^ 2

def gVert (z : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖z‖ ^ 2 - 15 / 16

def gBall (z : EuclideanSpace ℝ (Fin 2)) : ℝ := reL z - 4 / 5

theorem hasFDerivAt_gCusp (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt gCusp (-(2 • innerSL ℝ z)) z := by
  have h := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_sub (5 / 8 : ℝ))
  exact h

theorem hasFDerivAt_gBall (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt gBall reL z :=
  reL.hasFDerivAt.sub_const (4 / 5 : ℝ)

theorem contDiff_gCusp : ContDiff ℝ ∞ gCusp :=
  contDiff_const.sub (contDiff_norm_sq ℝ)

theorem contDiff_gBall : ContDiff ℝ ∞ gBall :=
  reL.contDiff.sub contDiff_const

def phiCusp (c : SolidTorusRows.rows.circle.Base) : ℝ := gCusp (vOf c)

def phiVert (c : SolidTorusRows.rows.circle.Base) : ℝ := gVert (vOf c)

def phiBall (c : SolidTorusRows.rows.circle.Base) : ℝ := gBall (vOf c)

theorem contMDiff_vOf : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ vOf :=
  contMDiff_subtype_val.comp (contMDiff_subtype_val.comp contMDiff_subtype_val)

theorem contMDiff_phi {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun c : SolidTorusRows.rows.circle.Base => g (vOf c)) :=
  hg.contMDiff.comp contMDiff_vOf

theorem mfderiv_planar {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {g' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (c : SolidTorusRows.rows.circle.Base) (hg : HasFDerivAt g g' (vOf c)) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y : SolidTorusRows.rows.circle.Base => g (vOf y)) c = g' := by
  have h1 := DifferentialGeometry.mfderiv_restrict_open (I := 𝓡 2) (J := 𝓘(ℝ, ℝ))
    (fun v : Models.radialCircleBase => (fun w : loopCircleBase => g w.val) v.val)
    (⊤ : TopologicalSpace.Opens Models.radialCircleBase) ⟨c.1, trivial⟩
  have h2 := DifferentialGeometry.mfderiv_restrict_open (I := 𝓡 2) (J := 𝓘(ℝ, ℝ))
    (fun w : loopCircleBase => g w.val) Models.radialCircleBase c.val
  have h3 := DifferentialGeometry.mfderiv_restrict_open (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) g
    loopCircleBase c.val.val
  have h4 : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) g (vOf c) = g' := by
    rw [mfderiv_eq_fderiv]
    exact hg.fderiv
  exact h1.trans (h2.trans (h3.trans h4))

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

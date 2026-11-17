module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutRelPlugMap
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageGeometry
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBall
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusEdgeChart

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance edgeProjectionCarrierCharts : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance edgeProjection_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

theorem graphDefault_mem : graphDefault ∈ solidTorusSet.{0} := by
  change cliffordHeight graphDefault ≤ 0
  simp [cliffordHeight, graphDefault]

theorem edgeMap_mem_solidTorus (x : EuclideanSpace ℝ (Fin 3)) :
    edgeMap x ∈ solidTorusSet.{0} := by
  by_cases hx : rho2 x < 4
  · have hp := (edgeMap_mem_target hx).1
    change cliffordHeight (edgeMap x) ≤ 0
    have h1 := norm_sphereFirst_sq_eq (edgeMap x)
    linarith
  · unfold edgeMap
    split_ifs with h
    · exact absurd h hx
    · exact graphDefault_mem

def edgeToW (x : EuclideanSpace ℝ (Fin 3)) : Wc.Carrier :=
  ⟨edgeMap x, edgeMap_mem_solidTorus x⟩

def edgeTargetW : Set Wc.Carrier := {w | w.val ∈ edgeTarget}

theorem isOpen_edgeTargetW : IsOpen edgeTargetW :=
  isOpen_edgeTarget.preimage continuous_subtype_val

def edgeChartW :
    PartialDiffeomorph (𝓡 3) (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) Wc.Carrier ∞ where
  toFun := edgeToW
  invFun w := edgeInv w.val
  source := {x | rho2 x < 4}
  target := edgeTargetW
  map_source' := fun _ hx => edgeMap_mem_target hx
  map_target' := fun _ hw => rho2_lt_of_target hw
  left_inv' := fun _ hx => edgeInv_edgeMap hx
  right_inv' := fun _ hw => Subtype.ext (edgeMap_edgeInv hw)
  open_source := isOpen_edgeSource
  open_target := isOpen_edgeTargetW
  contMDiffOn_toFun := (contMDiffOn_solidTorus_iff edgeToW _).2 contMDiffOn_edgeMap
  contMDiffOn_invFun :=
    contMDiffOn_edgeInv.comp contMDiff_solidTorus_val.contMDiffOn (fun _ hw => hw)

theorem surjective_mfderiv_comp_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : EuclideanSpace ℝ (Fin 3) → F) {w : Wc.Carrier} (hw : w ∈ edgeChartW.target)
    (hG : ContDiffAt ℝ ∞ G (edgeChartW.symm w))
    (hs : Surjective (fderiv ℝ G (edgeChartW.symm w))) :
    Surjective (mfderiv (𝓡∂ 3) 𝓘(ℝ, F) (G ∘ edgeChartW.symm) w) := by
  have hsymm : MDifferentiableAt (𝓡∂ 3) (𝓡 3) edgeChartW.symm w :=
    edgeChartW.symm.mdifferentiableAt (by simp) hw
  have hGm : MDifferentiableAt (𝓡 3) 𝓘(ℝ, F) G (edgeChartW.symm w) :=
    hG.contMDiffAt.mdifferentiableAt (by simp)
  have hchain := mfderiv_comp w hGm hsymm
  have hb : Bijective (mfderiv (𝓡∂ 3) (𝓡 3) edgeChartW.symm w) :=
    PartialDiffeomorph.bijective_mfderiv_of_mem_source edgeChartW.symm hw
  rw [hchain]
  have hG' : mfderiv (𝓡 3) 𝓘(ℝ, F) G (edgeChartW.symm w) =
      fderiv ℝ G (edgeChartW.symm w) := mfderiv_eq_fderiv
  rw [hG']
  exact hs.comp hb.2

def projLin : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.proj (2 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

theorem projLin_apply (x : EuclideanSpace ℝ (Fin 3)) :
    projLin x = EuclideanSpace.single (0 : Fin 1) (x 2) := by
  ext i
  fin_cases i
  simp [projLin]

theorem projLin_zero (x : EuclideanSpace ℝ (Fin 3)) : projLin x 0 = x 2 := by
  rw [projLin_apply]
  simp

theorem projLin_surjective : Surjective projLin := by
  intro v
  refine ⟨ofCoords 0 0 (v 0), ?_⟩
  ext i
  fin_cases i
  simp [projLin_zero]

def edgeParent : TopologicalSpace.Opens Wc.Carrier :=
  ⟨edgeTargetW, isOpen_edgeTargetW⟩

theorem mem_edgeParent {w : Wc.Carrier} :
    w ∈ edgeParent ↔ ‖sphereFirst w.val‖ ^ 2 < 1 / 4 ∧
      (sphereSecond w.val).re < ‖sphereSecond w.val‖ :=
  Iff.rfl

theorem edgeParent_interior : (edgeParent : Set Wc.Carrier) ⊆ Wc.interior := by
  intro w hw
  have h1 := norm_sphereFirst_sq_eq w.val
  have h2 := (mem_edgeParent.1 hw).1
  exact (solidTorus_isInteriorPoint_iff w).mpr (by linarith)

def edgeProjFun (w : edgeParent) : EuclideanSpace ℝ (Fin 1) :=
  projLin (edgeInv w.val.val)

theorem contMDiff_edgeProj : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ edgeProjFun := by
  have hval : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (fun w : edgeParent => w.val.val) :=
    contMDiff_solidTorus_val.comp contMDiff_subtype_val
  exact projLin.contDiff.contMDiff.comp
    (contMDiffOn_edgeInv.comp_contMDiff hval (fun w => w.2))

def edgeProj : C(edgeParent, EuclideanSpace ℝ (Fin 1)) :=
  ⟨edgeProjFun, contMDiff_edgeProj.continuous⟩

theorem edgeProj_submersion (x : edgeParent) :
    Surjective (mfderiv (𝓡∂ 3) (𝓡 1) edgeProj x) := by
  change Surjective (mfderiv (𝓡∂ 3) (𝓡 1)
    (fun y : edgeParent => (projLin ∘ edgeChartW.symm) y.val) x)
  rw [DifferentialGeometry.mfderiv_restrict_open (fun y : Wc.Carrier =>
    (projLin ∘ edgeChartW.symm) y) edgeParent x]
  refine surjective_mfderiv_comp_symm projLin x.2 projLin.contDiff.contDiffAt ?_
  rw [ContinuousLinearMap.fderiv]
  exact projLin_surjective

def edgeHeight (w : edgeParent) : ℝ := ‖sphereFirst w.val.val‖ ^ 2

theorem contMDiff_edgeHeight : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ edgeHeight :=
  ((contDiff_norm_sq ℝ).contMDiff.comp contMDiff_sphereFirst).comp
    (contMDiff_solidTorus_val.comp contMDiff_subtype_val)

def edgeLevel : ℝ := 1 / 16

def edgeStage : EdgeHeightSubmersion Wc where
  Base := EuclideanSpace ℝ (Fin 1)
  parent := edgeParent
  parent_interior := edgeParent_interior
  proj := edgeProj
  proj_smooth := contMDiff_edgeProj
  proj_submersion := edgeProj_submersion
  height := edgeHeight
  height_smooth := contMDiff_edgeHeight
  level := edgeLevel

theorem edgeInvW_apply (w : Wc.Carrier) : edgeChartW.symm w = edgeInv w.val := rfl

theorem edgeInv_two (p : SphereCarrier.{0}) :
    edgeInv p 2 = tOf (sphereSecond p) := by
  simp [edgeInv]

theorem edgeProj_val (w : edgeParent) :
    edgeProj w 0 = tOf (sphereSecond w.val.val) := by
  change projLin (edgeInv w.val.val) 0 = _
  rw [projLin_zero, edgeInv_two]

theorem sphereFirst_sq_edgeToW {x : EuclideanSpace ℝ (Fin 3)} (hx : rho2 x < 4) :
    ‖sphereFirst (edgeToW x).val‖ ^ 2 = rho2 x / 16 := by
  change ‖sphereFirst (edgeMap x)‖ ^ 2 = _
  rw [sphereFirst_edgeMap hx, Complex.sq_norm, Complex.normSq_apply]
  simp only [edgeFirst, rho2]
  ring

theorem tOf_edgeToW {x : EuclideanSpace ℝ (Fin 3)} (hx : rho2 x < 4) :
    tOf (sphereSecond (edgeToW x).val) = x 2 := by
  change tOf (sphereSecond (edgeMap x)) = _
  rw [sphereSecond_edgeMap hx]
  exact tOf_edgeSecond hx

theorem edgeToW_mem_parent {x : EuclideanSpace ℝ (Fin 3)} (hx : rho2 x < 4) :
    edgeToW x ∈ edgeParent :=
  edgeMap_mem_target hx

theorem edgeHeight_eq (w : edgeParent) :
    edgeHeight w = (1 / 16 : ℝ) * rho2 (edgeInv w.val.val) := by
  rw [edgeHeight, rho2_edgeInv]
  ring

theorem mfderiv_comp_symm_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : EuclideanSpace ℝ (Fin 3) → F) {w : Wc.Carrier} (hw : w ∈ edgeChartW.target)
    (hG : ContDiffAt ℝ ∞ G (edgeChartW.symm w)) (v : TangentSpace (𝓡∂ 3) w) :
    mfderiv (𝓡∂ 3) 𝓘(ℝ, F) (G ∘ edgeChartW.symm) w v =
      fderiv ℝ G (edgeChartW.symm w) (mfderiv (𝓡∂ 3) (𝓡 3) edgeChartW.symm w v) := by
  have hsymm : MDifferentiableAt (𝓡∂ 3) (𝓡 3) edgeChartW.symm w :=
    edgeChartW.symm.mdifferentiableAt (by simp) hw
  have hGm : MDifferentiableAt (𝓡 3) 𝓘(ℝ, F) G (edgeChartW.symm w) :=
    hG.contMDiffAt.mdifferentiableAt (by simp)
  have hchain := mfderiv_comp w hGm hsymm
  have hG' : mfderiv (𝓡 3) 𝓘(ℝ, F) G (edgeChartW.symm w) =
      fderiv ℝ G (edgeChartW.symm w) := mfderiv_eq_fderiv
  rw [hchain, hG']
  rfl

theorem hasFDerivAt_rho2 (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt rho2 (x 0 • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
      x 0 • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
      (x 1 • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
      x 1 • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))) x := by
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => z 0)
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => z 1)
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h := (h0.mul h0).add (h1.mul h1)
  have hf : rho2 = fun z : EuclideanSpace ℝ (Fin 3) => z 0 * z 0 + z 1 * z 1 := by
    funext z
    simp only [rho2]
    ring
  rw [hf]
  exact h

theorem fderiv_rho2_apply (x e : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ rho2 x e = 2 * x 0 * e 0 + 2 * x 1 * e 1 := by
  rw [(hasFDerivAt_rho2 x).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  change x 0 * e 0 + x 0 * e 0 + (x 1 * e 1 + x 1 * e 1) = 2 * x 0 * e 0 + 2 * x 1 * e 1
  ring

theorem contDiff_rho2_div :
    ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) => (1 / 16 : ℝ) * rho2 z) :=
  contDiff_const.mul contDiff_rho2

theorem mfderiv_edgeProj_apply (x : edgeParent)
    (v : TangentSpace (𝓡∂ 3) (x : Wc.Carrier)) :
    mfderiv (𝓡∂ 3) (𝓡 1) edgeProj x v =
      projLin (mfderiv (𝓡∂ 3) (𝓡 3) edgeChartW.symm x.val v) := by
  have h := congrArg (fun L => L v) (DifferentialGeometry.mfderiv_restrict_open
    (I := 𝓡∂ 3) (J := 𝓡 1) (fun y : Wc.Carrier => (projLin ∘ edgeChartW.symm) y)
    edgeParent x)
  have h2 := mfderiv_comp_symm_apply projLin x.2 projLin.contDiff.contDiffAt v
  rw [ContinuousLinearMap.fderiv] at h2
  exact h.trans h2

theorem mfderiv_edgeHeight_apply (x : edgeParent)
    (v : TangentSpace (𝓡∂ 3) (x : Wc.Carrier)) :
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) edgeHeight x v =
      fderiv ℝ (fun z => (1 / 16 : ℝ) * rho2 z) (edgeInv x.val.val)
        (mfderiv (𝓡∂ 3) (𝓡 3) edgeChartW.symm x.val v) := by
  have hfun : edgeHeight = fun y : edgeParent =>
      ((fun z => (1 / 16 : ℝ) * rho2 z) ∘ edgeChartW.symm) y.val :=
    funext edgeHeight_eq
  rw [hfun]
  have h := congrArg (fun L => L v) (DifferentialGeometry.mfderiv_restrict_open
    (I := 𝓡∂ 3) (J := 𝓘(ℝ, ℝ))
    (fun y : Wc.Carrier => ((fun z => (1 / 16 : ℝ) * rho2 z) ∘ edgeChartW.symm) y)
    edgeParent x)
  have h2 := mfderiv_comp_symm_apply (fun z => (1 / 16 : ℝ) * rho2 z) x.2
    contDiff_rho2_div.contDiffAt v
  exact h.trans h2

theorem fderiv_rho2_div_apply (x e : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun z => (1 / 16 : ℝ) * rho2 z) x e =
      (1 / 16 : ℝ) * (2 * x 0 * e 0 + 2 * x 1 * e 1) := by
  rw [((hasFDerivAt_rho2 x).const_mul (1 / 16 : ℝ)).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  change (1 / 16 : ℝ) * (x 0 * e 0 + x 0 * e 0 + (x 1 * e 1 + x 1 * e 1)) = _
  ring

theorem edgeRank_two (x : edgeParent) (hx : edgeHeight x = edgeLevel) :
    Surjective fun v : TangentSpace (𝓡∂ 3) (x : Wc.Carrier) =>
      (mfderiv (𝓡∂ 3) (𝓡 1) edgeProj x v,
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) edgeHeight x v) := by
  have hb : Bijective (mfderiv (𝓡∂ 3) (𝓡 3) edgeChartW.symm x.val) :=
    PartialDiffeomorph.bijective_mfderiv_of_mem_source edgeChartW.symm x.2
  set x₀ := edgeInv x.val.val with hx₀
  have hρ : x₀ 0 ^ 2 + x₀ 1 ^ 2 = 1 := by
    have h := edgeHeight_eq x
    rw [hx, edgeLevel] at h
    change 1 / 16 = (1 / 16 : ℝ) * rho2 x₀ at h
    rw [rho2] at h
    linarith only [h]
  intro p
  let a : EuclideanSpace ℝ (Fin 1) := p.1
  let b : ℝ := p.2
  obtain ⟨v, hv⟩ := hb.2 (ofCoords (8 * b * x₀ 0) (8 * b * x₀ 1) (a 0))
  refine ⟨v, Prod.ext ?_ ?_⟩
  · refine (mfderiv_edgeProj_apply x v).trans ((congrArg projLin hv).trans ?_)
    ext i
    fin_cases i
    exact (projLin_zero _).trans (ofCoords_two _ _ _)
  · refine (mfderiv_edgeHeight_apply x v).trans
      ((congrArg (fderiv ℝ (fun z => (1 / 16 : ℝ) * rho2 z) (edgeInv x.val.val)) hv).trans
        ((fderiv_rho2_div_apply _ _).trans ?_))
    simp only [ofCoords_zero, ofCoords_one]
    change (1 / 16 : ℝ) *
      (2 * x₀ 0 * (8 * b * x₀ 0) + 2 * x₀ 1 * (8 * b * x₀ 1)) = b
    calc
      _ = b * (x₀ 0 ^ 2 + x₀ 1 ^ 2) := by ring
      _ = b := by rw [hρ, mul_one]

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus

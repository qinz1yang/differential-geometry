module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialTorusCuspFaces

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialTorusCores

open DifferentialGeometry.Topology.ThreeManifold.StandardSphere

local instance carrierCharts_CuspFunctions :
    ChartedSpace (EuclideanHalfSpace 3) carrier.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance carrierSmooth_CuspFunctions : IsManifold (𝓡∂ 3) ∞ carrier.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

theorem height_smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ height :=
  contMDiff_cliffordHeight.comp contMDiff_solidTorus_val

theorem carrier_height_regular (p : carrier.Carrier) (hp : -1 < height p ∧ height p < 1) :
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) height p ≠ 0 := by
  have hval := solidTorusAtlas.mfderiv_subtypeVal_bijective p
  have hchain := mfderiv_comp p
    (contMDiff_cliffordHeight.mdifferentiableAt (by simp))
    (contMDiff_solidTorus_val.mdifferentiableAt (by simp))
  intro hzero
  have hz : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ)
      (cliffordHeight ∘ (Subtype.val : carrier.Carrier → SphereCarrier.{0})) p = 0 := hzero
  have hc := hchain.symm.trans hz
  apply radial_height_regular p.val hp
  ext v
  obtain ⟨u, hu⟩ := hval.2 v
  have hv := DFunLike.congr_fun hc u
  change mfderiv (𝓡 3) 𝓘(ℝ, ℝ) cliffordHeight p.val
    ((mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : carrier.Carrier → SphereCarrier.{0}) p) u) = 0 at hv
  rw [hu] at hv
  exact hv

theorem carrier_mvfderiv_height_regular (p : carrier.Carrier)
    (hp : -1 < height p ∧ height p < 1) : mvfderiv (𝓡∂ 3) height p ≠ 0 := by
  intro hzero
  apply carrier_height_regular p hp
  ext v
  apply (NormedSpace.fromTangentSpace (height p)).injective
  have h := DFunLike.congr_fun hzero v
  simpa only [mvfderiv, ContinuousLinearMap.comp_apply, zero_apply,
    ContinuousLinearEquiv.coe_coe, map_zero] using h

def cuspDefiner (p : carrier.Carrier) : ℝ := -(1 / 4 : ℝ) - height p

def cuspNear : TopologicalSpace.Opens carrier.Carrier :=
  ⟨{p | -(3 / 8 : ℝ) < height p ∧ height p < -(1 / 8 : ℝ)},
    (isOpen_lt continuous_const height_continuous).inter
      (isOpen_lt height_continuous continuous_const)⟩

theorem cuspDefiner_smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cuspDefiner :=
  contMDiff_const.sub height_smooth

theorem cuspDefiner_regular (p : carrier.Carrier) (hp : cuspDefiner p = 0) :
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) cuspDefiner p ≠ 0 := by
  have hh : height p = -(1 / 4 : ℝ) := by
    change -(1 / 4 : ℝ) - height p = 0 at hp
    linarith
  have hreg : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) height p ≠ 0 :=
    carrier_height_regular p (by
      rw [hh]
      constructor <;> norm_num)
  have hderiv : HasDerivAt (fun t : ℝ => -(1 / 4 : ℝ) - t) (-1) (height p) := by
    have h := (hasDerivAt_const (x := height p) (c := (-(1 / 4) : ℝ))).sub
      (hasDerivAt_id (x := height p))
    convert h using 1
    · ext x
      simp
    · norm_num
  have h := DifferentialGeometry.mfderiv_comp_ne_zero_of_deriv_ne_zero
    (I := 𝓡∂ 3) (f := height) (φ := fun t : ℝ => -(1 / 4 : ℝ) - t)
    (p := p) (c := -1) hderiv (by norm_num) hreg
  have hfun : cuspDefiner = (fun t : ℝ => -(1 / 4 : ℝ) - t) ∘ height := rfl
  rw [hfun]
  exact h

theorem cuspNear_interior : (cuspNear : Set carrier.Carrier) ⊆ carrier.interior := by
  intro p hp
  exact (solidTorus_isInteriorPoint_iff p).mpr (hp.2.trans (by norm_num))

theorem cusp_near_eq : range RadialTorusCusp.cuspPiece.map ∩ cuspNear =
    {p | p ∈ cuspNear ∧ cuspDefiner p ≤ 0} := by
  change range RadialTorusCusp.cuspToCarrier ∩ cuspNear = {p | p ∈ cuspNear ∧ cuspDefiner p ≤ 0}
  rw [RadialTorusCusp.cuspToCarrier_range]
  ext p
  constructor
  · intro hp
    exact ⟨hp.2, sub_nonpos.mpr hp.1⟩
  · intro hp
    exact ⟨sub_nonpos.mp hp.2, hp.1⟩

theorem cuspEnd_map_false (t : Torus) :
    RadialTorusCusp.cuspPiece.map (cuspEnd false t) = boundary.torusMap 0 t := by
  rw [boundary_torusMap]
  apply Subtype.ext
  change cliffordSeamMap.{0} (t, -((GraphManifold.iccEnd false).val / 4)) =
    cliffordSeamMap.{0} (t, -halfZero.val 0)
  norm_num [GraphManifold.iccEnd, halfZero, DifferentialGeometry.Topology.ThreeManifold.halfSpacePoint]

theorem cuspEnd_map_range (b : Bool) :
    range (fun t => RadialTorusCusp.cuspPiece.map (cuspEnd b t)) =
      {p | height p = if b then -(1 / 4 : ℝ) else 0} := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact cuspEnd_height b t
  · intro hp
    have hc : -(1 / 4 : ℝ) ≤ height p := by
      rw [hp]
      cases b <;> norm_num
    let q : RadialTorusCusp.cuspSet := ⟨p.val, (bandDefiner_nonpos_iff (by norm_num)).mpr ⟨hc, p.property⟩⟩
    have hq : q ∈ range (cuspEnd b) := by
      rw [cuspEnd_range]
      exact hp
    obtain ⟨t, ht⟩ := hq
    refine ⟨t, ?_⟩
    change RadialTorusCusp.cuspToCarrier (cuspEnd b t) = p
    rw [ht]
    exact Subtype.ext rfl

theorem cusp_internal_eq :
    range (fun t => RadialTorusCusp.cuspPiece.map (cuspEnd true t)) =
      {p | p ∈ cuspNear ∧ cuspDefiner p = 0} := by
  rw [cuspEnd_map_range true]
  ext p
  constructor
  · intro hp
    have hh : height p = -(1 / 4 : ℝ) := hp
    refine ⟨?_, ?_⟩
    · change -(3 / 8 : ℝ) < height p ∧ height p < -(1 / 8 : ℝ)
      rw [hh]
      constructor <;> norm_num
    · exact sub_eq_zero.mpr hh.symm
  · intro hp
    exact (sub_eq_zero.mp hp.2).symm

def radialCuspCores : GraphManifold.Decomposition.CuspCores carrier boundary where
  ports := boundary_exhausted
  piece := fun _ => RadialTorusCusp.cuspPiece
  product := fun _ => RadialTorusCusp.cuspPieceProduct
  external_end := by
    intro b t
    have hb : b = 0 := Subsingleton.elim b 0
    subst b
    exact cuspEnd_map_false t
  collar_owned := by
    intro b p hp
    have hb : b = 0 := Subsingleton.elim b 0
    subst b
    change p ∈ range RadialTorusCusp.cuspToCarrier
    rw [RadialTorusCusp.cuspToCarrier_range]
    have hh := collar_target_height hp
    change -(1 / 4 : ℝ) ≤ height p
    exact le_trans (by norm_num : -(1 / 4 : ℝ) ≤ -(1 / 8)) hh.le
  collar_closure_off := by
    intro b
    have hb : b = 0 := Subsingleton.elim b 0
    subst b
    change Disjoint (closure (boundary.collar 0).target)
      (range fun t => RadialTorusCusp.cuspPiece.map (cuspEnd true t))
    rw [cuspEnd_map_range true]
    exact collar_closure_off_internal
  disjoint := by
    intro b b' hne
    exact (hne (Subsingleton.elim b b')).elim
  cuspFn := fun _ => cuspDefiner
  near := fun _ => cuspNear
  near_interior := fun _ => cuspNear_interior
  fn_smooth := fun _ => cuspDefiner_smooth.contMDiffOn
  fn_regular := fun _ x => fun _ => cuspDefiner_regular x
  internal_eq := fun _ => cusp_internal_eq
  near_eq := fun _ => cusp_near_eq
  internalModelFace := fun _ => cuspModelFace true
  internalModelFace_eq := fun _ => rfl
  externalModelFace := fun _ => cuspModelFace false
  externalModelFace_eq := fun _ => rfl
  modelFace_cases := fun _ F => (cuspModelFace_cases F).elim Or.inr Or.inl



end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialTorusCores

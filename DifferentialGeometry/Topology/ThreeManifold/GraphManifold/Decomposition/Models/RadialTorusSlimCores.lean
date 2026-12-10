module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialTorusCores
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialTorusCuspFaces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialTorusSlim

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialTorusSlimCores

open DifferentialGeometry.Topology.ThreeManifold.StandardSphere

def cuspToSlim : RadialTorusCusp.cuspSet ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ RadialTorusSlim.slimSet :=
  RadialTorusCusp.cuspProduct.symm.trans RadialTorusSlim.slimProduct

theorem cuspToSlim_boundary :
    cuspToSlim '' ((𝓡∂ 3).boundary RadialTorusCusp.cuspSet) = (𝓡∂ 3).boundary RadialTorusSlim.slimSet := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ((cuspToSlim.isLocalDiffeomorph q).isBoundaryPoint_iff (by simp)).mp hq
  · intro hp
    refine ⟨cuspToSlim.symm p, ?_, cuspToSlim.apply_symm_apply p⟩
    exact ((cuspToSlim.symm.isLocalDiffeomorph p).isBoundaryPoint_iff (by simp)).mp hp

def slimEnd (b : Bool) (t : Torus) : RadialTorusSlim.slimSet := RadialTorusSlim.slimProduct (t, GraphManifold.iccEnd b)

theorem cuspToSlim_end (b : Bool) (t : Torus) :
    cuspToSlim (cuspEnd b t) = slimEnd b t := by
  change RadialTorusSlim.slimProduct (RadialTorusCusp.cuspProduct.symm (RadialTorusCusp.cuspProduct (t, GraphManifold.iccEnd b))) = _
  rw [RadialTorusCusp.cuspProduct.symm_apply_apply]
  rfl

theorem cuspToSlim_end_range (b : Bool) :
    cuspToSlim '' range (cuspEnd b) = range (slimEnd b) := by
  rw [← range_comp]
  congr 1
  funext t
  exact cuspToSlim_end b t

def slimEndPoint (b : Bool) : RadialTorusSlim.slimSet := slimEnd b (1, 1)

theorem slimEnd_component (b : Bool) :
    connectedComponentIn ((𝓡∂ 3).boundary RadialTorusSlim.slimSet) (slimEndPoint b) =
      range (slimEnd b) := by
  have h := cuspToSlim.toHomeomorph.image_connectedComponentIn
    (cuspEnd_in_boundary b (mem_range_self (1, 1)))
  change cuspToSlim '' connectedComponentIn ((𝓡∂ 3).boundary RadialTorusCusp.cuspSet)
    (cuspEndPoint b) = connectedComponentIn
    (cuspToSlim '' ((𝓡∂ 3).boundary RadialTorusCusp.cuspSet)) (cuspToSlim (cuspEndPoint b)) at h
  rw [cuspEnd_component, cuspToSlim_end_range, cuspToSlim_boundary] at h
  change range (slimEnd b) = connectedComponentIn ((𝓡∂ 3).boundary RadialTorusSlim.slimSet)
    (cuspToSlim (cuspEnd b (1, 1))) at h
  rw [cuspToSlim_end] at h
  exact h.symm

theorem slimEnd_in_boundary (b : Bool) : range (slimEnd b) ⊆ (𝓡∂ 3).boundary RadialTorusSlim.slimSet := by
  rw [← cuspToSlim_end_range, ← cuspToSlim_boundary]
  exact image_mono (cuspEnd_in_boundary b)

def slimModelFace (b : Bool) : ModelBoundaryFace RadialTorusSlim.slimPiece :=
  ⟨range (slimEnd b), slimEndPoint b, slimEnd_in_boundary b (mem_range_self (1, 1)),
    (slimEnd_component b).symm⟩

theorem slimEnd_height (b : Bool) (t : Torus) :
    cliffordHeight (slimEnd b t).val = if b then -(1 / 2 : ℝ) else -(1 / 4 : ℝ) := by
  change cliffordHeight (cliffordSeam.{0} (RadialTorusSlim.slimParameter (t, GraphManifold.iccEnd b))) = _
  rw [RadialTorusSlim.slimParameter_height]
  cases b <;> norm_num [GraphManifold.iccEnd]

theorem slimEnd_range (b : Bool) :
    range (slimEnd b) =
      {p | cliffordHeight p.val = if b then -(1 / 2 : ℝ) else -(1 / 4 : ℝ)} := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact slimEnd_height b t
  · intro hp
    have htime : (RadialTorusSlim.slimProductInverse p).2 = GraphManifold.iccEnd b := by
      apply Subtype.ext
      change -1 - 4 * cliffordHeight p.val = (GraphManifold.iccEnd b).val
      rw [hp]
      cases b <;> norm_num [GraphManifold.iccEnd]
    refine ⟨(RadialTorusSlim.slimProductInverse p).1, ?_⟩
    change RadialTorusSlim.slimProductMap ((RadialTorusSlim.slimProductInverse p).1, GraphManifold.iccEnd b) = p
    rw [← htime]
    exact RadialTorusSlim.slimProduct_right p

theorem slim_boundary_iff {p : RadialTorusSlim.slimSet} :
    (𝓡∂ 3).IsBoundaryPoint p ↔
      cliffordHeight p.val = -(1 / 2 : ℝ) ∨ cliffordHeight p.val = -(1 / 4 : ℝ) := by
  erw [SmoothBoundaryAtlas.regularSublevel_isBoundaryPoint_iff (𝓡 3) (n := 2)
    finrank_euclideanSpace_fin
    (bandDefiner_smooth (-(1 / 2 : ℝ)) (-(1 / 4 : ℝ))) 0
    (bandDefiner_regular (-(1 / 2 : ℝ)) (-(1 / 4 : ℝ))
      (by norm_num) (by norm_num) (by norm_num))]
  exact bandDefiner_zero_iff

theorem slimModelFace_cases (F : ModelBoundaryFace RadialTorusSlim.slimPiece) :
    F = slimModelFace false ∨ F = slimModelFace true := by
  obtain ⟨p, hp, hF⟩ := F.property
  have hpoint : ∃ b : Bool, p ∈ range (slimEnd b) := by
    rcases (slim_boundary_iff (p := p)).mp hp with hlow | hhigh
    · exact ⟨true, (slimEnd_range true).symm ▸ hlow⟩
    · exact ⟨false, (slimEnd_range false).symm ▸ hhigh⟩
  obtain ⟨b, hb⟩ := hpoint
  have hsame : F = slimModelFace b := by
    apply Subtype.ext
    rw [hF]
    change connectedComponentIn ((𝓡∂ 3).boundary RadialTorusSlim.slimSet) p = range (slimEnd b)
    rw [← slimEnd_component b]
    exact (connectedComponentIn_eq (slimEnd_component b ▸ hb)).symm
  cases b
  · exact Or.inl hsame
  · exact Or.inr hsame

local instance radialTorusSlimCoresCarrierChartedSpace :
    ChartedSpace (EuclideanHalfSpace 3) carrier.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance radialTorusSlimCores_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ carrier.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

def radialZeros : ZeroDomains carrier where
  count := 0
  piece := fun i => Fin.elim0 i
  disjoint := fun i => Fin.elim0 i
  ratio := fun i => Fin.elim0 i
  near := fun i => Fin.elim0 i
  near_interior := fun i => Fin.elim0 i
  ratio_smooth := fun i => Fin.elim0 i
  ratio_regular := fun i => Fin.elim0 i
  zero_subset_near := fun i => Fin.elim0 i
  boundary_eq := fun i => Fin.elim0 i
  range_eq := fun i => Fin.elim0 i
  model := fun i => Fin.elim0 i

def slimModel : GraphManifold.SlimModel RadialTorusSlim.slimPiece := .torusInterval RadialTorusSlim.slimProduct

def slimLowerDefiner (p : carrier.Carrier) : ℝ := -(1 / 2 : ℝ) - height p

def slimLowerNear : TopologicalSpace.Opens carrier.Carrier :=
  ⟨{p | -(5 / 8 : ℝ) < height p ∧ height p < -(3 / 8 : ℝ)},
    (isOpen_lt continuous_const height_continuous).inter
      (isOpen_lt height_continuous continuous_const)⟩

theorem slimLowerNear_interior :
    (slimLowerNear : Set carrier.Carrier) ⊆ carrier.interior := by
  intro p hp
  exact (solidTorus_isInteriorPoint_iff p).mpr (hp.2.trans (by norm_num))

theorem slimLowerDefiner_smooth :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ slimLowerDefiner := contMDiff_const.sub RadialTorusCores.height_smooth

theorem slimLowerDefiner_regular (p : carrier.Carrier) (hp : slimLowerDefiner p = 0) :
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) slimLowerDefiner p ≠ 0 := by
  have hh : height p = -(1 / 2 : ℝ) := by
    change -(1 / 2 : ℝ) - height p = 0 at hp
    linarith
  have hreg : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) height p ≠ 0 :=
    RadialTorusCores.carrier_height_regular p (by
      rw [hh]
      constructor <;> norm_num)
  have hderiv : HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) - t) (-1) (height p) := by
    have h := (hasDerivAt_const (x := height p) (c := (-(1 / 2) : ℝ))).sub
      (hasDerivAt_id (x := height p))
    convert h using 1
    · ext x
      simp
    · norm_num
  have h := DifferentialGeometry.mfderiv_comp_ne_zero_of_deriv_ne_zero
    (I := 𝓡∂ 3) (f := height) (φ := fun t : ℝ => -(1 / 2 : ℝ) - t)
    (p := p) (c := -1) hderiv (by norm_num) hreg
  have hfun : slimLowerDefiner = (fun t : ℝ => -(1 / 2 : ℝ) - t) ∘ height := rfl
  rw [hfun]
  exact h

theorem slimLower_near_eq : range RadialTorusSlim.slimPiece.map ∩ slimLowerNear =
    {p | p ∈ slimLowerNear ∧ slimLowerDefiner p ≤ 0} := by
  change range RadialTorusSlim.slimToCarrier ∩ slimLowerNear =
    {p | p ∈ slimLowerNear ∧ slimLowerDefiner p ≤ 0}
  rw [RadialTorusSlim.slimToCarrier_range]
  ext p
  change ((-(1 / 2 : ℝ) ≤ height p ∧ height p ≤ -(1 / 4 : ℝ)) ∧
    (-(5 / 8 : ℝ) < height p ∧ height p < -(3 / 8 : ℝ))) ↔
    ((-(5 / 8 : ℝ) < height p ∧ height p < -(3 / 8 : ℝ)) ∧
      -(1 / 2 : ℝ) - height p ≤ 0)
  constructor
  · intro hp
    exact ⟨hp.2, sub_nonpos.mpr hp.1.1⟩
  · intro hp
    exact ⟨⟨sub_nonpos.mp hp.2, (lt_trans hp.1.2 (by norm_num)).le⟩, hp.1⟩

theorem slimEnd_map_range (b : Bool) :
    range (fun t => RadialTorusSlim.slimToCarrier (slimEnd b t)) =
      {p | height p = if b then -(1 / 2 : ℝ) else -(1 / 4 : ℝ)} := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact slimEnd_height b t
  · intro hp
    have hband : -(1 / 2 : ℝ) ≤ height p ∧ height p ≤ -(1 / 4 : ℝ) := by
      rw [hp]
      cases b <;> norm_num
    let q : RadialTorusSlim.slimSet := ⟨p.val, (bandDefiner_nonpos_iff (by norm_num)).mpr hband⟩
    have hq : q ∈ range (slimEnd b) := by
      rw [slimEnd_range]
      exact hp
    obtain ⟨t, ht⟩ := hq
    exact ⟨t, by change RadialTorusSlim.slimToCarrier (slimEnd b t) = p; rw [ht]; exact Subtype.ext rfl⟩

theorem slim_cusp_shared : RadialTorusSlim.slimPiece.map '' (slimModelFace false).1 =
    RadialTorusCusp.cuspPiece.map '' (RadialTorusCores.radialCuspCores.internalModelFace 0).1 := by
  change RadialTorusSlim.slimToCarrier '' range (slimEnd false) = RadialTorusCusp.cuspToCarrier '' range (cuspEnd true)
  rw [← range_comp, ← range_comp]
  change range (fun t => RadialTorusSlim.slimToCarrier (slimEnd false t)) =
    range (fun t => RadialTorusCusp.cuspToCarrier (cuspEnd true t))
  rw [slimEnd_map_range]
  change {p | height p = -(1 / 4 : ℝ)} =
    range (fun t => RadialTorusCusp.cuspPiece.map (cuspEnd true t))
  rw [RadialTorusCores.cuspEnd_map_range]
  rfl

def radialSlimModel (_ : Fin 1) : GraphManifold.SlimModel RadialTorusSlim.slimPiece := slimModel

def radialSlimKind (e : SlimEnd radialSlimModel) : Option (NeighbourFace radialZeros
    RadialTorusCores.radialCuspCores) :=
  if e.1.2 then none else some (.inr ⟨0, ⟨RadialTorusCores.radialCuspCores.internalModelFace 0, rfl⟩⟩)

theorem radialSlim_new_true (e : {e : SlimEnd radialSlimModel // radialSlimKind e = none}) :
    e.1.1.2 = true := by
  have he := e.property
  cases hb : e.1.1.2
  · simp [radialSlimKind, hb] at he
  · rfl

theorem slimLower_level : RadialTorusSlim.slimPiece.map '' slimModelEnd slimModel true =
    {p | p ∈ slimLowerNear ∧ slimLowerDefiner p = 0} := by
  change RadialTorusSlim.slimToCarrier '' range (slimEnd true) = _
  rw [← range_comp]
  change range (fun t => RadialTorusSlim.slimToCarrier (slimEnd true t)) = _
  rw [slimEnd_map_range]
  ext p
  change (height p = -(1 / 2 : ℝ)) ↔
    ((-(5 / 8 : ℝ) < height p ∧ height p < -(3 / 8 : ℝ)) ∧
      -(1 / 2 : ℝ) - height p = 0)
  constructor
  · intro hp
    rw [hp]
    norm_num
  · intro hp
    exact (sub_eq_zero.mp hp.2).symm

def radialSlims : SlimPieces carrier radialZeros RadialTorusCores.radialCuspCores where
  count := 1
  piece := fun _ => RadialTorusSlim.slimPiece
  model := radialSlimModel
  disjoint := by
    intro j j' hne
    exact (hne (Subsingleton.elim j j')).elim
  endFace := fun e => slimModelFace e.1.2
  endFace_eq := fun _ => rfl
  endFace_exhausted := by
    intro j F
    rcases slimModelFace_cases F with hfalse | htrue
    · exact ⟨false, trivial, hfalse.symm⟩
    · exact ⟨true, trivial, htrue.symm⟩
  endKind := radialSlimKind
  endFn := fun _ => slimLowerDefiner
  endNear := fun _ => slimLowerNear
  endNear_interior := fun _ => slimLowerNear_interior
  endFn_smooth := fun _ => slimLowerDefiner_smooth.contMDiffOn
  endFn_regular := fun _ p => Function.const (p ∈ slimLowerNear) (slimLowerDefiner_regular p)
  endFn_level := by
    intro e
    change RadialTorusSlim.slimPiece.map '' slimModelEnd slimModel e.1.1.2 = _
    rw [radialSlim_new_true]
    exact slimLower_level
  endFn_eq := fun _ => slimLower_near_eq

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialTorusSlimCores

module

public import DifferentialGeometry.Topology.Embedding.CrossModelInstances
public import DifferentialGeometry.Topology.Embedding.CrossModelPartial
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusEdgeProjection
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.DiskSmale
public import DifferentialGeometry.Topology.Embedding.LinearEquiv
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance edgeCellCarrierCharts : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance edgeCell_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

attribute [local instance] DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc
  DifferentialGeometry.Topology.Handle.closedCellIsManifold

def pair (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  a • EuclideanSpace.single 0 (1 : ℝ) + b • EuclideanSpace.single 1 (1 : ℝ)

@[simp] theorem pair_zero (a b : ℝ) : pair a b 0 = a := by simp [pair]

@[simp] theorem pair_one (a b : ℝ) : pair a b 1 = b := by simp [pair]

def coords23 : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => ofCoords (p.1 0) (p.1 1) p.2
      invFun := fun v => (pair (v 0) (v 1), v 2)
      map_add' := by
        intro p q
        ext i
        fin_cases i <;> simp [ofCoords]
      map_smul' := by
        intro c p
        ext i
        fin_cases i <;> simp [ofCoords]
      left_inv := by
        intro p
        refine Prod.ext ?_ ?_
        · ext i
          fin_cases i <;> simp
        · simp
      right_inv := by
        intro v
        ext i
        fin_cases i <;> simp }

theorem coords23_apply (v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    coords23 (v, t) = ofCoords (v 0) (v 1) t := rfl

def cellPt (w : ClosedCell 2) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ofCoords (w.val 0) (w.val 1) t

theorem rho2_cellPt (w : ClosedCell 2) (t : ℝ) :
    rho2 (cellPt w t) = ‖w.val‖ ^ 2 := by
  simp [rho2, cellPt, DifferentialGeometry.Geometry.Metric.Approximation.norm_sq_fin_two]

theorem rho2_cellPt_le (w : ClosedCell 2) (t : ℝ) : rho2 (cellPt w t) ≤ 1 := by
  rw [rho2_cellPt]
  have := w.2
  nlinarith [norm_nonneg w.val]

theorem cellPt_slice (t : ℝ) :
    IsSmoothEmbedding (𝓡∂ 2) (𝓡 3) ∞ (fun w : ClosedCell 2 => cellPt w t) := by
  have h := ((DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_closedCell_inclusion 1).graph
    (V := ℝ) (g := fun _ => t) contDiff_const).continuousLinearEquiv_comp coords23
  exact h

theorem edgeSlice_immersion (t : ℝ) :
    IsImmersion (𝓡∂ 2) (𝓡∂ 3) ∞
      (fun w : ClosedCell 2 => edgeChartW (cellPt w t)) :=
  IsImmersion.partialDiffeomorph_comp_toHalfSpace (halfSpaceBoundaryShift 0)
    halfSpaceBoundaryShift_two.1 halfSpaceBoundaryShift_two.2
    (cellPt_slice t).isImmersion edgeChartW (fun w => lt_of_le_of_lt (rho2_cellPt_le w t) (by norm_num))

theorem cellPt_injective (t : ℝ) : Injective fun w : ClosedCell 2 => cellPt w t := by
  intro w w' h
  have h0 : w.val 0 = w'.val 0 := by
    simpa [cellPt] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have h1 : w.val 1 = w'.val 1 := by
    simpa [cellPt] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  apply Subtype.ext
  ext i
  fin_cases i
  exacts [h0, h1]

theorem edgeToW_injOn : InjOn edgeToW {x | rho2 x < 4} := by
  intro x hx y hy h
  have h1 := congrArg (fun w : Wc.Carrier => edgeInv w.val) h
  simpa only [edgeToW, edgeInv_edgeMap hx, edgeInv_edgeMap hy] using h1

theorem edgeSlice_injective (t : ℝ) :
    Injective fun w : ClosedCell 2 => edgeToW (cellPt w t) := by
  intro w w' h
  exact cellPt_injective t (edgeToW_injOn (lt_of_le_of_lt (rho2_cellPt_le w t) (by norm_num))
    (lt_of_le_of_lt (rho2_cellPt_le w' t) (by norm_num)) h)

theorem edgeSlice_embedding (t : ℝ) :
    IsSmoothEmbedding (𝓡∂ 2) (𝓡∂ 3) ∞ (fun w : ClosedCell 2 => edgeToW (cellPt w t)) :=
  ⟨edgeSlice_immersion t,
    (((edgeSlice_immersion t).contMDiff.continuous).isClosedEmbedding
      (edgeSlice_injective t)).isEmbedding⟩

theorem exists_cell {y : Wc.Carrier} (hy : y ∈ edgeParent)
    (h1 : ‖sphereFirst y.val‖ ^ 2 ≤ 1 / 16) :
    ∃ w : ClosedCell 2, edgeToW (cellPt w (tOf (sphereSecond y.val))) = y := by
  have hlt := rho2_lt_of_target hy
  have hρ : rho2 (edgeInv y.val) ≤ 1 := by
    rw [rho2_edgeInv]
    linarith
  set x := edgeInv y.val with hx
  have hn : ‖pair (x 0) (x 1)‖ ≤ 1 := by
    have h : ‖pair (x 0) (x 1)‖ ^ 2 ≤ 1 := by
      rw [DifferentialGeometry.Geometry.Metric.Approximation.norm_sq_fin_two]
      simpa [rho2] using hρ
    nlinarith [norm_nonneg (pair (x 0) (x 1))]
  refine ⟨⟨pair (x 0) (x 1), hn⟩, ?_⟩
  have hc : cellPt ⟨pair (x 0) (x 1), hn⟩ (tOf (sphereSecond y.val)) = x := by
    ext i
    fin_cases i
    · simp [cellPt]
    · simp [cellPt]
    · simp [cellPt, hx, edgeInv_two]
  rw [hc]
  exact Subtype.ext (edgeMap_edgeInv hy)

def fibreSet (τ : ℝ) : Set Wc.Carrier :=
  {y | ∃ _ : y ∈ edgeParent, tOf (sphereSecond y.val) = τ ∧
    ‖sphereFirst y.val‖ ^ 2 ≤ 1 / 16}

theorem range_edgeSlice (τ : ℝ) :
    range (fun w : ClosedCell 2 => edgeToW (cellPt w τ)) = fibreSet τ := by
  ext y
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨edgeToW_mem_parent (lt_of_le_of_lt (rho2_cellPt_le w τ) (by norm_num)), ?_, ?_⟩
    · rw [tOf_edgeToW (lt_of_le_of_lt (rho2_cellPt_le w τ) (by norm_num))]
      simp [cellPt]
    · rw [sphereFirst_sq_edgeToW (lt_of_le_of_lt (rho2_cellPt_le w τ) (by norm_num)), rho2_cellPt]
      have := w.2
      nlinarith [norm_nonneg w.val]
  · rintro ⟨hy, ht, h1⟩
    obtain ⟨w, hw⟩ := exists_cell hy h1
    rw [ht] at hw
    exact ⟨w, hw⟩

def handleIncl : ClosedCell 2 × Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2) × ℝ :=
  Prod.map Subtype.val Subtype.val

theorem handleIncl_smooth :
    ContMDiff ((𝓡∂ 2).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ handleIncl := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact
    (DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_closedCell_inclusion 1).contMDiff
      |>.prodMap (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞))

theorem handleIncl_bijective (p : ClosedCell 2 × Icc (0 : ℝ) 1) :
    Bijective (mfderiv ((𝓡∂ 2).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)
      handleIncl p) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  have hi :=
    (DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_closedCell_inclusion 1).prodMap
      (isSmoothEmbedding_subtypeVal_Icc (x := (0 : ℝ)) (y := 1))
  exact DifferentialGeometry.Topology.Manifold.bijective_mfderiv_of_isImmersionAt
    ((𝓡∂ 2).prod (𝓡∂ 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) handleIncl p
    (hi.isImmersion.isImmersionAt p) (by simp)

def handleEuclid : ClosedCell 2 × Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 3) :=
  coords23 ∘ handleIncl

theorem handleEuclid_apply (p : ClosedCell 2 × Icc (0 : ℝ) 1) :
    handleEuclid p = cellPt p.1 p.2.val := rfl

theorem handleEuclid_smooth :
    ContMDiff ((𝓡∂ 2).prod (𝓡∂ 1)) (𝓡 3) ∞ handleEuclid :=
  coords23.contDiff.contMDiff.comp handleIncl_smooth

theorem handleEuclid_bijective (p : ClosedCell 2 × Icc (0 : ℝ) 1) :
    Bijective (mfderiv ((𝓡∂ 2).prod (𝓡∂ 1)) (𝓡 3) handleEuclid p) := by
  unfold handleEuclid
  rw [mfderiv_comp p (coords23.contDiff.contMDiff.mdifferentiableAt
    (show (∞ : ℕ∞ω) ≠ 0 by simp)) (handleIncl_smooth.mdifferentiableAt (by simp))]
  exact (coords23.toDiffeomorph.mfderivToContinuousLinearEquiv
    (by simp) (handleIncl p)).bijective.comp (handleIncl_bijective p)

theorem rho2_handleEuclid_lt (p : ClosedCell 2 × Icc (0 : ℝ) 1) :
    rho2 (handleEuclid p) < 4 :=
  lt_of_le_of_lt (rho2_cellPt_le p.1 p.2.val) (by norm_num)

def handleMap (p : ClosedCell 2 × Icc (0 : ℝ) 1) : Wc.Carrier :=
  edgeToW (handleEuclid p)

theorem handleMap_smooth :
    ContMDiff ((𝓡∂ 2).prod (𝓡∂ 1)) (𝓡∂ 3) ∞ handleMap :=
  edgeChartW.contMDiffOn.comp_contMDiff handleEuclid_smooth rho2_handleEuclid_lt

theorem handleMap_bijective (p : ClosedCell 2 × Icc (0 : ℝ) 1) :
    Bijective (mfderiv ((𝓡∂ 2).prod (𝓡∂ 1)) (𝓡∂ 3) handleMap p) :=
  bijective_mfderiv_comp_of_mdifferentiableAt (handleEuclid_smooth.mdifferentiableAt (by simp))
    ((edgeChartW.mdifferentiableAt (by simp) (rho2_handleEuclid_lt p)))
    (handleEuclid_bijective p)
    (PartialDiffeomorph.bijective_mfderiv_of_mem_source edgeChartW (rho2_handleEuclid_lt p))

theorem handleMap_injective : Injective handleMap := by
  intro p q h
  have h1 := edgeToW_injOn (rho2_handleEuclid_lt p) (rho2_handleEuclid_lt q) h
  have h2 : cellPt p.1 p.2.val = cellPt q.1 q.2.val := h1
  have h3 : p.2.val = q.2.val := by
    simpa [cellPt] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h2
  have h4 : p.1 = q.1 := by
    apply cellPt_injective p.2.val
    rw [h3] at h2 ⊢
    exact h2
  exact Prod.ext h4 (Subtype.ext h3)

def edgeHandle : EdgeHandle Wc where
  map := handleMap
  smooth := handleMap_smooth
  mfderiv_bijective := handleMap_bijective
  injective := handleMap_injective
  interior := by
    rintro _ ⟨p, rfl⟩
    exact edgeParent_interior (edgeToW_mem_parent (rho2_handleEuclid_lt p))

def handleSet : Set Wc.Carrier :=
  {y | ∃ _ : y ∈ edgeParent, tOf (sphereSecond y.val) ∈ Icc (0 : ℝ) 1 ∧
    ‖sphereFirst y.val‖ ^ 2 ≤ 1 / 16}

theorem range_handleMap : range handleMap = handleSet := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    have hp := rho2_handleEuclid_lt p
    have hs := sphereFirst_sq_edgeToW hp
    refine ⟨edgeToW_mem_parent hp, ?_, ?_⟩
    · rw [handleMap, tOf_edgeToW hp]
      have h2 : (handleEuclid p) 2 = p.2.val := by
        simp [handleEuclid_apply, cellPt]
      rw [h2]
      exact p.2.2
    · change ‖sphereFirst (edgeToW (handleEuclid p)).val‖ ^ 2 ≤ 1 / 16
      rw [hs, handleEuclid_apply, rho2_cellPt]
      have := p.1.2
      nlinarith [norm_nonneg p.1.val]
  · rintro ⟨hy, ht, h1⟩
    obtain ⟨w, hw⟩ := exists_cell hy h1
    exact ⟨(w, ⟨_, ht⟩), hw⟩

theorem handleMap_slice (t : Icc (0 : ℝ) 1) :
    (fun w : ClosedCell 2 => handleMap (w, t)) =
      fun w => edgeToW (cellPt w t.val) := rfl

def rimSet (τ : ℝ) : Set Wc.Carrier :=
  {y | ∃ _ : y ∈ edgeParent, tOf (sphereSecond y.val) = τ ∧
    ‖sphereFirst y.val‖ ^ 2 = 1 / 16}

theorem slice_rim (τ : ℝ) :
    (fun w : ClosedCell 2 => edgeToW (cellPt w τ)) '' diskRim = rimSet τ := by
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    have h1 := mem_diskRim_iff.1 hw
    refine ⟨edgeToW_mem_parent (lt_of_le_of_lt (rho2_cellPt_le w τ) (by norm_num)), ?_, ?_⟩
    · rw [tOf_edgeToW (lt_of_le_of_lt (rho2_cellPt_le w τ) (by norm_num))]
      simp [cellPt]
    · rw [sphereFirst_sq_edgeToW (lt_of_le_of_lt (rho2_cellPt_le w τ) (by norm_num)), rho2_cellPt, h1]
      norm_num
  · rintro ⟨hy, ht, h1⟩
    obtain ⟨w, hw⟩ := exists_cell hy h1.le
    rw [ht] at hw
    refine ⟨w, mem_diskRim_iff.2 ?_, hw⟩
    have h2 := sphereFirst_sq_edgeToW (lt_of_le_of_lt (rho2_cellPt_le w τ) (by norm_num))
    rw [hw, h1, rho2_cellPt] at h2
    have h3 : ‖w.val‖ ^ 2 = 1 := by linarith
    nlinarith [norm_nonneg w.val, w.2]

theorem edgeProj_eq_single {y : Wc.Carrier} (hy : y ∈ edgeParent) :
    edgeProj ⟨y, hy⟩ = EuclideanSpace.single (0 : Fin 1) (tOf (sphereSecond y.val)) := by
  ext i
  fin_cases i
  simpa using edgeProj_val ⟨y, hy⟩

theorem continuousOn_edgeToW : ContinuousOn edgeToW {x | rho2 x < 4} :=
  edgeChartW.contMDiffOn.continuousOn

theorem continuous_cellPt : Continuous fun p : ClosedCell 2 × ℝ => cellPt p.1 p.2 := by
  have hf : Continuous fun p : ClosedCell 2 × ℝ => ((p.1.val 0, p.1.val 1, p.2) : ℝ × ℝ × ℝ) :=
    ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_fst)).prodMk
      (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  exact contDiff_ofCoords.continuous.comp hf

theorem edgeProper (K : Set (EuclideanSpace ℝ (Fin 1))) (hK : IsCompact K) :
    IsCompact {y : Wc.Carrier | ∃ hy : y ∈ edgeParent, edgeProj ⟨y, hy⟩ ∈ K ∧
      edgeHeight ⟨y, hy⟩ ≤ edgeLevel} := by
  have hK' : IsCompact ((fun v : EuclideanSpace ℝ (Fin 1) => v 0) '' K) :=
    hK.image (EuclideanSpace.proj (0 : Fin 1)).continuous
  have hcomp : IsCompact ((fun p : ClosedCell 2 × ℝ => edgeToW (cellPt p.1 p.2)) ''
      (univ ×ˢ ((fun v : EuclideanSpace ℝ (Fin 1) => v 0) '' K))) :=
    (isCompact_univ.prod hK').image
      (continuousOn_edgeToW.comp_continuous continuous_cellPt
        (fun p => lt_of_le_of_lt (rho2_cellPt_le p.1 p.2) (by norm_num)))
  convert hcomp using 1
  ext y
  constructor
  · rintro ⟨hy, hk, hh⟩
    have h1 : ‖sphereFirst y.val‖ ^ 2 ≤ 1 / 16 := hh
    obtain ⟨w, hw⟩ := exists_cell hy h1
    refine ⟨(w, tOf (sphereSecond y.val)), ⟨mem_univ _, ?_⟩, hw⟩
    rw [edgeProj_eq_single] at hk
    exact ⟨_, hk, by simp⟩
  · rintro ⟨⟨w, τ⟩, ⟨-, v, hv, rfl⟩, rfl⟩
    have hp := (lt_of_le_of_lt (rho2_cellPt_le w (v 0)) (by norm_num) : rho2 (cellPt w (v 0)) < 4)
    refine ⟨edgeToW_mem_parent hp, ?_, ?_⟩
    · rw [edgeProj_eq_single, tOf_edgeToW hp]
      convert hv using 1
      ext i
      fin_cases i
      simp [cellPt]
    · change ‖sphereFirst (edgeToW (cellPt w (v 0))).val‖ ^ 2 ≤ 1 / 16
      rw [sphereFirst_sq_edgeToW hp, rho2_cellPt]
      have := w.2
      nlinarith [norm_nonneg w.val]

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

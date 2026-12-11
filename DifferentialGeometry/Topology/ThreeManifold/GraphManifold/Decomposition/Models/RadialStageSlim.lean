module

public import DifferentialGeometry.Topology.Manifold.MFDeriv.Surjectivity
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.DecompositionFromBundles
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialHeightLayout

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

local instance radialStageSlimCarrierChartedSpace :
    ChartedSpace (EuclideanHalfSpace 3) carrier.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance radialStageSlim_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ carrier.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

def radialSlimCoordinateLinearEquiv : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).symm

def radialSlimProj : C(radialCircleDomain, EuclideanSpace ℝ (Fin 1)) where
  toFun x := radialSlimCoordinateLinearEquiv (height x.1)
  continuous_toFun := radialSlimCoordinateLinearEquiv.continuous.comp (height_continuous.comp continuous_subtype_val)

theorem radialSlimProj_smooth : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ radialSlimProj :=
  (radialSlimCoordinateLinearEquiv.contDiff.contMDiff).comp (RadialTorusCores.height_smooth.comp contMDiff_subtype_val)

theorem radialSlimProj_submersion (x : radialCircleDomain) :
    Surjective (mfderiv (𝓡∂ 3) (𝓡 1) radialSlimProj x) := by
  have hreg := RadialTorusCores.carrier_height_regular x.1 ⟨x.2.1, x.2.2.trans zero_lt_one⟩
  have hsm : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun y : radialCircleDomain => height y.1) :=
    RadialTorusCores.height_smooth.comp contMDiff_subtype_val
  have hhd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y : radialCircleDomain => height y.1) x :=
    hsm.mdifferentiableAt (by decide)
  have hLs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (radialSlimCoordinateLinearEquiv : ℝ → EuclideanSpace ℝ (Fin 1)) :=
    radialSlimCoordinateLinearEquiv.contDiff.contMDiff
  have hL : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (radialSlimCoordinateLinearEquiv : ℝ → EuclideanSpace ℝ (Fin 1))
      (height x.1) := hLs.mdifferentiableAt (by decide)
  have hd : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (radialSlimCoordinateLinearEquiv : ℝ → EuclideanSpace ℝ (Fin 1)) (height x.1) =
      (radialSlimCoordinateLinearEquiv : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) := by
    rw [mfderiv_eq_fderiv]
    exact ContinuousLinearEquiv.fderiv radialSlimCoordinateLinearEquiv
  have hsurj :
      Surjective (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y : radialCircleDomain => height y.1) x) := by
    rw [DifferentialGeometry.mfderiv_restrict_open (I := 𝓡∂ 3) (J := 𝓘(ℝ, ℝ)) height
      radialCircleDomain x]
    exact Manifold.MFDeriv.surjective_of_ne_zero hreg
  have hmf : mfderiv (𝓡∂ 3) (𝓡 1) radialSlimProj x =
      (radialSlimCoordinateLinearEquiv : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).comp
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y : radialCircleDomain => height y.1) x) := by
    change mfderiv (𝓡∂ 3) (𝓡 1) ((radialSlimCoordinateLinearEquiv : ℝ → EuclideanSpace ℝ (Fin 1)) ∘
      fun y : radialCircleDomain => height y.1) x =
      (radialSlimCoordinateLinearEquiv : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).comp
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y : radialCircleDomain => height y.1) x)
    rw [mfderiv_comp x hL hhd, hd]
    rfl
  intro v
  obtain ⟨u, hu⟩ := hsurj (radialSlimCoordinateLinearEquiv.symm v)
  refine ⟨u, ?_⟩
  rw [hmf]
  change radialSlimCoordinateLinearEquiv (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y : radialCircleDomain => height y.1) x u) = v
  rw [hu]
  exact radialSlimCoordinateLinearEquiv.apply_symm_apply v

def radialSlimStage : SlimSubmersion carrier where
  Base := EuclideanSpace ℝ (Fin 1)
  parent := radialCircleDomain
  parent_interior := radialCircleBundle.domain_interior
  proj := radialSlimProj
  proj_smooth := radialSlimProj_smooth
  proj_submersion := radialSlimProj_submersion
  C₃ := univ
  slabImage := ∅
  facePoints := ∅

def radialSlimInterval : Set (EuclideanSpace ℝ (Fin 1)) :=
  radialSlimCoordinateLinearEquiv '' Icc (-(1 / 2 : ℝ)) (-(1 / 4 : ℝ))

theorem radialSlimInterval_compact : IsCompact radialSlimInterval :=
  isCompact_Icc.image radialSlimCoordinateLinearEquiv.continuous

theorem radialSlimInterval_preconnected : IsPreconnected radialSlimInterval :=
  (isPreconnected_Icc).image _ radialSlimCoordinateLinearEquiv.continuous.continuousOn

def radialStage : SmoothDecompositionGeometry carrier boundary :=
  SmoothDecompositionGeometry.ofBundles RadialTorusSlimCores.radialZeros RadialTorusCores.radialCuspCores radialSlimStage
    RadialEdgeBundle.radialEdgeBundle radialCircleBundle

def radialCut : CutChoice radialStage :=
  CutChoice.ofBundles RadialTorusSlimCores.radialZeros RadialTorusCores.radialCuspCores radialSlimStage RadialEdgeBundle.radialEdgeBundle
    radialCircleBundle ⟨(1 : Circle), mem_univ _⟩ radialSlimInterval radialSlimInterval radialSlimInterval_compact
    radialSlimInterval_compact (inter_univ _).symm
    (by
      change (∅ : Set (EuclideanSpace ℝ (Fin 1))) ∪ ∅ ⊆ interior radialSlimInterval
      simp)
    (disjoint_empty _)

theorem radialCut_slimSet : radialCut.slimSet = RadialTorusSlimCores.radialSlims.union := by
  rw [radial_slim_union, RadialTorusSlim.slimToCarrier_range]
  ext x
  constructor
  · rintro ⟨hx, t, ht, hte⟩
    have h : t = height x := radialSlimCoordinateLinearEquiv.injective hte
    rw [h] at ht
    exact ht
  · rintro ⟨hlo, hhi⟩
    refine ⟨⟨by linarith, by linarith⟩, height x, ⟨hlo, hhi⟩, rfl⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

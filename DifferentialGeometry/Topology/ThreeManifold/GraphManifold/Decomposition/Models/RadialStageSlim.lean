import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCornerRankKernel74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageOfBundles74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialHeightLayout

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RadialBand

local instance radialStageSlimCarrierChartedSpace :
    ChartedSpace (EuclideanHalfSpace 3) carrier.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance radialStageSlim_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ carrier.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

def e1Equiv74 : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).symm

def radialSlimProj74 : C(radialCircleDomain, EuclideanSpace ℝ (Fin 1)) where
  toFun x := e1Equiv74 (height x.1)
  continuous_toFun := e1Equiv74.continuous.comp (height_continuous.comp continuous_subtype_val)

theorem radialSlimProj74_smooth : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ radialSlimProj74 :=
  (e1Equiv74.contDiff.contMDiff).comp (height_smooth.comp contMDiff_subtype_val)

theorem radialSlimProj74_submersion (x : radialCircleDomain) :
    Surjective (mfderiv (𝓡∂ 3) (𝓡 1) radialSlimProj74 x) := by
  have hreg := carrier_height_regular x.1 ⟨x.2.1, x.2.2.trans zero_lt_one⟩
  have hsm : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun y : radialCircleDomain => height y.1) :=
    height_smooth.comp contMDiff_subtype_val
  have hhd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y : radialCircleDomain => height y.1) x :=
    hsm.mdifferentiableAt (by decide)
  have hLs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (e1Equiv74 : ℝ → EuclideanSpace ℝ (Fin 1)) :=
    e1Equiv74.contDiff.contMDiff
  have hL : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (e1Equiv74 : ℝ → EuclideanSpace ℝ (Fin 1))
      (height x.1) := hLs.mdifferentiableAt (by decide)
  have hd : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (e1Equiv74 : ℝ → EuclideanSpace ℝ (Fin 1)) (height x.1) =
      (e1Equiv74 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) := by
    rw [mfderiv_eq_fderiv]
    exact ContinuousLinearEquiv.fderiv e1Equiv74
  have hsurj :
      Surjective (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y : radialCircleDomain => height y.1) x) := by
    rw [DifferentialGeometry.mfderiv_restrict_open (I := 𝓡∂ 3) (J := 𝓘(ℝ, ℝ)) height
      radialCircleDomain x]
    exact surjective_of_ne_zero hreg
  have hmf : mfderiv (𝓡∂ 3) (𝓡 1) radialSlimProj74 x =
      (e1Equiv74 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).comp
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y : radialCircleDomain => height y.1) x) := by
    change mfderiv (𝓡∂ 3) (𝓡 1) ((e1Equiv74 : ℝ → EuclideanSpace ℝ (Fin 1)) ∘
      fun y : radialCircleDomain => height y.1) x =
      (e1Equiv74 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).comp
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y : radialCircleDomain => height y.1) x)
    rw [mfderiv_comp x hL hhd, hd]
    rfl
  intro v
  obtain ⟨u, hu⟩ := hsurj (e1Equiv74.symm v)
  refine ⟨u, ?_⟩
  rw [hmf]
  change e1Equiv74 (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y : radialCircleDomain => height y.1) x u) = v
  rw [hu]
  exact e1Equiv74.apply_symm_apply v

def radialSlimStage74 : SlimStage74 carrier where
  Base := EuclideanSpace ℝ (Fin 1)
  parent := radialCircleDomain
  parent_interior := radialCircleBundle.domain_interior
  proj := radialSlimProj74
  proj_smooth := radialSlimProj74_smooth
  proj_submersion := radialSlimProj74_submersion
  C₃ := univ
  slabImage := ∅
  facePoints := ∅

def radialSlimInterval : Set (EuclideanSpace ℝ (Fin 1)) :=
  e1Equiv74 '' Icc (-(1 / 2 : ℝ)) (-(1 / 4 : ℝ))

theorem radialK3_74_compact : IsCompact radialSlimInterval :=
  isCompact_Icc.image e1Equiv74.continuous

theorem radialK3_74_connected : IsPreconnected radialSlimInterval :=
  (isPreconnected_Icc).image _ e1Equiv74.continuous.continuousOn

def radialStage74 : SmoothStageGeometry74 carrier boundary :=
  SmoothStageGeometry74.ofBundles74 radialZeros radialCuspCores radialSlimStage74
    radialEdgeBundle radialCircleBundle

def radialCut74 : StageCutChoice74 radialStage74 :=
  StageCutChoice74.ofBundles74 radialZeros radialCuspCores radialSlimStage74 radialEdgeBundle
    radialCircleBundle ⟨(1 : Circle), mem_univ _⟩ radialSlimInterval radialSlimInterval radialK3_74_compact
    radialK3_74_compact (inter_univ _).symm
    (by
      change (∅ : Set (EuclideanSpace ℝ (Fin 1))) ∪ ∅ ⊆ interior radialSlimInterval
      simp)
    (disjoint_empty _)

theorem radialCut74_slimSet : radialCut74.slimSet = radialSlims.union := by
  rw [radial_slim_union, slimToCarrier_range]
  ext x
  constructor
  · rintro ⟨hx, t, ht, hte⟩
    have h : t = height x := e1Equiv74.injective hte
    rw [h] at ht
    exact ht
  · rintro ⟨hlo, hhi⟩
    refine ⟨⟨by linarith, by linarith⟩, height x, ⟨hlo, hhi⟩, rfl⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RadialBand

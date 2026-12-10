module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MiddleSphereSliceEmbedding.Defs
public import DifferentialGeometry.Analysis.Calculus.RealInequalities
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildCarrierCollaredStarCover
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingComposition
public import DifferentialGeometry.Analysis.Calculus.ContinuousLinearMapLocality

public section

set_option autoImplicit false

noncomputable section

open Set Topology Manifold Function Filter
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

@[simp] theorem middleSphereSlice_apply (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :
    middleSphereSlice y = (y, middleLevel) := rfl

theorem injective_middleSphereSlice : Injective middleSphereSlice := by
  intro y₁ y₂ h
  simpa [middleSphereSlice] using congrArg Prod.fst h

theorem isEmbedding_middleSphereSlice : IsEmbedding middleSphereSlice :=
  isEmbedding_prodMkLeft middleLevel

theorem contMDiff_middleSphereSlice :
    ContMDiff (𝓡 2) ((𝓡 2).prod (𝓡∂ 1)) ∞ middleSphereSlice :=
  contMDiff_id.prodMk contMDiff_const

theorem range_middleSphereSlice :
    range middleSphereSlice = {z : DifferentialGeometry.Topology.ThreeManifold.TubeDomain | z.2.1 = 0} := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    rfl
  · intro hz
    exact ⟨z.1, Prod.ext rfl (Subtype.ext (by simpa [middleLevel] using hz.symm))⟩

theorem chartAt_middleLevel_apply :
    (chartAt (EuclideanHalfSpace 1) middleLevel) middleLevel =
      ⟨WithLp.toLp 2 (fun _ => (2 : ℝ)), by norm_num⟩ := by
  rw [Icc_chartedSpaceChartAt_of_le_top (z := middleLevel) (by norm_num [middleLevel])]
  simp [IccLeftChart_apply, middleLevel]

theorem chartAt_middleLevel_extend_apply :
    ((chartAt (EuclideanHalfSpace 1) middleLevel).extend (𝓡∂ 1)) middleLevel =
      WithLp.toLp 2 (fun _ => (2 : ℝ)) := by
  rw [OpenPartialHomeomorph.extend_coe, Function.comp_apply, chartAt_middleLevel_apply]
  rfl

theorem chartAt_middleLevel_extend_ne_zero :
    ((chartAt (EuclideanHalfSpace 1) middleLevel).extend (𝓡∂ 1)) middleLevel ≠ 0 := by
  rw [chartAt_middleLevel_extend_apply]
  intro h
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h

namespace TubeSystem

variable {M : Type*} [TopologicalSpace M] (T : DifferentialGeometry.Topology.ThreeManifold.TubeSystem M)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.TubeSystem.middleSphere_eq_image_middleSphereSlice (a : T.Index) :
    T.middleSphere a = T.tube a '' range middleSphereSlice := by
  rw [range_middleSphereSlice]
  rfl

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.TubeSystem.range_tube_middleSphereSlice (a : T.Index) :
    range (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => T.tube a (middleSphereSlice y)) = T.middleSphere a := by
  rw [show (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => T.tube a (middleSphereSlice y)) =
      (T.tube a) ∘ middleSphereSlice from rfl,
    Set.range_comp, range_middleSphereSlice]
  rfl

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.TubeSystem.isEmbedding_tube_middleSphereSlice (a : T.Index) :
    IsEmbedding (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => T.tube a (middleSphereSlice y)) :=
  (T.embedding a).comp isEmbedding_middleSphereSlice

section Smooth

variable [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.TubeSystem.contMDiff_tube_middleSphereSlice (a : T.Index)
    (hsm : IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (T.tube a)) :
    ContMDiff (𝓡 2) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => T.tube a (middleSphereSlice y)) :=
  hsm.contMDiff.comp contMDiff_middleSphereSlice

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.TubeSystem.isSmoothEmbedding_tube_middleSphereSlice
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (T.tube a))
    (hslice : DifferentialGeometry.Topology.ThreeManifold.TubeSystem.middleSphereSliceSmoothEmbedding) (a : T.Index) :
    IsSmoothEmbedding (𝓡 2) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => T.tube a (middleSphereSlice y)) :=
  IsSmoothEmbedding.comp (I := 𝓡 2) (J := (𝓡 2).prod (𝓡∂ 1)) (J' := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (f := middleSphereSlice) (g := fun z => T.tube a z) (hsm a) hslice (by decide)

end Smooth

end TubeSystem

theorem not_exists_eqOn_canonicalProductChart (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (equiv : (EuclideanSpace ℝ (Fin 2) × F) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))) :
    ¬ EqOn ((((chartAt (EuclideanSpace ℝ (Fin 2)) y).prod
            (chartAt (EuclideanHalfSpace 1) middleLevel)).extend ((𝓡 2).prod (𝓡∂ 1))) ∘
          middleSphereSlice ∘
          (((chartAt (EuclideanSpace ℝ (Fin 2)) y).extend (𝓡 2)).symm))
        (fun z => equiv (z, 0))
        (((chartAt (EuclideanSpace ℝ (Fin 2)) y).extend (𝓡 2)).target) := by
  intro h
  let χ := chartAt (EuclideanSpace ℝ (Fin 2)) y
  let e := chartAt (EuclideanHalfSpace 1) middleLevel
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))).comp
      ((equiv : (EuclideanSpace ℝ (Fin 2) × F) →L[ℝ]
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) F))
  have hconst : ∀ z ∈ (χ.extend (𝓡 2)).target, D z = (e.extend (𝓡∂ 1)) middleLevel := by
    intro z hz
    have hw : ((χ.extend (𝓡 2)).symm z) ∈ χ.source := by
      have hm := (χ.extend (𝓡 2)).map_target hz
      rwa [χ.extend_source] at hm
    have hmem_pair : (((χ.extend (𝓡 2)).symm z), middleLevel) ∈ (χ.prod e).source :=
      ⟨hw, mem_chart_source _ _⟩
    have hval : ((χ.prod e).extend ((𝓡 2).prod (𝓡∂ 1)))
        ((χ.extend (𝓡 2)).symm z, middleLevel) = (z, (e.extend (𝓡∂ 1)) middleLevel) := by
      rw [OpenPartialHomeomorph.extend_prod χ e, PartialEquiv.prod_coe]
      exact Prod.ext ((χ.extend (𝓡 2)).right_inv hz) rfl
    have hz'' : ((χ.prod e).extend ((𝓡 2).prod (𝓡∂ 1)))
        ((χ.extend (𝓡 2)).symm z, middleLevel) = equiv (z, 0) := by
      simpa only [Function.comp_apply, middleSphereSlice_apply] using h hz
    rw [hval] at hz''
    have hsnd := congrArg Prod.snd hz''
    simpa [D] using hsnd.symm
  have hmem : (χ.extend (𝓡 2)).target ∈ 𝓝 ((χ.extend (𝓡 2)) y) :=
    χ.isOpen_extend_target.mem_nhds (by
      rw [χ.extend_target_eq_image_source]
      exact mem_image_of_mem _ (mem_chart_source _ y))
  refine chartAt_middleLevel_extend_ne_zero ?_
  simpa only [e] using DifferentialGeometry.Analysis.Calculus.continuousLinearMap_eq_zero_of_eqOn_of_mem_nhds hmem hconst

namespace SmoothCutCapTransition

variable {P Q D N : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (E : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P Q D N)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.childCoreSimplyConnectedOfParent_of_componentwisePuncturedCoreOfParent
    (h : E.ComponentwisePuncturedCoreOfParent) : E.childCoreSimplyConnectedOfParent :=
  fun c hpar => E.simplyConnectedSpace_childCore_of_puncturedCoreComponent c (h c hpar)

end SmoothCutCapTransition

end DifferentialGeometry.RicciFlow.Surgery.Topology

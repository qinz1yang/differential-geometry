module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopArcSmooth
public import DifferentialGeometry.Topology.Manifold.Immersion
public import DifferentialGeometry.Topology.Manifold.Interval.Embedding

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Metric Manifold DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

private def arcRecover (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (3 / 5 - Complex.arg (modelPlaneComplex z) / modelAngleScale 1) / (6 / 5)

private theorem arcRecover_left (t : Set.Icc (0 : ℝ) 1) :
    arcRecover (loopBallArcBase t).val = t.val := by
  unfold arcRecover
  rw [loopBallArcBase_arg]
  have hk := modelAngleScale_pos (by norm_num : 0 < 1)
  have hd : (-modelAngleScale 1 * GraphManifold.latitudeHeight t) / modelAngleScale 1 =
      -GraphManifold.latitudeHeight t := by
    rw [div_eq_iff hk.ne']
    ring
  rw [hd]
  unfold GraphManifold.latitudeHeight
  ring

private theorem arcRecover_smooth (t : Set.Icc (0 : ℝ) 1) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ arcRecover (loopBallArcBase t).val := by
  have harg : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) =>
      Complex.arg (modelPlaneComplex z)) (loopBallArcBase t).val :=
    (DifferentialGeometry.Topology.contDiffAt_arg_of_mem_slitPlane
      (loopBallArcBase_slit t)).comp _
      modelPlaneComplex.toContinuousLinearEquiv.contDiff.contDiffAt
  exact ((contDiffAt_const.sub (harg.div_const _)).div_const _).contMDiffAt

private theorem arcAmbient_smooth : ContMDiff (𝓡∂ 1) (𝓡 2) ∞
    (fun t : Set.Icc (0 : ℝ) 1 => (loopBallArcBase t).val) :=
  (ContMDiff.subtypeVal_comp_iff loopCircleBase _).mpr loopBallArcBase_smooth

private theorem arcAmbient_embedding : IsSmoothEmbedding (𝓡∂ 1) (𝓡 2) ∞
    (fun t : Set.Icc (0 : ℝ) 1 => (loopBallArcBase t).val) := by
  have hinj : Injective (fun t : Set.Icc (0 : ℝ) 1 => (loopBallArcBase t).val) :=
    fun _ _ he => loopBallArcBase_injective (Subtype.ext he)
  refine DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_Icc_of_injective_of_injective_mfderiv
    arcAmbient_smooth hinj ?_
  intro t
  have hleft : arcRecover ∘ (fun t : Set.Icc (0 : ℝ) 1 => (loopBallArcBase t).val) =
      (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) := funext arcRecover_left
  refine DifferentialGeometry.Topology.Manifold.mfderiv_injective_of_comp_eq_of_injective
    (arcAmbient_smooth.mdifferentiableAt (by simp))
    ((arcRecover_smooth t).mdifferentiableAt (by simp))
    (Filter.EventuallyEq.of_eq hleft) ?_
  exact ((isImmersionOfComplement_subtypeVal_Icc
    (x := (0 : ℝ)) (y := 1) (n := ∞)).isImmersion.isImmersionAt t).mfderiv_injective
    (by simp)

private def arcRetarget : PartialDiffeomorph (𝓡 2) (𝓡 2)
    (EuclideanSpace ℝ (Fin 2)) loopCircleBase ∞ :=
  (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal
    loopCircleBase loopCircleBase_nonempty).symm

private theorem arcRetarget_source : arcRetarget.source = loopCircleBase :=
  TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target
    loopCircleBase loopCircleBase_nonempty

private theorem arcRetarget_apply (z : loopCircleBase) : arcRetarget z.val = z := by
  let φ : PartialDiffeomorph (𝓡 2) (𝓡 2) loopCircleBase
      (EuclideanSpace ℝ (Fin 2)) ∞ :=
    DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal
      loopCircleBase loopCircleBase_nonempty
  have he : φ.source = Set.univ :=
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source
      loopCircleBase loopCircleBase_nonempty
  exact φ.left_inv (he.symm ▸ Set.mem_univ z)

theorem loopBallArcBase_embedding : IsSmoothEmbedding (𝓡∂ 1) (𝓡 2) ∞ loopBallArcBase := by
  have hs : range (fun t : Set.Icc (0 : ℝ) 1 => (loopBallArcBase t).val) ⊆
      arcRetarget.source := by
    rintro z ⟨t, rfl⟩
    rw [arcRetarget_source]
    exact (loopBallArcBase t).property
  have he := DifferentialGeometry.Topology.isSmoothEmbedding_comp_partialDiffeomorph
    arcRetarget arcAmbient_embedding hs
  have hf : arcRetarget ∘ (fun t : Set.Icc (0 : ℝ) 1 => (loopBallArcBase t).val) =
      loopBallArcBase := funext fun t => arcRetarget_apply (loopBallArcBase t)
  rw [hf] at he
  exact he

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

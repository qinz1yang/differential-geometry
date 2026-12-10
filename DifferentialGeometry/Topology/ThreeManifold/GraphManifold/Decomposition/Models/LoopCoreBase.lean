module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopCoreFace
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopRegion
public import DifferentialGeometry.Topology.Manifold.Immersion

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Metric Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

def coreBaseRadius : ℝ := Real.sqrt (1 / 8)

def loopCoreBaseCircle (θ : Circle) : loopCircleBase :=
  ⟨coreBaseRadius • planeOfCircle θ, by
    have hr : (0 : ℝ) < coreBaseRadius := Real.sqrt_pos.mpr (by norm_num)
    have hs : coreBaseRadius ^ 2 = 1 / 8 := Real.sq_sqrt (by norm_num)
    change ‖coreBaseRadius • planeOfCircle θ‖ < 1
    rw [norm_smul, Real.norm_of_nonneg hr.le, planeOfCircle,
      LinearIsometryEquiv.norm_map, Circle.norm_coe, mul_one]
    nlinarith [hs]⟩

private def coreBaseInverse (z : loopCircleBase) : Circle :=
  unitOf (SolidTorus.modelPlaneComplex z.val)

theorem loopCoreBaseCircle_norm (θ : Circle) : ‖(loopCoreBaseCircle θ).val‖ ^ 2 = 1 / 8 := by
  have hr : (0 : ℝ) < coreBaseRadius := Real.sqrt_pos.mpr (by norm_num)
  have hs : coreBaseRadius ^ 2 = 1 / 8 := Real.sq_sqrt (by norm_num)
  change ‖coreBaseRadius • planeOfCircle θ‖ ^ 2 = 1 / 8
  rw [norm_smul, Real.norm_of_nonneg hr.le, planeOfCircle,
    LinearIsometryEquiv.norm_map, Circle.norm_coe, mul_one, hs]

theorem loopCoreBaseCircle_smooth : ContMDiff (𝓡 1) (𝓡 2) ∞ loopCoreBaseCircle := by
  apply (ContMDiff.subtypeVal_comp_iff loopCircleBase _).mp
  change ContMDiff (𝓡 1) (𝓡 2) ∞ (fun θ : Circle => coreBaseRadius • planeOfCircle θ)
  have hr : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun _ : Circle => coreBaseRadius) :=
    contMDiff_const
  exact hr.smul
    (SolidTorus.modelPlaneComplex.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp
      contMDiff_circle_coe)

theorem loopCoreBaseCircle_embedding : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ loopCoreBaseCircle := by
  have hi (θ : Circle) : coreBaseInverse (loopCoreBaseCircle θ) = θ := by
    have hr : (0 : ℝ) < coreBaseRadius := Real.sqrt_pos.mpr (by norm_num)
    change unitOf (SolidTorus.modelPlaneComplex (coreBaseRadius • planeOfCircle θ)) = θ
    rw [map_smul, SolidTorus.modelPlaneComplex, planeOfCircle, LinearIsometryEquiv.symm_apply_apply]
    exact unitOf_smul hr θ
  have hc : coreBaseInverse ∘ loopCoreBaseCircle = id := funext hi
  have hinj : Injective loopCoreBaseCircle := by
    intro θ θ' h
    have hh := congrArg coreBaseInverse h
    rwa [hi, hi] at hh
  refine ⟨DifferentialGeometry.Topology.Manifold.isImmersion_of_injective_mfderiv
    (by simp) loopCoreBaseCircle_smooth ?_,
    loopCoreBaseCircle_smooth.continuous.isClosedEmbedding hinj |>.isEmbedding⟩
  intro θ
  have hne : SolidTorus.modelPlaneComplex (loopCoreBaseCircle θ).val ≠ 0 := by
    rw [← SolidTorus.modelPlaneComplex.map_zero]
    apply SolidTorus.modelPlaneComplex.injective.ne
    have hn := loopCoreBaseCircle_norm θ
    intro hz
    rw [hz, norm_zero] at hn
    norm_num at hn
  have hzSmooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞
      (fun z : loopCircleBase => SolidTorus.modelPlaneComplex z.val) :=
    SolidTorus.modelPlaneComplex.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_subtype_val
  have hd : ContMDiffAt (𝓡 2) (𝓡 1) ∞ coreBaseInverse (loopCoreBaseCircle θ) :=
    (contMDiffOn_unitOf.contMDiffAt (isOpen_ne.mem_nhds hne)).comp
      (loopCoreBaseCircle θ) hzSmooth.contMDiffAt
  exact DifferentialGeometry.Topology.Manifold.mfderiv_injective_of_leftInverse
    (loopCoreBaseCircle_smooth.mdifferentiableAt (by simp))
    (hd.mdifferentiableAt (by simp))
    (Filter.EventuallyEq.of_eq hc)

theorem loopCoreBaseCircle_image : Subtype.val '' Set.range loopCoreBaseCircle =
    {z : EuclideanSpace ℝ (Fin 2) | ‖z‖ ^ 2 = 1 / 8} := by
  ext z
  constructor
  · rintro ⟨w, ⟨θ, rfl⟩, rfl⟩
    exact loopCoreBaseCircle_norm θ
  · intro hz
    have hn : ‖z‖ = coreBaseRadius := by
      have hr : (0 : ℝ) < coreBaseRadius := Real.sqrt_pos.mpr (by norm_num)
      have hs : coreBaseRadius ^ 2 = 1 / 8 := Real.sq_sqrt (by norm_num)
      change ‖z‖ ^ 2 = 1 / 8 at hz
      nlinarith [norm_nonneg z]
    refine ⟨loopCoreBaseCircle (unitOf (SolidTorus.modelPlaneComplex z)), mem_range_self _, ?_⟩
    change coreBaseRadius • planeOfCircle (unitOf (SolidTorus.modelPlaneComplex z)) = z
    apply SolidTorus.modelPlaneComplex.injective
    rw [map_smul, SolidTorus.modelPlaneComplex, planeOfCircle, LinearIsometryEquiv.symm_apply_apply]
    rw [← hn, ← SolidTorus.modelPlaneComplex.norm_map]
    exact norm_smul_unitOf (SolidTorus.modelPlaneComplex z)

theorem loopComplementFace_projection :
    loopComplementFace = loopCircleLift (Set.range loopCoreBaseCircle) := by
  rw [loopCircleLift_orbits, loopCoreBaseCircle_image, loopComplementFace_height]
  ext p
  constructor
  · intro hp
    have hne : sphereFirst p ≠ 0 := by
      have hh := norm_sphereFirst_sq_eq p
      rw [hp] at hh
      intro hz
      rw [hz, norm_zero] at hh
      norm_num at hh
    refine ⟨loopCircleCoordinates.symm p, ⟨?_, trivial⟩,
      loopCircleCoordinates.right_inv hne⟩
    rw [loopCircleCoordinates_inverse]
    change ‖SolidTorus.modelPlaneComplex.symm (sphereSecond p)‖ ^ 2 = 1 / 8
    rw [SolidTorus.modelPlaneComplex.symm.norm_map, norm_sphereSecond_sq_eq, hp]
    norm_num
  · rintro ⟨⟨z, θ⟩, hz, rfl⟩
    have hnorm : ‖z‖ ^ 2 = 1 / 8 := hz.1
    have hs : ‖z‖ < 1 := by nlinarith [norm_nonneg z]
    have hh := norm_sphereSecond_sq_eq (loopCircleCoordinates (z, θ))
    rw [loopCircleCoordinates_second (p := (z, θ)) hs, SolidTorus.modelPlaneComplex.norm_map] at hh
    change cliffordHeight (loopCircleCoordinates (z, θ)) = 3 / 4
    dsimp only [Prod.fst] at hh
    linarith

theorem loopCoreBaseCircle_rounding (θ : Circle) :
    loopCircleBaseRounding (loopCoreBaseCircle θ) = 0 :=
  loopShellRounding_zero_iff.mpr (Or.inr (loopCoreBaseCircle_norm θ))

theorem loopCoreBaseCircle_cornerBase (θ : Circle) :
    loopCoreBaseCircle θ ∈ loopCircleCornerBase := by
  left
  exact (loopCoreBaseCircle_rounding θ).le

theorem loopComplementFace_closed : IsClosed loopComplementFace := by
  rw [loopComplementFace_height]
  exact isClosed_eq contMDiff_cliffordHeight.continuous continuous_const

theorem loopComplementFace_nonempty : loopComplementFace.Nonempty := by
  rw [← loopComplementFaceMap_range]
  exact Set.range_nonempty _

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

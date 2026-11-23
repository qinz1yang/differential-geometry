module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopArcOrbit

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Metric Manifold DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem loopBallArcHeight_smooth : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ GraphManifold.latitudeHeight :=
  contMDiff_const.add (contMDiff_const.mul contMDiff_subtypeVal_Icc)

private def arcSmoothRadius (t : Set.Icc (0 : ℝ) 1) : ℝ :=
  Real.sqrt (1 - GraphManifold.latitudeHeight t ^ 2)

private theorem arcSmoothRadius_pos (t : Set.Icc (0 : ℝ) 1) : 0 < arcSmoothRadius t := by
  apply Real.sqrt_pos.mpr
  have ht := loopBallArcHeight_bounds t
  have hsq : GraphManifold.latitudeHeight t ^ 2 ≤ (3 / 5 : ℝ) ^ 2 := by
    have habs : |GraphManifold.latitudeHeight t| ≤ 3 / 5 := abs_le.mpr ⟨by linarith only [ht.1], ht.2⟩
    calc GraphManifold.latitudeHeight t ^ 2 = |GraphManifold.latitudeHeight t| ^ 2 := (sq_abs _).symm
      _ ≤ (3 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
  linarith only [hsq]

private theorem arcSmoothRadius_smooth : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ arcSmoothRadius := by
  intro t
  have hp : 0 < 1 - GraphManifold.latitudeHeight t ^ 2 := Real.sqrt_pos.mp (arcSmoothRadius_pos t)
  exact (Real.contDiffAt_sqrt hp.ne').contMDiffAt.comp t
    (contMDiff_const.sub (loopBallArcHeight_smooth.pow 2)).contMDiffAt

theorem loopBallArcImageRadius_smooth : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞
    loopBallArcImageRadius := by
  have hp : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun t : Set.Icc (0 : ℝ) 1 => (arcSmoothRadius t ^ 2, GraphManifold.latitudeHeight t)) :=
    (arcSmoothRadius_smooth.pow 2).prodMk_space loopBallArcHeight_smooth
  have hr := (contDiff_ballRatioSq (by norm_num : (0 : ℝ) < 1 / 16)
    (by norm_num : (1 / 16 : ℝ) ≤ 1 / 8)).contMDiff.comp hp
  exact arcSmoothRadius_smooth.mul hr

private def arcSlabChart : PartialDiffeomorph 𝓘(ℝ, ModelSpace) (𝓡 3)
    ModelSpace SphereCarrier.{0} ∞ := modelSphereChart (by norm_num : 0 < 1) (-2)

private theorem arcSlabSource (t : Set.Icc (0 : ℝ) 1) :
    (loopBallArcImageRadius t • planeOfCircle 1, -GraphManifold.latitudeHeight t) ∈ arcSlabChart.source := by
  rw [arcSlabChart, modelSphereChart_source]
  dsimp only [modelSlab, mem_ofPred_eq, Prod.fst, Prod.snd]
  simp only [Nat.cast_one]
  have ht := loopBallArcHeight_bounds t
  have hpos : 0 < loopBallArcImageRadius t :=
    mul_pos
      (Real.sqrt_pos.mpr (by
        nlinarith [mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)]))
      (ballRatioSq_pos (by norm_num) (by norm_num) _ _)
  constructor
  · rw [norm_smul, Real.norm_of_nonneg hpos.le, planeOfCircle,
      LinearIsometryEquiv.norm_map, Circle.norm_coe, mul_one]
    exact lt_of_le_of_lt (loopBallArcImageRadius_le t) (by norm_num)
  · constructor <;> linarith only [ht.1, ht.2]

private theorem arcModel_smooth : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ModelSpace) ∞
    (fun t : Set.Icc (0 : ℝ) 1 =>
      (loopBallArcImageRadius t • planeOfCircle 1, -GraphManifold.latitudeHeight t)) := by
  have hp : ContMDiff (𝓡∂ 1) (𝓡 2) ∞
      (fun _ : Set.Icc (0 : ℝ) 1 => planeOfCircle 1) := contMDiff_const
  exact (loopBallArcImageRadius_smooth.smul hp).prodMk_space loopBallArcHeight_smooth.neg

theorem loopBallAnnulus_one_smooth : ContMDiff (𝓡∂ 1) (𝓡 3) ∞
    (fun t : Set.Icc (0 : ℝ) 1 => loopBallAnnulus (1, t)) := by
  have hf : ContMDiff (𝓡∂ 1) (𝓡 3) ∞
      (fun t : Set.Icc (0 : ℝ) 1 => arcSlabChart
        (loopBallArcImageRadius t • planeOfCircle 1, -GraphManifold.latitudeHeight t)) := by
    intro t
    exact (arcSlabChart.contMDiffOn_toFun.contMDiffAt
      (arcSlabChart.open_source.mem_nhds (arcSlabSource t))).comp t arcModel_smooth.contMDiffAt
  apply hf.congr
  intro t
  exact loopBallAnnulus_model 1 t

theorem loopBallArcBase_smooth : ContMDiff (𝓡∂ 1) (𝓡 2) ∞ loopBallArcBase := by
  have hd : ContMDiff (𝓡∂ 1) (𝓡 3) ∞ (fun t : Set.Icc (0 : ℝ) 1 =>
      (⟨loopBallAnnulus (1, t), loopBallAnnulus_domain 1 t⟩ : loopCircleDomain)) :=
    (ContMDiff.subtypeVal_comp_iff loopCircleDomain _).mp loopBallAnnulus_one_smooth
  exact loopCircleProjection_smooth.comp hd

theorem loopBallArcBase_arg (t : Set.Icc (0 : ℝ) 1) :
    Complex.arg (modelPlaneComplex (loopBallArcBase t).val) =
      -modelAngleScale 1 * GraphManifold.latitudeHeight t := by
  have hs := arcSlabSource t
  have ha := arg_modelSecond_mul_exp (by norm_num : 0 < 1)
    (a := -2) (p := (loopBallArcImageRadius t • planeOfCircle 1, -GraphManifold.latitudeHeight t)) hs
  have hangle : modelSlabAngle 1 (-2) = 0 := by norm_num [modelSlabAngle]
  rw [hangle, neg_zero, Circle.exp_zero, Circle.coe_one, mul_one, sub_zero] at ha
  have hpos : 0 < loopBallArcImageRadius t :=
    mul_pos
      (Real.sqrt_pos.mpr (by
        have ht := loopBallArcHeight_bounds t
        nlinarith [mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)]))
      (ballRatioSq_pos (by norm_num) (by norm_num) _ _)
  have hn : ‖loopBallArcImageRadius t • planeOfCircle 1‖ ^ 2 ≤ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hpos.le, planeOfCircle,
      LinearIsometryEquiv.norm_map, Circle.norm_coe, mul_one]
    have h1 : loopBallArcImageRadius t ^ 2 ≤ 1 :=
      pow_le_one₀ hpos.le (loopBallArcImageRadius_le t)
    linarith only [h1]
  change Complex.arg (modelPlaneComplex
    (loopCircleProjection ⟨loopBallAnnulus (1, t), loopBallAnnulus_domain 1 t⟩).val) = _
  rw [loopCircleProjection_val, modelPlaneComplex.apply_symm_apply]
  change Complex.arg (sphereSecond (loopBallAnnulus (1, t))) = _
  rw [loopBallAnnulus_model]
  have he := sphereSecond_modelSphere.{0} 1
    (p := (loopBallArcImageRadius t • planeOfCircle 1, -GraphManifold.latitudeHeight t)) hn
  rw [he, ha]
  ring

theorem loopBallArcBase_slit (t : Set.Icc (0 : ℝ) 1) :
    modelPlaneComplex (loopBallArcBase t).val ∈ Complex.slitPlane := by
  have ht := arcSlabChart.map_source (arcSlabSource t)
  have he : arcSlabChart
      (loopBallArcImageRadius t • planeOfCircle 1, -GraphManifold.latitudeHeight t) =
      loopBallAnnulus (1, t) := (loopBallAnnulus_model 1 t).symm
  rw [he] at ht
  change _ ∧ sphereSecond (loopBallAnnulus (1, t)) *
    (Circle.exp (-modelSlabAngle 1 (-2)) : ℂ) ∈ Complex.slitPlane at ht
  have hangle : modelSlabAngle 1 (-2) = 0 := by norm_num [modelSlabAngle]
  rw [hangle, neg_zero, Circle.exp_zero, Circle.coe_one, mul_one] at ht
  change modelPlaneComplex
    (loopCircleProjection ⟨loopBallAnnulus (1, t), loopBallAnnulus_domain 1 t⟩).val ∈ _
  rw [loopCircleProjection_val, modelPlaneComplex.apply_symm_apply]
  exact ht.2

theorem loopBallArcBase_injective : Function.Injective loopBallArcBase := by
  intro t s he
  have hh := congrArg (fun z : loopCircleBase => Complex.arg (modelPlaneComplex z.val)) he
  rw [loopBallArcBase_arg, loopBallArcBase_arg] at hh
  have hk := modelAngleScale_pos (by norm_num : 0 < 1)
  have hheight : GraphManifold.latitudeHeight t = GraphManifold.latitudeHeight s :=
    mul_left_cancel₀ (neg_ne_zero.mpr hk.ne') hh
  apply Subtype.ext
  unfold GraphManifold.latitudeHeight at hheight
  linarith only [hheight]

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

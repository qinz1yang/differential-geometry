module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.AreaFormula
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.Metric
public import DifferentialGeometry.Analysis.Matrix.LoewnerDeterminant

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Metric Set Module MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Parametric (paramDensity paramGramMatrix paramGramMatrix_apply)
open DifferentialGeometry.Analysis.Integration.Measure.Chart (modelHaar)
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian (riemannianVolumeMeasure)
open scoped Manifold ContDiff RealInnerProductSpace ENNReal Topology Matrix
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry

section MatrixDet

open Matrix
open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end MatrixDet

variable {n : ℕ}

private local instance ballVolumeBoundMeasurable (n : ℕ) :
    MeasurableSpace (EuclideanSpace ℝ (Fin n)) := borel _
private local instance ballVolumeBoundBorel (n : ℕ) :
    BorelSpace (EuclideanSpace ℝ (Fin n)) := ⟨rfl⟩

private def graphMap {v : EuclideanSpace ℝ (Fin (n + 1))}
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (R y : EuclideanSpace ℝ (Fin (n + 1))) + Real.sqrt (1 - ‖y‖ ^ 2) • v

private theorem graphMap_mem_sphere {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : ‖v‖ = 1)
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : ‖y‖ < 1) : graphMap R y ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  have h0 : ⟪(R y : EuclideanSpace ℝ (Fin (n + 1))), v⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (R y).property
  have hnorm : ‖(R y : EuclideanSpace ℝ (Fin (n + 1)))‖ = ‖y‖ := by
    rw [Submodule.norm_coe, R.norm_map]
  have h1 : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have horth : ⟪(R y : EuclideanSpace ℝ (Fin (n + 1))), Real.sqrt (1 - ‖y‖ ^ 2) • v⟫ = 0 := by
    rw [real_inner_smul_right, h0, mul_zero]
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (R y : EuclideanSpace ℝ (Fin (n + 1))) (Real.sqrt (1 - ‖y‖ ^ 2) • v) horth
  have h3 : ‖graphMap R y‖ ^ 2 = 1 := by
    rw [graphMap, sq, h2, hnorm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), hv, mul_one, Real.mul_self_sqrt h1]
    ring
  rw [mem_sphere_zero_iff_norm]
  nlinarith [norm_nonneg (graphMap R y)]

private theorem contDiffAt_graphMap {v : EuclideanSpace ℝ (Fin (n + 1))}
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : ‖y‖ < 1) : ContDiffAt ℝ ∞ (graphMap R) y := by
  have hpos : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hR : ContDiffAt ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin n) => (R z : EuclideanSpace ℝ (Fin (n + 1)))) y :=
    ((Submodule.subtypeL (ℝ ∙ v)ᗮ).contDiff.comp R.contDiff).contDiffAt
  have hsq : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) => ‖z‖ ^ 2) y :=
    (contDiff_norm_sq ℝ).contDiffAt
  have hsqrt : ContDiffAt ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin n) => Real.sqrt (1 - ‖z‖ ^ 2)) y :=
    (contDiffAt_const.sub hsq).sqrt (by positivity)
  exact hR.add (hsqrt.smul contDiffAt_const)

private def graphParam {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : ‖v‖ = 1)
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    EuclideanSpace ℝ (Fin n) → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  fun y => by
    classical
    exact if hy : ‖y‖ < 1 then ⟨graphMap R y, graphMap_mem_sphere hv R hy⟩
      else ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩

private theorem coe_graphParam {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : ‖v‖ = 1)
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : ‖y‖ < 1) :
    (graphParam hv R y : EuclideanSpace ℝ (Fin (n + 1))) = graphMap R y := by
  rw [graphParam, dite_eq_left hy]

private def graphDomain (n : ℕ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨ball 0 1, isOpen_ball⟩

private theorem contMDiffAt_graphParam {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : ‖v‖ = 1)
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ graphDomain n) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ (graphParam hv R) y := by
  have hmem : ∀ z : graphDomain n, ‖(z : EuclideanSpace ℝ (Fin n))‖ < 1 :=
    fun z => mem_ball_zero_iff.mp z.2
  have hamb : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      (fun z : graphDomain n => graphMap R (z : EuclideanSpace ℝ (Fin n))) := by
    intro z
    exact (contMDiffAt_subtype_iff (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) (U := graphDomain n)
      (f := graphMap R)).mpr (contDiffAt_graphMap R (hmem z)).contMDiffAt
  have hcod := ContMDiff.codRestrict_sphere (n := n) hamb
    (fun z => graphMap_mem_sphere hv R (hmem z))
  have heq : (fun z : graphDomain n => graphParam hv R (z : EuclideanSpace ℝ (Fin n))) =
      Set.codRestrict (fun z : graphDomain n => graphMap R (z : EuclideanSpace ℝ (Fin n))) _
        (fun z => graphMap_mem_sphere hv R (hmem z)) := by
    funext z
    exact Subtype.ext (coe_graphParam hv R (hmem z))
  have hsub : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞
      (fun z : graphDomain n => graphParam hv R (z : EuclideanSpace ℝ (Fin n))) ⟨y, hy⟩ := by
    rw [heq]
    exact hcod ⟨y, hy⟩
  exact (contMDiffAt_subtype_iff (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (I' := 𝓡 n)
    (U := graphDomain n) (f := graphParam hv R) (x := ⟨y, hy⟩)).mp hsub

private theorem contMDiffOn_graphParam {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : ‖v‖ = 1)
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) 1 (graphParam hv R) (ball 0 1) :=
  fun _ hy => ((contMDiffAt_graphParam hv R hy).contMDiffWithinAt).of_le (by simp)

private def graphProj {v : EuclideanSpace ℝ (Fin (n + 1))}
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  R.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (ℝ ∙ v)ᗮ.orthogonalProjectionOnto

private theorem graphProj_graphMap {v : EuclideanSpace ℝ (Fin (n + 1))}
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) (y : EuclideanSpace ℝ (Fin n)) :
    graphProj R (graphMap R y) = y := by
  simp [graphProj, graphMap]

private theorem norm_le_norm_fderiv_graphMap {v : EuclideanSpace ℝ (Fin (n + 1))}
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : ‖y‖ < 1) (z : EuclideanSpace ℝ (Fin n)) :
    ‖z‖ ≤ ‖fderiv ℝ (graphMap R) y z‖ := by
  have hG : HasFDerivAt (graphMap R) (fderiv ℝ (graphMap R) y) y :=
    ((contDiffAt_graphMap R hy).differentiableAt (by simp)).hasFDerivAt
  have hcomp := (graphProj R).hasFDerivAt.comp y hG
  have hid : HasFDerivAt (graphProj R ∘ graphMap R)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y := by
    have hfun : graphProj R ∘ graphMap R = id := funext (graphProj_graphMap R)
    rw [hfun]
    exact hasFDerivAt_id y
  have huniq := hcomp.unique hid
  have hz : graphProj R (fderiv ℝ (graphMap R) y z) = z := by
    have := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L z)
      huniq
    simpa using this
  calc ‖z‖ = ‖graphProj R (fderiv ℝ (graphMap R) y z)‖ := by rw [hz]
    _ ≤ ‖fderiv ℝ (graphMap R) y z‖ := by
      change ‖R.symm ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto
        (fderiv ℝ (graphMap R) y z))‖ ≤ ‖fderiv ℝ (graphMap R) y z‖
      rw [LinearIsometryEquiv.norm_map]
      exact (ℝ ∙ v)ᗮ.norm_orthogonalProjectionOnto_apply_le _

private theorem dIncl_mfderiv_graphParam {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : ‖v‖ = 1)
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : ‖y‖ < 1) (z : EuclideanSpace ℝ (Fin n)) :
    dIncl (n := n) (graphParam hv R y)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (graphParam hv R) y z) =
      fderiv ℝ (graphMap R) y z := by
  have hyU : y ∈ graphDomain n := mem_ball_zero_iff.mpr hy
  have hdiffΨ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (graphParam hv R) y :=
    (contMDiffAt_graphParam hv R hyU).mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0)
  have hdiffι : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))
      (graphParam hv R y) :=
    (contMDiff_coe_sphere (n := n)).contMDiffAt.mdifferentiableAt
      (by decide : (∞ : ℕ∞ω) ≠ 0)
  have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (I' := 𝓡 n)
    (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) (f := graphParam hv R)
    (g := ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))))
    y hdiffι hdiffΨ z
  have hcoe : ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      EuclideanSpace ℝ (Fin (n + 1))) ∘ graphParam hv R =ᶠ[𝓝 y] graphMap R := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy)] with w hw
    exact coe_graphParam hv R (mem_ball_zero_iff.mp hw)
  rw [mfderiv_eq_fderiv, hcoe.fderiv_eq] at hcomp
  have hkey : dIncl (n := n) (graphParam hv R y)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (graphParam hv R) y z) =
      mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))
        (graphParam hv R y)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (graphParam hv R) y z) := by
    with_unfolding_all rfl
  exact hkey.trans hcomp.symm

private theorem paramGramMatrix_graphParam {v : EuclideanSpace ℝ (Fin (n + 1))}
    (hv : ‖v‖ = 1) (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ < 1) :
    paramGramMatrix (I := 𝓡 n) (roundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n))
        (graphParam hv R) y =
      Matrix.gram ℝ (fun i => fderiv ℝ (graphMap R) y
        (Analysis.Multilinear.Coordinates.chartModelBasis (EuclideanSpace ℝ (Fin n)) i)) := by
  ext i j
  rw [paramGramMatrix_apply, roundMetric_inner, dIncl_mfderiv_graphParam hv R hy,
    dIncl_mfderiv_graphParam hv R hy, Matrix.gram_apply]

private theorem sqrt_det_gram_le_paramDensity_graphParam {v : EuclideanSpace ℝ (Fin (n + 1))}
    (hv : ‖v‖ = 1) (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ < 1) :
    Real.sqrt (Matrix.gram ℝ (Analysis.Multilinear.Coordinates.chartModelBasis (EuclideanSpace ℝ (Fin n)))).det ≤
      paramDensity (I := 𝓡 n) (roundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n))
        (graphParam hv R) y := by
  classical
  rw [DifferentialGeometry.Analysis.Integration.Measure.Parametric.paramDensity_apply, paramGramMatrix_graphParam hv R hy]
  apply Real.sqrt_le_sqrt
  set b := Analysis.Multilinear.Coordinates.chartModelBasis (EuclideanSpace ℝ (Fin n))
  set L := fderiv ℝ (graphMap R) y
  have hL : ∀ u, ‖u‖ ≤ ‖L u‖ := norm_le_norm_fderiv_graphMap R hy
  have hinj : LinearMap.ker (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) =
      ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun u hu => ?_
    have hu' : L u = 0 := hu
    have := hL u
    rw [hu', norm_zero] at this
    exact norm_le_zero_iff.mp this
  have hli : LinearIndependent ℝ (fun i => L (b i)) :=
    b.linearIndependent.map' (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      hinj
  refine Matrix.det_le_det_of_posDef_of_dotProduct_le (Matrix.posSemidef_gram ℝ b)
    (Matrix.posDef_gram_of_linearIndependent hli) fun x => ?_
  have h1 := Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) b x x
  have h2 := Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) (fun i => L (b i)) x x
  simp only [star_trivial] at h1 h2
  rw [h1, h2]
  have hsum : ∑ i, x i • L (b i) = L (∑ i, x i • b i) := by
    simp only [map_sum, map_smul]
  rw [hsum, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (hL _) 2

private theorem graphParam_injOn {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : ‖v‖ = 1)
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    Set.InjOn (graphParam hv R) (ball 0 1) := by
  intro y hy y' hy' h
  have hcoe := congrArg (fun w : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
    graphProj R (w : EuclideanSpace ℝ (Fin (n + 1)))) h
  simpa only [coe_graphParam hv R (mem_ball_zero_iff.mp hy),
    coe_graphParam hv R (mem_ball_zero_iff.mp hy'), graphProj_graphMap] using hcoe

private theorem volume_ball_le_of_graph {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : ‖v‖ = 1)
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (ball 0 1) ≤
      riemannianVolumeMeasure (I := 𝓡 n) (M := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
        (roundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)) univ := by
  set b := Analysis.Multilinear.Coordinates.chartModelBasis (EuclideanSpace ℝ (Fin n))
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      ENNReal.ofReal (Real.sqrt (Matrix.gram ℝ b).det) •
        modelHaar (E := EuclideanSpace ℝ (Fin n)) := by
    have h :=
      DifferentialGeometry.Analysis.Integration.Measure.Riemannian.addHaar_withDensity_sqrt_det_gramMatrix_eq_volume b
    rw [← h, modelHaar, withDensity_const]
    rfl
  rw [hvol, smul_apply, smul_eq_mul, ← setLIntegral_const]
  calc ∫⁻ _ in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ENNReal.ofReal (Real.sqrt (Matrix.gram ℝ b).det) ∂modelHaar (E := EuclideanSpace ℝ (Fin n))
      ≤ ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          ENNReal.ofReal (paramDensity (I := 𝓡 n)
            (roundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)) (graphParam hv R) y)
          ∂modelHaar (E := EuclideanSpace ℝ (Fin n)) :=
        setLIntegral_mono' measurableSet_ball fun y hy =>
          ENNReal.ofReal_le_ofReal
            (sqrt_det_gram_le_paramDensity_graphParam hv R (mem_ball_zero_iff.mp hy))
    _ = riemannianVolumeMeasure (I := 𝓡 n) (M := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
          (roundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n))
          (graphParam hv R '' ball 0 1) :=
        (DifferentialGeometry.Analysis.Integration.Measure.Parametric.riemannianVolumeMeasure_image_eq
          (I := 𝓡 n) (M := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
          (roundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)) isOpen_ball
          measurableSet_ball Subset.rfl (contMDiffOn_graphParam hv R)
          (graphParam_injOn hv R)).symm
    _ ≤ _ := measure_mono (subset_univ _)

private theorem volume_ball_le_riemannianVolumeMeasure_roundMetric (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (ball 0 1) ≤
      riemannianVolumeMeasure (I := 𝓡 n) (M := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
        (roundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)) univ := by
  let v : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (Fin.last n) 1
  have hv : ‖v‖ = 1 := by simp [v]
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, norm_zero] at hv
    exact zero_ne_one hv
  let R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ :=
    ((stdOrthonormalBasis ℝ ((ℝ ∙ v)ᗮ)).reindex
      (finCongr (Submodule.finrank_orthogonal_span_singleton hv0))).repr.symm
  exact volume_ball_le_of_graph hv R

theorem ofReal_sqrt_pi_pow_div_gamma_le_riemannianVolumeMeasure_roundMetric_univ
    (n : ℕ) [NeZero n] :
    ENNReal.ofReal (Real.sqrt Real.pi ^ n / Real.Gamma (n / 2 + 1)) ≤
      riemannianVolumeMeasure (I := 𝓡 n) (M := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
        (roundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)) univ := by
  have h := volume_ball_le_riemannianVolumeMeasure_roundMetric n
  have hpos : 0 < finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]
    exact Nat.pos_of_ne_zero (NeZero.ne n)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := Module.nontrivial_of_finrank_pos hpos
  rw [InnerProductSpace.volume_ball, finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow,
    one_mul] at h
  exact h

theorem ofReal_four_pi_div_three_le_riemannianVolumeMeasure_roundMetric_univ :
    ENNReal.ofReal (4 * Real.pi / 3) ≤
      riemannianVolumeMeasure (I := 𝓡 3) (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)) univ := by
  have h := ofReal_sqrt_pi_pow_div_gamma_le_riemannianVolumeMeasure_roundMetric_univ 3
  have hG : Real.Gamma ((3 : ℕ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
    have h1 : ((3 : ℕ) : ℝ) / 2 + 1 = 3 / 2 + 1 := by norm_num
    have h2 : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
    rw [h1, Real.Gamma_add_one (by norm_num), h2, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hpi : Real.sqrt Real.pi ^ 3 / (3 / 4 * Real.sqrt Real.pi) = 4 * Real.pi / 3 := by
    have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hcube : Real.sqrt Real.pi ^ 3 = Real.pi * Real.sqrt Real.pi := by
      rw [pow_succ, hsq]
    rw [hcube]
    field_simp
  rw [hG, hpi] at h
  exact h

end DifferentialGeometry.Geometry

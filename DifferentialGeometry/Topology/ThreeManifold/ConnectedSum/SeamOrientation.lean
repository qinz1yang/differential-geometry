import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import DifferentialGeometry.Geometry.Metric.Sphere.Round.Intrinsic
import DifferentialGeometry.Topology.Manifold.SphereOrientation
import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.SmoothStructure
import DifferentialGeometry.Analysis.Calculus.InnerProductSpace.Radial
import DifferentialGeometry.Geometry.Metric.Sphere.RadialReflection

open scoped Manifold ContDiff Topology InnerProductSpace
open Module
open Set Function Manifold Metric
noncomputable section

namespace DifferentialGeometry.Topology
namespace ConnectedSumQuotient

private local instance csFact : Fact (Module.finrank ℝ csModel = 2 + 1) := ⟨by simp⟩

private theorem hasFDerivAt_norm_aux {y : csModel} (hy : y ≠ 0) :
    HasFDerivAt (fun x : csModel => ‖x‖) (innerSL ℝ ((‖y‖)⁻¹ • y)) y := by
  have hsq : HasFDerivAt (fun x : csModel => ‖x‖ ^ 2) (2 • innerSL ℝ y) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖y‖ ^ 2))) (‖y‖ ^ 2) :=
    Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))
  have hcomp := hsqrt.hasFDerivAt.comp y hsq
  have hfun : (Real.sqrt ∘ fun x : csModel => ‖x‖ ^ 2) = fun x : csModel => ‖x‖ := by
    funext x
    exact Real.sqrt_sq (norm_nonneg x)
  rw [hfun] at hcomp
  have hf' : ContinuousLinearMap.toSpanSingleton ℝ (1 / (2 * Real.sqrt (‖y‖ ^ 2))) ∘SL
      (2 • innerSL ℝ y) = innerSL ℝ ((‖y‖)⁻¹ • y) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      innerSL_apply_apply, real_inner_smul_left, smul_apply]
    rw [Real.sqrt_sq (norm_nonneg y), nsmul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [hf'] at hcomp
  exact hcomp

private theorem radial_norm_inv_self {y : csModel} (hy : y ≠ 0) :
    ‖((‖y‖)⁻¹ • y : csModel)‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg y),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

theorem fderiv_radial_self {y : csModel} (hy : y ≠ 0) :
    fderiv ℝ (fun x : csModel => (‖x‖)⁻¹ • x) y ((‖y‖)⁻¹ • y) = 0 := by
  rw [DifferentialGeometry.Analysis.fderiv_normalize_apply hy]
  have hinner : inner ℝ y (‖y‖⁻¹ • y) = ‖y‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr hy]
  rw [hinner, smul_smul, smul_smul]
  have hcoef : ‖y‖⁻¹ * ‖y‖⁻¹ = (‖y‖ ^ 3)⁻¹ * ‖y‖ := by
    field_simp [norm_ne_zero_iff.mpr hy]
  rw [hcoef, sub_self]

theorem fderiv_radial_eq_of_orthogonal {y v : csModel} (hy : y ≠ 0)
    (hv : ⟪(‖y‖)⁻¹ • y, v⟫_ℝ = 0) :
    fderiv ℝ (fun x : csModel => (‖x‖)⁻¹ • x) y v = (‖y‖)⁻¹ • v := by
  rw [DifferentialGeometry.Analysis.fderiv_normalize_apply hy]
  have hyv : inner ℝ y v = 0 := by
    rw [real_inner_smul_left] at hv
    exact (mul_eq_zero.mp hv).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hy))
  rw [hyv, zero_smul, smul_zero, sub_zero]

theorem unitVecFun_coe_eventuallyEq {y : csModel} (hy : y ≠ 0) :
    ((↑) : csSphere → csModel) ∘ unitVecFun =ᶠ[𝓝 y] (fun x : csModel => (‖x‖)⁻¹ • x) := by
  refine Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hy) fun x hx => ?_
  rw [Function.comp_apply, unitVecFun_of_ne hx]
  rfl

theorem mvfderiv_unitVecFun_eq_radial {y : csModel} (hy : y ≠ 0) (v : csModel) :
    Geometry.dIncl (n := 2) (unitVecFun y) (mfderiv (𝓘(ℝ, csModel)) (𝓡 2) unitVecFun y v)
      = fderiv ℝ (fun x : csModel => (‖x‖)⁻¹ • x) y v := by
  have hu : MDifferentiableAt (𝓘(ℝ, csModel)) (𝓡 2) unitVecFun y :=
    (contMDiffAt_unitVecFun_self y hy).mdifferentiableAt (by simp)
  have hincl : MDifferentiableAt (𝓡 2) (𝓡 3) ((↑) : csSphere → csModel) (unitVecFun y) :=
    (contMDiff_coe_sphere (n := 2) (m := ∞)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp_apply (x := y) hincl hu v
  rw [Filter.EventuallyEq.mfderiv_eq (unitVecFun_coe_eventuallyEq hy)] at hc
  rw [mfderiv_eq_fderiv] at hc
  change mfderiv (𝓡 2) (𝓡 3) ((↑) : csSphere → csModel) (unitVecFun y)
      (mfderiv (𝓘(ℝ, csModel)) (𝓡 2) unitVecFun y v)
      = fderiv ℝ (fun x : csModel => (‖x‖)⁻¹ • x) y v
  exact hc.symm

theorem dIncl_unitVecFun_injective (y : csModel) :
    Function.Injective (Geometry.dIncl (n := 2) (unitVecFun y)) := by
  have h := injective_mvfderiv_subtypeVal_sphere (n := 2) (unitVecFun y)
  have hd : Geometry.dIncl (n := 2) (unitVecFun y)
      = mvfderiv (𝓡 2) ((↑) : csSphere → csModel) (unitVecFun y) := rfl
  rwa [hd]

theorem coe_unitVecFun_eq {y : csModel} (hy : y ≠ 0) :
    ((unitVecFun y : csSphere) : csModel) = (‖y‖)⁻¹ • y := by
  rw [unitVecFun_of_ne hy]
  rfl

theorem mfderiv_unitVecFun_self {y : csModel} (hy : y ≠ 0) :
    mfderiv (𝓘(ℝ, csModel)) (𝓡 2) unitVecFun y ((‖y‖)⁻¹ • y) = 0 := by
  refine dIncl_unitVecFun_injective y ?_
  rw [map_zero, mvfderiv_unitVecFun_eq_radial hy, fderiv_radial_self hy]

theorem mfderiv_unitVecFun_eq_smul {y : csModel} (hy : y ≠ 0)
    (b : TangentSpace (𝓡 2) (unitVecFun y)) :
    mfderiv (𝓘(ℝ, csModel)) (𝓡 2) unitVecFun y (Geometry.dIncl (n := 2) (unitVecFun y) b)
      = (‖y‖)⁻¹ • b := by
  refine dIncl_unitVecFun_injective y ?_
  rw [mvfderiv_unitVecFun_eq_radial hy,
    fderiv_radial_eq_of_orthogonal hy (v := Geometry.dIncl (n := 2) (unitVecFun y) b) ?_,
    map_smul]
  rw [← coe_unitVecFun_eq hy]
  exact DifferentialGeometry.Geometry.dIncl_orth (n := 2) (unitVecFun y) b

variable (a : csSphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ csSphere)

private noncomputable def pushCoe : csModel → csModel :=
  fun x => ((a (unitVecFun x) : csSphere) : csModel)

theorem mfderiv_pushCoe_apply {y : csModel} (hy : y ≠ 0) (v : csModel) :
    mfderiv (𝓘(ℝ, csModel)) (𝓡 3) (pushCoe a) y v =
      Geometry.dIncl (n := 2) (a (unitVecFun y))
        (mfderiv (𝓡 2) (𝓡 2) a (unitVecFun y)
          (mfderiv (𝓘(ℝ, csModel)) (𝓡 2) unitVecFun y v)) := by
  have hu : MDifferentiableAt (𝓘(ℝ, csModel)) (𝓡 2) unitVecFun y :=
    (contMDiffAt_unitVecFun_self y hy).mdifferentiableAt (by simp)
  have ha : MDifferentiableAt (𝓡 2) (𝓡 2) a (unitVecFun y) :=
    a.contMDiff.mdifferentiableAt (by simp)
  have hincl : MDifferentiableAt (𝓡 2) (𝓡 3) (Subtype.val : csSphere → csModel)
      (a (unitVecFun y)) :=
    (contMDiff_coe_sphere (n := 2) (m := ∞)).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp_apply (x := y) hincl (ha.comp y hu) v
  have h2 := mfderiv_comp_apply (x := y) ha hu v
  rw [h2] at h1
  have hfun : (Subtype.val : csSphere → csModel) ∘ (a ∘ unitVecFun) = pushCoe a := rfl
  rw [hfun] at h1
  exact h1

theorem fderiv_pushCoe_self {y : csModel} (hy : y ≠ 0) :
    fderiv ℝ (pushCoe a) y ((‖y‖)⁻¹ • y) = 0 := by
  have h := mfderiv_pushCoe_apply a hy ((‖y‖)⁻¹ • y)
  rw [mfderiv_unitVecFun_self hy, map_zero] at h
  simp only [mfderiv_eq_fderiv, map_zero] at h
  exact h

theorem fderiv_pushCoe_dIncl {y : csModel} (hy : y ≠ 0)
    (b : TangentSpace (𝓡 2) (unitVecFun y)) :
    fderiv ℝ (pushCoe a) y (Geometry.dIncl (n := 2) (unitVecFun y) b) =
      (‖y‖)⁻¹ • Geometry.dIncl (n := 2) (a (unitVecFun y))
        (mfderiv (𝓡 2) (𝓡 2) a (unitVecFun y) b) := by
  have h := mfderiv_pushCoe_apply a hy (Geometry.dIncl (n := 2) (unitVecFun y) b)
  rw [mfderiv_unitVecFun_eq_smul hy b] at h
  simp only [mfderiv_eq_fderiv, map_smul] at h
  exact h

theorem differentiableAt_pushCoe {y : csModel} (hy : y ≠ 0) :
    DifferentiableAt ℝ (pushCoe a) y := by
  have hu : MDifferentiableAt (𝓘(ℝ, csModel)) (𝓡 2) unitVecFun y :=
    (contMDiffAt_unitVecFun_self y hy).mdifferentiableAt (by simp)
  have ha : MDifferentiableAt (𝓡 2) (𝓡 2) a (unitVecFun y) :=
    a.contMDiff.mdifferentiableAt (by simp)
  have hincl : MDifferentiableAt (𝓡 2) (𝓡 3) (Subtype.val : csSphere → csModel)
      (a (unitVecFun y)) :=
    (contMDiff_coe_sphere (n := 2) (m := ∞)).mdifferentiableAt (by simp)
  have hmd : MDifferentiableAt (𝓘(ℝ, csModel)) (𝓡 3) (pushCoe a) y :=
    hincl.comp y (ha.comp y hu)
  rwa [mdifferentiableAt_iff_differentiableAt] at hmd

theorem hasFDerivAt_pushCoe {y : csModel} (hy : y ≠ 0) :
    HasFDerivAt (pushCoe a) (fderiv ℝ (pushCoe a) y) y :=
  (differentiableAt_pushCoe a hy).hasFDerivAt

theorem hasFDerivAt_reflectMap {y : csModel} (hy : y ≠ 0) :
    HasFDerivAt (reflectMap a.toHomeomorph)
      ((2 - ‖y‖) • fderiv ℝ (pushCoe a) y +
        (-(innerSL ℝ ((‖y‖)⁻¹ • y))).smulRight (pushCoe a y)) y := by
  have h1 : HasFDerivAt (fun x : csModel => 2 - ‖x‖) (-(innerSL ℝ ((‖y‖)⁻¹ • y))) y := by
    have h := (hasFDerivAt_const (c := (2 : ℝ)) y).sub (hasFDerivAt_norm_aux hy)
    rw [zero_sub] at h
    refine h.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq ?_)
    funext x
    rfl
  have h2 := hasFDerivAt_pushCoe a hy
  have h := h1.smul h2
  have hfun : ((fun x : csModel => 2 - ‖x‖) • pushCoe a) = reflectMap a.toHomeomorph := by
    funext x
    rw [reflectMap]
    rfl
  exact h.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hfun)

theorem fderiv_reflectMap_self {y : csModel} (hy : y ≠ 0) :
    fderiv ℝ (reflectMap a.toHomeomorph) y ((‖y‖)⁻¹ • y) = - pushCoe a y := by
  have hinner : ⟪((‖y‖)⁻¹ • y : csModel), ((‖y‖)⁻¹ • y : csModel)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_mul_norm, radial_norm_inv_self hy, mul_one]
  rw [(hasFDerivAt_reflectMap a hy).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, neg_apply, fderiv_pushCoe_self a hy, smul_zero, zero_add, hinner,
    neg_one_smul]

theorem fderiv_reflectMap_dIncl {y : csModel} (hy : y ≠ 0)
    (b : TangentSpace (𝓡 2) (unitVecFun y)) :
    fderiv ℝ (reflectMap a.toHomeomorph) y (Geometry.dIncl (n := 2) (unitVecFun y) b) =
      ((2 - ‖y‖) * (‖y‖)⁻¹) • Geometry.dIncl (n := 2) (a (unitVecFun y))
        (mfderiv (𝓡 2) (𝓡 2) a (unitVecFun y) b) := by
  have hinner : ⟪((‖y‖)⁻¹ • y : csModel), Geometry.dIncl (n := 2) (unitVecFun y) b⟫_ℝ = 0 := by
    rw [← coe_unitVecFun_eq hy]
    exact DifferentialGeometry.Geometry.dIncl_orth (n := 2) (unitVecFun y) b
  rw [(hasFDerivAt_reflectMap a hy).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, neg_apply, fderiv_pushCoe_dIncl a hy b, hinner, neg_zero, zero_smul,
    add_zero, smul_smul]

private noncomputable def stdBasis : Module.Basis (Fin 3) ℝ csModel :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

theorem det_stdBasis_apply (v : Fin 3 → csModel) :
    (stdBasis).det v = Matrix.det (fun i j : Fin 3 => (v j) i) :=
  Module.Basis.det_apply (e := stdBasis) v

theorem sphereOutwardDeterminant_ne_zero_aux (x : csSphere)
    (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) x)) :
    sphereOutwardDeterminant 2 x b ≠ 0 := by
  classical
  have hne : (x : csModel) ≠ 0 := by
    intro h
    have hmem := x.2
    rw [h] at hmem
    simp at hmem
  have hnorm : ‖(x : csModel)‖ = 1 := by
    have h := Metric.mem_sphere.mp x.2
    simpa only [dist_zero_right] using h
  let frame : Fin 3 → csModel := fun j =>
    Fin.cases (x : csModel) (fun k => Geometry.dIncl (n := 2) x (b k)) j
  let Φ : csModel →ₗ[ℝ] csModel := stdBasis.constr ℝ frame
  have hΦ : ∀ j, Φ (stdBasis j) = frame j := fun j => stdBasis.constr_basis ℝ frame j
  have hdet : stdBasis.det frame = LinearMap.det Φ := by
    have h := Module.Basis.det_comp stdBasis Φ stdBasis
    rw [show (Φ ∘ stdBasis) = frame from funext fun j => hΦ j,
      Module.Basis.det_self, mul_one] at h
    exact h
  have hdet2 : sphereOutwardDeterminant 2 x b = LinearMap.det Φ := by
    rw [← hdet, det_stdBasis_apply]
    congr 1
  rw [hdet2]
  intro hzero
  have hker : LinearMap.ker Φ ≠ ⊥ :=
    (LinearMap.det_eq_zero_iff_ker_ne_bot (f := Φ)).mp hzero
  apply hker
  rw [Submodule.eq_bot_iff]
  intro u hu
  have hrepr : u = ∑ i : Fin 3, (stdBasis.repr u) i • stdBasis i :=
    (stdBasis.sum_repr u).symm
  have hΦu : Φ u = (stdBasis.repr u) 0 • (x : csModel) +
      Geometry.dIncl (n := 2) x
        (∑ k : Fin 2, (stdBasis.repr u) (Fin.succ k) • b k) := by
    calc Φ u = Φ (∑ i : Fin 3, (stdBasis.repr u) i • stdBasis i) := by conv_lhs => rw [hrepr]
      _ = ∑ i : Fin 3, (stdBasis.repr u) i • Φ (stdBasis i) := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [map_smul]
      _ = (stdBasis.repr u) 0 • (x : csModel) +
            ∑ k : Fin 2, (stdBasis.repr u) (Fin.succ k) •
              Geometry.dIncl (n := 2) x (b k) := by
            rw [Fin.sum_univ_succ]
            simp only [hΦ, frame, Fin.cases_zero, Fin.cases_succ]
      _ = (stdBasis.repr u) 0 • (x : csModel) +
            Geometry.dIncl (n := 2) x
              (∑ k : Fin 2, (stdBasis.repr u) (Fin.succ k) • b k) := by
            rw [map_sum]
            simp only [map_smul]
  have hzero' : (stdBasis.repr u) 0 • (x : csModel) +
      Geometry.dIncl (n := 2) x
        (∑ k : Fin 2, (stdBasis.repr u) (Fin.succ k) • b k) = 0 := by
    rw [← hΦu, hu]
  have h0 : (stdBasis.repr u) 0 = 0 := by
    have h := congrArg (fun z : csModel => ⟪(x : csModel), z⟫_ℝ) hzero'
    simp only [inner_add_right, inner_smul_right] at h
    rw [real_inner_self_eq_norm_mul_norm, hnorm, mul_one,
      DifferentialGeometry.Geometry.dIncl_orth (n := 2) x, add_zero] at h
    simpa using h
  have htail : ∑ k : Fin 2, (stdBasis.repr u) (Fin.succ k) • b k = 0 := by
    have hz : Geometry.dIncl (n := 2) x
        (∑ k : Fin 2, (stdBasis.repr u) (Fin.succ k) • b k) = 0 := by
      have h := hzero'
      rw [h0, zero_smul, zero_add] at h
      exact h
    exact injective_mvfderiv_subtypeVal_sphere (n := 2) x (by rw [map_zero]; exact hz)
  have hall : ∀ k : Fin 2, (stdBasis.repr u) (Fin.succ k) = 0 := by
    intro k
    have hmap := congrArg (fun w => b.repr w k) htail
    rw [map_sum, map_zero] at hmap
    simp only [map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul] at hmap
    have hval : (∑ l : Fin 2, (stdBasis.repr u) (Fin.succ l) *
        (Finsupp.single l (1 : ℝ)) k) = (stdBasis.repr u) (Fin.succ k) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hl
        rw [Finsupp.single_eq_of_ne hl.symm, mul_zero]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    rw [hval] at hmap
    simpa using hmap
  rw [hrepr, Fin.sum_univ_succ, h0, zero_smul, zero_add]
  exact Finset.sum_eq_zero fun k _ => by rw [hall k, zero_smul]

theorem det_fderiv_reflectMap_pos (a : csSphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ csSphere)
    (ha : a.preservesOrientation (sphereOrientation 2 (by decide))
      (sphereOrientation 2 (by decide)).opposite)
    {y : csModel} (hrpos : 0 < ‖y‖) (hy2 : ‖y‖ < 2) :
    0 < LinearMap.det (fderiv ℝ (reflectMap a.toHomeomorph) y : csModel →ₗ[ℝ] csModel) := by
  have hy : y ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hrpos)
  have hEq : reflectMap a.toHomeomorph =ᶠ[𝓝 y]
      Geometry.shellReflect a.toHomeomorph 2 := by
    filter_upwards [isOpen_ne.mem_nhds hy] with x hx
    exact reflectMap_eq_shellReflect_of_ne a.toHomeomorph hx
  rw [hEq.fderiv_eq]
  exact Geometry.det_fderiv_shellReflect_pos a ha hrpos hy2

theorem reflectMapInv_eq_reflectMap_symm (a : csSphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ csSphere) :
    reflectMapInv a.toHomeomorph = reflectMap a.symm.toHomeomorph := by
  funext x
  simp [reflectMap, reflectMapInv]

theorem det_fderiv_reflectMapInv_pos (a : csSphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ csSphere)
    (ha : a.preservesOrientation (sphereOrientation 2 (by decide))
      (sphereOrientation 2 (by decide)).opposite)
    {y : csModel} (hrpos : 0 < ‖y‖) (hy2 : ‖y‖ < 2) :
    0 < LinearMap.det (fderiv ℝ (reflectMapInv a.toHomeomorph) y : csModel →ₗ[ℝ] csModel) := by
  have hsymm : a.symm.preservesOrientation (sphereOrientation 2 (by decide))
      (sphereOrientation 2 (by decide)).opposite := by
    have h1 : a.symm.preservesOrientation (sphereOrientation 2 (by decide)).opposite
        (sphereOrientation 2 (by decide)) :=
      _root_.Diffeomorph.preservesOrientation_symm ha
    have h2 := _root_.Diffeomorph.preservesOrientation_opposite h1
    intro x
    have hx := h2 x
    simpa [ManifoldOrientation.opposite_opposite] using hx
  rw [reflectMapInv_eq_reflectMap_symm a]
  exact det_fderiv_reflectMap_pos a.symm hsymm hrpos hy2

theorem det_fderiv_reflectMap_pos_of_shell (a : csSphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ csSphere)
    (ha : a.preservesOrientation (sphereOrientation 2 (by decide))
      (sphereOrientation 2 (by decide)).opposite)
    {y : csModel} (hy : y ∈ SeamShell) :
    0 < LinearMap.det (fderiv ℝ (reflectMap a.toHomeomorph) y : csModel →ₗ[ℝ] csModel) :=
  det_fderiv_reflectMap_pos a ha (lt_trans (by norm_num) hy.1) (by linarith [hy.2])

end ConnectedSumQuotient
end DifferentialGeometry.Topology

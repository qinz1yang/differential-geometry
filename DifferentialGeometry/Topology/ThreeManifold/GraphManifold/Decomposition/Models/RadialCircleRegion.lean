module

public import DifferentialGeometry.Analysis.Calculus.Manifold.ChainRule
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopShellRound
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialFibreSphere
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialTorusInterior
public import Mathlib.Analysis.InnerProductSpace.Calculus
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

section

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RadialBand
local instance carrierChartsCircleProduct :
    ChartedSpace (EuclideanHalfSpace 3) carrier.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance
local instance carrierSmoothCircleProduct : IsManifold (𝓡∂ 3) ∞ carrier.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

def radialLoopCoordinateSupply : PartialDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3)
    (EuclideanSpace ℝ (Fin 2) × Circle) SphereCarrier.{0} ∞ := loopCircleCoordinates

def radialLoopBundleSupply : loopCircleDomain
    ≃ₘ⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯ (loopCircleBase × Circle) := loopCircleBundle

theorem radialLoop_inverse_height (q : loopCircleBase × Circle) :
    cliffordHeight (radialLoopBundleSupply.symm q).val = 1 - 2 * ‖q.1.val‖ ^ 2 := by
  have hv : (radialLoopBundleSupply.symm q).val =
      radialLoopCoordinateSupply (q.1.val, q.2) := rfl
  have hs : sphereSecond (radialLoopCoordinateSupply (q.1.val, q.2)) =
      modelPlaneComplex q.1.val := loopCircleCoordinates_second q.1.property
  have hh := norm_sphereSecond_sq_eq (radialLoopBundleSupply.symm q).val
  rw [hv, hs, modelPlaneComplex.norm_map] at hh
  rw [hv]
  linarith

theorem radialLoop_height (p : loopCircleDomain) :
    cliffordHeight p.val = 1 - 2 * ‖(radialLoopBundleSupply p).1.val‖ ^ 2 := by
  have hh := radialLoop_inverse_height (radialLoopBundleSupply p)
  rw [radialLoopBundleSupply.symm_apply_apply] at hh
  exact hh

def radialCircleBase : TopologicalSpace.Opens loopCircleBase :=
  ⟨{z | (1 / 2 : ℝ) < ‖z.val‖ ^ 2},
    isOpen_lt continuous_const ((continuous_norm.comp continuous_subtype_val).pow 2)⟩

def radialCircleDomain : TopologicalSpace.Opens carrier.Carrier :=
  ⟨{p | -1 < height p ∧ height p < 0},
    (isOpen_lt continuous_const height_continuous).inter
      (isOpen_lt height_continuous continuous_const)⟩

def radialCircleToLoop (p : radialCircleDomain) : loopCircleDomain :=
  ⟨p.val.val, by
    intro hz
    have hh := norm_sphereFirst_sq_eq p.val.val
    rw [hz, norm_zero, zero_pow (by decide)] at hh
    have hlo : -1 < cliffordHeight p.val.val := p.property.1
    linarith⟩

theorem radialCircleToLoop_smooth :
    ContMDiff (𝓡∂ 3) (𝓡 3) ∞ radialCircleToLoop :=
  (DifferentialGeometry.Topology.contMDiff_subtypeVal_comp_iff
    loopCircleDomain radialCircleToLoop).mp
      (contMDiff_solidTorus_val.comp contMDiff_subtype_val)

def radialCircleForward (p : radialCircleDomain) : radialCircleBase × Circle :=
  (⟨(radialLoopBundleSupply (radialCircleToLoop p)).1, by
      have hh := radialLoop_height (radialCircleToLoop p)
      have hn : cliffordHeight p.val.val < 0 := p.property.2
      change (1 / 2 : ℝ) < ‖(radialLoopBundleSupply (radialCircleToLoop p)).1.val‖ ^ 2
      change cliffordHeight p.val.val = _ at hh
      linarith⟩,
    (radialLoopBundleSupply (radialCircleToLoop p)).2)

def radialCircleInverseSphere (q : radialCircleBase × Circle) : radialSphereInterior :=
  ⟨(radialLoopBundleSupply.symm (q.1.val, q.2)).val, by
    change cliffordHeight (radialLoopBundleSupply.symm (q.1.val, q.2)).val < 0
    rw [radialLoop_inverse_height]
    have hq : (1 / 2 : ℝ) < ‖q.1.val.val‖ ^ 2 := q.1.property
    linarith⟩

def radialCircleBackward (q : radialCircleBase × Circle) : radialCircleDomain :=
  ⟨sphereInteriorToCarrier (radialCircleInverseSphere q), by
    change -1 < cliffordHeight (radialLoopBundleSupply.symm (q.1.val, q.2)).val ∧
      cliffordHeight (radialLoopBundleSupply.symm (q.1.val, q.2)).val < 0
    rw [radialLoop_inverse_height]
    have hl : ‖q.1.val.val‖ < 1 := q.1.val.property
    have hn : (1 / 2 : ℝ) < ‖q.1.val.val‖ ^ 2 := q.1.property
    constructor <;> nlinarith [norm_nonneg q.1.val.val]⟩

theorem radialCircleForward_smooth :
    ContMDiff (𝓡∂ 3) ((𝓡 2).prod (𝓡 1)) ∞ radialCircleForward := by
  have hc := radialLoopBundleSupply.contMDiff.comp radialCircleToLoop_smooth
  have hf : ContMDiff (𝓡∂ 3) (𝓡 2) ∞ (fun p => (radialCircleForward p).1) :=
    (DifferentialGeometry.Topology.contMDiff_subtypeVal_comp_iff
      radialCircleBase (fun p => (radialCircleForward p).1)).mp hc.fst
  exact hf.prodMk hc.snd

theorem radialCircleInverseSphere_smooth :
    ContMDiff ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ radialCircleInverseSphere := by
  have hi : ContMDiff ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1)) ∞
      (fun q : radialCircleBase × Circle => (q.1.val, q.2)) :=
    (contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd
  have hv : ContMDiff (𝓡 3) (𝓡 3) ∞
      (Subtype.val : loopCircleDomain → SphereCarrier.{0}) := contMDiff_subtype_val
  have hh := hv.comp (radialLoopBundleSupply.symm.contMDiff.comp hi)
  exact (DifferentialGeometry.Topology.contMDiff_subtypeVal_comp_iff
    radialSphereInterior radialCircleInverseSphere).mp hh

theorem radialCircleBackward_smooth :
    ContMDiff ((𝓡 2).prod (𝓡 1)) (𝓡∂ 3) ∞ radialCircleBackward :=
  (DifferentialGeometry.Topology.contMDiff_subtypeVal_comp_iff
    radialCircleDomain radialCircleBackward).mp
      (sphereInteriorToCarrier_smooth.comp radialCircleInverseSphere_smooth)

def radialCircleProduct : radialCircleDomain
    ≃ₘ⟮𝓡∂ 3, (𝓡 2).prod (𝓡 1)⟯ (radialCircleBase × Circle) where
  toFun := radialCircleForward
  invFun := radialCircleBackward
  left_inv := by
    intro p
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (Subtype.val : loopCircleDomain → SphereCarrier.{0})
      (radialLoopBundleSupply.symm_apply_apply (radialCircleToLoop p))
  right_inv := by
    intro q
    have hh := radialLoopBundleSupply.apply_symm_apply (q.1.val, q.2)
    have he : radialCircleToLoop (radialCircleBackward q) =
        radialLoopBundleSupply.symm (q.1.val, q.2) := Subtype.ext rfl
    apply Prod.ext
    · apply Subtype.ext
      change (radialLoopBundleSupply (radialCircleToLoop (radialCircleBackward q))).1 = q.1.val
      rw [he]
      exact congrArg Prod.fst hh
    · change (radialLoopBundleSupply (radialCircleToLoop (radialCircleBackward q))).2 = q.2
      rw [he]
      exact congrArg Prod.snd hh
  contMDiff_toFun := radialCircleForward_smooth
  contMDiff_invFun := radialCircleBackward_smooth

def radialCircleProjection : C(radialCircleDomain, radialCircleBase) :=
  ⟨fun p => (radialCircleProduct p).1, radialCircleProduct.continuous.fst⟩

theorem radialCircleProjection_smooth :
    ContMDiff (𝓡∂ 3) (𝓡 2) ∞ radialCircleProjection := radialCircleProduct.contMDiff.fst

theorem radialCircleProjection_onto (p : radialCircleDomain) :
    Surjective (mfderiv (𝓡∂ 3) (𝓡 2) radialCircleProjection p) := by
  have hd := (radialCircleProduct.mfderivToContinuousLinearEquiv (by simp) p).surjective
  have hc := mfderiv_comp (g := fun q : radialCircleBase × Circle => q.1)
    (f := radialCircleProduct) p mdifferentiableAt_fst
    (radialCircleProduct.contMDiff.mdifferentiableAt (by simp))
  change mfderiv (𝓡∂ 3) (𝓡 2) radialCircleProjection p = _ at hc
  rw [mfderiv_fst] at hc
  intro v
  obtain ⟨w, hw⟩ := hd (v, (0 : TangentSpace (𝓡 1) (radialCircleProduct p).2))
  refine ⟨w, ?_⟩
  rw [hc]
  exact congrArg Prod.fst hw

theorem radialCircleProjection_height (p : radialCircleDomain) :
    height p.val = 1 - 2 * ‖(radialCircleProjection p).val.val‖ ^ 2 :=
  radialLoop_height (radialCircleToLoop p)

theorem radialCircleProduct_meridian (p : radialCircleDomain) :
    (radialCircleProduct p).2 = unitOf (sphereFirst p.val.val) := rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RadialBand
end
end

section

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology RealInnerProductSpace
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RadialBand

def radialBaseNorm (b : radialCircleBase) : ℝ := ‖b.val.val‖ ^ 2

theorem radialBaseNorm_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ radialBaseNorm :=
  (contDiff_norm_sq ℝ).contMDiff.comp (contMDiff_subtype_val.comp contMDiff_subtype_val)

theorem radialBaseNorm_mfderiv (b : radialCircleBase) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) radialBaseNorm b = 2 • innerSL ℝ b.val.val := by
  change mfderiv (𝓡 2) 𝓘(ℝ, ℝ)
    (fun y : radialCircleBase => (fun v : loopCircleBase => ‖v.val‖ ^ 2) y.val) b = _
  rw [DifferentialGeometry.mfderiv_restrict_open
      (fun v : loopCircleBase => ‖v.val‖ ^ 2) radialCircleBase b,
    DifferentialGeometry.mfderiv_restrict_open
      (fun v : EuclideanSpace ℝ (Fin 2) => ‖v‖ ^ 2) loopCircleBase b.val,
    mfderiv_eq_fderiv, fderiv_norm_sq_apply]
  rfl

theorem radialBaseNorm_regular (b : radialCircleBase) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) radialBaseNorm b ≠ 0 := by
  let z : EuclideanSpace ℝ (Fin 2) := b.val.val
  have hpos : (1 / 2 : ℝ) < ‖z‖ ^ 2 := b.property
  have hc : 2 * ‖z‖ ^ 2 ≠ 0 := by
    have hpos' : 0 < 2 * ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]
    exact ne_of_gt hpos'
  have hderiv : HasDerivAt (fun s : ℝ => ‖s • z‖ ^ 2) (2 * ‖z‖ ^ 2) 1 := by
    have h : HasDerivAt (fun s : ℝ => s ^ 2 * ‖z‖ ^ 2) (2 * ‖z‖ ^ 2) 1 :=
      ((hasDerivAt_pow 2 (1 : ℝ)).mul_const (‖z‖ ^ 2)).congr_deriv (by norm_num)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards with s
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hf : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 2) => ‖v‖ ^ 2) z :=
    (hasStrictFDerivAt_norm_sq z).differentiableAt
  have hfd : fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 2) => ‖v‖ ^ 2) z ≠ 0 :=
    DifferentialGeometry.fderiv_ne_zero_of_hasDerivAt_smul hf hderiv hc
  have hmf : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) radialBaseNorm b =
      fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 2) => ‖v‖ ^ 2) z := by
    rw [radialBaseNorm_mfderiv, fderiv_norm_sq_apply]
    simp only [z]
    rfl
  intro hzero
  rw [hmf] at hzero
  exact hfd hzero

def radialDefiningAmbient (l : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if l = 0 then (3 / 4 : ℝ) - ‖z‖ ^ 2 else ‖z‖ ^ 2 - (7 / 8 : ℝ)

def radialCircleDefining (l : Fin 2) (b : radialCircleBase) : ℝ :=
  radialDefiningAmbient l b.val.val

theorem radialDefiningAmbient_smooth (l : Fin 2) :
    ContDiff ℝ ∞ (radialDefiningAmbient l) := by
  by_cases hl : l = 0
  · have hf : radialDefiningAmbient l =
        (fun z : EuclideanSpace ℝ (Fin 2) => (3 / 4 : ℝ) - ‖z‖ ^ 2) := by
      funext z
      unfold radialDefiningAmbient
      rw [ite_eq_left hl]
    rw [hf]
    exact contDiff_const.sub (contDiff_norm_sq ℝ)
  · have hf : radialDefiningAmbient l =
        (fun z : EuclideanSpace ℝ (Fin 2) => ‖z‖ ^ 2 - (7 / 8 : ℝ)) := by
      funext z
      unfold radialDefiningAmbient
      rw [ite_eq_right hl]
    rw [hf]
    exact (contDiff_norm_sq ℝ).sub contDiff_const

theorem radialCircleDefining_smooth (l : Fin 2) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (radialCircleDefining l) :=
  (radialDefiningAmbient_smooth l).contMDiff.comp
    (contMDiff_subtype_val.comp contMDiff_subtype_val)

private theorem mfderiv_sub_const_radial {f : radialCircleBase → ℝ} {x : radialCircleBase}
    (hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) f x) (c : ℝ) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => f y - c) x = mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f x :=
  (hf.hasMFDerivAt.sub (hasMFDerivAt_const (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) c x)).mfderiv.trans
    (sub_zero _)

theorem radialCircleDefining_mfderiv (l : Fin 2) (b : radialCircleBase) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (radialCircleDefining l) b =
      if l = 0 then -(2 • innerSL ℝ b.val.val) else 2 • innerSL ℝ b.val.val := by
  have hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) radialBaseNorm b :=
    radialBaseNorm_smooth.mdifferentiableAt (by simp)
  by_cases hl : l = 0
  · rw [ite_eq_left hl,
      show radialCircleDefining l =
          (fun y : radialCircleBase => (3 / 4 : ℝ) - radialBaseNorm y) from by
        funext y
        simp only [radialCircleDefining, radialDefiningAmbient, ite_eq_left hl, radialBaseNorm]]
    exact (DifferentialGeometry.Manifold.mfderiv_const_sub_real (x := b) hf (3 / 4 : ℝ)).trans
      (congrArg Neg.neg (radialBaseNorm_mfderiv b))
  · rw [ite_eq_right hl,
      show radialCircleDefining l =
          (fun y : radialCircleBase => radialBaseNorm y - (7 / 8 : ℝ)) from by
        funext y
        simp only [radialCircleDefining, radialDefiningAmbient, ite_eq_right hl, radialBaseNorm]]
    exact (mfderiv_sub_const_radial (f := radialBaseNorm) (x := b) hf (7 / 8 : ℝ)).trans
      (radialBaseNorm_mfderiv b)

theorem radialCircleDefining_regular (l : Fin 2) (b : radialCircleBase) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (radialCircleDefining l) b ≠ 0 := by
  have hreg := radialBaseNorm_regular b
  by_cases hl : l = 0
  · have hderiv : HasDerivAt (fun t : ℝ => (3 / 4 : ℝ) - t) (-1) (radialBaseNorm b) := by
      have h := (hasDerivAt_const (x := radialBaseNorm b) (c := (3 / 4 : ℝ))).sub
        (hasDerivAt_id (x := radialBaseNorm b))
      convert h using 1
      · ext x
        simp
      · norm_num
    have h := DifferentialGeometry.mfderiv_comp_ne_zero_of_deriv_ne_zero
      (I := 𝓡 2) (f := radialBaseNorm) (φ := fun t : ℝ => (3 / 4 : ℝ) - t)
      (p := b) (c := -1) hderiv (by norm_num) hreg
    have hfun : radialCircleDefining l =
        (fun t : ℝ => (3 / 4 : ℝ) - t) ∘ radialBaseNorm := by
      funext x
      simp [radialCircleDefining, radialDefiningAmbient, hl, radialBaseNorm]
    rw [hfun]
    exact h
  · have hderiv : HasDerivAt (fun t : ℝ => t - (7 / 8 : ℝ)) 1 (radialBaseNorm b) := by
      have h := (hasDerivAt_id (x := radialBaseNorm b)).sub_const (7 / 8 : ℝ)
      convert h using 1
      ext x
      simp
    have h := DifferentialGeometry.mfderiv_comp_ne_zero_of_deriv_ne_zero
      (I := 𝓡 2) (f := radialBaseNorm) (φ := fun t : ℝ => t - (7 / 8 : ℝ))
      (p := b) (c := 1) hderiv (by norm_num) hreg
    have hfun : radialCircleDefining l =
        (fun t : ℝ => t - (7 / 8 : ℝ)) ∘ radialBaseNorm := by
      funext x
      simp [radialCircleDefining, radialDefiningAmbient, hl, radialBaseNorm]
    rw [hfun]
    exact h

theorem radialCircleDefining_no_double (b : radialCircleBase) {l l' : Fin 2}
    (hn : l ≠ l') (hl : radialCircleDefining l b = 0)
    (hl' : radialCircleDefining l' b = 0) : False := by
  fin_cases l <;> fin_cases l'
  · exact hn rfl
  · change (3 / 4 : ℝ) - ‖b.val.val‖ ^ 2 = 0 at hl
    change ‖b.val.val‖ ^ 2 - (7 / 8 : ℝ) = 0 at hl'
    linarith only [hl, hl']
  · change ‖b.val.val‖ ^ 2 - (7 / 8 : ℝ) = 0 at hl
    change (3 / 4 : ℝ) - ‖b.val.val‖ ^ 2 = 0 at hl'
    linarith only [hl, hl']
  · exact hn rfl

def radialCircleCornerBase : Set radialCircleBase :=
  {b | (3 / 4 : ℝ) ≤ radialBaseNorm b ∧ radialBaseNorm b ≤ (7 / 8 : ℝ)}

theorem radialCircleCornerBase_eq : radialCircleCornerBase =
    {b | ∀ l : Fin 2, radialCircleDefining l b ≤ 0} := by
  ext b
  constructor
  · rintro ⟨hlo, hhi⟩ l
    fin_cases l
    · change (3 / 4 : ℝ) - radialBaseNorm b ≤ 0
      linarith only [hlo]
    · change radialBaseNorm b - (7 / 8 : ℝ) ≤ 0
      linarith only [hhi]
  · intro h
    have hlo := h (0 : Fin 2)
    have hhi := h (1 : Fin 2)
    change (3 / 4 : ℝ) - radialBaseNorm b ≤ 0 at hlo
    change radialBaseNorm b - (7 / 8 : ℝ) ≤ 0 at hhi
    exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

def radialCircleCornerAmbient : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | (3 / 4 : ℝ) ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ (7 / 8 : ℝ)}

theorem radialCircleCornerAmbient_compact : IsCompact radialCircleCornerAmbient := by
  have hc : IsClosed radialCircleCornerAmbient :=
    (isClosed_le continuous_const (continuous_norm.pow 2)).inter
      (isClosed_le (continuous_norm.pow 2) continuous_const)
  apply (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).of_isClosed_subset hc
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  have hhi : ‖z‖ ^ 2 ≤ (7 / 8 : ℝ) := hz.2
  nlinarith only [hhi, norm_nonneg z]

theorem radialCircleCornerBase_image :
    (fun b : radialCircleBase => b.val.val) '' radialCircleCornerBase =
      radialCircleCornerAmbient := by
  ext z
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact hb
  · intro hz
    have hnorm : ‖z‖ < 1 := by nlinarith only [hz.2, norm_nonneg z]
    have hpos : (1 / 2 : ℝ) < ‖z‖ ^ 2 := by linarith only [hz.1]
    exact ⟨⟨⟨z, hnorm⟩, hpos⟩, hz, rfl⟩

theorem radialCircleCornerBase_compact : IsCompact radialCircleCornerBase := by
  have he : Topology.IsEmbedding (fun b : radialCircleBase => b.val.val) :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  apply he.isCompact_iff.mpr
  rw [radialCircleCornerBase_image]
  exact radialCircleCornerAmbient_compact

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RadialBand
end
end

section

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology RealInnerProductSpace
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RadialBand

def radialRoundingAmbient (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (‖z‖ ^ 2 - (3 / 4 : ℝ)) * (‖z‖ ^ 2 - (7 / 8 : ℝ))

def radialCircleRounding (b : radialCircleBase) : ℝ := radialRoundingAmbient b.val.val

theorem radialRoundingAmbient_smooth : ContDiff ℝ ∞ radialRoundingAmbient :=
  ((contDiff_norm_sq ℝ).sub contDiff_const).mul
    ((contDiff_norm_sq ℝ).sub contDiff_const)

theorem radialCircleRounding_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ radialCircleRounding :=
  radialRoundingAmbient_smooth.contMDiff.comp
    (contMDiff_subtype_val.comp contMDiff_subtype_val)

theorem radialRoundingAmbient_deriv (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt radialRoundingAmbient
      ((‖z‖ ^ 2 - (3 / 4 : ℝ)) • ((2 : ℕ) • innerSL ℝ z) +
        (‖z‖ ^ 2 - (7 / 8 : ℝ)) • ((2 : ℕ) • innerSL ℝ z)) z :=
  ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.sub_const (3 / 4 : ℝ)).mul
    ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.sub_const (7 / 8 : ℝ))

theorem radialCircleRounding_mfderiv (b : radialCircleBase) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) radialCircleRounding b =
      (radialBaseNorm b - (3 / 4 : ℝ)) • ((2 : ℕ) • innerSL ℝ b.val.val) +
        (radialBaseNorm b - (7 / 8 : ℝ)) • ((2 : ℕ) • innerSL ℝ b.val.val) := by
  change mfderiv (𝓡 2) 𝓘(ℝ, ℝ)
    (fun y : radialCircleBase => (fun v : loopCircleBase =>
      radialRoundingAmbient v.val) y.val) b = _
  rw [DifferentialGeometry.mfderiv_restrict_open
    (fun v : loopCircleBase => radialRoundingAmbient v.val) radialCircleBase b]
  rw [DifferentialGeometry.mfderiv_restrict_open
    radialRoundingAmbient loopCircleBase b.val, mfderiv_eq_fderiv]
  change fderiv ℝ radialRoundingAmbient b.val.val =
      (‖b.val.val‖ ^ 2 - (3 / 4 : ℝ)) • ((2 : ℕ) • innerSL ℝ b.val.val) +
        (‖b.val.val‖ ^ 2 - (7 / 8 : ℝ)) • ((2 : ℕ) • innerSL ℝ b.val.val)
  exact (HasFDerivAt.fderiv (radialRoundingAmbient_deriv b.val.val) :
    fderiv ℝ radialRoundingAmbient b.val.val =
      (‖b.val.val‖ ^ 2 - (3 / 4 : ℝ)) • ((2 : ℕ) • innerSL ℝ b.val.val) +
        (‖b.val.val‖ ^ 2 - (7 / 8 : ℝ)) • ((2 : ℕ) • innerSL ℝ b.val.val))

theorem radialCircleRounding_regular (b : radialCircleBase)
    (hb : radialCircleRounding b = 0) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) radialCircleRounding b ≠ 0 := by
  have hreg := radialBaseNorm_regular b
  have hb' : (radialBaseNorm b - (3 / 4 : ℝ)) * (radialBaseNorm b - (7 / 8 : ℝ)) = 0 := by
    change (radialBaseNorm b - (3 / 4 : ℝ)) * (radialBaseNorm b - (7 / 8 : ℝ)) = 0 at hb
    exact hb
  have hderiv : HasDerivAt (fun t : ℝ => (t - (3 / 4 : ℝ)) * (t - (7 / 8 : ℝ)))
      (2 * radialBaseNorm b - (3 / 4 : ℝ) - (7 / 8 : ℝ)) (radialBaseNorm b) := by
    have h1 : HasDerivAt (fun t : ℝ => t - (3 / 4 : ℝ)) 1 (radialBaseNorm b) :=
      (hasDerivAt_id (x := radialBaseNorm b)).sub_const (3 / 4 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => t - (7 / 8 : ℝ)) 1 (radialBaseNorm b) :=
      (hasDerivAt_id (x := radialBaseNorm b)).sub_const (7 / 8 : ℝ)
    have h := h1.mul h2
    convert h using 1
    ring
  have hc : 2 * radialBaseNorm b - (3 / 4 : ℝ) - (7 / 8 : ℝ) ≠ 0 := by
    rcases mul_eq_zero.mp hb' with h | h
    · have h1 : radialBaseNorm b = 3 / 4 := sub_eq_zero.mp h
      rw [h1]
      norm_num
    · have h1 : radialBaseNorm b = 7 / 8 := sub_eq_zero.mp h
      rw [h1]
      norm_num
  have h := DifferentialGeometry.mfderiv_comp_ne_zero_of_deriv_ne_zero
    (I := 𝓡 2) (f := radialBaseNorm)
    (φ := fun t : ℝ => (t - (3 / 4 : ℝ)) * (t - (7 / 8 : ℝ)))
    (p := b) (c := 2 * radialBaseNorm b - (3 / 4 : ℝ) - (7 / 8 : ℝ)) hderiv hc hreg
  have hfun : radialCircleRounding =
      (fun t : ℝ => (t - (3 / 4 : ℝ)) * (t - (7 / 8 : ℝ))) ∘ radialBaseNorm := by
    funext x
    simp [radialCircleRounding, radialRoundingAmbient, radialBaseNorm]
  rw [hfun]
  exact h

theorem radialCircleRounding_sublevel : {b | radialCircleRounding b ≤ 0} =
    radialCircleCornerBase := by
  ext b
  change (radialBaseNorm b - (3 / 4 : ℝ)) * (radialBaseNorm b - (7 / 8 : ℝ)) ≤ 0 ↔
    (3 / 4 : ℝ) ≤ radialBaseNorm b ∧ radialBaseNorm b ≤ (7 / 8 : ℝ)
  constructor
  · intro h
    constructor
    · by_contra! hl
      have hp : 0 < ((3 / 4 : ℝ) - radialBaseNorm b) *
          ((7 / 8 : ℝ) - radialBaseNorm b) := mul_pos (sub_pos.mpr hl) (by linarith)
      nlinarith
    · by_contra! hh
      have hp : 0 < (radialBaseNorm b - (3 / 4 : ℝ)) *
          (radialBaseNorm b - (7 / 8 : ℝ)) := mul_pos (by linarith) (sub_pos.mpr hh)
      linarith
  · rintro ⟨hl, hh⟩
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) (sub_nonpos.mpr hh)

theorem radialCircleRounding_compact : IsCompact {b | radialCircleRounding b ≤ 0} := by
  rw [radialCircleRounding_sublevel]
  exact radialCircleCornerBase_compact

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RadialBand
end
end

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RadialBand
local instance carrierChartsCircleRegion :
    ChartedSpace (EuclideanHalfSpace 3) carrier.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance
local instance carrierSmoothCircleRegion : IsManifold (𝓡∂ 3) ∞ carrier.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

def radialCircleTopBase : TopologicalSpace.Opens radialCircleBase := ⊤
def radialCircleTopDomain : TopologicalSpace.Opens radialCircleDomain :=
  TopologicalSpace.Opens.comap radialCircleProjection radialCircleTopBase

def radialCircleTopForward (p : radialCircleTopDomain) : radialCircleTopBase × Circle :=
  (⟨(radialCircleProduct p.val).1, mem_univ _⟩, (radialCircleProduct p.val).2)

def radialCircleTopBackward (q : radialCircleTopBase × Circle) : radialCircleTopDomain :=
  ⟨radialCircleProduct.symm (q.1.val, q.2), mem_univ _⟩

theorem radialCircleTopForward_smooth :
    ContMDiff (𝓡∂ 3) ((𝓡 2).prod (𝓡 1)) ∞ radialCircleTopForward := by
  have hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞
      (Subtype.val : radialCircleTopDomain → radialCircleDomain) := contMDiff_subtype_val
  have hd := radialCircleProduct.contMDiff.comp hv
  have hf : ContMDiff (𝓡∂ 3) (𝓡 2) ∞ (fun p => (radialCircleTopForward p).1) :=
    (DifferentialGeometry.Topology.contMDiff_subtypeVal_comp_iff
      radialCircleTopBase (fun p => (radialCircleTopForward p).1)).mp hd.fst
  exact hf.prodMk hd.snd

theorem radialCircleTopBackward_smooth :
    ContMDiff ((𝓡 2).prod (𝓡 1)) (𝓡∂ 3) ∞ radialCircleTopBackward := by
  have hi : ContMDiff ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1)) ∞
      (fun q : radialCircleTopBase × Circle => (q.1.val, q.2)) :=
    (contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd
  exact (DifferentialGeometry.Topology.contMDiff_subtypeVal_comp_iff
    radialCircleTopDomain radialCircleTopBackward).mp
      (radialCircleProduct.symm.contMDiff.comp hi)

def radialCircleTrivialization : radialCircleTopDomain
    ≃ₘ⟮𝓡∂ 3, (𝓡 2).prod (𝓡 1)⟯ (radialCircleTopBase × Circle) where
  toFun := radialCircleTopForward
  invFun := radialCircleTopBackward
  left_inv := by
    intro p
    apply Subtype.ext
    exact radialCircleProduct.symm_apply_apply p.val
  right_inv := by
    intro q
    have hh := radialCircleProduct.apply_symm_apply (q.1.val, q.2)
    have hf := congrArg Prod.fst hh
    have hs := congrArg Prod.snd hh
    apply Prod.ext
    · exact Subtype.ext hf
    · exact hs
  contMDiff_toFun := radialCircleTopForward_smooth
  contMDiff_invFun := radialCircleTopBackward_smooth

def radialCircleRegion : CircleRegion carrier where
  Base := radialCircleBase
  domain := radialCircleDomain
  domain_interior := fun p hp => sphereInteriorToCarrier_interior
    (openCarrierToSphere ⟨p, hp.2⟩)
  proj := radialCircleProjection
  proj_smooth := radialCircleProjection_smooth
  proj_submersion := radialCircleProjection_onto
  neighborhood _ := radialCircleTopBase
  mem_neighborhood _ := mem_univ _
  trivialization _ := radialCircleTrivialization
  projection_trivialization _ _ := rfl
  definingCount := 2
  defining := radialCircleDefining
  defining_smooth := radialCircleDefining_smooth
  defining_regular l b _ := radialCircleDefining_regular l b
  depth_le_two b := by
    exact (Finset.card_filter_le _ _).trans (by simp)
  defining_independent b l l' hn hl hl' :=
    (radialCircleDefining_no_double b hn hl hl').elim
  cornerBase := radialCircleCornerBase
  cornerBase_eq := radialCircleCornerBase_eq
  cornerBase_compact := radialCircleCornerBase_compact
  cornerCount := 0
  cornerChart k := k.elim0
  cornerChart_source k := k.elim0
  cornerChart_disjoint k := k.elim0
  cornerFirst k := k.elim0
  cornerSecond k := k.elim0
  corner_ne k := k.elim0
  cornerScale k := k.elim0
  cornerScale_pos k := k.elim0
  chart_first k := k.elim0
  chart_second k := k.elim0
  chart_other k := k.elim0
  corner_center b l l' hn hl hl' := (radialCircleDefining_no_double b hn hl hl').elim
  rounding := radialCircleRounding
  rounding_smooth := radialCircleRounding_smooth
  rounding_regular := radialCircleRounding_regular
  rounding_chart k := k.elim0
  rounding_agree := by simpa using radialCircleRounding_sublevel
  rounded_compact := radialCircleRounding_compact

theorem radialCircleRegion_range : radialCircleRegion.region =
    {p : carrier.Carrier | -(3 / 4 : ℝ) ≤ height p ∧ height p ≤ -(1 / 2 : ℝ)} := by
  ext p
  constructor
  · rintro ⟨q, ⟨hl, hh⟩, rfl⟩
    have he := radialCircleProjection_height q
    change height q.val = 1 - 2 * radialBaseNorm (radialCircleProjection q) at he
    change (3 / 4 : ℝ) ≤ radialBaseNorm (radialCircleProjection q) at hl
    change radialBaseNorm (radialCircleProjection q) ≤ (7 / 8 : ℝ) at hh
    refine ⟨?_, ?_⟩
    · calc -(3 / 4 : ℝ) = 1 - 2 * (7 / 8 : ℝ) := by norm_num
        _ ≤ 1 - 2 * radialBaseNorm (radialCircleProjection q) :=
          sub_le_sub_left (mul_le_mul_of_nonneg_left hh zero_le_two) 1
        _ = height q.val := he.symm
    · calc height q.val = 1 - 2 * radialBaseNorm (radialCircleProjection q) := he
        _ ≤ 1 - 2 * (3 / 4 : ℝ) :=
          sub_le_sub_left (mul_le_mul_of_nonneg_left hl zero_le_two) 1
        _ = -(1 / 2 : ℝ) := by norm_num
  · rintro ⟨hl, hh⟩
    have hi : -1 < height p ∧ height p < 0 :=
      ⟨lt_of_lt_of_le (by norm_num : (-1 : ℝ) < -(3 / 4)) hl,
        lt_of_le_of_lt hh (by norm_num : (-(1 / 2) : ℝ) < 0)⟩
    let q : radialCircleDomain := ⟨p, hi⟩
    refine ⟨q, ?_, rfl⟩
    have he := radialCircleProjection_height q
    change height p = 1 - 2 * radialBaseNorm (radialCircleProjection q) at he
    change (3 / 4 : ℝ) ≤ radialBaseNorm (radialCircleProjection q) ∧
      radialBaseNorm (radialCircleProjection q) ≤ (7 / 8 : ℝ)
    have hge : (2 : ℝ) * (3 / 4 : ℝ) ≤ (2 : ℝ) * radialBaseNorm (radialCircleProjection q) := by
      calc (2 : ℝ) * (3 / 4 : ℝ) = 1 - (-(1 / 2) : ℝ) := by norm_num
        _ ≤ 1 - height p := sub_le_sub_left hh 1
        _ = (2 : ℝ) * radialBaseNorm (radialCircleProjection q) := by rw [he]; ring
    have hle : (2 : ℝ) * radialBaseNorm (radialCircleProjection q) ≤ (2 : ℝ) * (7 / 8 : ℝ) := by
      calc (2 : ℝ) * radialBaseNorm (radialCircleProjection q) = 1 - height p := by rw [he]; ring
        _ ≤ 1 - (-(3 / 4) : ℝ) := sub_le_sub_left hl 1
        _ = (2 : ℝ) * (7 / 8 : ℝ) := by norm_num
    refine ⟨?_, ?_⟩
    · exact (mul_le_mul_iff_of_pos_left (by norm_num : (0 : ℝ) < 2)).mp hge
    · exact (mul_le_mul_iff_of_pos_left (by norm_num : (0 : ℝ) < 2)).mp hle

theorem radialCircleRegion_rounded : radialCircleRegion.rounded = radialCircleRegion.region := by
  change Subtype.val '' (radialCircleProjection ⁻¹' {b | radialCircleRounding b ≤ 0}) =
    Subtype.val '' (radialCircleProjection ⁻¹' radialCircleCornerBase)
  rw [radialCircleRounding_sublevel]

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RadialBand

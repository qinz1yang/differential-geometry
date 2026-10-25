import Mathlib.Analysis.InnerProductSpace.Calculus
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialCircleProduct
import DifferentialGeometry.Analysis.Calculus.Derivative.Radial
import DifferentialGeometry.Analysis.Calculus.Manifold.ChainRule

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

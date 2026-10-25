import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialCircleDefiners
import DifferentialGeometry.Analysis.Calculus.Manifold.ChainRule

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

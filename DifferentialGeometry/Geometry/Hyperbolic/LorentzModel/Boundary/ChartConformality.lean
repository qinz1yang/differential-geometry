/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hongzhou Lin
-/
module

public import DifferentialGeometry.Analysis.Calculus.Quasiconformal.DerivativeEccentricity
public import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Boundary.ChartAction
public import DifferentialGeometry.Analysis.Calculus.Conformal.DistanceScaling

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Matrix
open scoped Topology ContDiff

namespace DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Boundary.ChartConformality

open DifferentialGeometry.Hyperbolic
open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Boundary.MobiusTransformations DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Horosphere GeodesicFlow DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Boundary.ChartAction

variable {m : ℕ}

local instance : MulAction (IsometryGroup m) (BoundaryH (m + 1)) :=
  poBoundaryMulAction (by omega)

theorem rawImage_eq_denominator_smul (A : LorGrp (m + 1)) {x : Horizontal m}
    (hx : x ∈ chartDomain (QuotientGroup.mk' _ A)) :
    rawImage A x = denominator A x •
      horoVec (fun i => chartAction (QuotientGroup.mk' _ A) x i) := by
  let y := chartAction (QuotientGroup.mk' _ A) x
  have he : boundaryRep (rawImage A x) = boundaryRep (horoVec (fun i => y i)) := by
    have h := congrArg BoundaryH.val (embed_chartAction (QuotientGroup.mk' _ A) hx)
    rw [action_mk_val] at h
    exact h.symm
  have hd := congrArg vHeight he
  simp only [boundaryRep, vHeight_smul, vHeight_horoVec, mul_one] at hd
  change (tc (rawImage A x))⁻¹ * denominator A x = (tc (horoVec (fun i => y i)))⁻¹ at hd
  have hd' : tc (rawImage A x) * (tc (horoVec (fun i => y i)))⁻¹ = denominator A x := by
    rw [← hd, ← mul_assoc, mul_inv_cancel₀ (rawImage_time_ne_zero A x), one_mul]
  calc
    rawImage A x = tc (rawImage A x) • boundaryRep (rawImage A x) := by
      rw [boundaryRep, smul_smul, mul_inv_cancel₀ (rawImage_time_ne_zero A x), one_smul]
    _ = tc (rawImage A x) • boundaryRep (horoVec (fun i => y i)) := by rw [he]
    _ = denominator A x • horoVec (fun i => y i) := by
      rw [boundaryRep, smul_smul, hd']

theorem lorB_horoVec_horizontal (x y : Horizontal m) :
    lorB (horoVec (fun i => x i)) (horoVec (fun i => y i)) = -dist x y ^ 2 / 2 := by
  rw [lorB_horoVec_horoVec]
  have hs : normSq ((fun i => x i) - (fun i => y i)) = dist x y ^ 2 := by
    change normSq (fun i => (x - y) i) = _
    rw [normSq_horizontal, dist_eq_norm]
  rw [hs]

theorem dist_sq_mul_denominator (A : LorGrp (m + 1)) {x y : Horizontal m}
    (hx : x ∈ chartDomain (QuotientGroup.mk' _ A))
    (hy : y ∈ chartDomain (QuotientGroup.mk' _ A)) :
    dist (chartAction (QuotientGroup.mk' _ A) x) (chartAction (QuotientGroup.mk' _ A) y) ^ 2 *
        denominator A x * denominator A y = dist x y ^ 2 := by
  have h := lorB_matOf_mulVec A (horoVec (fun i => x i)) (horoVec (fun i => y i))
  change lorB (rawImage A x) (rawImage A y) = _ at h
  rw [rawImage_eq_denominator_smul A hx, rawImage_eq_denominator_smul A hy,
    lorB_smul_left, lorB_smul_right, lorB_horoVec_horizontal, lorB_horoVec_horizontal] at h
  nlinarith

theorem norm_fderiv_sq_mul_denominator (A : LorGrp (m + 1)) {x : Horizontal m}
    (hx : x ∈ chartDomain (QuotientGroup.mk' _ A)) (v : Horizontal m) :
    ‖fderiv ℝ (chartAction (QuotientGroup.mk' _ A)) x v‖ ^ 2 * denominator A x ^ 2 =
      ‖v‖ ^ 2 := by
  let g : IsometryGroup m := QuotientGroup.mk' _ A
  have hD : ContinuousAt (denominator A) x :=
    (contDiff_denominator A 0).continuous.continuousAt
  have hdiff : DifferentiableAt ℝ (chartAction g) x :=
    differentiableAt_chartAction g hx
  have hev : ∀ᶠ y in 𝓝 x,
      dist (chartAction g y) (chartAction g x) ^ 2 * denominator A y * denominator A x =
        dist y x ^ 2 := by
    filter_upwards [(isOpen_chartDomain g).mem_nhds hx] with y hy
    exact dist_sq_mul_denominator A hy hx
  exact Analysis.norm_fderiv_sq_mul_of_dist_sq_mul_eq hD hdiff hev v

theorem norm_fderiv_eq (A : LorGrp (m + 1)) {x : Horizontal m}
    (hx : x ∈ chartDomain (QuotientGroup.mk' _ A)) (v : Horizontal m) :
    ‖fderiv ℝ (chartAction (QuotientGroup.mk' _ A)) x v‖ =
      |denominator A x|⁻¹ * ‖v‖ := by
  let g : IsometryGroup m := QuotientGroup.mk' _ A
  have hD : ContinuousAt (denominator A) x :=
    (contDiff_denominator A 0).continuous.continuousAt
  have hDx : denominator A x ≠ 0 := (denominator_ne_zero_iff A x).mpr hx
  have hdiff : DifferentiableAt ℝ (chartAction g) x :=
    differentiableAt_chartAction g hx
  have hev : ∀ᶠ y in 𝓝 x,
      dist (chartAction g y) (chartAction g x) ^ 2 * denominator A y * denominator A x =
        dist y x ^ 2 := by
    filter_upwards [(isOpen_chartDomain g).mem_nhds hx] with y hy
    exact dist_sq_mul_denominator A hy hx
  exact Analysis.norm_fderiv_of_dist_sq_mul_eq hD hDx hdiff hev v

theorem isConformalMap_fderiv_chartAction (g : IsometryGroup m) {x : Horizontal m}
    (hx : x ∈ chartDomain g) : IsConformalMap (fderiv ℝ (chartAction g) x) := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective _ g
  have hD : ContinuousAt (denominator A) x :=
    (contDiff_denominator A 0).continuous.continuousAt
  have hDx : denominator A x ≠ 0 := (denominator_ne_zero_iff A x).mpr hx
  have hdiff : DifferentiableAt ℝ (chartAction (QuotientGroup.mk' _ A)) x :=
    differentiableAt_chartAction (QuotientGroup.mk' _ A) hx
  have hev : ∀ᶠ y in 𝓝 x,
      dist (chartAction (QuotientGroup.mk' _ A) y)
          (chartAction (QuotientGroup.mk' _ A) x) ^ 2 * denominator A y * denominator A x =
        dist y x ^ 2 := by
    filter_upwards [(isOpen_chartDomain (QuotientGroup.mk' _ A)).mem_nhds hx] with y hy
    exact dist_sq_mul_denominator A hy hx
  exact Analysis.isConformalMap_fderiv_of_dist_sq_mul_eq hD hDx hdiff hev

variable [Nonempty (Fin m)]

theorem ae_chartEccentricity_conjugacy (g h : IsometryGroup m)
    (ψ : BoundaryH (m + 1) → BoundaryH (m + 1)) (F : Horizontal m ≃ₜ Horizontal m)
    (hF : ∀ x, embed (F x) = ψ (embed x))
    (heq : ∀ v, ψ (g • v) = h • ψ v)
    (hdiff : ∀ᵐ x ∂(volume : Measure (Horizontal m)), DifferentiableAt ℝ F x)
    (hinverse : ∀ᵐ x ∂(volume : Measure (Horizontal m)),
      (fderiv ℝ F.symm (F x)).comp (fderiv ℝ F x) = ContinuousLinearMap.id ℝ (Horizontal m) ∧
      (fderiv ℝ F x).comp (fderiv ℝ F.symm (F x)) = ContinuousLinearMap.id ℝ (Horizontal m)) :
    ∀ᵐ x ∂(volume : Measure (Horizontal m)),
      DerivativeEccentricity.chartEccentricity F (chartAction g x) =
        DerivativeEccentricity.chartEccentricity F x := by
  filter_upwards [ae_fderiv_conjugacy g h ψ F hF heq hdiff, hinverse,
    (quasiMeasurePreserving_chartAction g).2.ae hinverse] with x hchain hix higx
  exact DerivativeEccentricity.eccentricity_conjugacy _ _ _ _ _ _ _ _
    hix.2 higx.1
    (inverse_fderiv_chartAction g hchain.1) (fderiv_inverse_chartAction g hchain.1)
    (inverse_fderiv_chartAction h hchain.2.1) (fderiv_inverse_chartAction h hchain.2.1)
    (isConformalMap_fderiv_chartAction g hchain.1)
    (isConformalMap_fderiv_chartAction h hchain.2.1) hchain.2.2

end DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Boundary.ChartConformality

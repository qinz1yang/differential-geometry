module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import DifferentialGeometry.Analysis.InnerProductSpace.AdjustmentFactorization
public import DifferentialGeometry.Analysis.InnerProductSpace.Projection
public import DifferentialGeometry.Analysis.InnerProductSpace.Orthogonal

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Analysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem hasFDerivAt_adjustmentMap (Q : Submodule ℝ H) [Q.HasOrthogonalProjection]
    {P : H → H} {ψ : H → ℝ} {y : H} (hP : DifferentiableAt ℝ P (Q.starProjection y))
    (hψ : DifferentiableAt ℝ ψ y) :
    HasFDerivAt (adjustmentMap Q P ψ)
      (ContinuousLinearMap.id ℝ H +
        (ψ y • ((fderiv ℝ P (Q.starProjection y)).comp Q.starProjection - Q.starProjection) +
          (fderiv ℝ ψ y).smulRight (P (Q.starProjection y) - Q.starProjection y))) y := by
  have hv : HasFDerivAt (fun z => P (Q.starProjection z) - Q.starProjection z)
      ((fderiv ℝ P (Q.starProjection y)).comp Q.starProjection - Q.starProjection) y :=
    (hP.hasFDerivAt.comp y Q.starProjection.hasFDerivAt).sub Q.starProjection.hasFDerivAt
  exact (hasFDerivAt_id y).add (hψ.hasFDerivAt.smul hv)

theorem adjustmentMap_step_value (Q : Submodule ℝ H) [Q.HasOrthogonalProjection]
    {P : H → H} {ψ : H → ℝ} {y z₀ : H} {a E₀ ρ : ℝ}
    (hψI : ψ y ∈ Icc (0 : ℝ) 1)
    (hvalue : ‖P (Q.starProjection y) - Q.starProjection y‖ ≤ a * ρ)
    (hprior : ‖y - z₀‖ ≤ E₀ * ρ) :
    ‖adjustmentMap Q P ψ y - z₀‖ ≤ (E₀ + a) * ρ := by
  rw [adjustmentMap_apply]
  have h1 : ‖ψ y • (P (Q.starProjection y) - Q.starProjection y)‖ ≤ a * ρ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hψI.1]
    have h := mul_le_mul_of_nonneg_right hψI.2 (norm_nonneg
      (P (Q.starProjection y) - Q.starProjection y))
    linarith
  have h2 : y + ψ y • (P (Q.starProjection y) - Q.starProjection y) - z₀ =
      (y - z₀) + ψ y • (P (Q.starProjection y) - Q.starProjection y) := by abel
  rw [h2]
  calc _ ≤ ‖y - z₀‖ + ‖ψ y • (P (Q.starProjection y) - Q.starProjection y)‖ := norm_add_le _ _
    _ ≤ E₀ * ρ + a * ρ := add_le_add hprior h1
    _ = (E₀ + a) * ρ := by ring

theorem adjustmentMap_step_deriv (Q : Submodule ℝ H) [Q.HasOrthogonalProjection]
    {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {P : H → H} {ψ : H → ℝ} {y : H} (hP : DifferentiableAt ℝ P (Q.starProjection y))
    (hψ : DifferentiableAt ℝ ψ y) (A : H →L[ℝ] H) (Df DF₀ : T →L[ℝ] H) (w : T)
    {a b d L ν H₀ ρ N : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hL : 0 ≤ L) (hH : 0 ≤ H₀)
    (hρ : 0 < ρ) (hN : 0 ≤ N) (hψI : ψ y ∈ Icc (0 : ℝ) 1)
    (hA : ‖ContinuousLinearMap.id ℝ H - A‖ ≤ 1)
    (hvalue : ‖P (Q.starProjection y) - Q.starProjection y‖ ≤ a * ρ)
    (hcut : ‖fderiv ℝ ψ y‖ ≤ b / ρ)
    (hcomparison : ‖fderiv ℝ P (Q.starProjection y) - A‖ ≤ d)
    (hfirst : ‖DF₀ w‖ ≤ L * N)
    (hnormal : ‖(ContinuousLinearMap.id ℝ H - A) (Q.starProjection (DF₀ w))‖ ≤ ν * N)
    (hprior : ‖Df w - DF₀ w‖ ≤ H₀ * N) :
    ‖fderiv ℝ (adjustmentMap Q P ψ) y (Df w) - DF₀ w‖ ≤
      (a * b * (L + H₀) + d * (L + H₀) + ν + 2 * H₀) * N := by
  rw [(hasFDerivAt_adjustmentMap Q hP hψ).fderiv]
  set u := Df w with hu
  set D := fderiv ℝ P (Q.starProjection y) with hD
  set v := P (Q.starProjection y) - Q.starProjection y with hv
  have hQ1 : ∀ z : H, ‖Q.starProjection z‖ ≤ ‖z‖ := fun z => Q.norm_starProjection_apply_le z
  have hu_le : ‖u‖ ≤ (L + H₀) * N := by
    have h' : ‖u‖ ≤ ‖DF₀ w‖ + ‖u - DF₀ w‖ := by
      have := norm_add_le (DF₀ w) (u - DF₀ w)
      rwa [add_sub_cancel] at this
    linarith
  have hsplit : (ContinuousLinearMap.id ℝ H +
        (ψ y • (D.comp Q.starProjection - Q.starProjection) +
          (fderiv ℝ ψ y).smulRight v)) u - DF₀ w =
      (u - DF₀ w) + ψ y • ((D - A) (Q.starProjection u) -
        (ContinuousLinearMap.id ℝ H - A) (Q.starProjection u)) + (fderiv ℝ ψ y u) • v := by
    simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, smul_sub]
    abel
  rw [hsplit]
  have hnorm_u : ‖(ContinuousLinearMap.id ℝ H - A) (Q.starProjection u)‖ ≤ ν * N + H₀ * N := by
    have heq : (ContinuousLinearMap.id ℝ H - A) (Q.starProjection u) =
        (ContinuousLinearMap.id ℝ H - A) (Q.starProjection (DF₀ w)) +
          (ContinuousLinearMap.id ℝ H - A) (Q.starProjection (u - DF₀ w)) := by
      rw [← map_add, ← map_add, add_sub_cancel]
    rw [heq]
    refine (norm_add_le _ _).trans (add_le_add hnormal ?_)
    calc _ ≤ ‖ContinuousLinearMap.id ℝ H - A‖ * ‖Q.starProjection (u - DF₀ w)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖u - DF₀ w‖ := mul_le_mul hA (hQ1 _) (norm_nonneg _) zero_le_one
      _ ≤ H₀ * N := by rw [one_mul]; exact hprior
  have hcomp_u : ‖(D - A) (Q.starProjection u)‖ ≤ d * ((L + H₀) * N) :=
    calc _ ≤ ‖D - A‖ * ‖Q.starProjection u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ d * ((L + H₀) * N) := mul_le_mul hcomparison ((hQ1 u).trans hu_le) (norm_nonneg _) hd
  have hmid : ‖ψ y • ((D - A) (Q.starProjection u) -
      (ContinuousLinearMap.id ℝ H - A) (Q.starProjection u))‖ ≤
        d * ((L + H₀) * N) + (ν * N + H₀ * N) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hψI.1]
    have h := norm_sub_le ((D - A) (Q.starProjection u))
      ((ContinuousLinearMap.id ℝ H - A) (Q.starProjection u))
    have hnn : 0 ≤ ‖(D - A) (Q.starProjection u) -
        (ContinuousLinearMap.id ℝ H - A) (Q.starProjection u)‖ := norm_nonneg _
    calc _ ≤ 1 * ‖(D - A) (Q.starProjection u) -
          (ContinuousLinearMap.id ℝ H - A) (Q.starProjection u)‖ :=
          mul_le_mul_of_nonneg_right hψI.2 hnn
      _ ≤ _ := by linarith
  have hcutu : ‖(fderiv ℝ ψ y u) • v‖ ≤ a * b * ((L + H₀) * N) := by
    rw [norm_smul]
    have h1 : ‖fderiv ℝ ψ y u‖ ≤ b / ρ * ((L + H₀) * N) :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hcut hu_le (norm_nonneg _) (div_nonneg hb hρ.le))
    have h2 := mul_le_mul h1 hvalue (norm_nonneg _) (by positivity)
    have h3 : b / ρ * ((L + H₀) * N) * (a * ρ) = a * b * ((L + H₀) * N) := by
      field_simp
    linarith
  calc _ ≤ ‖(u - DF₀ w) + ψ y • ((D - A) (Q.starProjection u) -
        (ContinuousLinearMap.id ℝ H - A) (Q.starProjection u))‖ + ‖(fderiv ℝ ψ y u) • v‖ :=
        norm_add_le _ _
    _ ≤ (‖u - DF₀ w‖ + ‖ψ y • ((D - A) (Q.starProjection u) -
        (ContinuousLinearMap.id ℝ H - A) (Q.starProjection u))‖) + ‖(fderiv ℝ ψ y u) • v‖ :=
        add_le_add_left (norm_add_le _ _) _
    _ ≤ (H₀ * N + (d * ((L + H₀) * N) + (ν * N + H₀ * N))) + a * b * ((L + H₀) * N) :=
        add_le_add (add_le_add hprior hmid) hcutu
    _ = (a * b * (L + H₀) + d * (L + H₀) + ν + 2 * H₀) * N := by ring

open Metric

theorem starProjection_comp_and_adjustmentMap_bounds [FiniteDimensional ℝ H] (Q : Submodule ℝ H) (S : Set H) (r : H → ℝ)
    (plane : H → Submodule ℝ H) (a : H → H) {Ξ : ℝ} (hSQ : ∀ x ∈ S, x ∈ Q)
    (hplane : ∀ x ∈ S, plane x ≤ Q) (hsm : ContDiffOn ℝ ∞ a (⋃ x ∈ S, ball x (r x)))
    (hpt : ∀ x ∈ S, ∀ z ∈ ball x (r x),
      ‖a z - (x + (plane x).starProjection (z - x))‖ ≤ Ξ * r x ∧ DifferentiableAt ℝ a z ∧
        ‖fderiv ℝ a z - (plane x).starProjection‖ ≤ Ξ) :
    (∀ z, Q.starProjection (a z) ∈ Q) ∧
      ContDiffOn ℝ ∞ (fun z => Q.starProjection (a z)) (⋃ x ∈ S, ball x (r x)) ∧
      ∀ x ∈ S, ∀ z ∈ ball x (r x),
        ‖Q.starProjection (a z) - (x + (plane x).starProjection (z - x))‖ ≤ Ξ * r x ∧
        DifferentiableAt ℝ (fun z => Q.starProjection (a z)) z ∧
        ‖fderiv ℝ (fun z => Q.starProjection (a z)) z - (plane x).starProjection‖ ≤ Ξ ∧
        ∀ (ψ : H → ℝ) (y : H), ψ y ∈ Icc (0 : ℝ) 1 → Q.starProjection y = z →
          ‖adjustmentMap Q (fun z => Q.starProjection (a z)) ψ y - y‖ ≤ Ξ * r x + ‖z - x‖ := by
  refine ⟨fun z => Q.starProjection_apply_mem (a z),
    Q.starProjection.contDiff.comp_contDiffOn hsm, fun x hx z hz => ?_⟩
  obtain ⟨hv, hd, hD⟩ := hpt x hx z hz
  have hval :=
    Submodule.norm_starProjection_comp_sub_le Q (plane x) a (hSQ x hx) (hplane x hx) hv
  obtain ⟨hdiff, hder⟩ :=
    Submodule.norm_fderiv_starProjection_comp_sub_le Q (plane x) hd (hplane x hx) hD
  refine ⟨hval, hdiff, hder, fun ψ y hψ hy => ?_⟩
  have h1 := Submodule.norm_sub_self_le_of_affine (plane x) hval
  have h1' : ‖Q.starProjection (a (Q.starProjection y)) - Q.starProjection y‖ ≤
      (Ξ * r x + ‖z - x‖) * 1 := by
    rw [hy, mul_one]
    exact h1
  have h0 : ‖y - y‖ ≤ 0 * 1 := by simp
  have h2 := adjustmentMap_step_value Q (P := fun z => Q.starProjection (a z)) hψ h1' h0
  rw [zero_add, mul_one] at h2
  exact h2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} {M : Type*} [TopologicalSpace M] [ChartedSpace G M]
  {H' : Type*} [NormedAddCommGroup H'] [NormedSpace ℝ H']

theorem mvfderiv_comp_apply_of_differentiableAt {f : M → H} {Ψ : H → H'} {q : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, H) f q) (hΨ : DifferentiableAt ℝ Ψ (f q))
    (w : TangentSpace I q) :
    mvfderiv I (Ψ ∘ f) q w = fderiv ℝ Ψ (f q) (mvfderiv I f q w) := by
  rw [mvfderiv_comp_apply q hΨ.mdifferentiableAt hf w, mvfderiv_eq_fderiv]
  rfl

theorem starProjection_comp_c1_bounds (Q : Submodule ℝ H) [Q.HasOrthogonalProjection] (S : Set H)
    (r : H → ℝ) (plane : H → Submodule ℝ H) [∀ x, (plane x).HasOrthogonalProjection]
    (hplane : ∀ x ∈ S, plane x ≤ Q) (hSQ : S ⊆ Q) (a : H → H) {Ξ : ℝ}
    (ha : ∀ x ∈ S, ∀ z ∈ ball x (r x),
      ‖a z - (x + (plane x).starProjection (z - x))‖ ≤ Ξ * r x ∧ DifferentiableAt ℝ a z ∧
        ‖fderiv ℝ a z - (plane x).starProjection‖ ≤ Ξ) :
    (∀ z, Q.starProjection (a z) ∈ Q) ∧
      (∀ z, ContDiffAt ℝ ∞ a z → ContDiffAt ℝ ∞ (fun y => Q.starProjection (a y)) z) ∧
      ∀ x ∈ S, ∀ z ∈ ball x (r x),
        ‖Q.starProjection (a z) - (x + (plane x).starProjection (z - x))‖ ≤ Ξ * r x ∧
        DifferentiableAt ℝ (fun y => Q.starProjection (a y)) z ∧
        ‖fderiv ℝ (fun y => Q.starProjection (a y)) z - (plane x).starProjection‖ ≤ Ξ := by
  refine ⟨fun z => Q.starProjection_apply_mem _, fun z hz =>
    Q.starProjection.contDiff.contDiffAt.comp z hz, fun x hx z hz => ?_⟩
  obtain ⟨hv, hd, hD⟩ := ha x hx z hz
  have hfix : ∀ w ∈ Q, Q.starProjection w = w := fun w hw =>
    Q.starProjection_eq_self_iff.mpr hw
  have hmem : x + (plane x).starProjection (z - x) ∈ Q :=
    Q.add_mem (hSQ hx) (hplane x hx ((plane x).starProjection_apply_mem _))
  have hDcomp : fderiv ℝ (fun y => Q.starProjection (a y)) z =
      Q.starProjection.comp (fderiv ℝ a z) :=
    (Q.starProjection.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  refine ⟨?_, (Q.starProjection.differentiableAt).comp z hd, ?_⟩
  · rw [← hfix _ hmem, ← map_sub]
    exact (Q.norm_starProjection_apply_le _).trans hv
  · rw [hDcomp]
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hD) fun v => ?_
    have hPi : Q.starProjection ((plane x).starProjection v) = (plane x).starProjection v :=
      hfix _ (hplane x hx ((plane x).starProjection_apply_mem _))
    have heq : (Q.starProjection.comp (fderiv ℝ a z) - (plane x).starProjection) v =
        Q.starProjection ((fderiv ℝ a z - (plane x).starProjection) v) := by
      simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub, hPi]
    rw [heq]
    calc ‖Q.starProjection ((fderiv ℝ a z - (plane x).starProjection) v)‖ ≤
        ‖(fderiv ℝ a z - (plane x).starProjection) v‖ := Q.norm_starProjection_apply_le _
      _ ≤ ‖fderiv ℝ a z - (plane x).starProjection‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ Ξ * ‖v‖ := mul_le_mul_of_nonneg_right hD (norm_nonneg v)

end DifferentialGeometry.Analysis

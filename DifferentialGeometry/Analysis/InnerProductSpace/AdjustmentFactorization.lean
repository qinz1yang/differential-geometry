module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Linear

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem comp_eq_comp_of_eq {M X Z : Type*} (Ψ : X → Z) {f : M → X} {p q : M} (h : f p = f q) :
    (Ψ ∘ f) p = (Ψ ∘ f) q := by
  simp only [Function.comp_apply, h]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def adjustmentMap (Q : Submodule ℝ H) [Q.HasOrthogonalProjection]
    (P : H → H) (ψ : H → ℝ) : H → H :=
  fun x => x + ψ x • (P (Q.starProjection x) - Q.starProjection x)

theorem adjustmentMap_apply (Q : Submodule ℝ H) [Q.HasOrthogonalProjection]
    (P : H → H) (ψ : H → ℝ) (x : H) :
    adjustmentMap Q P ψ x = x + ψ x • (P (Q.starProjection x) - Q.starProjection x) := rfl

theorem norm_adjustmentMap_sub_le (Q : Submodule ℝ H) [Q.HasOrthogonalProjection]
    (a : H → H) (ψ : H → ℝ) (z : H) (hψ : ψ z ∈ Icc (0 : ℝ) 1) :
    ‖adjustmentMap Q (fun y => Q.starProjection (a y)) ψ z - z‖ ≤
      ‖Q.starProjection (a (Q.starProjection z)) - Q.starProjection z‖ := by
  rw [adjustmentMap_apply, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hψ.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hψ.2

theorem adjustmentMap_eq_of_notMem_tsupport (Q : Submodule ℝ H) [Q.HasOrthogonalProjection]
    (a : H → H) (ψ : H → ℝ) {z : H} (hz : z ∉ tsupport ψ) :
    adjustmentMap Q (fun y => Q.starProjection (a y)) ψ z = z := by
  rw [adjustmentMap_apply, image_eq_zero_of_notMem_tsupport hz, zero_smul, add_zero]

theorem adjustmentMap_apply_eq (Q : Submodule ℝ H) [Q.HasOrthogonalProjection]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : H → H) (ψ : H → ℝ) (J : H →L[ℝ] V) (hJQ : ∀ y, J (Q.starProjection y) = J y)
    {x : H} {c : V} (hy : J (P (Q.starProjection x)) = c) (hψ : ψ x = 1 ∨ J x = c) :
    J (adjustmentMap Q P ψ x) = c := by
  rw [adjustmentMap_apply, map_add, map_smul, map_sub, hy, hJQ]
  rcases hψ with h | h
  · rw [h, one_smul, add_sub_cancel]
  · rw [h, sub_self, smul_zero, add_zero]

theorem ker_le_ker_of_hasFDerivAt_comp {E H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H'] [NormedSpace ℝ H'] {f : E → H} {Ψ : H → H'} {x : E}
    {Df : E →L[ℝ] H} {DΨ : H →L[ℝ] H'} (hf : HasFDerivAt f Df x) (hΨ : HasFDerivAt Ψ DΨ (f x)) :
    LinearMap.ker (Df : E →ₗ[ℝ] H) ≤ LinearMap.ker (fderiv ℝ (Ψ ∘ f) x : E →ₗ[ℝ] H') := by
  intro v hv
  have hv' : Df v = 0 := hv
  change fderiv ℝ (Ψ ∘ f) x v = 0
  rw [(hΨ.comp x hf).fderiv]
  change DΨ (Df v) = 0
  rw [hv', map_zero]

variable (Q : Submodule ℝ H) [Q.HasOrthogonalProjection] [Qᗮ.HasOrthogonalProjection]

theorem starProjection_orthogonal_adjustmentMap {P : H → H} (hP : ∀ z, P z ∈ Q) (ψ : H → ℝ)
    (x : H) : Qᗮ.starProjection (adjustmentMap Q P ψ x) = Qᗮ.starProjection x := by
  have hmem : P (Q.starProjection x) - Q.starProjection x ∈ Q :=
    Q.sub_mem (hP _) (Q.starProjection_apply_mem x)
  rw [adjustmentMap_apply, map_add, map_smul, Submodule.starProjection_orthogonal_apply_eq_zero hmem,
    smul_zero, add_zero]

omit [Qᗮ.HasOrthogonalProjection] in
theorem starProjection_adjustmentMap_of_eq_one {P : H → H} (hP : ∀ z, P z ∈ Q) {ψ : H → ℝ}
    {y : H} (hψ : ψ y = 1) : Q.starProjection (adjustmentMap Q P ψ y) = P (Q.starProjection y) := by
  rw [adjustmentMap_apply, hψ, one_smul, map_add, map_sub,
    (Submodule.starProjection_eq_self_iff).mpr (hP _),
    (Submodule.starProjection_eq_self_iff).mpr (Q.starProjection_apply_mem y)]
  abel

omit [Qᗮ.HasOrthogonalProjection] in
theorem hasFDerivAt_starProjection_adjustmentMap_of_eventually_eq_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : H → H} (hP : ∀ z, P z ∈ Q) {ψ : H → ℝ}
    {f : E → H} {x : E} {Df : E →L[ℝ] H} {DP : H →L[ℝ] H} (hf : HasFDerivAt f Df x)
    (hPd : HasFDerivAt P DP (Q.starProjection (f x))) (hone : ∀ᶠ y in 𝓝 x, ψ (f y) = 1) :
    HasFDerivAt (fun y => Q.starProjection (adjustmentMap Q P ψ (f y)))
      (DP.comp (Q.starProjection.comp Df)) x := by
  have hbase : HasFDerivAt (fun y => P (Q.starProjection (f y))) (DP.comp (Q.starProjection.comp Df)) x :=
    hPd.comp x (Q.starProjection.hasFDerivAt.comp x hf)
  apply hbase.congr_of_eventuallyEq
  filter_upwards [hone] with y hy
  exact starProjection_adjustmentMap_of_eq_one Q hP hy

omit [Qᗮ.HasOrthogonalProjection] in
theorem starProjection_adjustmentMap_of_le {Q₂ : Submodule ℝ H} [Q₂.HasOrthogonalProjection]
    (h32 : Q ≤ Q₂) {P : H → H} (hP : ∀ z, P z ∈ Q) (ψ' : H → ℝ) (x : H) :
    Q₂.starProjection (adjustmentMap Q P (ψ' ∘ Q₂.starProjection) x) =
      adjustmentMap Q P ψ' (Q₂.starProjection x) := by
  have hproj : Q.starProjection (Q₂.starProjection x) = Q.starProjection x := by
    have := congrArg (fun L : H →L[ℝ] H => L x) (Submodule.starProjection_comp_starProjection_of_le h32)
    simpa using this
  have hmem : P (Q.starProjection x) - Q.starProjection x ∈ Q₂ :=
    h32 (Q.sub_mem (hP _) (Q.starProjection_apply_mem x))
  rw [adjustmentMap_apply, adjustmentMap_apply, map_add, map_smul,
    (Submodule.starProjection_eq_self_iff).mpr hmem, hproj]
  rfl

end DifferentialGeometry.Analysis

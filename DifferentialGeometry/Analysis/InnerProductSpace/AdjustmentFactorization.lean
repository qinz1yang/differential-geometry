module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.Support
public import DifferentialGeometry.Analysis.Calculus.AdjustmentFactorization
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Linear

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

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

theorem adjustmentMap_add_orthogonal (Q₂ Q₃ : Submodule ℝ H) [Q₂.HasOrthogonalProjection]
    [Q₃.HasOrthogonalProjection] (h32 : Q₃ ≤ Q₂) (P : H → H) {ψ : H → ℝ}
    (hψ : ∀ z, ψ (Q₂.starProjection z) = ψ z) {n : H} (hn : n ∈ Q₂ᗮ) (z : H) :
    adjustmentMap Q₃ P ψ (z + n) = adjustmentMap Q₃ P ψ z + n := by
  have hn₂ : Q₂.starProjection n = 0 := (Submodule.starProjection_apply_eq_zero_iff Q₂).mpr hn
  have hn₃ : Q₃.starProjection n = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff Q₃).mpr (Submodule.orthogonal_le h32 hn)
  have hψn : ψ (z + n) = ψ z := by
    rw [← hψ (z + n), map_add, hn₂, add_zero, hψ]
  rw [adjustmentMap_apply, adjustmentMap_apply, hψn, map_add Q₃.starProjection, hn₃, add_zero]
  abel

theorem adjustmentMap_factor_eq_of_mem (Q₂ Q₃ : Submodule ℝ H) [Q₂.HasOrthogonalProjection]
    [Q₃.HasOrthogonalProjection] (P₃ : H → H) (ψ' : H → ℝ) {y : H} (hy : y ∈ Q₂) :
    adjustmentMap Q₃ P₃ ψ' y = adjustmentMap Q₃ P₃ (ψ' ∘ Q₂.starProjection) y := by
  rw [adjustmentMap_apply, adjustmentMap_apply, Function.comp_apply,
    Submodule.starProjection_eq_self_iff.mpr hy]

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

namespace DifferentialGeometry.Analysis

theorem contDiffAt_adjustmentMap_starProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Q₂ Q₃ : Submodule ℝ H)
    [Q₂.HasOrthogonalProjection] [Q₃.HasOrthogonalProjection] (h32 : Q₃ ≤ Q₂) (P : H → H)
    {ψ : H → ℝ} (hψ : ∀ z, ψ (Q₂.starProjection z) = ψ z) {y : H}
    (hy : ContDiffAt ℝ ∞ (adjustmentMap Q₃ P ψ) y) :
    ContDiffAt ℝ ∞ (adjustmentMap Q₃ P ψ) (Q₂.starProjection y) := by
  set n : H := y - Q₂.starProjection y with hn
  have hnmem : n ∈ Q₂ᗮ := Q₂.sub_starProjection_mem_orthogonal y
  have hfun : adjustmentMap Q₃ P ψ = fun z => adjustmentMap Q₃ P ψ (z + n) - n := by
    funext z
    rw [adjustmentMap_add_orthogonal Q₂ Q₃ h32 P hψ hnmem, add_sub_cancel_right]
  have hpt : Q₂.starProjection y + n = y := by rw [hn]; abel
  rw [hfun]
  have hy' : ContDiffAt ℝ ∞ (adjustmentMap Q₃ P ψ) (Q₂.starProjection y + n) := by rwa [hpt]
  exact (ContDiffAt.comp (f := fun z : H => z + n) (Q₂.starProjection y) hy'
    (contDiffAt_id.add contDiffAt_const)).sub contDiffAt_const

end DifferentialGeometry.Analysis

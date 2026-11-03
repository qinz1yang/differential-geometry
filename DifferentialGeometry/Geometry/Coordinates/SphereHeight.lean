module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Topology InnerProductSpace

namespace DifferentialGeometry.Geometry.Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

omit [FiniteDimensional ℝ E] in
theorem contMDiff_height (e0 : E) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun q : Metric.sphere (0 : E) 1 => ⟪(q : E), e0⟫_ℝ) := by
  change ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞
    ((innerSLFlip ℝ e0) ∘ ((↑) : Metric.sphere (0 : E) 1 → E))
  exact (innerSLFlip ℝ e0).contDiff.contMDiff.comp contMDiff_coe_sphere

omit [FiniteDimensional ℝ E] in
theorem abs_height_le_one (e0 : E) (he0 : ‖e0‖ = 1)
    (q : Metric.sphere (0 : E) 1) : |⟪(q : E), e0⟫_ℝ| ≤ 1 := by
  have h := abs_real_inner_le_norm (q : E) e0
  rwa [norm_eq_of_mem_sphere q, he0, one_mul] at h

omit [FiniteDimensional ℝ E] in
theorem height_eq_one_iff (e0 : E) (he0 : ‖e0‖ = 1)
    (q : Metric.sphere (0 : E) 1) :
    ⟪(q : E), e0⟫_ℝ = 1 ↔ (q : E) = e0 := by
  rw [inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere q) he0]

omit [FiniteDimensional ℝ E] in
theorem height_eq_neg_one_iff (e0 : E) (he0 : ‖e0‖ = 1)
    (q : Metric.sphere (0 : E) 1) :
    ⟪(q : E), e0⟫_ℝ = -1 ↔ (q : E) = -e0 := by
  rw [inner_eq_neg_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere q) he0]

omit [FiniteDimensional ℝ E] in
theorem inner_stereographic_symm (v : Metric.sphere (0 : E) 1)
    (y : EuclideanSpace ℝ (Fin n)) :
    ⟪((stereographic' n v).symm y : E), (v : E)⟫_ℝ =
      (‖y‖ ^ 2 - 4) / (‖y‖ ^ 2 + 4) := by
  rw [stereographic'_symm_apply]
  set U : (ℝ ∙ (v : E))ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton n
      (ne_zero_of_mem_unit_sphere v)).repr
  have hperp : ⟪((U.symm y : (ℝ ∙ (v : E))ᗮ) : E), (v : E)⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (Submodule.mem_span_singleton_self _) (U.symm y).2
  have hnorm : ‖((U.symm y : (ℝ ∙ (v : E))ᗮ) : E)‖ = ‖y‖ := by
    rw [Submodule.norm_coe, LinearIsometryEquiv.norm_map]
  have hvv : ⟪(v : E), (v : E)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere v]
    norm_num
  simp only [hnorm, inner_add_left, inner_smul_left, hperp, hvv, _root_.RCLike.conj_to_real]
  have hpos : (0 : ℝ) < ‖y‖ ^ 2 + 4 := by positivity
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
theorem mfderiv_height_ne_zero (e0 : E) (he0 : ‖e0‖ = 1)
    (q : Metric.sphere (0 : E) 1) :
    mfderiv (𝓡 n) 𝓘(ℝ, ℝ)
        (fun q : Metric.sphere (0 : E) 1 => ⟪(q : E), e0⟫_ℝ) q ≠ 0 ↔
      |⟪(q : E), e0⟫_ℝ| < 1 := by
  let H : Metric.sphere (0 : E) 1 → ℝ :=
    (innerSLFlip ℝ e0) ∘ ((↑) : Metric.sphere (0 : E) 1 → E)
  have hmvf : mvfderiv (𝓡 n) H q =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (H q)).toContinuousLinearMap.comp
        (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) H q) := rfl
  have hiff : mvfderiv (𝓡 n) H q ≠ 0 ↔
      mfderiv (𝓡 n) 𝓘(ℝ, ℝ) H q ≠ 0 := by
    constructor
    · intro hmv hmf
      apply hmv
      simp [hmvf, hmf]
    · intro hmf hmv
      apply hmf
      ext v
      apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (H q)).injective
      have h := congrArg (fun L => L v) hmv
      rw [hmvf, ContinuousLinearMap.comp_apply, zero_apply] at h
      exact h
  have hcomp : mvfderiv (𝓡 n) H q =
      (innerSLFlip ℝ e0).comp
        (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) q) := by
    have hcoe := (contMDiff_coe_sphere (n := n) (m := ∞) q).mdifferentiableAt
      (by simp)
    have hlin : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (innerSLFlip ℝ e0) (q : E) :=
      (innerSLFlip ℝ e0).differentiableAt.mdifferentiableAt
    have hlin_mv : mvfderiv (𝓘(ℝ, E)) (innerSLFlip ℝ e0) (q : E) =
        (innerSLFlip ℝ e0).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (q : E)).toContinuousLinearMap := by
      rw [mvfderiv_eq_fderiv]
      rw [(innerSLFlip ℝ e0).hasFDerivAt.fderiv]
    have hcomp0 := mvfderiv_comp q hlin hcoe
    rw [hlin_mv] at hcomp0
    simpa [H, mvfderiv, ContinuousLinearMap.comp_assoc] using hcomp0
  have hmv : mvfderiv (𝓡 n) H q ≠ 0 ↔ |H q| < 1 := by
    constructor
    · intro hne
      by_contra hnot
      have habs : |H q| = 1 :=
        le_antisymm (abs_height_le_one e0 he0 q) (le_of_not_gt hnot)
      have hq0 : (q : E) ≠ 0 := ne_zero_of_mem_unit_sphere q
      have hnorm : ‖⟪(q : E), e0⟫_ℝ‖ = ‖(q : E)‖ * ‖e0‖ := by
        simpa [H, Real.norm_eq_abs, norm_eq_of_mem_sphere q, he0] using habs
      have hcol := (norm_inner_eq_norm_tfae ℝ (q : E) e0).out 1 3 |>.1 hnorm
      rcases hcol with hzero | ⟨r, hr⟩
      · exact hq0 hzero
      · have hr2 : r ^ 2 = 1 := by
          have h := congrArg norm hr
          rw [norm_smul, he0, norm_eq_of_mem_sphere q, mul_one, Real.norm_eq_abs] at h
          have habsr : |r| = 1 := h.symm
          rw [← sq_abs, habsr]
          norm_num
        rcases sq_eq_one_iff.mp hr2 with rfl | rfl
        · have he : e0 = (q : E) := by simpa using hr
          have hzero : mvfderiv (𝓡 n) H q = 0 := by
            rw [hcomp]
            ext w
            have hw : mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) q w ∈
                (ℝ ∙ (q : E))ᗮ := by
              rw [← range_mvfderiv_subtypeVal (n := n) q]
              exact LinearMap.mem_range_self _ w
            rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw
            change ⟪mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) q w, e0⟫_ℝ = 0
            rw [he]
            simpa [real_inner_comm] using hw
          exact hne hzero
        · have he : e0 = -(q : E) := by simpa using hr
          have hzero : mvfderiv (𝓡 n) H q = 0 := by
            rw [hcomp]
            ext w
            have hw : mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) q w ∈
                (ℝ ∙ (q : E))ᗮ := by
              rw [← range_mvfderiv_subtypeVal (n := n) q]
              exact LinearMap.mem_range_self _ w
            rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw
            change ⟪mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) q w, e0⟫_ℝ = 0
            rw [he, inner_neg_right]
            simp [real_inner_comm, hw]
          exact hne hzero
    · intro hlt hzero
      let s : ℝ := ⟪(q : E), e0⟫_ℝ
      let u : E := e0 - s • (q : E)
      have hu : u ∈ (ℝ ∙ (q : E))ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        change ⟪(q : E), e0 - s • (q : E)⟫_ℝ = 0
        simp [s, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
          norm_eq_of_mem_sphere q]
      rw [← range_mvfderiv_subtypeVal (n := n) q] at hu
      obtain ⟨w, hw⟩ := LinearMap.mem_range.1 hu
      have hval := congrArg (fun L => L w) hzero
      rw [hcomp, ContinuousLinearMap.comp_apply] at hval
      change ⟪mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) q w, e0⟫_ℝ = 0 at hval
      have hval' : ⟪u, e0⟫_ℝ = 0 := by
        rw [← hw]
        exact hval
      change ⟪e0 - s • (q : E), e0⟫_ℝ = 0 at hval'
      rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he0,
        _root_.RCLike.conj_to_real] at hval'
      norm_num at hval'
      simp only [s] at hval'
      have hsval : s * s = 1 := by
        have hsq : ⟪(q : E), e0⟫_ℝ * ⟪(q : E), e0⟫_ℝ = 1 := by linarith
        simpa [s] using hsq
      have hs : s ^ 2 < 1 := by
        have hHs : H q = s := rfl
        have := abs_lt.mp (by simpa [hHs] using hlt)
        exact this.elim fun h1 h2 => by nlinarith
      nlinarith [hsval]
  have hEq : (fun q : Metric.sphere (0 : E) 1 => ⟪(q : E), e0⟫_ℝ) = H := by
    funext x
    rfl
  rw [hEq]
  exact hiff.symm.trans hmv

end DifferentialGeometry.Geometry.Sphere

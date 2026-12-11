module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import DifferentialGeometry.Analysis.Calculus.Inverse.VectorParameterizedInverse
public import DifferentialGeometry.Analysis.InnerProductSpace.EigenvectorAxisEstimate
public import DifferentialGeometry.Analysis.InnerProductSpace.LeastEigenvalueGap
public import DifferentialGeometry.Analysis.Spectral.FiniteDimensional.EigenpairDerivative
public import DifferentialGeometry.Analysis.Spectral.FiniteDimensional.LeastEigenvector

public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff InnerProductSpace

namespace DifferentialGeometry.Analysis

theorem exists_smooth_bilinear_normalized_eigenpair
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : P → E →L[ℝ] E) (B : P → E →L[ℝ] E →L[ℝ] ℝ)
    {U : Set P} (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U)
    {p₀ : P} (hp₀ : p₀ ∈ U) (hsym : ∀ u v : E, B p₀ u v = B p₀ v u)
    (hself : ∀ u v : E, B p₀ (A p₀ u) v = B p₀ u (A p₀ v))
    (μ₀ : ℝ) (w₀ : E) (hw₀ : B p₀ w₀ w₀ = 1) (heigen : A p₀ w₀ = μ₀ • w₀)
    (hsimple : Module.End.eigenspace (A p₀).toLinearMap μ₀ = Submodule.span ℝ {w₀}) :
    ∃ V : Set P, IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧
      ∃ (μ : P → ℝ) (w : P → E), ContDiffOn ℝ ∞ μ V ∧ ContDiffOn ℝ ∞ w V ∧
        μ p₀ = μ₀ ∧ w p₀ = w₀ ∧ ∀ p ∈ V, B p (w p) (w p) = 1 ∧ A p (w p) = μ p • w p := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let f : P × (ℝ × E) → ℝ × E := fun q ↦
    ((B q.1 q.2.2 q.2.2 - 1) / 2, A q.1 q.2.2 - q.2.1 • q.2.2)
  let q₀ : P × (ℝ × E) := (p₀, μ₀, w₀)
  have hq₀ : q₀ ∈ U ×ˢ univ := ⟨hp₀, mem_univ _⟩
  have hf : ContDiffOn ℝ ∞ f (U ×ˢ univ) := by
    have hAp : ContDiffOn ℝ ∞ (fun q : P × (ℝ × E) ↦ A q.1) (U ×ˢ univ) :=
      hA.comp contDiffOn_fst (fun _ h ↦ h.1)
    have hs : ContDiffOn ℝ ∞ (fun q : P × (ℝ × E) ↦ q.2.2) (U ×ˢ univ) :=
      contDiffOn_snd.snd
    have hBp : ContDiffOn ℝ ∞ (fun q : P × (ℝ × E) ↦ B q.1) (U ×ˢ univ) :=
      hB.comp contDiffOn_fst (fun _ h ↦ h.1)
    exact ((((hBp.clm_apply hs).clm_apply hs).sub contDiffOn_const).div_const 2).prodMk
      ((hAp.clm_apply contDiffOn_snd.snd).sub (contDiffOn_snd.fst.smul contDiffOn_snd.snd))
  let D := fderiv ℝ (fun q : ℝ × E ↦ ((B p₀ q.2 q.2 - 1) / 2, A p₀ q.2 - q.1 • q.2)) (μ₀, w₀)
  have hbij : Function.Bijective D :=
    bijective_fderiv_bilinear_normalized_eigenpair (A p₀) (B p₀) hsym hself μ₀ w₀ hw₀ heigen hsimple
  let L : (ℝ × E) ≃L[ℝ] (ℝ × E) := (LinearEquiv.ofBijective D.toLinearMap hbij).toContinuousLinearEquiv
  have hslice := (((hf.contDiffAt ((hU.prod isOpen_univ).mem_nhds hq₀)).differentiableAt
    (by simp)).hasFDerivAt).comp (μ₀, w₀)
      ((hasFDerivAt_const p₀ (μ₀, w₀)).prodMk (hasFDerivAt_id (μ₀, w₀)))
  have hvertical : ∀ q : ℝ × E, fderiv ℝ f q₀ (0, q) = L q := by
    intro q
    have h := congrArg (fun K : (ℝ × E) →L[ℝ] (ℝ × E) ↦ K q) hslice.fderiv
    exact h.symm
  obtain ⟨e, he₀, _, _, hei, he, hparam⟩ :=
    exists_localInverse_preserving_vector_parameter hf (hU.prod isOpen_univ) hq₀ L hvertical
  have hf₀ : f q₀ = 0 := by
    change ((B p₀ w₀ w₀ - 1) / 2, A p₀ w₀ - μ₀ • w₀) = 0
    simp [hw₀, heigen]
  have heval : e q₀ = (p₀, 0) := by rw [he, hf₀]
  have htarget : (p₀, (0 : ℝ × E)) ∈ e.target := heval ▸ e.map_source he₀
  let V := U ∩ (fun p : P ↦ (p, (0 : ℝ × E))) ⁻¹' e.target
  have hVo : IsOpen V := hU.inter (e.open_target.preimage (continuous_id.prodMk continuous_const))
  let s : P → ℝ × E := fun p ↦ (e.symm (p, 0)).2
  have hs : ContDiffOn ℝ ∞ s V :=
    (hei.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ h ↦ by exact h.2)).snd
  have hs₀ : s p₀ = (μ₀, w₀) := by
    change (e.symm (p₀, 0)).2 = (μ₀, w₀)
    rw [← heval, e.left_inv he₀]
  refine ⟨V, hVo, ⟨hp₀, htarget⟩, inter_subset_left, (fun p ↦ (s p).1),
    (fun p ↦ (s p).2), hs.fst, hs.snd, congrArg Prod.fst hs₀, congrArg Prod.snd hs₀, ?_⟩
  intro p hp
  have hroot := hparam (p, 0) hp.2
  have hpair : (p, s p) = e.symm (p, 0) := Prod.ext hroot.1.symm rfl
  have heq : f (p, s p) = 0 := (congrArg f hpair).trans hroot.2
  have hnorm := congrArg Prod.fst heq
  have heigen' := congrArg Prod.snd heq
  change (B p (s p).2 (s p).2 - 1) / 2 = 0 at hnorm
  change A p (s p).2 - (s p).1 • (s p).2 = 0 at heigen'
  exact ⟨by linarith only [hnorm], sub_eq_zero.mp heigen'⟩

theorem exists_smooth_eigenpair_near_simple
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : P → E →L[ℝ] E) {U : Set P} (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    {p₀ : P} (hp₀ : p₀ ∈ U) (hself : IsSelfAdjoint (A p₀))
    (μ₀ : ℝ) (w₀ : E) (hw₀ : ‖w₀‖ = 1) (heigen : A p₀ w₀ = μ₀ • w₀)
    (hsimple : Module.End.eigenspace (A p₀).toLinearMap μ₀ = Submodule.span ℝ {w₀}) :
    ∃ V : Set P, IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧
      ∃ (μ : P → ℝ) (w : P → E), ContDiffOn ℝ ∞ μ V ∧ ContDiffOn ℝ ∞ w V ∧
        μ p₀ = μ₀ ∧ w p₀ = w₀ ∧ ∀ p ∈ V, ‖w p‖ = 1 ∧ A p (w p) = μ p • w p := by
  obtain ⟨V, hV, hpV, hVU, μ, w, hμ, hw, hμ0, hw0, hAll⟩ :=
    exists_smooth_bilinear_normalized_eigenpair A (fun _ => innerSL ℝ) hU hA
      contDiffOn_const hp₀
      (fun u v => by rw [innerSL_apply_apply, innerSL_apply_apply]; exact (real_inner_comm u v).symm)
      (fun u v => by rw [innerSL_apply_apply, innerSL_apply_apply]; exact hself.isSymmetric u v)
      μ₀ w₀ (by rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, hw₀]; norm_num) heigen hsimple
  refine ⟨V, hV, hpV, hVU, μ, w, hμ, hw, hμ0, hw0, ?_⟩
  intro p hp
  obtain ⟨hB, hEq⟩ := hAll p hp
  refine ⟨?_, hEq⟩
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq] at hB
  nlinarith [norm_nonneg (w p)]

theorem exists_smooth_least_eigenpair_of_axis_error
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : P → E →L[ℝ] E) {U : Set P} (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    (hself : ∀ p ∈ U, IsSelfAdjoint (A p)) (v : P → E)
    (hv : ContinuousOn v U) (hunit : ∀ p ∈ U, ‖v p‖ = 1)
    {κ ε : ℝ} (hκ : 0 < κ) (hε : ε < κ / 2)
    (herror : ∀ p ∈ U, ∀ x : E,
      ‖A p x - κ • (x - ⟪v p, x⟫_ℝ • v p)‖ ≤ ε * ‖x‖)
    {p₀ : P} (hp₀ : p₀ ∈ U) :
    ∃ V : Set P, IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧
      ∃ (μ : P → ℝ) (w : P → E), ContDiffOn ℝ ∞ μ V ∧ ContDiffOn ℝ ∞ w V ∧
        ∀ p ∈ V, ‖w p‖ = 1 ∧ A p (w p) = μ p • w p ∧
          (∀ x : E, ‖x‖ = 1 → μ p ≤ ⟪A p x, x⟫_ℝ) ∧ |μ p| ≤ ε ∧
          0 < ⟪v p, w p⟫_ℝ ∧
          Module.End.eigenspace (A p).toLinearMap (μ p) = Submodule.span ℝ {w p} := by
  obtain ⟨μ₀, w₀, hw₀, heigen₀, _, hμ₀, hpos₀, _, hsimple₀⟩ :=
    exists_least_eigenvector_close_to_axis (A p₀) (hself p₀ hp₀) (v p₀)
      (hunit p₀ hp₀) hκ hε (herror p₀ hp₀)
  obtain ⟨V, hV, hpV, hVU, μ, w, hμ, hw, heqμ, heqw, heigen⟩ :=
    exists_smooth_eigenpair_near_simple A hU hA hp₀ (hself p₀ hp₀)
      μ₀ w₀ hw₀ heigen₀ hsimple₀
  let W := (V ∩ μ ⁻¹' Iio (κ - ε)) ∩
    (V ∩ (fun p ↦ ⟪v p, w p⟫_ℝ) ⁻¹' Ioi 0)
  have hW : IsOpen W :=
    (hμ.continuousOn.isOpen_inter_preimage hV isOpen_Iio).inter
      (((hv.mono hVU).inner hw.continuousOn).isOpen_inter_preimage hV isOpen_Ioi)
  have hpW : p₀ ∈ W := by
    refine ⟨⟨hpV, ?_⟩, hpV, ?_⟩
    · change μ p₀ < κ - ε
      rw [heqμ]
      have hh := le_abs_self μ₀
      linarith
    · change 0 < ⟪v p₀, w p₀⟫_ℝ
      rwa [heqw]
  have hWV : W ⊆ V := fun _ hp ↦ hp.1.1
  refine ⟨W, hW, hpW, hWV.trans hVU, μ, w, hμ.mono hWV, hw.mono hWV, ?_⟩
  intro p hp
  have hpU := hVU (hWV hp)
  obtain ⟨hnorm, hroot⟩ := heigen p (hWV hp)
  have hmin := is_least_eigenvalue_of_axis_error (A p) (hself p hpU) (v p)
    (herror p hpU) (w p) hnorm hroot hp.1.2
  have habs := abs_least_eigenvalue_le_axis_error (A p) (v p) (hunit p hpU)
    hκ.le (herror p hpU) (w p) hnorm hroot hmin
  refine ⟨hnorm, hroot, hmin, habs, hp.2.2, ?_⟩
  apply eigenspace_eq_span_of_axis_error (A p) (v p) hκ (herror p hpU)
    (by linarith) (w p) _ hroot
  intro hz
  simp [hz] at hnorm

theorem exists_unit_eigenvector_iInf_rayleigh
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (A : E →L[ℝ] E) (hA : IsSelfAdjoint A) :
    ∃ w : E, ‖w‖ = 1 ∧
      A w = (⨅ x : {x : E // x ≠ 0}, A.rayleighQuotient x) • w ∧
      ∀ x : E, ‖x‖ = 1 →
        (⨅ y : {y : E // y ≠ 0}, A.rayleighQuotient y) ≤ ⟪A x, x⟫_ℝ := by
  obtain ⟨μ, w, hw, heig, hmin⟩ := exists_unit_least_eigenvector A hA
  have hvalue : A.rayleighQuotient w = μ := by
    simp only [ContinuousLinearMap.rayleighQuotient,
      ContinuousLinearMap.reApplyInnerSelf_apply, heig, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hw, one_pow, mul_one, div_one, RCLike.re_to_real]
  have hinf : (⨅ x : {x : E // x ≠ 0}, A.rayleighQuotient x) = μ := by
    rw [A.iInf_rayleigh_eq_iInf_rayleigh_sphere (by norm_num : (0 : ℝ) < 1)]
    rw [← hvalue]
    apply IsMinOn.iInf_eq (mem_sphere_zero_iff_norm.mpr hw)
    intro x hx
    rw [hvalue]
    change μ ≤ A.rayleighQuotient x
    simpa only [ContinuousLinearMap.rayleighQuotient,
      ContinuousLinearMap.reApplyInnerSelf_apply, mem_sphere_zero_iff_norm.mp hx,
      one_pow, div_one, RCLike.re_to_real] using hmin x (mem_sphere_zero_iff_norm.mp hx)
  exact ⟨w, hw, hinf.symm ▸ heig, hinf.symm ▸ hmin⟩

namespace Spectral
namespace FiniteDimensional

private theorem exists_unit_orthogonal_of_finrank_two
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hrank : 2 ≤ Module.finrank ℝ E)
    {v : E} (hv : ‖v‖ = 1) :
    ∃ u : E, ‖u‖ = 1 ∧ ⟪v, u⟫_ℝ = 0 := by
  let i0 : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank ℝ E) := ⟨1, by omega⟩
  have hON : Orthonormal ℝ (({i0} : Set (Fin (Module.finrank ℝ E))).domRestrict
      (fun _ : Fin (Module.finrank ℝ E) => v)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subtype.ext (i.property.trans j.property.symm)
    simp only [hij, ↓reduceIte, Set.domRestrict_apply, real_inner_self_eq_norm_sq,
      hv, one_pow]
  obtain ⟨b, hb⟩ := hON.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ E = Fintype.card (Fin (Module.finrank ℝ E)))
  refine ⟨b i1, b.orthonormal.norm_eq_one i1, ?_⟩
  rw [← hb i0 (by simp), b.inner_eq_ite]
  have h01 : i0 ≠ i1 := by
    intro h
    have hval := congrArg Fin.val h
    simp [i0, i1] at hval
  rw [ite_eq_right h01]

theorem exists_unit_least_eigenvector_low_cluster
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (hrank : 2 ≤ Module.finrank ℝ E)
    (B : E →L[ℝ] E) (hB : IsSelfAdjoint B)
    {v : E} (hv : ‖v‖ = 1) {ε : ℝ}
    (hclose : ∀ x : E,
      ‖(B - InnerProductSpace.rankOne ℝ v v) x‖ ≤ ε * ‖x‖) :
    ∃ w : E, ‖w‖ = 1 ∧
      B w = (⨅ x : {x : E // x ≠ 0}, B.rayleighQuotient x) • w ∧
      |⨅ x : {x : E // x ≠ 0}, B.rayleighQuotient x| ≤ ε ∧
      ⟪v, w⟫_ℝ ^ 2 ≤ 2 * ε ∧ |⟪v, w⟫_ℝ| ≤ 2 * ε := by
  have hNontrivial : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ)
    (lt_of_lt_of_le (by norm_num : 0 < 2) hrank)
  obtain ⟨w, hw, heig, hmin⟩ := exists_unit_eigenvector_iInf_rayleigh B hB
  let μ := ⨅ x : {x : E // x ≠ 0}, B.rayleighQuotient x
  have hquad : ⟪B w, w⟫_ℝ = μ := by
    rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq, hw]
    simp only [one_pow, mul_one, μ]
  have herr (u : E) (hu : ‖u‖ = 1) :
      |⟪B u, u⟫_ℝ - ⟪v, u⟫_ℝ ^ 2| ≤ ε := by
    calc
      |⟪B u, u⟫_ℝ - ⟪v, u⟫_ℝ ^ 2| =
          |⟪(B - InnerProductSpace.rankOne ℝ v v) u, u⟫_ℝ| := by
        simp only [sub_apply, InnerProductSpace.rankOne_apply,
          inner_sub_left, real_inner_smul_left, pow_two]
      _ ≤ ‖(B - InnerProductSpace.rankOne ℝ v v) u‖ * ‖u‖ := abs_real_inner_le_norm _ _
      _ ≤ ε := by simpa only [hu, mul_one] using hclose u
  obtain ⟨u, hu, huv⟩ := exists_unit_orthogonal_of_finrank_two hrank hv
  have hupper : μ ≤ ε := by
    have h := (abs_le.mp (herr u hu)).2
    rw [huv, zero_pow (by decide : 2 ≠ 0), sub_zero] at h
    exact (hmin u hu).trans h
  have herrw := abs_le.mp (herr w hw)
  rw [hquad] at herrw
  have habs : |μ| ≤ ε := abs_le.mpr ⟨by nlinarith [sq_nonneg ⟪v, w⟫_ℝ], hupper⟩
  have hsq : ⟪v, w⟫_ℝ ^ 2 ≤ 2 * ε := by linarith [herrw.1]
  refine ⟨w, hw, heig, habs, hsq, ?_⟩
  calc
    |⟪v, w⟫_ℝ| = ‖InnerProductSpace.rankOne ℝ v v w‖ := by
      simp only [InnerProductSpace.rankOne_apply, norm_smul, Real.norm_eq_abs, hv, mul_one]
    _ = ‖B w - (B - InnerProductSpace.rankOne ℝ v v) w‖ := by
      rw [sub_apply, sub_sub_cancel]
    _ ≤ ‖B w‖ + ‖(B - InnerProductSpace.rankOne ℝ v v) w‖ := norm_sub_le _ _
    _ ≤ ε + ε := add_le_add (by
        simpa only [heig, norm_smul, Real.norm_eq_abs, hw, mul_one] using habs)
      (by simpa only [hw, mul_one] using hclose w)
    _ = 2 * ε := by ring

theorem iInf_rayleigh_ge_relative_low_cluster
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (hrank : 2 ≤ Module.finrank ℝ E)
    (A B : E →L[ℝ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {v : E} (hv : ‖v‖ = 1) {ε : ℝ}
    (hclose : ∀ x : E,
      ‖(B - InnerProductSpace.rankOne ℝ v v) x‖ ≤ ε * ‖x‖)
    {t α η : ℝ} (ht : 0 ≤ t) (hα : 0 ≤ α)
    (hincrement : ∀ x : E,
      α * (‖x‖ ^ 2 - ⟪v, x⟫_ℝ ^ 2) - η * ‖x‖ ^ 2 ≤ ⟪(B - t • A) x, x⟫_ℝ) :
    t * (⨅ x : {x : E // x ≠ 0}, A.rayleighQuotient x) + α * (1 - 2 * ε) - η ≤
      (⨅ x : {x : E // x ≠ 0}, B.rayleighQuotient x) := by
  have hNontrivial : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ)
    (lt_of_lt_of_le (by norm_num : 0 < 2) hrank)
  obtain ⟨w, hw, heig, _, hsq, _⟩ :=
    exists_unit_least_eigenvector_low_cluster hrank B hB hv hclose
  obtain ⟨_, _, _, hminA⟩ := exists_unit_eigenvector_iInf_rayleigh A hA
  have hAw := mul_le_mul_of_nonneg_left (hminA w hw) ht
  have htilt := mul_le_mul_of_nonneg_left hsq hα
  have hinc := hincrement w
  simp only [sub_apply, smul_apply,
    inner_sub_left, real_inner_smul_left, hw, one_pow, mul_one] at hinc
  rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq, hw, one_pow, mul_one] at hinc
  nlinarith

end FiniteDimensional
end Spectral

end DifferentialGeometry.Analysis

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.RegularSublevelAtlas
import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.Maps

set_option autoImplicit false

noncomputable section

open Set Manifold TopologicalSpace

open scoped Manifold ContDiff Topology

open scoped Manifold Topology

namespace DifferentialGeometry

def radialAnnulusProfile {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : ℝ) (x : E) : ℝ :=
  (‖x‖ ^ 2 - a ^ 2) * (‖x‖ ^ 2 - b ^ 2)

theorem radialAnnulus_profile_eq_zero_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x : E} :
    radialAnnulusProfile a b x = 0 ↔ ‖x‖ = a ∨ ‖x‖ = b := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · left
      exact (pow_left_inj₀ (norm_nonneg x) ha.le two_ne_zero).mp (sub_eq_zero.mp h)
    · right
      exact (pow_left_inj₀ (norm_nonneg x) hb.le two_ne_zero).mp (sub_eq_zero.mp h)
  · rintro (h | h)
    · simp [radialAnnulusProfile, h]
    · simp [radialAnnulusProfile, h]

theorem radialAnnulus_profile_nonpos_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x : E} :
    radialAnnulusProfile a b x ≤ 0 ↔ (‖x‖ - a) * (‖x‖ - b) ≤ 0 := by
  have hpa : 0 < ‖x‖ + a := by linarith [norm_nonneg x]
  have hpb : 0 < ‖x‖ + b := by linarith [norm_nonneg x]
  have hp : 0 < (‖x‖ + a) * (‖x‖ + b) := mul_pos hpa hpb
  rw [radialAnnulusProfile,
    show ‖x‖ ^ 2 - a ^ 2 = (‖x‖ - a) * (‖x‖ + a) by ring,
    show ‖x‖ ^ 2 - b ^ 2 = (‖x‖ - b) * (‖x‖ + b) by ring,
    show (‖x‖ - a) * (‖x‖ + a) * ((‖x‖ - b) * (‖x‖ + b)) =
      ((‖x‖ - a) * (‖x‖ - b)) * ((‖x‖ + a) * (‖x‖ + b)) by ring]
  constructor
  · intro h
    exact nonpos_of_mul_nonpos_left h hp
  · intro h
    exact mul_nonpos_of_nonpos_of_nonneg h hp.le

theorem radialAnnulus_profile_nonpos_iff_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a b : ℝ} (ha : 0 < a) (hab : a < b) {x : E} :
    radialAnnulusProfile a b x ≤ 0 ↔ a ≤ ‖x‖ ∧ ‖x‖ ≤ b := by
  rw [radialAnnulus_profile_nonpos_iff ha (lt_trans ha hab)]
  constructor
  · intro h
    rcases (mul_nonpos_iff.mp h) with h' | h'
    · exact ⟨sub_nonneg.mp h'.1, sub_nonpos.mp h'.2⟩
    · have hba : b ≤ a := le_trans (sub_nonneg.mp h'.2) (sub_nonpos.mp h'.1)
      exact False.elim ((not_lt_of_ge hba) hab)
  · rintro ⟨h1, h2⟩
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) (sub_nonpos.mpr h2)

theorem radialAnnulus_mfderiv_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {x : E} (hx : ‖x‖ = a ∨ ‖x‖ = b) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (radialAnnulusProfile a b) x ≠ 0 := by
  have hb : 0 < b := lt_trans ha hab
  have hne : a ≠ b := ne_of_lt hab
  have hderiv : HasFDerivAt (radialAnnulusProfile a b)
      (((‖x‖ ^ 2 - a ^ 2) • (2 • innerSL ℝ x)) +
        ((‖x‖ ^ 2 - b ^ 2) • (2 • innerSL ℝ x))) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (a ^ 2)).mul
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (b ^ 2))
  have hs : a ^ 2 ≠ b ^ 2 := by
    intro h
    exact hne ((pow_left_inj₀ ha.le hb.le two_ne_zero).mp h)
  have hfd : fderiv ℝ (radialAnnulusProfile a b) x ≠ 0 := by
    intro hzero
    have hval : (((‖x‖ ^ 2 - a ^ 2) • (2 • innerSL ℝ x)) +
        ((‖x‖ ^ 2 - b ^ 2) • (2 • innerSL ℝ x))) x = 0 := by
      rw [← hderiv.fderiv]
      exact congrFun (congrArg DFunLike.coe hzero) x
    simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
      real_inner_self_eq_norm_sq] at hval
    rcases hx with hx | hx
    · rw [hx] at hval
      have h1 : (a ^ 2 - b ^ 2) * (2 * a ^ 2) = 0 := by
        ring_nf at hval ⊢
        linarith
      exact (mul_ne_zero (sub_ne_zero.mpr hs)
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 ha.ne'))) h1
    · rw [hx] at hval
      have h1 : (b ^ 2 - a ^ 2) * (2 * b ^ 2) = 0 := by
        ring_nf at hval ⊢
        linarith
      exact (mul_ne_zero (sub_ne_zero.mpr hs.symm)
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 hb.ne'))) h1
  intro hzero
  apply hfd
  apply ContinuousLinearMap.ext
  intro v
  have h := congrFun (congrArg DFunLike.coe hzero) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
  rw [mfderiv_eq_fderiv] at h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    zero_apply] at h
  exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (radialAnnulusProfile a b x)).symm.injective h

private theorem interior_norm_ge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} (ha : 0 < a) :
    interior {x : E | a ≤ ‖x‖} = {x : E | a < ‖x‖} := by
  apply Set.Subset.antisymm
  · intro x hx
    have hxnhds := mem_interior_iff_mem_nhds.mp hx
    by_contra h
    have hle : ‖x‖ ≤ a := le_of_not_gt h
    have hxA : x ∈ {x : E | a ≤ ‖x‖} := interior_subset hx
    have hnorm : ‖x‖ = a := le_antisymm hle hxA
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hxnhds
    let δ : ℝ := min (ε / (2 * a)) (1 / 2)
    have hδpos : 0 < δ := lt_min (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 2) ha)) (by norm_num)
    have hδlt : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    let y : E := (1 - δ) • x
    have hyball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hyx : y - x = (-δ) • x := by
        dsimp only [y]
        module
      rw [hyx, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδpos, hnorm]
      have hδle : δ ≤ ε / (2 * a) := min_le_left _ _
      have hmul : δ * a ≤ ε / 2 := by
        have h2a : 0 < 2 * a := mul_pos (by norm_num : (0 : ℝ) < 2) ha
        have := mul_le_mul_of_nonneg_right hδle ha.le
        field_simp [ha.ne'] at this ⊢
        nlinarith
      nlinarith
    have hynot : y ∉ {x : E | a ≤ ‖x‖} := by
      change ¬a ≤ ‖y‖
      rw [show y = (1 - δ) • x from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < 1 - δ), hnorm]
      nlinarith
    exact hynot (hball hyball)
  · intro x hx
    change a < ‖x‖ at hx
    rw [mem_interior_iff_mem_nhds]
    refine Metric.mem_nhds_iff.mpr ⟨‖x‖ - a, by linarith, ?_⟩
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    change a ≤ ‖y‖
    have hineq : ‖x‖ - ‖y‖ ≤ ‖y - x‖ := by
      simpa [norm_sub_rev] using norm_sub_norm_le x y
    linarith

private theorem interior_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℝ} (hb : 0 < b) :
    interior {x : E | ‖x‖ ≤ b} = {x : E | ‖x‖ < b} := by
  apply Set.Subset.antisymm
  · intro x hx
    have hxnhds := mem_interior_iff_mem_nhds.mp hx
    by_contra h
    have hle : b ≤ ‖x‖ := le_of_not_gt h
    have hxA : x ∈ {x : E | ‖x‖ ≤ b} := interior_subset hx
    have hnorm : ‖x‖ = b := le_antisymm hxA hle
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hxnhds
    let δ : ℝ := min (ε / (2 * b)) (1 / 2)
    have hδpos : 0 < δ := lt_min (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 2) hb)) (by norm_num)
    let y : E := (1 + δ) • x
    have hyball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hyx : y - x = δ • x := by
        dsimp only [y]
        module
      rw [hyx, norm_smul, Real.norm_eq_abs, abs_of_pos hδpos, hnorm]
      have hδle : δ ≤ ε / (2 * b) := min_le_left _ _
      have hmul : δ * b ≤ ε / 2 := by
        have h2b : 0 < 2 * b := mul_pos (by norm_num : (0 : ℝ) < 2) hb
        have := mul_le_mul_of_nonneg_right hδle hb.le
        field_simp [hb.ne'] at this ⊢
        nlinarith
      nlinarith
    have hynot : y ∉ {x : E | ‖x‖ ≤ b} := by
      change ¬‖y‖ ≤ b
      rw [show y = (1 + δ) • x from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < 1 + δ), hnorm]
      nlinarith
    exact hynot (hball hyball)
  · intro x hx
    change ‖x‖ < b at hx
    rw [mem_interior_iff_mem_nhds]
    refine Metric.mem_nhds_iff.mpr ⟨b - ‖x‖, by linarith, ?_⟩
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    change ‖y‖ ≤ b
    have hineq : ‖y‖ - ‖x‖ ≤ ‖y - x‖ := norm_sub_norm_le y x
    linarith

theorem frontier_radialAnnulus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    frontier {x : E | a ≤ ‖x‖ ∧ ‖x‖ ≤ b} = {x : E | ‖x‖ = a} ∪ {x : E | ‖x‖ = b} := by
  have hcl : IsClosed {x : E | a ≤ ‖x‖ ∧ ‖x‖ ≤ b} :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hinter : interior {x : E | a ≤ ‖x‖ ∧ ‖x‖ ≤ b} =
      {x : E | a < ‖x‖ ∧ ‖x‖ < b} := by
    apply Set.Subset.antisymm
    · intro x hx
      have hx1 : x ∈ interior {y : E | a ≤ ‖y‖} :=
        interior_mono (fun y hy => hy.1) hx
      have hx2 : x ∈ interior {y : E | ‖y‖ ≤ b} :=
        interior_mono (fun y hy => hy.2) hx
      rw [interior_norm_ge ha] at hx1
      rw [interior_norm_le (lt_trans ha hab)] at hx2
      exact ⟨hx1, hx2⟩
    · apply interior_maximal
      · rintro y ⟨hy1, hy2⟩
        exact ⟨le_of_lt hy1, le_of_lt hy2⟩
      · exact (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
  rw [hcl.frontier_eq, hinter]
  ext x
  simp only [mem_sdiff, mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨⟨h1, h2⟩, hnot⟩
    by_cases hxa : ‖x‖ = a
    · exact Or.inl hxa
    by_cases hxb : ‖x‖ = b
    · exact Or.inr hxb
    · exact False.elim (hnot ⟨lt_of_le_of_ne h1 (Ne.symm hxa),
        lt_of_le_of_ne h2 hxb⟩)
  · rintro (h | h)
    · rw [h]
      exact ⟨⟨le_rfl, hab.le⟩, fun hc => (lt_irrefl a) hc.1⟩
    · rw [h]
      exact ⟨⟨hab.le, le_rfl⟩, fun hc => (lt_irrefl b) hc.2⟩

def sphereProdAnnulusCylinder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) : Opens (Metric.sphere (0 : E) 1 × ℝ) :=
  ⟨{q | 0 < q.2 ∧ q.2 < r}, isOpen_Ioo.preimage continuous_snd⟩

def sphereProdAnnulus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L r : ℝ) : Opens E :=
  ⟨{x | L < ‖x‖ ∧ ‖x‖ < L + r},
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)⟩

private theorem sphereProdAnnulus_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L r : ℝ} (hL : 0 < L) (q : sphereProdAnnulusCylinder (E := E) r) :
    ‖(L + q.val.2) • q.val.1.val‖ = L + q.val.2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (add_pos hL q.property.1),
    mem_sphere_zero_iff_norm.mp q.val.1.property, mul_one]

private def sphereProdAnnulusRadial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} (hL : 0 < L) (r : ℝ) :
    sphereProdAnnulusCylinder (E := E) r → sphereProdAnnulus (E := E) L r :=
  fun q => ⟨(L + q.val.2) • q.val.1.val, by
    change L < ‖(L + q.val.2) • q.val.1.val‖ ∧
      ‖(L + q.val.2) • q.val.1.val‖ < L + r
    rw [sphereProdAnnulus_norm hL]
    exact ⟨lt_add_of_pos_right L q.property.1,
      (add_lt_add_iff_left L).mpr q.property.2⟩⟩

private theorem sphereProdAnnulus_point_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L r : ℝ} (hL : 0 < L)
    (x : sphereProdAnnulus (E := E) L r) : x.val ≠ 0 :=
  norm_pos_iff.mp (hL.trans x.property.1)

private def sphereProdAnnulusRadialBack {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} (hL : 0 < L) (r : ℝ) :
    sphereProdAnnulus (E := E) L r → sphereProdAnnulusCylinder (E := E) r :=
  fun x => ⟨((homeomorphUnitSphereProd E ⟨x.val, sphereProdAnnulus_point_ne_zero hL x⟩).1,
      ‖x.val‖ - L), by
    change 0 < ‖x.val‖ - L ∧ ‖x.val‖ - L < r
    constructor <;> linarith [x.property.1, x.property.2]⟩

private theorem sphereProdAnnulus_back_direction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L r : ℝ} (hL : 0 < L)
    (x : sphereProdAnnulus (E := E) L r) :
    (sphereProdAnnulusRadialBack hL r x).val.1.val = ‖x.val‖⁻¹ • x.val :=
  homeomorphUnitSphereProd_apply_fst_coe E _

private theorem sphereProdAnnulusRadial_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L r : ℝ} (hL : 0 < L)
    (q : sphereProdAnnulusCylinder (E := E) r) :
    sphereProdAnnulusRadialBack hL r (sphereProdAnnulusRadial hL r q) = q := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    rw [sphereProdAnnulus_back_direction]
    change ‖(L + q.val.2) • q.val.1.val‖⁻¹ • ((L + q.val.2) • q.val.1.val) = q.val.1.val
    rw [sphereProdAnnulus_norm hL, smul_smul,
      inv_mul_cancel₀ (add_pos hL q.property.1).ne', one_smul]
  · change ‖(L + q.val.2) • q.val.1.val‖ - L = q.val.2
    rw [sphereProdAnnulus_norm hL]
    ring

private theorem sphereProdAnnulusRadial_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L r : ℝ} (hL : 0 < L)
    (x : sphereProdAnnulus (E := E) L r) :
    sphereProdAnnulusRadial hL r (sphereProdAnnulusRadialBack hL r x) = x := by
  apply Subtype.ext
  change (L + (‖x.val‖ - L)) •
    (sphereProdAnnulusRadialBack hL r x).val.1.val = x.val
  rw [sphereProdAnnulus_back_direction,
    show L + (‖x.val‖ - L) = ‖x.val‖ by ring, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sphereProdAnnulus_point_ne_zero hL x)), one_smul]

private theorem sphereProdAnnulusRadial_smooth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    {L : ℝ} (hL : 0 < L) (r : ℝ) :
    ContMDiff ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ (sphereProdAnnulusRadial (E := E) hL r) := by
  apply (ContMDiff.subtypeVal_comp_iff (sphereProdAnnulus (E := E) L r)
    (sphereProdAnnulusRadial hL r)).mp
  have hv := contMDiff_subtype_val (I := (𝓡 n).prod 𝓘(ℝ)) (n := ∞)
    (U := sphereProdAnnulusCylinder (E := E) r)
  exact (contMDiff_const.add (contMDiff_snd.comp hv)).smul
    ((contMDiff_coe_sphere (n := n)).comp (contMDiff_fst.comp hv))

private theorem sphereProdAnnulusRadialBack_smooth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    {L : ℝ} (hL : 0 < L) (r : ℝ) :
    ContMDiff 𝓘(ℝ, E) ((𝓡 n).prod 𝓘(ℝ)) ∞
      (sphereProdAnnulusRadialBack (E := E) hL r) := by
  have hn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun x : sphereProdAnnulus (E := E) L r => ‖x.val‖) := by
    intro x
    apply (contMDiffAt_subtype_iff (U := sphereProdAnnulus (E := E) L r)).mpr
    exact (contDiffAt_norm ℝ (sphereProdAnnulus_point_ne_zero hL x)).contMDiffAt
  have hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
      (fun x : sphereProdAnnulus (E := E) L r =>
        (sphereProdAnnulusRadialBack hL r x).val.1.val) := by
    simp_rw [sphereProdAnnulus_back_direction]
    exact (hn.inv₀ (fun x => norm_ne_zero_iff.mpr
      (sphereProdAnnulus_point_ne_zero hL x))).smul
      (contMDiff_subtype_val (U := sphereProdAnnulus (E := E) L r))
  have hy : ContMDiff 𝓘(ℝ, E) (𝓡 n) ∞
      (fun x : sphereProdAnnulus (E := E) L r =>
        (sphereProdAnnulusRadialBack hL r x).val.1) :=
    ContMDiff.codRestrict_sphere hv (fun x => (sphereProdAnnulusRadialBack hL r x).val.1.property)
  apply (ContMDiff.subtypeVal_comp_iff (sphereProdAnnulusCylinder (E := E) r)
    (sphereProdAnnulusRadialBack hL r)).mp
  exact hy.prodMk (hn.sub contMDiff_const)

noncomputable def sphereProdAnnulusDiffeomorph {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    [Fact (Module.finrank ℝ E = n + 1)] (L r : ℝ) (hL : 0 < L) :
    Diffeomorph ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ, E)
      (sphereProdAnnulusCylinder (E := E) r) (sphereProdAnnulus (E := E) L r) ∞ where
  toEquiv :=
    { toFun := sphereProdAnnulusRadial hL r
      invFun := sphereProdAnnulusRadialBack hL r
      left_inv := fun q => sphereProdAnnulusRadial_left (L := L) (r := r) hL q
      right_inv := fun x => sphereProdAnnulusRadial_right (L := L) (r := r) hL x }
  contMDiff_toFun := sphereProdAnnulusRadial_smooth hL r
  contMDiff_invFun := sphereProdAnnulusRadialBack_smooth hL r

theorem sphereProdAnnulusDiffeomorph_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    [Fact (Module.finrank ℝ E = n + 1)] {L r : ℝ} (hL : 0 < L)
    (q : sphereProdAnnulusCylinder (E := E) r) :
    (sphereProdAnnulusDiffeomorph (E := E) (n := n) L r hL q).val = (L + q.val.2) • q.val.1.val := rfl

theorem sphereProdAnnulusDiffeomorph_symm_direction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    [Fact (Module.finrank ℝ E = n + 1)] {L r : ℝ} (hL : 0 < L)
    (x : sphereProdAnnulus (E := E) L r) :
    ((sphereProdAnnulusDiffeomorph (E := E) (n := n) L r hL).symm x).val.1.val =
      ‖x.val‖⁻¹ • x.val :=
  sphereProdAnnulus_back_direction hL x

theorem sphereProdAnnulusDiffeomorph_symm_height {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    [Fact (Module.finrank ℝ E = n + 1)] {L r : ℝ} (hL : 0 < L)
    (x : sphereProdAnnulus (E := E) L r) :
    ((sphereProdAnnulusDiffeomorph (E := E) (n := n) L r hL).symm x).val.2 = ‖x.val‖ - L := rfl


private abbrev RadialAnnulusE2 := EuclideanSpace ℝ (Fin 2)

private instance radialAnnulusE2Finrank : Fact (Module.finrank ℝ RadialAnnulusE2 = 1 + 1) :=
  ⟨by simp⟩

def radialAnnulusSet (a b : ℝ) : Set RadialAnnulusE2 :=
  {x | radialAnnulusProfile (E := RadialAnnulusE2) a b x ≤ 0}

abbrev RadialAnnulusK (a b : ℝ) := radialAnnulusSet a b

theorem radialAnnulusSet_eq {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    radialAnnulusSet a b = {x : RadialAnnulusE2 | a ≤ ‖x‖ ∧ ‖x‖ ≤ b} := by
  ext x
  exact radialAnnulus_profile_nonpos_iff_bounds ha hab

private theorem contMDiff_radialAnnulusProfile {a b : ℝ} :
    ContMDiff 𝓘(ℝ, RadialAnnulusE2) 𝓘(ℝ, ℝ) ∞
      (radialAnnulusProfile (E := RadialAnnulusE2) a b) := by
  have h : ContDiff ℝ ∞ (fun x : RadialAnnulusE2 => ‖x‖ ^ 2) :=
    contDiff_norm_sq (𝕜 := ℝ) (n := ∞)
  exact ((h.sub contDiff_const).mul (h.sub contDiff_const)).contMDiff

private noncomputable def radialAnnulusAtlas {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    DifferentialGeometry.Topology.SmoothBoundaryAtlas (𝓘(ℝ, RadialAnnulusE2)) 2
      (radialAnnulusSet a b) :=
  DifferentialGeometry.Topology.SmoothBoundaryAtlas.regularSublevel
    (I := 𝓘(ℝ, RadialAnnulusE2)) (n := 1) (by simp)
    (contMDiff_radialAnnulusProfile (a := a) (b := b)) 0
    (fun x hx => radialAnnulus_mfderiv_ne_zero ha hab
      ((radialAnnulus_profile_eq_zero_iff ha (lt_trans ha hab)).mp hx))

@[instance_reducible] noncomputable def radialAnnulusChartedSpace {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ChartedSpace (EuclideanHalfSpace 2) (RadialAnnulusK a b) :=
  (radialAnnulusAtlas ha hab).toChartedSpace


private def radialAnnulusForward {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Metric.sphere (0 : RadialAnnulusE2) 1 × Icc a b →
      RadialAnnulusK a b :=
  fun q =>
    ⟨(q.2 : ℝ) • (q.1 : RadialAnnulusE2), by
      change radialAnnulusProfile (E := RadialAnnulusE2) a b
        ((q.2 : ℝ) • (q.1 : RadialAnnulusE2)) ≤ 0
      rw [radialAnnulus_profile_nonpos_iff_bounds ha hab]
      constructor
      · rw [norm_smul, Real.norm_eq_abs,
          abs_of_pos (lt_of_lt_of_le ha q.2.property.1),
          mem_sphere_zero_iff_norm.mp q.1.property, mul_one]
        exact q.2.property.1
      · rw [norm_smul, Real.norm_eq_abs,
          abs_of_pos (lt_of_lt_of_le ha q.2.property.1),
          mem_sphere_zero_iff_norm.mp q.1.property, mul_one]
        exact q.2.property.2⟩

private def radialAnnulusDirection {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (x : RadialAnnulusK a b) : Metric.sphere (0 : RadialAnnulusE2) 1 :=
  ⟨‖x.val‖⁻¹ • x.val, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀]
    exact ne_of_gt (lt_of_lt_of_le ha
      ((radialAnnulus_profile_nonpos_iff_bounds ha hab).mp x.property).1)⟩

private def radialAnnulusHeight {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (x : RadialAnnulusK a b) : Icc a b :=
  ⟨‖x.val‖, (radialAnnulus_profile_nonpos_iff_bounds ha hab).mp x.property⟩

private def radialAnnulusBack {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    RadialAnnulusK a b →
      Metric.sphere (0 : RadialAnnulusE2) 1 × Icc a b :=
  fun x => (radialAnnulusDirection ha hab x, radialAnnulusHeight ha hab x)

theorem radialAnnulusChartedSpace_isManifold {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    @IsManifold ℝ _ (EuclideanSpace ℝ (Fin 2)) _ _ (EuclideanHalfSpace 2) _
      (𝓡∂ 2) ∞ (RadialAnnulusK a b) _ (radialAnnulusChartedSpace ha hab) :=
  (radialAnnulusAtlas ha hab).isManifold


private theorem radialAnnulusForward_contMDiff {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    letI : Fact (a < b) := ⟨hab⟩;
    letI := radialAnnulusChartedSpace ha hab;
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ (radialAnnulusForward ha hab) :=
  letI : Fact (a < b) := ⟨hab⟩
  letI := radialAnnulusChartedSpace ha hab
  by
  refine ((radialAnnulusAtlas ha hab).contMDiff_iff_subtype_val
    (radialAnnulusForward ha hab)).mpr ?_
  have hs : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun q : Metric.sphere (0 : RadialAnnulusE2) 1 × Icc a b => (q.2 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_snd
  have hv : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, RadialAnnulusE2) ∞
      (fun q : Metric.sphere (0 : RadialAnnulusE2) 1 × Icc a b =>
        (q.1 : RadialAnnulusE2)) :=
    (contMDiff_coe_sphere (n := 1)).comp contMDiff_fst
  change ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, RadialAnnulusE2) ∞
    (fun q : Metric.sphere (0 : RadialAnnulusE2) 1 × Icc a b =>
      (q.2 : ℝ) • (q.1 : RadialAnnulusE2))
  exact hs.smul hv

private theorem radialAnnulusBack_contMDiff {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    letI : Fact (a < b) := ⟨hab⟩
    letI := radialAnnulusChartedSpace ha hab
    ContMDiff (𝓡∂ 2) ((𝓡 1).prod (𝓡∂ 1)) ∞ (radialAnnulusBack ha hab) :=
  letI : Fact (a < b) := ⟨hab⟩
  letI := radialAnnulusChartedSpace ha hab
  letI : IsManifold (𝓡∂ 2) ∞ (RadialAnnulusK a b) :=
    radialAnnulusChartedSpace_isManifold ha hab
  by
  have hval : ContMDiff (𝓡∂ 2) 𝓘(ℝ, RadialAnnulusE2) ∞
      (fun x : RadialAnnulusK a b => x.val) :=
    (radialAnnulusAtlas ha hab).contMDiff_subtype_val
  have hnorm : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
      (fun x : RadialAnnulusK a b => ‖x.val‖) := by
    intro x
    have hx := (radialAnnulus_profile_nonpos_iff_bounds ha hab).mp x.property
    have hne : x.val ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le ha hx.1)
    exact (contDiffAt_norm ℝ hne).contMDiffAt.comp x hval.contMDiffAt
  have hdir : ContMDiff (𝓡∂ 2) (𝓡 1) ∞
      (fun x : RadialAnnulusK a b => radialAnnulusDirection ha hab x) := by
    refine ContMDiff.codRestrict_sphere (E := RadialAnnulusE2) (n := 1) ?_ ?_
    · exact (hnorm.inv₀ (fun x => ne_of_gt (lt_of_lt_of_le ha
        ((radialAnnulus_profile_nonpos_iff_bounds ha hab).mp x.property).1))).smul hval
  have hheight : ContMDiff (𝓡∂ 2) (𝓡∂ 1) ∞
      (fun x : RadialAnnulusK a b => radialAnnulusHeight ha hab x) := by
    apply contMDiff_iff_comp_subtypeVal_Icc.mpr
    exact ⟨hnorm.continuous.subtype_mk _, hnorm⟩
  change ContMDiff (𝓡∂ 2) ((𝓡 1).prod (𝓡∂ 1)) ∞
    (fun x : RadialAnnulusK a b =>
      (radialAnnulusDirection ha hab x, radialAnnulusHeight ha hab x))
  exact hdir.prodMk hheight

private theorem radialAnnulusForward_back {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (q : Metric.sphere (0 : RadialAnnulusE2) 1 × Icc a b) :
    radialAnnulusBack ha hab (radialAnnulusForward ha hab q) = q := by
  apply Prod.ext
  · apply Subtype.ext
    change ‖(q.2 : ℝ) • (q.1 : RadialAnnulusE2)‖⁻¹ •
      ((q.2 : ℝ) • (q.1 : RadialAnnulusE2)) = (q.1 : RadialAnnulusE2)
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (lt_of_lt_of_le ha q.2.property.1),
      mem_sphere_zero_iff_norm.mp q.1.property, mul_one, smul_smul,
      inv_mul_cancel₀ (ne_of_gt (lt_of_lt_of_le ha q.2.property.1)), one_smul]
  · apply Subtype.ext
    change ‖(q.2 : ℝ) • (q.1 : RadialAnnulusE2)‖ = (q.2 : ℝ)
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (lt_of_lt_of_le ha q.2.property.1),
      mem_sphere_zero_iff_norm.mp q.1.property, mul_one]

private theorem radialAnnulusBack_forward {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (x : RadialAnnulusK a b) :
    radialAnnulusForward ha hab (radialAnnulusBack ha hab x) = x := by
  apply Subtype.ext
  change ‖x.val‖ • (‖x.val‖⁻¹ • x.val) = x.val
  rw [smul_smul, mul_inv_cancel₀]
  · exact one_smul ℝ x.val
  · exact ne_of_gt (lt_of_lt_of_le ha
      ((radialAnnulus_profile_nonpos_iff_bounds ha hab).mp x.property).1)

noncomputable def radialAnnulusProdDiffeomorph {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    letI : Fact (a < b) := ⟨hab⟩
    letI := radialAnnulusChartedSpace ha hab
    Diffeomorph ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2)
      (Metric.sphere (0 : RadialAnnulusE2) 1 × Icc a b)
      (RadialAnnulusK a b) ∞ := by
  letI : Fact (a < b) := ⟨hab⟩
  letI := radialAnnulusChartedSpace ha hab
  exact
    { toEquiv :=
        { toFun := radialAnnulusForward ha hab
          invFun := radialAnnulusBack ha hab
          left_inv := radialAnnulusForward_back ha hab
          right_inv := radialAnnulusBack_forward ha hab }
      contMDiff_toFun := radialAnnulusForward_contMDiff ha hab
      contMDiff_invFun := radialAnnulusBack_contMDiff ha hab }

theorem radialAnnulusProdDiffeomorph_apply {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (q : Metric.sphere (0 : RadialAnnulusE2) 1 × Icc a b) :
    letI : Fact (a < b) := ⟨hab⟩
    letI := radialAnnulusChartedSpace ha hab
    (radialAnnulusProdDiffeomorph ha hab q).val =
      (q.2 : ℝ) • (q.1 : RadialAnnulusE2) := rfl

theorem radialAnnulusProdDiffeomorph_symm_direction {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (x : RadialAnnulusK a b) :
    letI : Fact (a < b) := ⟨hab⟩
    letI := radialAnnulusChartedSpace ha hab
    ((radialAnnulusProdDiffeomorph ha hab).symm x).1.val =
      ‖x.val‖⁻¹ • x.val := rfl

theorem radialAnnulusProdDiffeomorph_symm_height {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (x : RadialAnnulusK a b) :
    letI : Fact (a < b) := ⟨hab⟩
    letI := radialAnnulusChartedSpace ha hab
    ((radialAnnulusProdDiffeomorph ha hab).symm x).2.val = ‖x.val‖ := rfl
namespace Geometry.Metric

noncomputable def sphereProdAnnulusDiffeomorph {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    [Fact (Module.finrank ℝ E = n + 1)] (L r : ℝ) (hL : 0 < L) :
    Diffeomorph ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ, E)
      (sphereProdAnnulusCylinder (E := E) r) (sphereProdAnnulus (E := E) L r) ∞ :=
  DifferentialGeometry.sphereProdAnnulusDiffeomorph (E := E) (n := n) L r hL

end Geometry.Metric

end DifferentialGeometry

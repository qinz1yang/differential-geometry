module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Separation.Regular

@[expose] public section

open Set

section

variable {Z F : Type*} [TopologicalSpace Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : Z → F →L[ℝ] F →L[ℝ] ℝ} {K : Set Z}

theorem ContinuousOn.exists_uniform_bilin_quadratic_lower_bound
    (hB : ContinuousOn (fun p : Z × F => B p.1 p.2 p.2) (K ×ˢ (univ : Set F)))
    (hK : IsCompact K) (hpos : ∀ x ∈ K, ∀ v : F, v ≠ 0 → 0 < B x v v) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v : F, c * ‖v‖ ^ 2 ≤ B x v v := by
  have hcpt := hK.prod (isCompact_sphere (0 : F) 1)
  have hc : ContinuousOn (fun p : Z × F => B p.1 p.2 p.2)
      (K ×ˢ Metric.sphere (0 : F) 1) :=
    hB.mono (prod_mono Subset.rfl (subset_univ _))
  have hp : ∀ p ∈ K ×ˢ Metric.sphere (0 : F) 1, 0 < B p.1 p.2 p.2 := by
    intro p hp
    apply hpos p.1 hp.1 p.2
    intro hzero
    have hn := hp.2
    rw [hzero, Metric.mem_sphere, dist_self] at hn
    exact zero_ne_one hn
  obtain ⟨c, hcpos, hcbound⟩ := hcpt.exists_forall_le' hc hp
  refine ⟨c, hcpos, ?_⟩
  intro x hx v
  by_cases hv : v = 0
  · subst v
    simp
  · have hvnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : F) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv,
        Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hvnorm]
    have hbound := hcbound (x, ‖v‖⁻¹ • v) ⟨hx, hu⟩
    calc
      c * ‖v‖ ^ 2 ≤ B x (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hbound (sq_nonneg ‖v‖)
      _ = B x v v := by
        simp only [map_smul, smul_apply, smul_eq_mul]
        field_simp

section

variable {Y V : Type*} [TopologicalSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [ProperSpace V]

theorem exists_pos_mul_norm_sq_le_of_isCompact_of_homogeneous_two
    (K : Set Y) (hK : IsCompact K) (Q : Y → V → ℝ)
    (hcont : ContinuousOn (fun p : Y × V => Q p.1 p.2) (K ×ˢ univ))
    (hpos : ∀ y ∈ K, ∀ v : V, v ≠ 0 → 0 < Q y v)
    (hscale : ∀ y v c, Q y (c • v) = c ^ 2 * Q y v) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ K, ∀ v : V, c * ‖v‖ ^ 2 ≤ Q y v := by
  let B := K ×ˢ Metric.sphere (0 : V) 1
  have hB : IsCompact B := hK.prod (isCompact_sphere (0 : V) 1)
  have hnorm {v : V} (hv : v ∈ Metric.sphere (0 : V) 1) : ‖v‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hv
  have hunit {v : V} (hv : v ∈ Metric.sphere (0 : V) 1) : v ≠ 0 := by
    intro hv0
    simpa [hv0] using hnorm hv
  by_cases hne : B.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hB.exists_isMinOn hne
      (hcont.mono (fun q hq => ⟨hq.1, mem_univ _⟩))
    refine ⟨Q p.1 p.2, hpos p.1 hp.1 p.2 (hunit hp.2), ?_⟩
    intro y hy v
    by_cases hv : v = 0
    · have hz : Q y (0 : V) = 0 := by simpa using hscale y (0 : V) 0
      simp [hv, hz]
    · have hnormalize : NormedSpace.normalize v ∈ Metric.sphere (0 : V) 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using NormedSpace.norm_normalize hv
      have hb := hmin (a := (y, NormedSpace.normalize v)) ⟨hy, hnormalize⟩
      have hscaled := mul_le_mul_of_nonneg_left hb (sq_nonneg ‖v‖)
      have heq := hscale y (NormedSpace.normalize v) ‖v‖
      rw [NormedSpace.norm_smul_normalize] at heq
      calc
        _ = ‖v‖ ^ 2 * Q p.1 p.2 := mul_comm _ _
        _ ≤ ‖v‖ ^ 2 * Q y (NormedSpace.normalize v) := hscaled
        _ = Q y v := heq.symm
  · refine ⟨1, zero_lt_one, ?_⟩
    intro y hy v
    by_cases hv : v = 0
    · have hz : Q y (0 : V) = 0 := by simpa using hscale y (0 : V) 0
      simp [hv, hz]
    · have hnormalize : NormedSpace.normalize v ∈ Metric.sphere (0 : V) 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using NormedSpace.norm_normalize hv
      exact (hne ⟨(y, NormedSpace.normalize v), hy, hnormalize⟩).elim

end

omit [TopologicalSpace Z] in
theorem ContinuousLinearMap.isCoercive_of_posDef
    (B : F →L[ℝ] F →L[ℝ] ℝ) (hpos : ∀ v : F, v ≠ 0 → 0 < B v v) :
    IsCoercive B := by
  have hc : ContinuousOn (fun p : Unit × F => B p.2 p.2)
      ((univ : Set Unit) ×ˢ (univ : Set F)) :=
    ((B.continuous.comp continuous_snd).clm_apply continuous_snd).continuousOn
  obtain ⟨c, hcpos, hbound⟩ := hc.exists_uniform_bilin_quadratic_lower_bound
    isCompact_univ (fun _ _ v hv => hpos v hv)
  refine ⟨c, hcpos, ?_⟩
  intro v
  simpa only [pow_two, mul_assoc] using hbound () (mem_univ _) v

end

theorem IsCoercive.isBounded_le
    {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {B : F →L[ℝ] F →L[ℝ] ℝ} (hB : IsCoercive B) (r : ℝ) :
    Bornology.IsBounded {v : F | B v v ≤ r} := by
  obtain ⟨c, hcpos, hbound⟩ := hB
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨max (r / c) 1 + 1, ?_⟩
  intro v hv
  change B v v ≤ r at hv
  have hn : ‖v‖ ^ 2 ≤ r / c := by
    apply (le_div_iff₀ hcpos).mpr
    nlinarith [hbound v]
  have hr := le_max_left (r / c) 1
  have hone := le_max_right (r / c) 1
  nlinarith [sq_nonneg (‖v‖ - 1)]

section

variable {Z E : Type*} [TopologicalSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem ContinuousOn.exists_uniform_bilin_quadratic_bounds
    {B : Z → E →L[ℝ] E →L[ℝ] ℝ} {K : Set Z}
    (hB : ContinuousOn B K) (hK : IsCompact K)
    (hpos : ∀ z ∈ K, ∀ v : E, v ≠ 0 → 0 < B z v v) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z ∈ K, ∀ v : E,
      C⁻¹ * ‖v‖ ^ 2 ≤ B z v v ∧ B z v v ≤ C * ‖v‖ ^ 2 := by
  have hc : ContinuousOn (fun p : Z × E => B p.1 p.2 p.2) (K ×ˢ univ) :=
    ((hB.comp continuous_fst.continuousOn (fun _ hp => hp.1)).clm_apply
      continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
  obtain ⟨c, hcp, hc⟩ := hc.exists_uniform_bilin_quadratic_lower_bound hK hpos
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hB
  let C := max 1 (max c⁻¹ A)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  have hcC : C⁻¹ ≤ c := (inv_le_comm₀ hCpos hcp).mpr
    ((le_max_left _ _).trans (le_max_right _ _))
  have hAC : A ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hC1, fun z hz v => ⟨?_, ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right hcC (sq_nonneg ‖v‖)).trans (hc z hz v)
  · calc
      B z v v ≤ ‖B z v v‖ := le_abs_self _
      _ ≤ ‖B z‖ * ‖v‖ * ‖v‖ := (B z).le_opNorm₂ v v
      _ ≤ C * ‖v‖ ^ 2 := by
        simpa only [pow_two, mul_assoc] using
          mul_le_mul_of_nonneg_right ((hA z hz).trans hAC) (sq_nonneg ‖v‖)

theorem ContinuousOn.exists_uniform_bilin_quadratic_bounds_nhds
    [LocallyCompactSpace Z] [RegularSpace Z]
    {B : Z → E →L[ℝ] E →L[ℝ] ℝ} {U K : Set Z}
    (hB : ContinuousOn B U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hpos : ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < B z v v) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ W : Set Z, IsOpen W ∧ K ⊆ W ∧ closure W ⊆ U ∧
      IsCompact (closure W) ∧ ∀ z ∈ closure W, ∀ v : E,
        C⁻¹ * ‖v‖ ^ 2 ≤ B z v v ∧ B z v v ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨W, hW, hKW, hWU, hcW⟩ :=
    exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨C, hC, hb⟩ := (hB.mono hWU).exists_uniform_bilin_quadratic_bounds hcW
    (fun z hz => hpos z (hWU hz))
  exact ⟨C, hC, W, hW, hKW, hWU, hcW, hb⟩

end

namespace DifferentialGeometry.Analysis.InnerProductSpace

open Set

theorem exists_uniform_metric_equivalence_of_compact
    {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace K] [CompactSpace K]
    (g₀ : E →L[ℝ] E →L[ℝ] ℝ)
    (hg₀pos : ∀ v, v ≠ 0 → 0 < g₀ v v)
    (G : K → E →L[ℝ] E →L[ℝ] ℝ)
    (hGcont : Continuous G)
    (hGpos : ∀ k v, v ≠ 0 → 0 < G k v v) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ k v, c * g₀ v v ≤ G k v v ∧ G k v v ≤ C * g₀ v v := by
  classical
  let B₀ : Unit → E →L[ℝ] E →L[ℝ] ℝ := fun _ => g₀
  have hB₀ : ContinuousOn B₀ univ := continuous_const.continuousOn
  obtain ⟨C₀, hC₀1, hB₀bound⟩ := hB₀.exists_uniform_bilin_quadratic_bounds
    isCompact_univ (fun _ _ v hv => hg₀pos v hv)
  obtain ⟨C, hC1, hGbound⟩ := hGcont.continuousOn.exists_uniform_bilin_quadratic_bounds
    (K := (univ : Set K)) isCompact_univ (fun k _ v hv => hGpos k v hv)
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀1
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  refine ⟨C⁻¹ * C₀⁻¹, C * C₀, mul_pos (inv_pos.mpr hCpos) (inv_pos.mpr hC₀pos),
    mul_pos hCpos hC₀pos, ?_⟩
  intro k v
  have h₀ := hB₀bound () (mem_univ _) v
  dsimp only [B₀] at h₀
  have hG := hGbound k (mem_univ _) v
  have hnorm_ge : C₀⁻¹ * g₀ v v ≤ ‖v‖ ^ 2 := by
    calc
      C₀⁻¹ * g₀ v v ≤ C₀⁻¹ * (C₀ * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h₀.2 (inv_nonneg.mpr hC₀pos.le)
      _ = ‖v‖ ^ 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ hC₀pos.ne', one_mul]
  have hnorm_le : ‖v‖ ^ 2 ≤ C₀ * g₀ v v := by
    calc
      ‖v‖ ^ 2 = C₀ * (C₀⁻¹ * ‖v‖ ^ 2) := by
        rw [← mul_assoc, mul_inv_cancel₀ hC₀pos.ne', one_mul]
      _ ≤ C₀ * g₀ v v := mul_le_mul_of_nonneg_left h₀.1 hC₀pos.le
  constructor
  · calc
      (C⁻¹ * C₀⁻¹) * g₀ v v = C⁻¹ * (C₀⁻¹ * g₀ v v) := by ring
      _ ≤ C⁻¹ * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hnorm_ge (inv_nonneg.mpr hCpos.le)
      _ ≤ G k v v := hG.1
  · calc
      G k v v ≤ C * ‖v‖ ^ 2 := hG.2
      _ ≤ C * (C₀ * g₀ v v) :=
        mul_le_mul_of_nonneg_left hnorm_le hCpos.le
      _ = (C * C₀) * g₀ v v := by ring

end DifferentialGeometry.Analysis.InnerProductSpace

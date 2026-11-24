module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem linearFunctional_eq_zero_iff_of_tangent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (l : E →L[ℝ] ℝ) {v : ℝ → E → E} {γ : ℝ → E}
    (hγ : IsIntegralCurve γ v) (hv : ContDiff ℝ 1 (Function.uncurry v))
    (htangent : ∀ t : ℝ, ∀ x : E, l x = 0 → l (v t x) = 0) (s t : ℝ) :
    l (γ s) = 0 ↔ l (γ t) = 0 := by
  by_cases hl : l = 0
  · simp [hl]
  let Z : Set ℝ := {u | l (γ u) = 0}
  have hclosed : IsClosed Z := isClosed_eq (l.continuous.comp hγ.continuous) continuous_const
  have hopen : IsOpen Z := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro u hu
    change l (γ u) = 0 at hu
    obtain ⟨e, he⟩ : ∃ e : E, l e = 1 := by
      by_contra h
      apply hl
      ext x
      by_contra hx
      exact h ⟨(l x)⁻¹ • x, by
        rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hx]⟩
    obtain ⟨K, U, hU, hLip⟩ :=
      (hv.contDiffAt (x := (u, γ u))).exists_lipschitzOnWith
    let y : ℝ → E := fun a => γ a - l (γ a) • e
    let W : ℝ → ℝ → ℝ := fun a b => l (v a (b • e + y a))
    let D : ℝ → Set ℝ := fun a => {b | (a, b • e + y a) ∈ U}
    have hW : ∀ a : ℝ, LipschitzOnWith (‖l‖₊ * K * ‖e‖₊) (W a) (D a) := by
      intro a
      refine LipschitzOnWith.of_dist_le_mul ?_
      intro b hb c hc
      calc
        dist (W a b) (W a c) ≤ ‖l‖₊ * dist (v a (b • e + y a))
            (v a (c • e + y a)) := l.lipschitzWith.dist_le_mul _ _
        _ ≤ ‖l‖₊ * (K * dist (a, b • e + y a) (a, c • e + y a)) := by
          gcongr
          exact hLip.dist_le_mul _ hb _ hc
        _ = (‖l‖₊ * K * ‖e‖₊) * dist b c := by
          have hdist : dist (b • e + y a) (c • e + y a) = dist b c * ‖e‖ := by
            rw [dist_eq_norm]
            have hsub : b • e + y a - (c • e + y a) = (b - c) • e := by
              rw [sub_smul]
              abel
            rw [hsub, norm_smul]
            simp only [Real.norm_eq_abs, dist_eq_norm]
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, hdist]
          simp only [coe_nnnorm]
          ring
    have hcontγ : Continuous γ := hγ.continuous
    have hy : Continuous y :=
      hcontγ.sub ((l.continuous.comp hcontγ).smul continuous_const)
    have hγU : ∀ᶠ a in 𝓝 u, l (γ a) ∈ D a := by
      have hcont : Continuous (fun a : ℝ => (a, l (γ a) • e + y a)) :=
        continuous_id.prodMk (((l.continuous.comp hcontγ).smul continuous_const).add hy)
      have h0 : (u, l (γ u) • e + y u) = (u, γ u) := by
        simp [y, hu]
      have := hcont.continuousAt.preimage_mem_nhds (h0.symm ▸ hU)
      exact this
    have hzeroU : ∀ᶠ a in 𝓝 u, (0 : ℝ) ∈ D a := by
      have hcont : Continuous (fun a : ℝ => (a, (0 : ℝ) • e + y a)) :=
        continuous_id.prodMk (continuous_const.add hy)
      have hpoint : (u, ((0 : ℝ) • e + y u)) = (u, γ u) := by
        simp [y, hu]
      have := hcont.continuousAt.preimage_mem_nhds (hpoint.symm ▸ hU)
      exact this
    have hγ' : ∀ᶠ a in 𝓝 u, HasDerivAt (fun a => l (γ a)) (W a (l (γ a))) a := by
      refine Eventually.of_forall fun a => ?_
      dsimp only [W]
      change HasDerivAt (l ∘ γ) (l (v a (l (γ a) • e + y a))) a
      have hy : l (γ a) • e + y a = γ a := by simp [y]
      have h := l.hasFDerivAt.comp_hasDerivAt a (hγ a)
      simpa [hy] using h
    have hzero : ∀ᶠ a in 𝓝 u, HasDerivAt (fun _ : ℝ => (0 : ℝ)) (W a 0) a := by
      refine Eventually.of_forall fun a => ?_
      have hker : l (y a) = 0 := by simp [y, he]
      have hv0 := htangent a (y a) hker
      simpa [W, hv0] using hasDerivAt_const a 0
    have heq : (fun a => l (γ a)) =ᶠ[𝓝 u] (fun _ : ℝ => (0 : ℝ)) :=
      ODE_solution_unique_of_eventually (Eventually.of_forall hW)
        (hγ'.and hγU) (hzero.and hzeroU) hu
    exact heq
  have hclopen : IsClopen Z := ⟨hclosed, hopen⟩
  constructor
  · intro hs
    have hZ : Z = univ := hclopen.eq_univ ⟨s, hs⟩
    change t ∈ Z
    rw [hZ]
    exact mem_univ t
  · intro ht
    have hZ : Z = univ := hclopen.eq_univ ⟨t, ht⟩
    change s ∈ Z
    rw [hZ]
    exact mem_univ s

theorem linearFunctional_pos_iff_of_tangent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (l : E →L[ℝ] ℝ) {v : ℝ → E → E} {γ : ℝ → E}
    (hγ : IsIntegralCurve γ v) (hv : ContDiff ℝ 1 (Function.uncurry v))
    (htangent : ∀ t : ℝ, ∀ x : E, l x = 0 → l (v t x) = 0) (s t : ℝ) :
    0 < l (γ s) ↔ 0 < l (γ t) := by
  have hzero := linearFunctional_eq_zero_iff_of_tangent l hγ hv htangent
  have hpos : ∀ a b : ℝ, 0 < l (γ a) → 0 < l (γ b) := by
    intro a b ha
    by_contra hb
    have hb' : l (γ b) ≤ 0 := le_of_not_gt hb
    obtain ⟨u, hu⟩ := intermediate_value_univ b a
      (l.continuous.comp hγ.continuous) ⟨hb', ha.le⟩
    have ha₀ := (hzero u a).mp hu
    exact ha.ne' ha₀
  exact ⟨hpos s t, hpos t s⟩

theorem linearFunctional_nonneg_iff_of_tangent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (l : E →L[ℝ] ℝ) {v : ℝ → E → E} {γ : ℝ → E}
    (hγ : IsIntegralCurve γ v) (hv : ContDiff ℝ 1 (Function.uncurry v))
    (htangent : ∀ t : ℝ, ∀ x : E, l x = 0 → l (v t x) = 0) (s t : ℝ) :
    0 ≤ l (γ s) ↔ 0 ≤ l (γ t) := by
  rw [le_iff_eq_or_lt, le_iff_eq_or_lt]
  exact or_congr
    (by simpa only [eq_comm] using
      linearFunctional_eq_zero_iff_of_tangent l hγ hv htangent s t)
    (linearFunctional_pos_iff_of_tangent l hγ hv htangent s t)

theorem linearFunctional_neg_iff_of_tangent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (l : E →L[ℝ] ℝ) {v : ℝ → E → E} {γ : ℝ → E}
    (hγ : IsIntegralCurve γ v) (hv : ContDiff ℝ 1 (Function.uncurry v))
    (htangent : ∀ t : ℝ, ∀ x : E, l x = 0 → l (v t x) = 0) (s t : ℝ) :
    l (γ s) < 0 ↔ l (γ t) < 0 := by
  simpa only [not_le] using not_congr
    (linearFunctional_nonneg_iff_of_tangent l hγ hv htangent s t)

theorem linearFunctional_nonpos_iff_of_tangent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (l : E →L[ℝ] ℝ) {v : ℝ → E → E} {γ : ℝ → E}
    (hγ : IsIntegralCurve γ v) (hv : ContDiff ℝ 1 (Function.uncurry v))
    (htangent : ∀ t : ℝ, ∀ x : E, l x = 0 → l (v t x) = 0) (s t : ℝ) :
    l (γ s) ≤ 0 ↔ l (γ t) ≤ 0 := by
  simpa only [not_lt] using not_congr
    (linearFunctional_pos_iff_of_tangent l hγ hv htangent s t)

end DifferentialGeometry.Analysis

namespace IsIntegralCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {v : ℝ → ℝ × E → ℝ × E} {γ : ℝ → ℝ × E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem fst_tangent_of_kernel {v : ℝ → ℝ × E → ℝ × E}
    (htangent : ∀ t : ℝ, ∀ y : E, (v t (0, y)).1 = 0) {t : ℝ} {x : ℝ × E}
    (hx : x.1 = 0) : (v t x).1 = 0 := by
  have hx' : x = (0, x.2) := Prod.ext hx rfl
  rw [hx']
  exact htangent t x.2

theorem fst_eq_zero_iff_of_tangent (hγ : IsIntegralCurve γ v)
    (hv : ContDiff ℝ 1 (fun p : ℝ × (ℝ × E) => v p.1 p.2))
    (htangent : ∀ t : ℝ, ∀ y : E, (v t (0, y)).1 = 0) (s t : ℝ) :
    (γ s).1 = 0 ↔ (γ t).1 = 0 := by
  simpa using DifferentialGeometry.Analysis.linearFunctional_eq_zero_iff_of_tangent
    (l := ContinuousLinearMap.fst ℝ ℝ E) hγ hv (fun t x hx => fst_tangent_of_kernel htangent hx) s t

theorem fst_pos_iff_of_tangent (hγ : IsIntegralCurve γ v)
    (hv : ContDiff ℝ 1 (fun p : ℝ × (ℝ × E) => v p.1 p.2))
    (htangent : ∀ t : ℝ, ∀ y : E, (v t (0, y)).1 = 0) (s t : ℝ) :
    0 < (γ s).1 ↔ 0 < (γ t).1 := by
  simpa using DifferentialGeometry.Analysis.linearFunctional_pos_iff_of_tangent
    (l := ContinuousLinearMap.fst ℝ ℝ E) hγ hv (fun t x hx => fst_tangent_of_kernel htangent hx) s t

theorem fst_nonneg_iff_of_tangent (hγ : IsIntegralCurve γ v)
    (hv : ContDiff ℝ 1 (fun p : ℝ × (ℝ × E) => v p.1 p.2))
    (htangent : ∀ t : ℝ, ∀ y : E, (v t (0, y)).1 = 0) (s t : ℝ) :
    0 ≤ (γ s).1 ↔ 0 ≤ (γ t).1 := by
  simpa using DifferentialGeometry.Analysis.linearFunctional_nonneg_iff_of_tangent
    (l := ContinuousLinearMap.fst ℝ ℝ E) hγ hv (fun t x hx => fst_tangent_of_kernel htangent hx) s t

theorem fst_neg_iff_of_tangent (hγ : IsIntegralCurve γ v)
    (hv : ContDiff ℝ 1 (fun p : ℝ × (ℝ × E) => v p.1 p.2))
    (htangent : ∀ t : ℝ, ∀ y : E, (v t (0, y)).1 = 0) (s t : ℝ) :
    (γ s).1 < 0 ↔ (γ t).1 < 0 := by
  simpa using DifferentialGeometry.Analysis.linearFunctional_neg_iff_of_tangent
    (l := ContinuousLinearMap.fst ℝ ℝ E) hγ hv (fun t x hx => fst_tangent_of_kernel htangent hx) s t

theorem fst_nonpos_iff_of_tangent (hγ : IsIntegralCurve γ v)
    (hv : ContDiff ℝ 1 (fun p : ℝ × (ℝ × E) => v p.1 p.2))
    (htangent : ∀ t : ℝ, ∀ y : E, (v t (0, y)).1 = 0) (s t : ℝ) :
    (γ s).1 ≤ 0 ↔ (γ t).1 ≤ 0 := by
  simpa using DifferentialGeometry.Analysis.linearFunctional_nonpos_iff_of_tangent
    (l := ContinuousLinearMap.fst ℝ ℝ E) hγ hv (fun t x hx => fst_tangent_of_kernel htangent hx) s t

end IsIntegralCurve

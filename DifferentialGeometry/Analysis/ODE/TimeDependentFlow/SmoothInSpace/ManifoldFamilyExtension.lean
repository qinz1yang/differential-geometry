module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

def IsTimeDependentIntegralCurveOn
    (v : ℝ → (x : M) → TangentSpace I x) (γ : ℝ → M) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ s t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v t (γ t)))

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem exists_contMDiffOn_integralCurveFamily_of_extends_along
    {v : ℝ → (x : M) → TangentSpace I x}
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M =>
        (TotalSpace.mk' E q.2 (v q.1 q.2) : TangentBundle I M)))
    {J : Set ℝ} (hJ : IsOpen J)
    {γ : ℝ → M} (hγ : IsTimeDependentIntegralCurveOn (I := I) v γ J)
    {p₀ : P} {V₀ : Set P} (hV₀ : IsOpen V₀) (hp₀ : p₀ ∈ V₀)
    {K₀ : Set ℝ} (hK₀ : IsOpen K₀) (hK₀c : IsPreconnected K₀)
    (hK₀J : K₀ ⊆ J)
    {β₀ : P → ℝ → M}
    (hβ₀ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, P)) I ∞
      (fun q : ℝ × P => β₀ q.2 q.1) (K₀ ×ˢ V₀))
    (hgeo₀ : ∀ p ∈ V₀, IsTimeDependentIntegralCurveOn (I := I) v (β₀ p) K₀)
    (href₀ : ∀ s ∈ K₀, β₀ p₀ s = γ s)
    {c b : ℝ} (hc : c ∈ K₀) (hcb : uIcc c b ⊆ J)
    (hstep : ∀ (V : Set P) (K : Set ℝ) (β : P → ℝ → M),
      IsOpen V → p₀ ∈ V → V ⊆ V₀ →
      IsOpen K → IsPreconnected K → K₀ ⊆ K → K ⊆ J →
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, P)) I ∞
        (fun q : ℝ × P => β q.2 q.1) (K ×ˢ V) →
      (∀ p ∈ V, IsTimeDependentIntegralCurveOn (I := I) v (β p) K) →
      (∀ s ∈ K, β p₀ s = γ s) →
      (∀ p ∈ V, ∀ s ∈ K₀, β p s = β₀ p s) →
      ∀ r ∈ J, ∃ V' : Set P, ∃ K' : Set ℝ, ∃ β' : P → ℝ → M,
        IsOpen V' ∧ p₀ ∈ V' ∧ V' ⊆ V₀ ∧
        IsOpen K' ∧ IsPreconnected K' ∧ K₀ ⊆ K' ∧ K ⊆ K' ∧ r ∈ K' ∧ K' ⊆ J ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, P)) I ∞
          (fun q : ℝ × P => β' q.2 q.1) (K' ×ˢ V') ∧
        (∀ p ∈ V', IsTimeDependentIntegralCurveOn (I := I) v (β' p) K') ∧
        (∀ s ∈ K', β' p₀ s = γ s) ∧
        (∀ p ∈ V', ∀ s ∈ K₀, β' p s = β₀ p s) ∧
        (∀ p ∈ V', ∀ s ∈ K, β' p s = β p s)) :
    ∃ V : Set P, ∃ K : Set ℝ, ∃ β : P → ℝ → M,
      IsOpen V ∧ p₀ ∈ V ∧ V ⊆ V₀ ∧
      IsOpen K ∧ IsPreconnected K ∧ K₀ ⊆ K ∧ b ∈ K ∧ K ⊆ J ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, P)) I ∞
        (fun q : ℝ × P => β q.2 q.1) (K ×ˢ V) ∧
      (∀ p ∈ V, IsTimeDependentIntegralCurveOn (I := I) v (β p) K) ∧
      (∀ s ∈ K, β p₀ s = γ s) ∧
      ∀ p ∈ V, ∀ s ∈ K₀, β p s = β₀ p s := by
  classical
  let _ := hv
  let _ := hJ
  let _ := hγ
  let Good : Set ℝ := {r | ∃ (V : Set P) (K : Set ℝ) (β : P → ℝ → M),
    IsOpen V ∧ p₀ ∈ V ∧ V ⊆ V₀ ∧ IsOpen K ∧ IsPreconnected K ∧ K₀ ⊆ K ∧
      r ∈ K ∧ K ⊆ J ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, P)) I ∞
        (fun q : ℝ × P => β q.2 q.1) (K ×ˢ V) ∧
      (∀ p ∈ V, IsTimeDependentIntegralCurveOn (I := I) v (β p) K) ∧
      (∀ s ∈ K, β p₀ s = γ s) ∧
      ∀ p ∈ V, ∀ s ∈ K₀, β p s = β₀ p s}
  have hGoodOpen : IsOpen Good := by
    rw [isOpen_iff_mem_nhds]
    rintro r ⟨V, K, β, hV, hpV, hVV, hK, hKc, hK₀K, hrK, hKJ, hβ, hgeo, href, hβeq⟩
    filter_upwards [hK.mem_nhds hrK] with r' hr'
    exact ⟨V, K, β, hV, hpV, hVV, hK, hKc, hK₀K, hr', hKJ, hβ, hgeo, href, hβeq⟩
  have hcGood : c ∈ Good :=
    ⟨V₀, K₀, β₀, hV₀, hp₀, subset_rfl, hK₀, hK₀c, subset_rfl, hc, hK₀J,
      hβ₀, hgeo₀, href₀, fun _ _ _ _ => rfl⟩
  have hclosed : closure Good ∩ uIcc c b ⊆ Good := by
    rintro r ⟨hrcl, hrI⟩
    have hrJ : r ∈ J := hcb hrI
    obtain ⟨r', hr'G, hr'd⟩ := Metric.mem_closure_iff.1 hrcl 1 zero_lt_one
    obtain ⟨V, K, β, hV, hpV, hVV, hK, hKc, hK₀K, hr'K, hKJ, hβ, hgeo, href, hβeq⟩ := hr'G
    obtain ⟨V', K', β', hV', hpV', hV'V, hK', hK'c, hK₀K', hKK', hrK', hK'J,
      hβ', hgeo', href', hβeq', hagree⟩ :=
      hstep V K β hV hpV hVV hK hKc hK₀K hKJ hβ hgeo href hβeq r hrJ
    exact ⟨V', K', β', hV', hpV', hV'V, hK', hK'c, hK₀K', hrK', hK'J,
      hβ', hgeo', href', hβeq'⟩
  have hall : uIcc c b ⊆ Good :=
    isPreconnected_uIcc.subset_of_closure_inter_subset hGoodOpen
      ⟨c, left_mem_uIcc, hcGood⟩ hclosed
  obtain ⟨V, K, β, hV, hpV, hVV, hK, hKc, hK₀K, hbK, hKJ, hβ, hgeo, href, hβeq⟩ :=
    hall right_mem_uIcc
  exact ⟨V, K, β, hV, hpV, hVV, hK, hKc, hK₀K, hbK, hKJ, hβ, hgeo, href, hβeq⟩

end DifferentialGeometry.Analysis.ODE

module

public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

namespace DifferentialGeometry.Analysis.ODE

open Set Function Manifold Bundle
open scoped Manifold Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M]

noncomputable def autonomizedFlowVF (X : ℝ → ∀ x : M, TangentSpace I x) :
    (p : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) p :=
  fun p => ((1 : ℝ), X p.1 p.2)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] in
theorem autonomizedFlow_snd_hasMFDerivAt (X : ℝ → ∀ x : M, TangentSpace I x)
    (c : ℝ → ℝ × M) (t : ℝ)
    (hc : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) c t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (autonomizedFlowVF X (c t)))) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => (c s).2) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (c t).1 (c t).2)) := by
  have h := (hasMFDerivAt_snd (c t)).comp t hc
  have hmap : (ContinuousLinearMap.snd ℝ
      (TangentSpace 𝓘(ℝ, ℝ) (c t).1) (TangentSpace I (c t).2)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (autonomizedFlowVF X (c t))) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (X (c t).1 (c t).2) := by
    apply ContinuousLinearMap.ext
    intro s
    change (s • ((1 : ℝ), X (c t).1 (c t).2)).2 = s • X (c t).1 (c t).2
    rfl
  change HasMFDerivAt 𝓘(ℝ, ℝ) I (Prod.snd ∘ c) t
    ((1 : ℝ →L[ℝ] ℝ).smulRight (X (c t).1 (c t).2))
  exact h.congr_mfderiv hmap

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] in
theorem autonomizedFlow_fst_hasDerivAt (X : ℝ → ∀ x : M, TangentSpace I x)
    (c : ℝ → ℝ × M) (t : ℝ)
    (hc : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) c t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (autonomizedFlowVF X (c t)))) :
    HasDerivAt (fun s => (c s).1) (1 : ℝ) t := by
  have h := (hasMFDerivAt_fst (c t)).comp t hc
  rw [hasMFDerivAt_iff_hasFDerivAt] at h
  have hmap : (ContinuousLinearMap.fst ℝ
      (TangentSpace 𝓘(ℝ, ℝ) (c t).1) (TangentSpace I (c t).2)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (autonomizedFlowVF X (c t))) =
      (1 : ℝ →L[ℝ] ℝ) := by
    apply ContinuousLinearMap.ext
    intro s
    change (s • ((1 : ℝ), X (c t).1 (c t).2)).1 = s
    simp
  have h' := h.congr_fderiv hmap
  change HasDerivAt (Prod.fst ∘ c) 1 t
  have hone : (1 : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.toSpanSingleton ℝ 1 := by
    ext
    simp [ContinuousLinearMap.toSpanSingleton_apply]
  exact hasDerivAt_iff_hasFDerivAt.mpr (h'.congr_fderiv hone)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] in
theorem hasDerivAt_one_eq_self_on_Ioo (φ : ℝ → ℝ) {a b : ℝ}
    (h0mem : (0 : ℝ) ∈ Ioo a b)
    (hφ : ∀ s ∈ Ioo a b, HasDerivAt φ 1 s) (hval : φ 0 = 0) :
    ∀ s ∈ Ioo a b, φ s = s := by
  have hconst : ∀ s ∈ Ioo a b, HasDerivAt (fun u => φ u - u) (0 : ℝ) s := by
    intro u hu
    change HasDerivAt (φ - id) 0 u
    simpa only [sub_self] using (hφ u hu).sub (hasDerivAt_id u)
  intro s hs
  have hkey : (fun u => φ u - u) s = (fun u => φ u - u) 0 := by
    apply Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (convex_Ioo a b)
      (f := fun u => φ u - u) (s := Ioo a b)
    · intro u hu
      exact (hconst u hu).differentiableAt.differentiableWithinAt
    · intro u hu
      have huniq : UniqueDiffWithinAt ℝ (Ioo a b) u :=
        isOpen_Ioo.uniqueDiffWithinAt hu
      have hfd : HasFDerivWithinAt (fun u => φ u - u)
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (0 : ℝ)) (Ioo a b) u :=
        ((hconst u hu).hasDerivWithinAt).hasFDerivWithinAt
      rw [hfd.fderivWithin huniq]; ext; simp
    · exact hs
    · exact h0mem
  simp only at hkey; rw [hval] at hkey; linarith

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem exists_local_integral_curve_of_contMDiff_autonomizedField [CompleteSpace E]
    (X : ℝ → ∀ x : M, TangentSpace I x)
    (hX : ∀ p : ℝ × M,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ × E)) 1
        (fun p : ℝ × M =>
          (⟨p, autonomizedFlowVF X p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M)))
        p)
    (x : M) :
    ∃ (ε : ℝ) (_ : 0 < ε) (γ : ℝ → M), γ 0 = x ∧
      ∀ t ∈ Ioo (-ε) ε,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ (Ici 0) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t))) := by
  obtain ⟨c, hc0, hcurve⟩ :=
    exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless 0 (hX (0, x))
  rw [IsMIntegralCurveAt, Filter.eventually_iff_exists_mem] at hcurve
  obtain ⟨S, hS, hSon⟩ := hcurve
  rw [Metric.mem_nhds_iff] at hS
  obtain ⟨ε, hε, hball⟩ := hS
  refine ⟨ε, hε, fun s => (c s).2, by change (c 0).2 = x; rw [hc0], ?_⟩
  intro t ht
  have htS : t ∈ S := by
    apply hball
    rw [Real.ball_eq_Ioo]
    constructor
    · simpa using ht.1
    · simpa using ht.2
  have hct : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) c t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (autonomizedFlowVF X (c t))) := hSon t htS
  have h0mem : (0 : ℝ) ∈ Ioo (-ε) ε := by constructor <;> simp [hε]
  have htime : ∀ s ∈ Ioo (-ε) ε, (c s).1 = s := by
    apply hasDerivAt_one_eq_self_on_Ioo (fun s => (c s).1) h0mem
    · intro u hu
      have huS : u ∈ S := by
        apply hball
        rw [Real.ball_eq_Ioo]
        constructor
        · simpa using hu.1
        · simpa using hu.2
      exact autonomizedFlow_fst_hasDerivAt X c u (hSon u huS)
    · rw [hc0]
  have hsnd := autonomizedFlow_snd_hasMFDerivAt X c t hct
  rw [htime t ht] at hsnd
  exact hsnd.hasMFDerivWithinAt

variable [CompactSpace M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
    [CompactSpace M] [SigmaCompactSpace M] in
theorem time_dependent_vf_manifold_integral_flow_family
    (X : ℝ → ∀ x : M, TangentSpace I x)
    (T : ℝ) (Φ : ℝ → M → M)
    (hdiffeo : ∀ t, 0 < t → t < T → ∃ d : M ≃ₘ⟮I, I⟯ M, ∀ x : M, d x = Φ t x)
    (hflow : ∀ t, 0 < t → t < T → ∀ x : M,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => Φ s x) (Ici 0) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (Φ t x)))) :
    ∃ (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M)),
      Φ_fam 0 = Diffeomorph.refl I M ∞ ∧
      (∀ t : ℝ, 0 < t → t < T → ∀ x : M, Φ_fam t x = Φ t x) ∧
      (∀ s : ℝ, 0 < s → s < T → ∀ x : M,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun u : ℝ => Φ_fam u x) (Ici 0) s
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X s (Φ_fam s x)))) := by
  classical
  refine ⟨fun t =>
    if h : 0 < t ∧ t < T then (hdiffeo t h.1 h.2).choose else Diffeomorph.refl I M ∞,
    ?_, ?_, ?_⟩
  · have h0 : ¬ (0 < (0 : ℝ) ∧ (0 : ℝ) < T) := by
      rintro ⟨h, _⟩; exact (lt_irrefl 0) h
    simp only [h0, dite_eq_right, not_false_iff]
  · intro t ht htT x
    have hguard : 0 < t ∧ t < T := ⟨ht, htT⟩
    simp only [hguard, dite_eq_left, and_self]
    exact (hdiffeo t ht htT).choose_spec x
  · intro s hs hsT x
    have hagree : ∀ t : ℝ, 0 < t → t < T → ∀ y : M,
        (if h : 0 < t ∧ t < T then (hdiffeo t h.1 h.2).choose
          else Diffeomorph.refl I M ∞) y = Φ t y := by
      intro t ht htT y
      have hguard : 0 < t ∧ t < T := ⟨ht, htT⟩
      simp only [hguard, dite_eq_left, and_self]
      exact (hdiffeo t ht htT).choose_spec y
    have hbase : (if h : 0 < s ∧ s < T then (hdiffeo s h.1 h.2).choose
        else Diffeomorph.refl I M ∞) x = Φ s x := hagree s hs hsT x
    have hcurve_eq : (fun u : ℝ =>
          (if h : 0 < u ∧ u < T then (hdiffeo u h.1 h.2).choose
            else Diffeomorph.refl I M ∞) x) =ᶠ[𝓝[Ici 0] s]
        (fun u : ℝ => Φ u x) := by
      have hopen : Ioo (0 : ℝ) T ∈ 𝓝[Ici 0] s :=
        mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hs hsT)
      filter_upwards [hopen] with u hu
      exact hagree u hu.1 hu.2 x
    have hbase_flow := hflow s hs hsT x
    rw [← hbase] at hbase_flow
    exact hbase_flow.congr_of_eventuallyEq hcurve_eq hbase

end DifferentialGeometry.Analysis.ODE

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
end

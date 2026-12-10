module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.Order.IntermediateValue
public import DifferentialGeometry.Analysis.Calculus.LevelPreservation
public import DifferentialGeometry.Analysis.ODE.Flow.LinearODE.Solution
public import DifferentialGeometry.Topology.Manifold.FiniteOrderFlow.TimeLift

open DifferentialGeometry.Topology.Manifold.FiniteOrderFlow

public section

section

namespace DifferentialGeometry.Analysis.ODE

theorem zero_eq_iff_of_hasDerivAt_mul_Ioo
    {a b : ℝ} {u κ : ℝ → ℝ} (hκ : ContinuousOn κ (Set.Ioo a b))
    (hu : ∀ t ∈ Set.Ioo a b, HasDerivAt u (κ t * u t) t)
    {s t : ℝ} (hs : s ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo a b) :
    u s = 0 ↔ u t = 0 := by
  let A : ℝ → (ℝ →L[ℝ] ℝ) := fun t => κ t • ContinuousLinearMap.id ℝ ℝ
  have hA : ContinuousOn A (Set.Ioo a b) := hκ.smul continuousOn_const
  have huA : ∀ t ∈ Set.Ioo a b, HasDerivAt u (A t (u t)) t := by
    intro t ht
    simpa only [A, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul] using hu t ht
  have hzA : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun _ : ℝ => (0 : ℝ))
      (A t 0) t := by
    intro t _
    simpa only [map_zero] using hasDerivAt_const t (0 : ℝ)
  constructor
  · intro hz
    exact Flow.linearODE_unique_on_Ioo hs hA huA hzA hz ht
  · intro hz
    exact Flow.linearODE_unique_on_Ioo ht hA huA hzA hz hs

theorem neg_iff_neg_of_hasDerivAt_mul_Ioo
    {a b : ℝ} {u κ : ℝ → ℝ} (hκ : ContinuousOn κ (Set.Ioo a b))
    (hu : ∀ t ∈ Set.Ioo a b, HasDerivAt u (κ t * u t) t)
    {s t : ℝ} (hs : s ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo a b) :
    u s < 0 ↔ u t < 0 := by
  have hc : ContinuousOn u (Set.Ioo a b) :=
    fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have hneg : ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b, u s < 0 → u t < 0 := by
    intro s hs t ht hsu
    by_contra htu
    obtain ⟨z, hz, huz⟩ := isPreconnected_Ioo.intermediate_value hs ht hc
      ⟨hsu.le, le_of_not_gt htu⟩
    exact hsu.ne ((zero_eq_iff_of_hasDerivAt_mul_Ioo hκ hu hz hs).mp huz)
  exact ⟨hneg s hs t ht, hneg t ht s hs⟩

theorem nonpos_iff_nonpos_of_hasDerivAt_mul_Ioo
    {a b : ℝ} {u κ : ℝ → ℝ} (hκ : ContinuousOn κ (Set.Ioo a b))
    (hu : ∀ t ∈ Set.Ioo a b, HasDerivAt u (κ t * u t) t)
    {s t : ℝ} (hs : s ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo a b) :
    u s ≤ 0 ↔ u t ≤ 0 := by
  rw [le_iff_eq_or_lt, le_iff_eq_or_lt]
  exact or_congr (zero_eq_iff_of_hasDerivAt_mul_Ioo hκ hu hs ht)
    (neg_iff_neg_of_hasDerivAt_mul_Ioo hκ hu hs ht)

end DifferentialGeometry.Analysis.ODE

end

namespace IsIntegralCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v : ℝ → E → E} {γ : ℝ → E} {F : ℝ × E → ℝ}

private theorem deriv_time_dependent_comp_at (t : ℝ)
    (hγ : HasDerivAt γ (v t (γ t)) t) (hF : DifferentiableAt ℝ F (t, γ t)) :
    deriv (fun u => F (u, γ u)) t = deriv (fun u => F (u, γ t)) t +
      fderiv ℝ (fun x => F (t, x)) (γ t) (v t (γ t)) := by
  let L := fderiv ℝ F (t, γ t)
  have h := hF.hasFDerivAt
  have htotal := (h.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hγ)).deriv
  have htime := (h.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t (γ t)))).deriv
  have hspace := congrArg (fun A : E →L[ℝ] ℝ => A (v t (γ t)))
    (h.comp (γ t) (hasFDerivAt_prodMk_right (𝕜 := ℝ) t (γ t))).fderiv
  change deriv (fun u => F (u, γ u)) t = L (1, v t (γ t)) at htotal
  change deriv (fun u => F (u, γ t)) t = L (1, 0) at htime
  change fderiv ℝ (fun x => F (t, x)) (γ t) (v t (γ t)) = L (0, v t (γ t)) at hspace
  rw [htotal, htime, hspace, ← map_add]
  congr 1
  simp

private theorem deriv_time_dependent_comp (hγ : IsIntegralCurve γ v)
    (hF : Differentiable ℝ F) (t : ℝ) :
    deriv (fun u => F (u, γ u)) t = deriv (fun u => F (u, γ t)) t +
      fderiv ℝ (fun x => F (t, x)) (γ t) (v t (γ t)) :=
  deriv_time_dependent_comp_at t (hγ t) (hF (t, γ t))

theorem level_eq_iff_of_transport_on (hγ : IsIntegralCurve γ v) (hF : Differentiable ℝ F)
    {D : Set (ℝ × E)} (hstay : ∀ t, (t, γ t) ∈ D)
    {U : Set ℝ} (hU : IsOpen U)
    (htransport : ∀ t x, (t, x) ∈ D → F (t, x) ∈ U →
      fderiv ℝ (fun z => F (t, z)) x (v t x) = -deriv (fun s => F (s, x)) t)
    {r : ℝ} (hr : r ∈ U) (s t : ℝ) :
    F (s, γ s) = r ↔ F (t, γ t) = r := by
  have hdiff : Differentiable ℝ (fun u => F (u, γ u)) :=
    hF.comp (differentiable_id.prodMk (fun u => (hγ u).differentiableAt))
  apply hdiff.continuous.eq_iff_eq_of_deriv_eq_zero_on_preimage hU hdiff.differentiableOn
    (fun u hu => ?_) hr s t
  rw [hγ.deriv_time_dependent_comp hF, htransport u (γ u) (hstay u) hu, add_neg_cancel]

theorem sublevel_lt_iff_of_transport_on (hγ : IsIntegralCurve γ v) (hF : Differentiable ℝ F)
    {D : Set (ℝ × E)} (hstay : ∀ t, (t, γ t) ∈ D)
    {U : Set ℝ} (hU : IsOpen U)
    (htransport : ∀ t x, (t, x) ∈ D → F (t, x) ∈ U →
      fderiv ℝ (fun z => F (t, z)) x (v t x) = -deriv (fun s => F (s, x)) t)
    {r : ℝ} (hr : r ∈ U) (s t : ℝ) :
    F (s, γ s) < r ↔ F (t, γ t) < r := by
  have hdiff : Differentiable ℝ (fun u => F (u, γ u)) :=
    hF.comp (differentiable_id.prodMk (fun u => (hγ u).differentiableAt))
  apply hdiff.continuous.lt_iff_lt_of_deriv_eq_zero_on_preimage hU hdiff.differentiableOn
    (fun u hu => ?_) hr s t
  rw [hγ.deriv_time_dependent_comp hF, htransport u (γ u) (hstay u) hu, add_neg_cancel]

theorem sublevel_le_iff_of_transport_on (hγ : IsIntegralCurve γ v) (hF : Differentiable ℝ F)
    {D : Set (ℝ × E)} (hstay : ∀ t, (t, γ t) ∈ D)
    {U : Set ℝ} (hU : IsOpen U)
    (htransport : ∀ t x, (t, x) ∈ D → F (t, x) ∈ U →
      fderiv ℝ (fun z => F (t, z)) x (v t x) = -deriv (fun s => F (s, x)) t)
    {r : ℝ} (hr : r ∈ U) (s t : ℝ) :
    F (s, γ s) ≤ r ↔ F (t, γ t) ≤ r := by
  rw [le_iff_eq_or_lt, le_iff_eq_or_lt]
  exact or_congr (hγ.level_eq_iff_of_transport_on hF hstay hU htransport hr s t)
    (hγ.sublevel_lt_iff_of_transport_on hF hstay hU htransport hr s t)

theorem level_eq_iff_of_transport (hγ : IsIntegralCurve γ v) (hF : Differentiable ℝ F)
    {U : Set ℝ} (hU : IsOpen U)
    (htransport : ∀ t x, F (t, x) ∈ U →
      fderiv ℝ (fun z => F (t, z)) x (v t x) = -deriv (fun s => F (s, x)) t)
    {r : ℝ} (hr : r ∈ U) (s t : ℝ) :
    F (s, γ s) = r ↔ F (t, γ t) = r :=
  hγ.level_eq_iff_of_transport_on hF (D := Set.univ) (fun _ => Set.mem_univ _) hU
    (fun t x _ => htransport t x) hr s t

theorem sublevel_lt_iff_of_transport (hγ : IsIntegralCurve γ v) (hF : Differentiable ℝ F)
    {U : Set ℝ} (hU : IsOpen U)
    (htransport : ∀ t x, F (t, x) ∈ U →
      fderiv ℝ (fun z => F (t, z)) x (v t x) = -deriv (fun s => F (s, x)) t)
    {r : ℝ} (hr : r ∈ U) (s t : ℝ) :
    F (s, γ s) < r ↔ F (t, γ t) < r :=
  hγ.sublevel_lt_iff_of_transport_on hF (D := Set.univ) (fun _ => Set.mem_univ _) hU
    (fun t x _ => htransport t x) hr s t

theorem sublevel_le_iff_of_transport (hγ : IsIntegralCurve γ v) (hF : Differentiable ℝ F)
    {U : Set ℝ} (hU : IsOpen U)
    (htransport : ∀ t x, F (t, x) ∈ U →
      fderiv ℝ (fun z => F (t, z)) x (v t x) = -deriv (fun s => F (s, x)) t)
    {r : ℝ} (hr : r ∈ U) (s t : ℝ) :
    F (s, γ s) ≤ r ↔ F (t, γ t) ≤ r :=
  hγ.sublevel_le_iff_of_transport_on hF (D := Set.univ) (fun _ => Set.mem_univ _) hU
    (fun t x _ => htransport t x) hr s t

end IsIntegralCurve

namespace IsIntegralCurveOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v : ℝ → E → E} {γ : ℝ → E} {F κ : ℝ × E → ℝ} {a b r : ℝ}

private theorem level_and_sublevels_iff_of_proportional_transport_Ioo
    (hγ : IsIntegralCurveOn γ v (Set.Ioo a b))
    {D : Set (ℝ × E)} (hD : IsOpen D) (hstay : ∀ t ∈ Set.Ioo a b, (t, γ t) ∈ D)
    (hF : DifferentiableOn ℝ F D) (hκ : ContinuousOn κ D)
    (htransport : ∀ t ∈ Set.Ioo a b,
      deriv (fun u => F (u, γ t)) t +
        fderiv ℝ (fun x => F (t, x)) (γ t) (v t (γ t)) =
          κ (t, γ t) * (F (t, γ t) - r))
    {s t : ℝ} (hs : s ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo a b) :
    (F (s, γ s) = r ↔ F (t, γ t) = r) ∧
      (F (s, γ s) < r ↔ F (t, γ t) < r) ∧
      (F (s, γ s) ≤ r ↔ F (t, γ t) ≤ r) := by
  have hd : ∀ u ∈ Set.Ioo a b, HasDerivAt (fun z => F (z, γ z) - r)
      (κ (u, γ u) * (F (u, γ u) - r)) u := by
    intro u hu
    have hγu := (hγ u hu).hasDerivAt (isOpen_Ioo.mem_nhds hu)
    have hFu := (hF (u, γ u) (hstay u hu)).differentiableAt (hD.mem_nhds (hstay u hu))
    have htotal := hFu.hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_id u).prodMk hγu)
    have hchain := IsIntegralCurve.deriv_time_dependent_comp_at u hγu hFu
    have hderiv : deriv (fun z => F (z, γ z)) u =
        κ (u, γ u) * (F (u, γ u) - r) := hchain.trans (htransport u hu)
    rw [← hderiv]
    exact htotal.differentiableAt.hasDerivAt.sub_const r
  have hκγ : ContinuousOn (fun u => κ (u, γ u)) (Set.Ioo a b) :=
    hκ.comp (continuousOn_id.prodMk hγ.continuousOn) hstay
  have hz := DifferentialGeometry.Analysis.ODE.zero_eq_iff_of_hasDerivAt_mul_Ioo hκγ hd hs ht
  have hn := DifferentialGeometry.Analysis.ODE.neg_iff_neg_of_hasDerivAt_mul_Ioo hκγ hd hs ht
  have hp := DifferentialGeometry.Analysis.ODE.nonpos_iff_nonpos_of_hasDerivAt_mul_Ioo hκγ hd hs ht
  exact ⟨by simpa only [sub_eq_zero] using hz,
    by simpa only [sub_lt_zero] using hn, by simpa only [sub_nonpos] using hp⟩

theorem level_eq_iff_of_proportional_transport_Ioo
    (hγ : IsIntegralCurveOn γ v (Set.Ioo a b))
    {D : Set (ℝ × E)} (hD : IsOpen D) (hstay : ∀ t ∈ Set.Ioo a b, (t, γ t) ∈ D)
    (hF : DifferentiableOn ℝ F D) (hκ : ContinuousOn κ D)
    (htransport : ∀ t ∈ Set.Ioo a b,
      deriv (fun u => F (u, γ t)) t +
        fderiv ℝ (fun x => F (t, x)) (γ t) (v t (γ t)) =
          κ (t, γ t) * (F (t, γ t) - r))
    {s t : ℝ} (hs : s ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo a b) :
    F (s, γ s) = r ↔ F (t, γ t) = r :=
  (level_and_sublevels_iff_of_proportional_transport_Ioo hγ hD hstay hF hκ htransport hs ht).1

theorem sublevel_lt_iff_of_proportional_transport_Ioo
    (hγ : IsIntegralCurveOn γ v (Set.Ioo a b))
    {D : Set (ℝ × E)} (hD : IsOpen D) (hstay : ∀ t ∈ Set.Ioo a b, (t, γ t) ∈ D)
    (hF : DifferentiableOn ℝ F D) (hκ : ContinuousOn κ D)
    (htransport : ∀ t ∈ Set.Ioo a b,
      deriv (fun u => F (u, γ t)) t +
        fderiv ℝ (fun x => F (t, x)) (γ t) (v t (γ t)) =
          κ (t, γ t) * (F (t, γ t) - r))
    {s t : ℝ} (hs : s ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo a b) :
    F (s, γ s) < r ↔ F (t, γ t) < r :=
  (level_and_sublevels_iff_of_proportional_transport_Ioo hγ hD hstay hF hκ htransport hs ht).2.1

theorem sublevel_le_iff_of_proportional_transport_Ioo
    (hγ : IsIntegralCurveOn γ v (Set.Ioo a b))
    {D : Set (ℝ × E)} (hD : IsOpen D) (hstay : ∀ t ∈ Set.Ioo a b, (t, γ t) ∈ D)
    (hF : DifferentiableOn ℝ F D) (hκ : ContinuousOn κ D)
    (htransport : ∀ t ∈ Set.Ioo a b,
      deriv (fun u => F (u, γ t)) t +
        fderiv ℝ (fun x => F (t, x)) (γ t) (v t (γ t)) =
          κ (t, γ t) * (F (t, γ t) - r))
    {s t : ℝ} (hs : s ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo a b) :
    F (s, γ s) ≤ r ↔ F (t, γ t) ≤ r :=
  (level_and_sublevels_iff_of_proportional_transport_Ioo hγ hD hstay hF hκ htransport hs ht).2.2

end IsIntegralCurveOn

section AllLevelsTimeLift

open Set Function Filter Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.ODE

theorem exists_allLevels_timeLift [T2Space M] [SigmaCompactSpace M]
    {Ψ : ℝ × M → ℝ} (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ Ψ)
    {S : Set M} (hS : IsCompact S) {N : Set M} (hN : IsOpen N) (hSN : S ⊆ N)
    (htrans : ∀ q : ℝ × M, q.2 ∈ S →
      Surjective (mfderiv I 𝓘(ℝ, ℝ) (fun y => Ψ (q.1, y)) q.2))
    (hfree : ∀ q : ℝ × M, q.2 ∉ S →
      mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) Ψ q ((1 : ℝ), (0 : E)) = 0) :
    ∃ (V : ℝ → (x : M) → TangentSpace I x) (K : Set M),
      ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
        (fun q : ℝ × M => (⟨q.2, V q.1 q.2⟩ : TangentBundle I M)) ∧
      IsCompact K ∧ K ⊆ N ∧ (∀ t x, x ∉ K → V t x = 0) ∧
      ∀ q : ℝ × M, mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) Ψ q ((1 : ℝ), V q.1 q.2) = 0 := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  set T : (q : ℝ × M) → Set (TangentSpace (𝓘(ℝ, ℝ).prod I) q) := fun q =>
    {w | w.1 = 1 ∧ mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) Ψ q w = 0} with hT
  have hTconv : ∀ q, Convex ℝ (T q) := by
    intro q w₁ hw₁ w₂ hw₂ a b ha hb hab
    refine ⟨?_, ?_⟩
    · change a * w₁.1 + b * w₂.1 = 1
      rw [hw₁.1, hw₂.1, mul_one, mul_one, hab]
    · rw [map_add, map_smul, map_smul, hw₁.2, hw₂.2, smul_zero, smul_zero, add_zero]
  have hzero : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent (⊤ : ℕ∞)
      (fun q : ℝ × M => (⟨q.2, (0 : TangentSpace I q.2)⟩ : TangentBundle I M)) :=
    (contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)).comp contMDiff_snd
  have hloc : ∀ q₀ : ℝ × M, ∃ U ∈ 𝓝 q₀,
      ∃ Y : (p : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) p,
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent (⊤ : ℕ∞)
          (fun p ↦ (⟨p, Y p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) U ∧
        ∀ p ∈ U, Y p ∈ T p := by
    intro q₀
    by_cases h : q₀.2 ∈ S
    · obtain ⟨U, hU, Y, hY, hYU⟩ := exists_local_timeLift_Cn (n := ⊤) (by simp) hΨ
        (htrans q₀ h)
      exact ⟨U, hU, Y, hY, fun p hp => hYU p hp⟩
    · refine ⟨Prod.snd ⁻¹' Sᶜ, (hS.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds h,
        autonomizedFlowVF (fun (_ : ℝ) (x : M) => (0 : TangentSpace I x)),
        (contMDiff_autonomizedFlowVF_section _ hzero).contMDiffOn, fun p hp => ⟨rfl, ?_⟩⟩
      exact hfree p hp
  obtain ⟨Y, hYT⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    (I := 𝓘(ℝ, ℝ).prod I) (n := ⊤) (TangentSpace (𝓘(ℝ, ℝ).prod I)) T hTconv hloc
  obtain ⟨K, hK, hSK, hKN⟩ := exists_compact_between hS hN hSN
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤)
    hS.isClosed hSK
  obtain ⟨U₁, hU₁o, hSU₁, hU₁χ⟩ := mem_nhdsSet_iff_exists.1 hχ1
  set V : ℝ → (x : M) → TangentSpace I x := fun t x => χ x • (Y (t, x)).2 with hVdef
  have hYs : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent (⊤ : ℕ∞)
      (fun q ↦ (⟨q, Y q⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) := Y.contMDiff
  have hχP : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (fun q : ℝ × M => χ q.2) :=
    χ.contMDiff.comp contMDiff_snd
  have hZs : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent (⊤ : ℕ∞)
      (fun q ↦ (⟨q, χ q.2 • Y q⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) :=
    hχP.smul_section hYs
  have hV : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent (⊤ : ℕ∞)
      (fun q : ℝ × M => (⟨q.2, V q.1 q.2⟩ : TangentBundle I M)) :=
    contMDiff_snd.comp ((contMDiff_equivTangentBundleProd (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := I)
      (M' := M)).comp hZs)
  refine ⟨V, K, hV, hK, hKN, ?_, ?_⟩
  · intro t x hx
    change χ x • (Y (t, x)).2 = 0
    rw [hχ0 x hx, zero_smul]
  · intro q
    by_cases hq : q.2 ∈ U₁
    · have h1 : χ q.2 = 1 := hU₁χ hq
      have hVY : ((((1 : ℝ), V q.1 q.2) : ℝ × E) : TangentSpace (𝓘(ℝ, ℝ).prod I) q) = Y q := by
        refine Prod.ext (hYT q).1.symm ?_
        change χ q.2 • (Y q).2 = (Y q).2
        rw [h1, one_smul]
      rw [hVY]
      exact (hYT q).2
    · have hqS : q.2 ∉ S := fun h => hq (hSU₁ h)
      have key : mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) Ψ q
          ((1 - χ q.2) • (show TangentSpace (𝓘(ℝ, ℝ).prod I) q from ((1 : ℝ), (0 : E))) +
            χ q.2 • Y q) = 0 := by
        rw [map_add, map_smul, map_smul, hfree q hqS, (hYT q).2, smul_zero, smul_zero,
          add_zero]
      convert key using 1
      congr 1
      refine Prod.ext ?_ ?_
      · change (1 : ℝ) = (1 - χ q.2) * 1 + χ q.2 * (Y q).1
        rw [(hYT q).1]
        ring
      · change χ q.2 • (Y q).2 = (1 - χ q.2) • (0 : E) + χ q.2 • (Y q).2
        rw [smul_zero, zero_add]

end DifferentialGeometry.Analysis

end AllLevelsTimeLift

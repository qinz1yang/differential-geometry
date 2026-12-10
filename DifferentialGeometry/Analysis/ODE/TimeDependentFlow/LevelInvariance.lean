module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Connected.Clopen
public import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.FiniteOrder.CompactSupportFlow
public import DifferentialGeometry.Topology.Manifold.FiniteOrderFlow.SublevelInvariance

public section

set_option autoImplicit false

section

open Set Filter Function
open scoped Topology

namespace DifferentialGeometry.Analysis

private theorem locally_constant_on_Icc_of_derivative_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) {U : Set ℝ} (hU : IsOpen U)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ U → HasFDerivAt f (0 : ℝ →L[ℝ] F) t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (htu : t ∈ U) :
    ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, dist u t < δ → f u = f t := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds htu)
  let J := Icc (0 : ℝ) 1 ∩ Metric.ball t δ
  have hJ : Convex ℝ J := (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).inter (convex_ball t δ)
  have htJ : t ∈ J := ⟨ht, by simpa only [Metric.mem_ball, dist_self] using hδ⟩
  refine ⟨δ, hδ, fun u hu hud => ?_⟩
  have huJ : u ∈ J := ⟨hu, hud⟩
  have hz : ‖f u - f t‖ ≤ 0 := by
    have hle := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun v hv => by exact (hd v hv.1 (hball hv.2)).hasFDerivWithinAt)
      (fun _v _hv => by simp : ∀ v ∈ J, ‖(0 : ℝ →L[ℝ] F)‖ ≤ (0 : ℝ)) hJ htJ huJ
    simpa only [zero_mul] using hle
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))

private theorem forall_Icc_of_closed_of_local
    (Z : Set ℝ) (hZ : IsClosed Z)
    (hlocal : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Z →
      ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, dist u t < δ → u ∈ Z)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hsZ : s ∈ Z) :
    ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Z := by
  let J := ↥(Icc (0 : ℝ) 1)
  let S : Set J := Subtype.val ⁻¹' Z
  let : PreconnectedSpace J :=
    Subtype.preconnectedSpace (isPreconnected_Icc : IsPreconnected (Icc (0 : ℝ) 1))
  have hSc : IsClosed S := hZ.preimage continuous_subtype_val
  have hSo : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨δ, hδ, hδZ⟩ := hlocal t t.2 ht
    have hnb : Subtype.val ⁻¹' Metric.ball (t : ℝ) δ ∈ 𝓝 t :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (t : ℝ) hδ)
    exact mem_of_superset hnb (fun u hu => hδZ u u.2 hu)
  have hSuniv : S = univ := (show IsClopen S from ⟨hSc, hSo⟩).eq_univ ⟨⟨s, hs⟩, hsZ⟩
  intro t ht
  have hmem : (⟨t, ht⟩ : J) ∈ S := by rw [hSuniv]; trivial
  exact hmem

theorem sublevel_level_invariant_on_Icc_of_neighborhood_derivatives
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : ℝ → F) (R : ℝ → ℝ) (hH : Continuous H) (hR : Continuous R)
    (a : F) (c : ℝ) {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (htrace : ∀ t ∈ Icc (0 : ℝ) 1, H t = a → R t ≤ c → t ∈ U)
    (hboundary : ∀ t ∈ Icc (0 : ℝ) 1, H t = a → R t = c → t ∈ V)
    (hDH : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ U → HasFDerivAt H (0 : ℝ →L[ℝ] F) t)
    (hDR : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ V → HasDerivAt R 0 t)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (H s = a ∧ R s ≤ c → ∀ t ∈ Icc (0 : ℝ) 1, H t = a ∧ R t ≤ c) ∧
    (H s = a ∧ R s = c → ∀ t ∈ Icc (0 : ℝ) 1, H t = a ∧ R t = c) := by
  have hRzero : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ V → HasFDerivAt R (0 : ℝ →L[ℝ] ℝ) t := by
    intro t ht hv
    simpa using (hDR t ht hv).hasFDerivAt
  have hlocalBoundary : ∀ t ∈ Icc (0 : ℝ) 1, H t = a → R t = c →
      ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, dist u t < δ → H u = a ∧ R u = c := by
    intro t ht hta htc
    obtain ⟨δH, hδH, hconstH⟩ := locally_constant_on_Icc_of_derivative_zero H hU hDH ht
      (htrace t ht hta (le_of_eq htc))
    obtain ⟨δR, hδR, hconstR⟩ := locally_constant_on_Icc_of_derivative_zero R hV hRzero ht
      (hboundary t ht hta htc)
    refine ⟨min δH δR, lt_min hδH hδR, fun u hu hud => ?_⟩
    exact ⟨(hconstH u hu (hud.trans_le (min_le_left _ _))).trans hta,
      (hconstR u hu (hud.trans_le (min_le_right _ _))).trans htc⟩
  constructor
  · intro hstart
    apply forall_Icc_of_closed_of_local {t | H t = a ∧ R t ≤ c}
      ((isClosed_eq hH continuous_const).inter (isClosed_le hR continuous_const))
      ?_ hs hstart
    intro t ht hmem
    by_cases heq : R t = c
    · obtain ⟨δ, hδ, hδmem⟩ := hlocalBoundary t ht hmem.1 heq
      exact ⟨δ, hδ, fun u hu hud => ⟨(hδmem u hu hud).1, le_of_eq (hδmem u hu hud).2⟩⟩
    · have hlt : R t < c := lt_of_le_of_ne hmem.2 heq
      obtain ⟨δH, hδH, hconstH⟩ := locally_constant_on_Icc_of_derivative_zero H hU hDH ht
        (htrace t ht hmem.1 hmem.2)
      obtain ⟨δR, hδR, hball⟩ := Metric.mem_nhds_iff.mp
        ((isOpen_lt hR continuous_const).mem_nhds hlt)
      refine ⟨min δH δR, lt_min hδH hδR, fun u hu hud => ?_⟩
      exact ⟨(hconstH u hu (hud.trans_le (min_le_left _ _))).trans hmem.1,
        le_of_lt (hball (hud.trans_le (min_le_right _ _)))⟩
  · intro hstart
    exact forall_Icc_of_closed_of_local {t | H t = a ∧ R t = c}
      ((isClosed_eq hH continuous_const).inter (isClosed_eq hR continuous_const))
      (fun t ht hmem => hlocalBoundary t ht hmem.1 hmem.2) hs hstart


section FlowPreserves

open DifferentialGeometry.Analysis.ODE
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
theorem flow_preserves_of_timeLift [CompleteSpace E] [T2Space M]
    [BoundarylessManifold I M]
    (V : ℝ → (x : M) → TangentSpace I x)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun q : ℝ × M => (⟨q.2, V q.1 q.2⟩ : TangentBundle I M)))
    {K : Set M} (hK : IsCompact K) (hsupp : ∀ t x, x ∉ K → V t x = 0)
    {Ψ : ℝ × M → ℝ} (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ Ψ)
    (htr : ∀ q : ℝ × M, mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) Ψ q ((1 : ℝ), V q.1 q.2) = 0)
    (s t : ℝ) (x : M) : Ψ (t, finiteOrderFlow V s t x) = Ψ (s, x) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hW := (contMDiff_autonomizedFlowVF_section V hV).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  set γ : ℝ → M := fun σ => finiteOrderFlow V s σ x with hγdef
  have hγ : ∀ σ, HasMFDerivAt 𝓘(ℝ, ℝ) I γ σ ((1 : ℝ →L[ℝ] ℝ).smulRight (V σ (γ σ))) :=
    fun σ => hasMFDerivAt_finiteOrderFlow V hW hK hsupp s σ x
  have hopen := DifferentialGeometry.Topology.Manifold.FiniteOrderFlow.isOpen_graph_preimage_inter_of_transport V hγ isOpen_univ
    (fun p _ => hΨ.mdifferentiableAt (by simp)) (fun p _ => htr p) {Ψ (s, x)}
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun σ => (hγ σ).continuousAt
  have hclosed : IsClosed ({σ : ℝ | ((σ, γ σ) : ℝ × M) ∈ univ} ∩
      (fun σ : ℝ => Ψ (σ, γ σ)) ⁻¹' {Ψ (s, x)}) :=
    (isClosed_univ.preimage (continuous_id.prodMk hγc)).inter
      (isClosed_singleton.preimage (hΨ.continuous.comp (continuous_id.prodMk hγc)))
  have hs : s ∈ ({σ : ℝ | ((σ, γ σ) : ℝ × M) ∈ univ} ∩
      (fun σ : ℝ => Ψ (σ, γ σ)) ⁻¹' {Ψ (s, x)}) := by
    refine ⟨mem_univ _, ?_⟩
    change Ψ (s, finiteOrderFlow V s s x) = Ψ (s, x)
    rw [finiteOrderFlow_self V hW hK hsupp]
  have huniv := (isClopen_iff.1 ⟨hclosed, hopen⟩).resolve_left
    (Set.nonempty_iff_ne_empty.1 ⟨s, hs⟩)
  have ht : t ∈ ({σ : ℝ | ((σ, γ σ) : ℝ × M) ∈ univ} ∩
      (fun σ : ℝ => Ψ (σ, γ σ)) ⁻¹' {Ψ (s, x)}) := huniv ▸ mem_univ t
  exact ht.2

end FlowPreserves

end DifferentialGeometry.Analysis

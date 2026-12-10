module

public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.TransverseShiftRegularity
public import DifferentialGeometry.Geometry.Geodesic.FiniteMetric.Speed
public import DifferentialGeometry.Topology.VectorBundle.Negation

public section

section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem continuousAt_negFiber (v : TangentBundle I M) :
    ContinuousAt (fun u : TangentBundle I M => (⟨u.proj, -u.snd⟩ : TangentBundle I M)) v := by
  exact DifferentialGeometry.Topology.continuous_neg_fiber.continuousAt

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem continuousOn_neg_field {s : Set ℝ} {γ : ℝ → M} {N : ℝ → E}
    (h : ContinuousOn (fun t => (⟨γ t, N t⟩ : TangentBundle I M)) s) :
    ContinuousOn (fun t => (⟨γ t, -N t⟩ : TangentBundle I M)) s := fun t ht =>
  DifferentialGeometry.Topology.continuous_neg_fiber.comp_continuousOn h t ht

omit [I.Boundaryless] [FiniteDimensional ℝ E] in
theorem exists_not_mem_span_singleton_dim_two (hdim : Module.finrank ℝ E = 2) {U : E}
    (hU : U ≠ 0) : ∃ W : E, LinearIndependent ℝ ![U, W] := by
  by_contra hne
  push Not at hne
  have htop : Submodule.span ℝ {U} = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro W
    have h := hne W
    rw [LinearIndependent.pair_iff' hU] at h
    push Not at h
    obtain ⟨a, ha⟩ := h
    rw [← ha]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self U)
  have h1 := finrank_span_singleton (K := ℝ) hU
  rw [htop, finrank_top, hdim] at h1
  norm_num at h1

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem mem_extChartAt_tangent_target (q : TangentBundle I M) (y v : E)
    (hy : y ∈ (extChartAt I q.proj).target) : (y, v) ∈ (extChartAt I.tangent q).target := by
  simp only [extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.trans_target] at hy ⊢
  simp only [ModelWithCorners.target_eq, ModelWithCorners.toPartialEquiv_coe_symm,
    Set.mem_inter_iff, Set.mem_range, Set.mem_preimage, modelWithCorners_prod_toPartialEquiv,
    modelWithCornersSelf_partialEquiv, PartialEquiv.prod_target, PartialEquiv.refl_target,
    FiberBundle.chartedSpace_chartAt, OpenPartialHomeomorph.trans_toPartialEquiv,
    OpenPartialHomeomorph.prod_toPartialHomeomorph, OpenPartialHomeomorph.refl_partialEquiv,
    PartialEquiv.trans_target, TangentBundle.trivializationAt_target, Set.preimage_inter,
    Set.mem_prod, Set.mem_univ, and_true] at hy ⊢
  exact ⟨hy.1, ⟨hy.2, Set.mem_univ _⟩, (chartAt H q.proj).map_target hy.2⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
theorem gramSchmidt_unit (B : E →L[ℝ] E →L[ℝ] ℝ) (hsymm : ∀ a b, B a b = B b a) {U W : E}
    (hUU : B U U = 1) (hd : 0 < B W W - (B W U) ^ 2) :
    B ((Real.sqrt (B W W - (B W U) ^ 2))⁻¹ • (W - B W U • U)) U = 0 ∧
      B ((Real.sqrt (B W W - (B W U) ^ 2))⁻¹ • (W - B W U • U))
        ((Real.sqrt (B W W - (B W U) ^ 2))⁻¹ • (W - B W U • U)) = 1 := by
  have hUW : B U W = B W U := hsymm U W
  have hsq := Real.sq_sqrt hd.le
  have hsp := Real.sqrt_pos.mpr hd
  constructor
  · simp only [map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul, hUU]
    ring
  · simp only [map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul, hUU, hUW]
    field_simp
    nlinarith [hsq]

variable [T2Space M] {r : ℕ∞}
  (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))

theorem exists_local_unitNormal_dim_two (hr : 1 ≤ r) (hdim : Module.finrank ℝ E = 2)
    (p : TangentBundle I M) (hdom : ∀ t, (p, t) ∈ g.geodesicFlowDomain)
    (hp : g.inner p.proj p.snd p.snd = 1) (t₀ : ℝ) :
    ∃ δ > 0, ∃ N : ℝ → E,
      ContinuousOn (fun t => (⟨(g.geodesicFlow p t).proj, N t⟩ : TangentBundle I M))
        (Ioo (t₀ - δ) (t₀ + δ)) ∧
      ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), g.inner (g.geodesicFlow p t).proj (N t) (N t) = 1 ∧
        g.inner (g.geodesicFlow p t).proj (N t) (g.geodesicFlow p t).snd = 0 := by
  set Fl : ℝ → TangentBundle I M := fun t => g.geodesicFlow p t with hFl
  set q₀ := Fl t₀ with hq₀
  set x₀ := q₀.proj with hx₀
  set ψ := extChartAt I.tangent q₀ with hψ
  have hFlc : ∀ t, ContinuousAt Fl t := by
    intro t
    have hin : ContMDiff 𝓘(ℝ, ℝ) (I.tangent.prod 𝓘(ℝ, ℝ)) ∞ (fun s : ℝ => (p, s)) :=
      contMDiff_const.prodMk contMDiff_id
    exact (((g.contMDiffOn_geodesicFlow hr).contMDiffAt
      ((g.isOpen_geodesicFlowDomain hr).mem_nhds (hdom t))).comp t
      ((hin t).of_le (by exact_mod_cast le_top))).continuousAt
  have hsrc_iff : ∀ u : TangentBundle I M, u ∈ ψ.source ↔ u.proj ∈ (chartAt H x₀).source := by
    intro u
    rw [hψ, extChartAt_source, TangentBundle.mem_chart_source_iff]
  set Y : ℝ → E := fun t => (ψ (Fl t)).1 with hY
  set U : ℝ → E := fun t => (ψ (Fl t)).2 with hU
  have hYeq : ∀ t, Y t = extChartAt I x₀ (g.geodesicFlow p t).proj := fun t =>
    TangentBundle.extChartAt_tangent_apply_fst q₀
  have hUeq : ∀ t, (g.geodesicFlow p t).proj ∈ (chartAt H x₀).source →
      U t = mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (g.geodesicFlow p t).proj
        (g.geodesicFlow p t).snd := by
    intro t ht
    simp only [hU, hψ]
    rw [TangentBundle.extChartAt_tangent_apply_snd q₀ ht,
      TangentBundle.continuousLinearMapAt_trivializationAt ht]
    rfl
  set B : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun t => g.chartInner x₀ (Y t) with hB
  have hspeed : ∀ t, g.inner (g.geodesicFlow p t).proj (g.geodesicFlow p t).snd
      (g.geodesicFlow p t).snd = 1 := fun t => by
    rw [g.inner_geodesicFlow_eq hr p t (hdom t), hp]
  have hread : ∀ t, (g.geodesicFlow p t).proj ∈ (chartAt H x₀).source → ∀ a b : E,
      g.inner (g.geodesicFlow p t).proj a b = B t (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀)
        (g.geodesicFlow p t).proj a) (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀)
        (g.geodesicFlow p t).proj b) := by
    intro t ht a b
    simp only [hB]
    rw [hYeq]
    exact g.inner_eq_chartInner ht a b
  have hBUU : ∀ t, (g.geodesicFlow p t).proj ∈ (chartAt H x₀).source → B t (U t) (U t) = 1 :=
    fun t ht => by
      have h := hread t ht (g.geodesicFlow p t).snd (g.geodesicFlow p t).snd
      rw [hspeed t] at h
      rw [hUeq t ht]; exact h.symm
  have hBsymm : ∀ t (a b : E), B t a b = B t b a := fun t a b => g.chartInner_symm x₀ _ a b
  have hS₀ : (g.geodesicFlow p t₀).proj ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hYt : ∀ t, (g.geodesicFlow p t).proj ∈ (chartAt H x₀).source →
      Y t ∈ (extChartAt I x₀).target := fun t ht => by
    rw [hYeq]
    exact (extChartAt I x₀).map_source (by rwa [extChartAt_source])
  have hU₀ : U t₀ ≠ 0 := by
    intro h0
    have h := hBUU t₀ hS₀
    rw [h0, map_zero] at h
    exact zero_ne_one h
  obtain ⟨W, hW⟩ := exists_not_mem_span_singleton_dim_two hdim hU₀
  have hco₀ : IsCoercive (B t₀) := g.isCoercive_chartInner x₀ (hYt t₀ hS₀)
  have hgram := DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.bilin_gram_pos_of_linearIndependent (hBsymm t₀)
    hco₀ hW
  rw [hBUU t₀ hS₀, one_mul, hBsymm t₀ (U t₀) W] at hgram
  have hψFl : ∀ t, (g.geodesicFlow p t).proj ∈ (chartAt H x₀).source →
      ContinuousAt (fun s => ψ (Fl s)) t := fun t ht =>
    (continuousAt_extChartAt' (by
      rw [extChartAt_source, TangentBundle.mem_chart_source_iff]; exact ht)).comp (hFlc t)
  have hBc : ∀ t, (g.geodesicFlow p t).proj ∈ (chartAt H x₀).source → ContinuousAt B t :=
    fun t ht => ((g.contDiffOn_chartInner x₀).continuousOn.continuousAt
      ((isOpen_extChartAt_target x₀).mem_nhds (hYt t ht))).comp (hψFl t ht).fst
  set d : ℝ → ℝ := fun t => B t W W - (B t W (U t)) ^ 2 with hd
  have hdc : ∀ t, (g.geodesicFlow p t).proj ∈ (chartAt H x₀).source → ContinuousAt d t :=
    fun t ht => (((hBc t ht).clm_apply continuousAt_const).clm_apply continuousAt_const).sub
      ((((hBc t ht).clm_apply continuousAt_const).clm_apply (hψFl t ht).snd).pow 2)
  have hγc : Continuous fun t => (g.geodesicFlow p t).proj :=
    (FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).comp
      (continuous_iff_continuousAt.mpr hFlc)
  have hev : ∀ᶠ t in 𝓝 t₀, (g.geodesicFlow p t).proj ∈ (chartAt H x₀).source ∧ 0 < d t :=
    (show ∀ᶠ t in 𝓝 t₀, (g.geodesicFlow p t).proj ∈ (chartAt H x₀).source from
      hγc.continuousAt.preimage_mem_nhds ((chartAt H x₀).open_source.mem_nhds hS₀)).and
      (continuousAt_const.eventually_lt (hdc t₀ hS₀) hgram)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have hIoo : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), (g.geodesicFlow p t).proj ∈ (chartAt H x₀).source ∧
      0 < d t := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  set Nc : ℝ → E := fun t => (Real.sqrt (d t))⁻¹ • (W - B t W (U t) • U t) with hNc
  set VN : ℝ → TangentBundle I M := fun t => ψ.symm (Y t, Nc t) with hVN
  have hfacts : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
      (⟨(g.geodesicFlow p t).proj, (VN t).snd⟩ : TangentBundle I M) = VN t ∧
      mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (g.geodesicFlow p t).proj (VN t).snd = Nc t ∧
      (Y t, Nc t) ∈ ψ.target := by
    intro t ht
    obtain ⟨hts, -⟩ := hIoo t ht
    have htarget : (Y t, Nc t) ∈ ψ.target := mem_extChartAt_tangent_target q₀ _ _ (hYt t hts)
    have hVNsrc : VN t ∈ ψ.source := ψ.map_target htarget
    have hψVN : ψ (VN t) = (Y t, Nc t) := ψ.right_inv htarget
    have hVNsrc' : (VN t).proj ∈ (chartAt H x₀).source := (hsrc_iff _).mp hVNsrc
    have hproj : (VN t).proj = (g.geodesicFlow p t).proj := by
      have h1 : extChartAt I x₀ (VN t).proj = Y t := by
        rw [← TangentBundle.extChartAt_tangent_apply_fst q₀, hψVN]
      rw [hYeq] at h1
      exact (extChartAt I x₀).injOn (by rwa [extChartAt_source])
        (by rwa [extChartAt_source]) h1
    have hDc : ∀ (x x' : M) (u u' : E), x = x' → u = u' →
        mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x u = mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x' u' := by
      rintro x x' u u' rfl rfl
      rfl
    have hsnd : mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (VN t).proj (VN t).snd = Nc t := by
      have h2 := TangentBundle.extChartAt_tangent_apply_snd q₀ (p := VN t) hVNsrc'
      rw [TangentBundle.continuousLinearMapAt_trivializationAt hVNsrc', hψVN] at h2
      exact h2.symm
    refine ⟨Bundle.TotalSpace.ext hproj.symm HEq.rfl, ?_, htarget⟩
    exact (hDc _ _ _ _ hproj.symm rfl).trans hsnd
  refine ⟨δ, hδ, fun t => (VN t).snd, ?_, ?_⟩
  · intro t ht
    obtain ⟨hts, hdt⟩ := hIoo t ht
    obtain ⟨heq, -, htarget⟩ := hfacts t ht
    have hNcc : ContinuousAt Nc t :=
      (((hdc t hts).sqrt).inv₀ (Real.sqrt_pos.mpr hdt).ne').smul
        (continuousAt_const.sub ((((hBc t hts).clm_apply continuousAt_const).clm_apply
          (hψFl t hts).snd).smul (hψFl t hts).snd))
    have hVNc : ContinuousAt VN t :=
      ContinuousAt.comp (f := fun t => (Y t, Nc t)) (continuousAt_extChartAt_symm'' htarget)
        ((hψFl t hts).fst.prodMk hNcc)
    refine hVNc.continuousWithinAt.congr (fun s hs => (hfacts s hs).1) heq
  · intro t ht
    obtain ⟨hts, hdt⟩ := hIoo t ht
    obtain ⟨-, hD, -⟩ := hfacts t ht
    have hgs := gramSchmidt_unit (B t) (hBsymm t) (hBUU t hts) hdt
    have h1 := hread t hts (VN t).snd (VN t).snd
    have h2 := hread t hts (VN t).snd (g.geodesicFlow p t).snd
    rw [hD] at h1 h2
    rw [← hUeq t hts] at h2
    exact ⟨h1.trans hgs.2, h2.trans hgs.1⟩

end DifferentialGeometry.Geometry.Comparison.FiniteSoul
end
end

set_option autoImplicit false

noncomputable section

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] in
private theorem signed_unit_facts (B : E →L[ℝ] E →L[ℝ] ℝ) {c : ℝ} (hc : c * c = 1) {v u : E}
    (hvv : B v v = 1) (hvu : B v u = 0) : B (c • v) (c • v) = 1 ∧ B (c • v) u = 0 := by
  constructor
  · simp only [map_smul, smul_apply, smul_eq_mul, hvv]
    linarith
  · simp only [map_smul, smul_apply, smul_eq_mul, hvu, mul_zero]

private theorem coeff_sq_of_orthonormal_dim_two (hdim : Module.finrank ℝ E = 2)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hsymm : ∀ a b, B a b = B b a) {U N X : E}
    (hU : B U U = 1) (hN : B N N = 1) (hNU : B N U = 0) (hXU : B X U = 0) (hXX : B X X = 1) :
    X = B X N • N ∧ B X N * B X N = 1 := by
  have hrep := eq_smul_of_orthonormal_dim_two hdim hsymm hU hN hNU hXU
  refine ⟨hrep, ?_⟩
  have h := hXX
  rw [hrep] at h
  simp only [map_smul, smul_apply, smul_eq_mul, hN, mul_one] at h
  linarith

variable {r : ℕ∞}
  (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))

theorem exists_signed_unitNormal (hr : 1 ≤ r) (hdim : Module.finrank ℝ E = 2)
    (p : TangentBundle I M) (hdom : ∀ t, (p, t) ∈ g.geodesicFlowDomain)
    (hp : g.inner p.proj p.snd p.snd = 1) {S : Set ℝ} {N : ℝ → E}
    (hNc : ContinuousOn (fun t => (⟨(g.geodesicFlow p t).proj, N t⟩ : TangentBundle I M)) S)
    (hN : ∀ t ∈ S, g.inner (g.geodesicFlow p t).proj (N t) (N t) = 1 ∧
      g.inner (g.geodesicFlow p t).proj (N t) (g.geodesicFlow p t).snd = 0)
    {T : ℝ} (hT : T ∈ S) {w : E} (hw : g.inner (g.geodesicFlow p T).proj w w = 1)
    (hwp : g.inner (g.geodesicFlow p T).proj w (g.geodesicFlow p T).snd = 0) :
    ∃ Ñ : ℝ → E,
      ContinuousOn (fun t => (⟨(g.geodesicFlow p t).proj, Ñ t⟩ : TangentBundle I M)) S ∧
      (∀ t ∈ S, g.inner (g.geodesicFlow p t).proj (Ñ t) (Ñ t) = 1 ∧
        g.inner (g.geodesicFlow p t).proj (Ñ t) (g.geodesicFlow p t).snd = 0) ∧ Ñ T = w := by
  have hspeed : g.inner (g.geodesicFlow p T).proj (g.geodesicFlow p T).snd
      (g.geodesicFlow p T).snd = 1 := by
    rw [g.inner_geodesicFlow_eq hr p T (hdom T), hp]
  obtain ⟨hrep, hc2⟩ := coeff_sq_of_orthonormal_dim_two (E := E) hdim
    (g.inner (g.geodesicFlow p T).proj) (fun a b => g.symm _ a b) hspeed (hN T hT).1
    (hN T hT).2 hwp hw
  generalize g.inner (g.geodesicFlow p T).proj w (N T) = c at hrep hc2
  refine ⟨fun t => c • N t, ?_, ?_, hrep.symm⟩
  · rcases mul_self_eq_one_iff.mp hc2 with h1 | h1
    · simp only [h1, one_smul]
      exact hNc
    · simp only [h1, neg_one_smul]
      exact continuousOn_neg_field hNc
  · intro t ht
    exact signed_unit_facts (E := E) (g.inner (g.geodesicFlow p t).proj) hc2 (hN t ht).1
      (hN t ht).2

omit [I.Boundaryless] [T2Space M] in
theorem unitNormal_extend (p : TangentBundle I M) {ξ Ñ : ℝ → E} {a T' T'' : ℝ} {S : Set ℝ}
    (haT : a ≤ T') (hTT : T' ≤ T'') (hsub : Icc T' T'' ⊆ S)
    (hξc : ContinuousOn (fun t => (⟨(g.geodesicFlow p t).proj, ξ t⟩ : TangentBundle I M))
      (Icc a T'))
    (hξ : ∀ t ∈ Icc a T', g.inner (g.geodesicFlow p t).proj (ξ t) (ξ t) = 1 ∧
      g.inner (g.geodesicFlow p t).proj (ξ t) (g.geodesicFlow p t).snd = 0)
    (hÑc : ContinuousOn (fun t => (⟨(g.geodesicFlow p t).proj, Ñ t⟩ : TangentBundle I M)) S)
    (hÑ : ∀ t ∈ S, g.inner (g.geodesicFlow p t).proj (Ñ t) (Ñ t) = 1 ∧
      g.inner (g.geodesicFlow p t).proj (Ñ t) (g.geodesicFlow p t).snd = 0)
    (hmatch : ξ T' = Ñ T') :
    ContinuousOn (fun t => (⟨(g.geodesicFlow p t).proj,
        (if t ≤ T' then ξ t else Ñ t)⟩ : TangentBundle I M)) (Icc a T'') ∧
      (∀ t ∈ Icc a T'', g.inner (g.geodesicFlow p t).proj (if t ≤ T' then ξ t else Ñ t)
          (if t ≤ T' then ξ t else Ñ t) = 1 ∧
        g.inner (g.geodesicFlow p t).proj (if t ≤ T' then ξ t else Ñ t)
          (g.geodesicFlow p t).snd = 0) ∧
      (if a ≤ T' then ξ a else Ñ a) = ξ a := by
  refine ⟨?_, ?_, by simp [haT]⟩
  · have h1 : ContinuousOn (fun t => (⟨(g.geodesicFlow p t).proj,
        (if t ≤ T' then ξ t else Ñ t)⟩ : TangentBundle I M)) (Icc a T') :=
      hξc.congr fun t ht => by simp [ht.2]
    have h2 : ContinuousOn (fun t => (⟨(g.geodesicFlow p t).proj,
        (if t ≤ T' then ξ t else Ñ t)⟩ : TangentBundle I M)) (Icc T' T'') := by
      refine (hÑc.mono hsub).congr fun t ht => ?_
      by_cases htT : t ≤ T'
      · have : t = T' := le_antisymm htT ht.1
        subst this
        simp [hmatch]
      · simp [htT]
    refine (h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc).mono fun t ht => ?_
    by_cases htT : t ≤ T'
    · exact Or.inl ⟨ht.1, htT⟩
    · exact Or.inr ⟨le_of_lt (not_le.mp htT), ht.2⟩
  · intro t ht
    by_cases htT : t ≤ T'
    · simp only [htT, ↓reduceIte]
      exact hξ t ⟨ht.1, htT⟩
    · simp only [htT, ↓reduceIte]
      exact hÑ t (hsub ⟨le_of_lt (not_le.mp htT), ht.2⟩)

theorem exists_unitNormal_Icc (hr : 1 ≤ r) (hdim : Module.finrank ℝ E = 2)
    (p : TangentBundle I M) (hdom : ∀ t, (p, t) ∈ g.geodesicFlowDomain)
    (hp : g.inner p.proj p.snd p.snd = 1) {a b : ℝ} (hab : a ≤ b) {w₀ : E}
    (hw₀ : g.inner (g.geodesicFlow p a).proj w₀ w₀ = 1)
    (hw₀p : g.inner (g.geodesicFlow p a).proj w₀ (g.geodesicFlow p a).snd = 0) :
    ∃ ξ : ℝ → E,
      ContinuousOn (fun t => (⟨(g.geodesicFlow p t).proj, ξ t⟩ : TangentBundle I M)) (Icc a b) ∧
      (∀ t ∈ Icc a b, g.inner (g.geodesicFlow p t).proj (ξ t) (ξ t) = 1 ∧
        g.inner (g.geodesicFlow p t).proj (ξ t) (g.geodesicFlow p t).snd = 0) ∧ ξ a = w₀ := by
  set A : Set ℝ := {T | T ∈ Icc a b ∧ ∃ ξ : ℝ → E,
    ContinuousOn (fun t => (⟨(g.geodesicFlow p t).proj, ξ t⟩ : TangentBundle I M)) (Icc a T) ∧
    (∀ t ∈ Icc a T, g.inner (g.geodesicFlow p t).proj (ξ t) (ξ t) = 1 ∧
      g.inner (g.geodesicFlow p t).proj (ξ t) (g.geodesicFlow p t).snd = 0) ∧ ξ a = w₀}
    with hA
  have haA : a ∈ A := by
    refine ⟨⟨le_rfl, hab⟩, fun _ => w₀, ?_, ?_, rfl⟩
    · rw [Icc_self]; exact continuousOn_singleton _ _
    · intro t ht
      rw [Icc_self, mem_singleton_iff] at ht
      subst ht
      exact ⟨hw₀, hw₀p⟩
  have hAbdd : BddAbove A := ⟨b, fun T hT => hT.1.2⟩
  set s := sSup A with hs
  have has : a ≤ s := le_csSup hAbdd haA
  have hsb : s ≤ b := csSup_le ⟨a, haA⟩ fun T hT => hT.1.2
  obtain ⟨δ, hδ, N, hNc, hN⟩ := exists_local_unitNormal_dim_two g hr hdim p hdom hp s
  obtain ⟨T', hT'A, hT'⟩ := exists_lt_of_lt_csSup ⟨a, haA⟩ (show s - δ < s by linarith)
  have hT's : T' ≤ s := le_csSup hAbdd hT'A
  obtain ⟨⟨haT', -⟩, ξ', hξ'c, hξ', hξ'a⟩ := hT'A
  have hT'S : T' ∈ Ioo (s - δ) (s + δ) := ⟨hT', by linarith⟩
  obtain ⟨Ñ, hÑc, hÑ, hÑT⟩ := exists_signed_unitNormal g hr hdim p hdom hp hNc hN hT'S
    (hξ' T' ⟨haT', le_rfl⟩).1 (hξ' T' ⟨haT', le_rfl⟩).2
  set T'' := min b (s + δ / 2) with hT''
  have hT'T'' : T' ≤ T'' := le_min (hT's.trans hsb) (by linarith)
  have hsub : Icc T' T'' ⊆ Ioo (s - δ) (s + δ) := fun t ht =>
    ⟨lt_of_lt_of_le hT' ht.1, lt_of_le_of_lt (ht.2.trans (min_le_right _ _)) (by linarith)⟩
  obtain ⟨hc, hu, h0⟩ := unitNormal_extend g p haT' hT'T'' hsub hξ'c hξ' hÑc hÑ hÑT.symm
  have hT''A : T'' ∈ A := ⟨⟨haT'.trans hT'T'', min_le_left _ _⟩, _, hc, hu, h0.trans hξ'a⟩
  have hT''b : T'' = b := by
    by_contra hne
    have h1 : T'' = s + δ / 2 := by
      rcases min_choice b (s + δ / 2) with h | h
      · exact absurd h hne
      · exact h
    have h2 : T'' ≤ s := le_csSup hAbdd hT''A
    linarith
  rw [hT''b] at hT''A
  exact hT''A.2

theorem exists_unitNormal_dim_two (hr : 1 ≤ r) (hdim : Module.finrank ℝ E = 2)
    (p : TangentBundle I M) (hdom : ∀ t, (p, t) ∈ g.geodesicFlowDomain)
    (hp : g.inner p.proj p.snd p.snd = 1) {w : E} (hw : g.inner p.proj w w = 1)
    (hwp : g.inner p.proj w p.snd = 0) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    ∃ ξ : ℝ → E,
      ContinuousOn (fun t => (⟨(g.geodesicFlow p t).proj, ξ t⟩ : TangentBundle I M)) (Icc a b) ∧
      (∀ t ∈ Icc a b, g.inner (g.geodesicFlow p t).proj (ξ t) (ξ t) = 1 ∧
        g.inner (g.geodesicFlow p t).proj (ξ t) (g.geodesicFlow p t).snd = 0) ∧ ξ 0 = w := by
  obtain ⟨δ, hδ, N, hNc, hN⟩ := exists_local_unitNormal_dim_two g hr hdim p hdom hp a
  have haS : a ∈ Ioo (a - δ) (a + δ) := ⟨by linarith, by linarith⟩
  obtain ⟨ξ', hξ'c, hξ', -⟩ := exists_unitNormal_Icc g hr hdim p hdom hp (ha.trans hb)
    (hN a haS).1 (hN a haS).2
  have h0 : (0 : ℝ) ∈ Icc a b := ⟨ha, hb⟩
  have hw' : g.inner (g.geodesicFlow p 0).proj w w = 1 := by rw [g.geodesicFlow_zero hr]; exact hw
  have hwp' : g.inner (g.geodesicFlow p 0).proj w (g.geodesicFlow p 0).snd = 0 := by
    rw [g.geodesicFlow_zero hr]; exact hwp
  obtain ⟨ξ, hξc, hξ, hξ0⟩ := exists_signed_unitNormal g hr hdim p hdom hp
    (S := Icc a b) hξ'c hξ' h0 hw' hwp'
  exact ⟨ξ, hξc, hξ, hξ0⟩

end DifferentialGeometry.Geometry.Comparison.FiniteSoul

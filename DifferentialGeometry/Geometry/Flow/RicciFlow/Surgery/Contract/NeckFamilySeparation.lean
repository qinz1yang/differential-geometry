module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.FullNeckHornCapture
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.HornScalarLevel

public section

set_option autoImplicit false
noncomputable section
open Set TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Contract.TerminalCorePresentation
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ)

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_scale_threshold_neck_family_in_horns
    (hε : ε ≤ 1 / 8646) {δ : ℝ} (hεδ : ε ≤ δ) (hδ1 : δ < 1)
    (hfit : δ⁻¹ + 1 < ε⁻¹) (r : ∀ c, P.hornIndex c → ℝ) :
    ∃ Q₀ : ℝ, 0 < Q₀ ∧ ∀ Q : ℝ, Q₀ < Q → ∀ y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2,
      ∃ (t δ₀ : ∀ c, P.hornIndex c → ℝ) (k : ∀ c, P.hornIndex c → ℕ)
        (N : ∀ c e, DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck D.terminal.metric (δ₀ c e) (k c e))
        (hδ : ∀ c e, δ₀ c e ≤ δ),
        ∀ c e, 0 < t c e ∧ (N c e).center = P.horn c e (y, t c e) ∧
          (N c e).scale = Q ∧ δ₀ c e ≤ ε ∧ ⌊ε⁻¹⌋₊ + 1 ≤ k c e ∧
          (∀ q : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ,
            Q / 2 ≤ metricScalarAt D.terminal.metric (((N c e).monoDelta (hδ c e) hδ1).chart q)) ∧
          ∃ Θ : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ → positiveHornDomain,
            IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ Θ ∧
            (∀ q : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ,
              P.horn c e (Θ q).val = ((N c e).monoDelta (hδ c e) hδ1).chart q) ∧
            (∀ q : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ, r c e < (Θ q).val.2) ∧
            ∃ K : Set D.slab.terminalRegularOpen, IsCompact K ∧
              range ((N c e).monoDelta (hδ c e) hδ1).chart ⊆ K ∧
              K ⊆ P.horn c e '' (univ ×ˢ Ioi (r c e)) := by
  classical
  have hc (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) :
      c ∈ P.component := by
    by_contra hn
    exact (P.hornIndex_empty c hn).false e
  choose C _ hC using fun c e =>
    P.exists_scale_threshold_full_neck_in_horn c (hc c e) e (r c e)
  let J := Σ c : P.component, P.hornIndex c.val
  let : Finite P.component := P.component_finite.to_subtype
  let (c : P.component) : Finite (P.hornIndex c.val) := P.hornIndex_finite c.val
  have : Finite J := inferInstance
  obtain ⟨B, hB⟩ := (finite_range (fun j : J => C j.1.val j.2)).bddAbove
  let Q₀ := max (max B (Λ * (P.coreRadius ^ 2)⁻¹)) 0 + 1
  refine ⟨Q₀, by dsimp only [Q₀]; positivity, ?_⟩
  intro Q hQ y
  have hQbase : Λ * (P.coreRadius ^ 2)⁻¹ < Q := by
    have h₁ := le_max_right B (Λ * (P.coreRadius ^ 2)⁻¹)
    have h₂ := le_max_left (max B (Λ * (P.coreRadius ^ 2)⁻¹)) 0
    dsimp only [Q₀] at hQ
    linarith
  obtain ⟨t, δ₀, k, N, hN⟩ := P.exists_neck_family_scale_eq_and_scalar_lower y hQbase hε
  let hδ : ∀ c e, δ₀ c e ≤ δ := fun c e => (hN c e).2.2.2.1.trans hεδ
  refine ⟨t, δ₀, k, N, hδ, ?_⟩
  intro c e
  obtain ⟨ht, hcenter, hscale, hδε, hk, hscalar⟩ := hN c e
  have hε1 : 1 ≤ ε⁻¹ := ((one_lt_inv₀ P.epsilon_pos).mpr (by linarith : ε < 1)).le
  have hfloor : 1 ≤ ⌊ε⁻¹⌋₊ := Nat.le_floor (by exact_mod_cast hε1)
  have hk2 : 2 ≤ k c e := by omega
  have hfit₀ : δ⁻¹ + 1 < (δ₀ c e)⁻¹ :=
    hfit.trans_le (inv_anti₀ (N c e).delta_pos hδε)
  have hCQ : C c e < (N c e).scale := by
    have hCB := hB (mem_range_self (⟨⟨c, hc c e⟩, e⟩ : J))
    have h₁ := le_max_left B (Λ * (P.coreRadius ^ 2)⁻¹)
    have h₂ := le_max_left (max B (Λ * (P.coreRadius ^ 2)⁻¹)) 0
    rw [hscale]
    dsimp only [Q₀] at hQ
    change C c e ≤ B at hCB
    linarith
  have hcenter' : (N c e).center ∈ hornHalfRange P c e := by
    rw [hcenter]
    exact ⟨⟨(y, t c e), ht.le⟩, rfl⟩
  refine ⟨ht, hcenter, hscale, hδε, hk, ?_,
    hC c e (N c e) hk2 (hδε.trans hε) hcenter' hCQ (hδ c e) hδ1 hfit₀⟩
  intro q
  apply hscalar (Opens.inclusion (DifferentialGeometry.Geometry.Neck.neckBuffer_le_of_le (N c e).delta_pos (hδ c e)) q)
  exact ⟨by change -(δ₀ c e)⁻¹ ≤ q.val.2; linarith [q.property.1],
    by change q.val.2 ≤ (δ₀ c e)⁻¹; linarith [q.property.2]⟩

private theorem closure_chart_subset_horn
    {δ : ℝ} {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck D.terminal.metric δ k)
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
    {r : ℝ} (hr : 0 ≤ r) (K : Set D.slab.terminalRegularOpen)
    (hK : IsCompact K) (hchart : range N.chart ⊆ K)
    (hKhorn : K ⊆ P.horn c e '' (univ ×ˢ Ioi r)) :
    IsCompact (closure (range N.chart)) ∧
      closure (range N.chart) ⊆ hornHalfRange P c e := by
  have hcl : closure (range N.chart) ⊆ K := closure_minimal hchart hK.isClosed
  refine ⟨hK.of_isClosed_subset isClosed_closure hcl,?_⟩
  intro x hx
  obtain ⟨q,hq,rfl⟩ := hKhorn (hcl hx)
  exact ⟨⟨q,hr.trans hq.2.le⟩,rfl⟩

private theorem scalar_lower_on_closure_chart
    {δ : ℝ} {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck D.terminal.metric δ k) (B : ℝ)
    (hlower : ∀ q, B ≤ metricScalarAt D.terminal.metric (N.chart q)) :
    ∀ x ∈ closure (range N.chart), B ≤ metricScalarAt D.terminal.metric x := by
  intro x hx
  refine closure_minimal (t := {x | B ≤ metricScalarAt D.terminal.metric x}) ?_ ?_ hx
  · rintro x ⟨q,rfl⟩
    exact hlower q
  · exact isClosed_le continuous_const (metricScalar_smooth D.terminal.metric).continuous

theorem exists_scale_threshold_disjoint_neck_family_in_horns
    (hε : ε ≤ 1 / 8646) {δ : ℝ} (hεδ : ε ≤ δ) (hδ1 : δ < 1)
    (hfit : δ⁻¹ + 1 < ε⁻¹) (r : ∀ c, P.hornIndex c → ℝ) (L : ℝ) :
    ∃ Q₀ : ℝ, 0 < Q₀ ∧ ∀ Q : ℝ, Q₀ < Q → ∀ y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2,
      ∃ (t δ₀ : ∀ c, P.hornIndex c → ℝ) (k : ∀ c, P.hornIndex c → ℕ)
        (N : ∀ c e, DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck D.terminal.metric (δ₀ c e) (k c e))
        (hδ : ∀ c e, δ₀ c e ≤ δ),
        (∀ c e, 0 < t c e ∧ (N c e).center = P.horn c e (y, t c e) ∧
          (N c e).scale = Q ∧ δ₀ c e ≤ ε ∧ ⌊ε⁻¹⌋₊ + 1 ≤ k c e ∧
          IsCompact (closure (range ((N c e).monoDelta (hδ c e) hδ1).chart)) ∧
          (∀ x ∈ closure (range ((N c e).monoDelta (hδ c e) hδ1).chart),
            Q / 2 ≤ metricScalarAt D.terminal.metric x) ∧
          Disjoint (closure (range ((N c e).monoDelta (hδ c e) hδ1).chart))
            {x | metricScalarAt D.terminal.metric x ≤ L} ∧
          ∃ Θ : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ → positiveHornDomain,
            IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ Θ ∧
            (∀ q : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ,
              P.horn c e (Θ q).val = ((N c e).monoDelta (hδ c e) hδ1).chart q) ∧
            (∀ q : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ, r c e < (Θ q).val.2) ∧
            closure (range ((N c e).monoDelta (hδ c e) hδ1).chart) ⊆
              P.horn c e '' (univ ×ˢ Ioi (r c e))) ∧
        Pairwise (fun ce ce' : (c : ConnectedComponents D.slab.terminalRegularOpen) × P.hornIndex c =>
          Disjoint (closure (range ((N ce.1 ce.2).monoDelta (hδ ce.1 ce.2) hδ1).chart))
            (closure (range ((N ce'.1 ce'.2).monoDelta (hδ ce'.1 ce'.2) hδ1).chart))) ∧
        ∀ x : D.slab.terminalRegularOpen, metricScalarAt D.terminal.metric x ≤ L →
          x.val ∈ interior ((⋃ c, ⋃ e : P.hornIndex c,
            range (fun q : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ => (((N c e).monoDelta (hδ c e) hδ1).chart q).val))ᶜ) := by
  obtain ⟨C,hC,hfamily⟩ := P.exists_scale_threshold_neck_family_in_horns hε hεδ hδ1 hfit
    (fun c e => max (r c e) 0)
  refine ⟨max C (2 * L),lt_of_lt_of_le hC (le_max_left _ _),?_⟩
  intro Q hQ y
  have hCQ : C < Q := (le_max_left _ _).trans_lt hQ
  have hLQ : L < Q / 2 := by linarith [lt_of_le_of_lt (le_max_right C (2*L)) hQ]
  obtain ⟨t,δ₀,k,N,hδ,hN⟩ := hfamily Q hCQ y
  have hclosure (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) :
      IsCompact (closure (range ((N c e).monoDelta (hδ c e) hδ1).chart)) ∧
        closure (range ((N c e).monoDelta (hδ c e) hδ1).chart) ⊆ hornHalfRange P c e := by
    obtain ⟨_,_,_,_,_,_,Θ,hΘ,hmap,hdepth,K,hK,hNK,hKhorn⟩ := hN c e
    exact P.closure_chart_subset_horn _ c e (le_max_right _ _) K hK hNK hKhorn
  refine ⟨t,δ₀,k,N,hδ,?_,?_,?_⟩
  · intro c e
    obtain ⟨ht,hcenter,hscale,hδ₀,hk,hscalar,Θ,hΘ,hmap,hdepth,K,hK,hNK,hKhorn⟩ := hN c e
    have hscalarcl := scalar_lower_on_closure_chart ((N c e).monoDelta (hδ c e) hδ1) (Q/2) hscalar
    refine ⟨ht,hcenter,hscale,hδ₀,hk,(hclosure c e).1,hscalarcl,?_,Θ,hΘ,hmap,?_,?_⟩
    · rw [disjoint_left]
      intro x hx hxL
      exact (not_lt_of_ge (le_trans (hscalarcl x hx) hxL)) hLQ
    · intro q
      exact (le_max_left _ _).trans_lt (hdepth q)
    · intro x hx
      obtain ⟨q,hq,rfl⟩ := hKhorn (closure_minimal hNK hK.isClosed hx)
      exact ⟨q,⟨hq.1,(le_max_left (r c e) 0).trans_lt (show max (r c e) 0 < q.2 from hq.2)⟩,rfl⟩
  · intro ce ce' hne
    exact (P.hornHalfRange_pairwise_disjoint hne).mono
      (hclosure ce.1 ce.2).2 (hclosure ce'.1 ce'.2).2
  · intro x hx
    let U : Set D.slab.terminalRegularOpen :=
      {z | metricScalarAt D.terminal.metric z < Q / 2}
    have hUopen : IsOpen U := isOpen_lt (metricScalar_smooth D.terminal.metric).continuous continuous_const
    have hxU : x ∈ U := hx.trans_lt hLQ
    have hVopen : IsOpen ((Subtype.val : D.slab.terminalRegularOpen → D.stage.Carrier) '' U) :=
      D.slab.terminalRegularOpen.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hUopen
    apply hVopen.subset_interior_iff.mpr ?_ (mem_image_of_mem Subtype.val hxU)
    rintro z ⟨w,hw,rfl⟩ hz
    obtain ⟨c,hc⟩ := mem_iUnion.mp hz
    obtain ⟨e,q,hq⟩ := mem_iUnion.mp hc
    have heq : ((N c e).monoDelta (hδ c e) hδ1).chart q = w := Subtype.ext hq
    have hlow := (hN c e).2.2.2.2.2.1 q
    rw [heq] at hlow
    exact (not_lt_of_ge hlow) hw

end DifferentialGeometry.RicciFlow.Surgery.Contract.TerminalCorePresentation

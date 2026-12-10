module

public import DifferentialGeometry.Geometry.Comparison.FiniteMetric.FirstVariation
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.BoundedFlow
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.HittingTime
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.OutwardPatch

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem infDist_add_mul_le_flow [CompleteSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {S : Set M} (hS : IsClosed S) (hSne : S.Nonempty) {Φ : ℝ → M → M}
    (hΦc : Continuous (fun p : ℝ × M => Φ p.1 p.2)) (hΦ0 : ∀ x, Φ 0 x = x)
    (V : (x : M) → TangentSpace I x)
    (hder : ∀ t x, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => Φ s x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V (Φ t x))))
    {U : Set M} (hUS : ∀ x ∈ U, x ∉ S) {κ : ℝ}
    (hout : ∀ x ∈ U, ∀ u ∈ g.finiteMinimizingDirectionsTo S x, g.inner x (V x) u ≤ -κ) :
    ∀ x t, 0 ≤ t → (∀ s ∈ Icc 0 t, Φ s x ∈ U) → infDist x S + κ * t ≤ infDist (Φ t x) S := by
  intro x t ht hU
  have h := g.le_infDist_sub_of_forall_finite hr hnorm hS hSne (γ := fun s => Φ s x)
    (X := fun s => V (Φ s x)) (a := 0) (b := t) ht
    (hΦc.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun s _ => hder s x) (fun s hs => hUS _ (hU s ⟨hs.1, hs.2.le⟩))
    (fun s hs u hu => by
      have h1 := hout _ (hU s ⟨hs.1, hs.2.le⟩) u hu
      rw [g.symm]
      linarith)
  rw [hΦ0, sub_zero] at h
  linarith

theorem exists_flow_infDist_band_product [CompleteSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {S : Set M} (hS : IsClosed S) (hSne : S.Nonempty) {n : ℕ∞} (hn : 1 ≤ n)
    (V : (x : M) → TangentSpace I x)
    (hV : ContMDiff I I.tangent n (fun x => (⟨x, V x⟩ : TangentBundle I M)))
    {B : ℝ} (hB : ∀ x, g.inner x (V x) (V x) ≤ B ^ 2) {U : Set M} (hU : IsOpen U)
    {a b c κ : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hc : c ∈ Icc a b)
    (hbandU : (fun x => infDist x S) ⁻¹' Icc a b ⊆ U)
    (hout : ∀ x ∈ U, ∀ u ∈ g.finiteMinimizingDirectionsTo S x, g.inner x (V x) u ≤ -κ) :
    ∃ Φ : ℝ → M → M,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I n (fun q : ℝ × M => Φ q.1 q.2) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
      (∀ t x, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => Φ s x) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (V (Φ t x)))) ∧
      ContinuousOn (fun p : M × ℝ => Topology.Flow.FlowBand.hittingTime Φ (fun x => infDist x S) p.1 p.2)
        (((fun x => infDist x S) ⁻¹' Icc a b) ×ˢ Icc a b) ∧
      (∀ x, infDist x S ∈ Icc a b → ∀ s ∈ Icc a b,
        infDist (Φ (Topology.Flow.FlowBand.hittingTime Φ (fun x => infDist x S) x s) x) S = s ∧
          (∀ u ∈ uIcc 0 (Topology.Flow.FlowBand.hittingTime Φ (fun x => infDist x S) x s),
            infDist (Φ u x) S ∈ uIcc (infDist x S) s) ∧
          κ * |Topology.Flow.FlowBand.hittingTime Φ (fun x => infDist x S) x s| ≤ |s - infDist x S|) ∧
      ∃ e : ({x : M // infDist x S = c} × Icc a b) ≃ₜ {x : M // infDist x S ∈ Icc a b},
        (∀ p, (e p : M) = Φ (Topology.Flow.FlowBand.hittingTime Φ (fun x => infDist x S) p.1 p.2) p.1) ∧
        (∀ y, ((e.symm y).1 : M) = Φ (Topology.Flow.FlowBand.hittingTime Φ (fun x => infDist x S) y c) y) ∧
        (∀ y, ((e.symm y).2 : ℝ) = infDist (y : M) S) ∧
        (∀ p, infDist (e p : M) S = p.2) ∧
        ∀ x : {x : M // infDist x S = c}, (e (x, ⟨c, hc⟩) : M) = x := by
  obtain ⟨Φ, hΦ, hΦ0, hΦadd, hder, -, -⟩ := exists_complete_flow_of_bounded_ENat g hnorm hn V hV hB
  have hUS : ∀ x ∈ U ∩ Sᶜ, x ∉ S := fun x hx => hx.2
  have hband' : (fun x => infDist x S) ⁻¹' Icc a b ⊆ U ∩ Sᶜ := fun x hx =>
    ⟨hbandU hx, fun hxS => by
      have h0 : infDist x S = 0 := infDist_zero_of_mem hxS
      have : a ≤ infDist x S := hx.1
      linarith⟩
  have hrate := infDist_add_mul_le_flow g hr hnorm hS hSne hΦ.continuous hΦ0 V hder hUS
    (fun x hx u hu => hout x hx.1 u hu)
  obtain ⟨hcont, hspec, e, he1, he2, he3, he4, he5⟩ :=
    DifferentialGeometry.Topology.Flow.FlowBand.exists_hittingTime_product
      hΦ.continuous hΦ0 hΦadd (continuous_infDist_pt S) (hU.inter hS.isOpen_compl) hκ hc hband' hrate
  exact ⟨Φ, hΦ, hΦ0, hΦadd, hder, hcont, hspec, e, he1, he2, he3, he4, he5⟩

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] in
theorem isCompact_infDist_band [ProperSpace M] {S : Set M} (hS : IsCompact S)
    (hSne : S.Nonempty) (a b : ℝ) : IsCompact ((fun x => infDist x S) ⁻¹' Icc a b) := by
  obtain ⟨s₀, hs₀⟩ := hSne
  obtain ⟨D, hD⟩ := (isBounded_iff_subset_closedBall s₀).mp hS.isBounded
  refine (isCompact_closedBall s₀ (b + D)).of_isClosed_subset
    (isClosed_Icc.preimage (continuous_infDist_pt S)) fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := hS.exists_infDist_eq_dist ⟨s₀, hs₀⟩ x
  have h1 : dist x y ≤ b := hxy ▸ hx.2
  have h2 : dist y s₀ ≤ D := hD hy
  rw [mem_closedBall]
  linarith [dist_triangle x y s₀]

theorem exists_flow_infDist_halfBand_product [CompleteSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {S : Set M} (hS : IsCompact S) (hSne : S.Nonempty) {n : ℕ∞} (hn : 1 ≤ n)
    (V : (x : M) → TangentSpace I x)
    (hV : ContMDiff I I.tangent n (fun x => (⟨x, V x⟩ : TangentBundle I M)))
    {B : ℝ} (hB : ∀ x, g.inner x (V x) (V x) ≤ B ^ 2) {a c : ℝ} (ha : 0 < a) (hc : c ∈ Ici a)
    (hout : ∀ x, a ≤ infDist x S →
      ∀ u ∈ g.finiteMinimizingDirectionsTo S x, g.inner x (V x) u < 0) :
    ∃ Φ : ℝ → M → M,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I n (fun q : ℝ × M => Φ q.1 q.2) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
      (∀ t x, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => Φ s x) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (V (Φ t x)))) ∧
      ContinuousOn (fun p : M × ℝ => Topology.Flow.FlowBand.hittingTime Φ (fun x => infDist x S) p.1 p.2)
        (((fun x => infDist x S) ⁻¹' Ici a) ×ˢ Ici a) ∧
      (∀ x, infDist x S ∈ Ici a → ∀ s ∈ Ici a,
        infDist (Φ (Topology.Flow.FlowBand.hittingTime Φ (fun x => infDist x S) x s) x) S = s ∧
          ∀ u ∈ uIcc 0 (Topology.Flow.FlowBand.hittingTime Φ (fun x => infDist x S) x s),
            infDist (Φ u x) S ∈ uIcc (infDist x S) s) ∧
      ∃ e : ({x : M // infDist x S = c} × Ici a) ≃ₜ {x : M // infDist x S ∈ Ici a},
        (∀ p, (e p : M) = Φ (Topology.Flow.FlowBand.hittingTime Φ (fun x => infDist x S) p.1 p.2) p.1) ∧
        (∀ y, ((e.symm y).1 : M) = Φ (Topology.Flow.FlowBand.hittingTime Φ (fun x => infDist x S) y c) y) ∧
        (∀ y, ((e.symm y).2 : ℝ) = infDist (y : M) S) ∧
        (∀ p, infDist (e p : M) S = p.2) ∧
        ∀ x : {x : M // infDist x S = c}, (e (x, ⟨c, hc⟩) : M) = x := by
  obtain ⟨Φ, hΦ, hΦ0, hΦadd, hder, -, -⟩ := exists_complete_flow_of_bounded_ENat g hnorm hn V hV hB
  have : ProperSpace M := Manifold.properSpace_of_isRiemannianManifold I
  have hVc : Continuous (fun x => (⟨x, V x⟩ : TangentBundle I M)) := hV.continuous
  have hDbdd : ∀ x, ∀ u ∈ g.finiteMinimizingDirectionsTo S x, g.inner x u u ≤ 1 :=
    fun _ _ hu => hu.1.le
  have hDclosed : ∀ (p : ℕ → TangentBundle I M) (pInf : TangentBundle I M),
      (∀ k, (p k).snd ∈ g.finiteMinimizingDirectionsTo S (p k).proj) →
        Tendsto p atTop (𝓝 pInf) → pInf.snd ∈ g.finiteMinimizingDirectionsTo S pInf.proj :=
    fun _ _ hp hlim => g.mem_finiteMinimizingDirectionsTo_of_tendsto hr hnorm hS.isClosed hp hlim
  have hrate : ∀ b, ∃ U : Set M, IsOpen U ∧ (fun x => infDist x S) ⁻¹' Icc a b ⊆ U ∧
      ∃ κ > 0, ∀ x t, 0 ≤ t → (∀ s ∈ Icc 0 t, Φ s x ∈ U) →
        infDist x S + κ * t ≤ infDist (Φ t x) S := by
    intro b
    have hK := isCompact_infDist_band hS hSne a b
    obtain ⟨κ, hκ, hκK⟩ := exists_margin_of_isCompact g (fun x => g.finiteMinimizingDirectionsTo S x)
      hDbdd hDclosed V hVc hK (c := 0) (fun x hx u hu => by
        rw [neg_zero]; exact hout x hx.1 u hu)
    set U : Set M := interior {y | ∀ u ∈ g.finiteMinimizingDirectionsTo S y,
      g.inner y (V y) u < -(κ / 2)} ∩ Sᶜ with hUdef
    refine ⟨U, isOpen_interior.inter hS.isClosed.isOpen_compl, fun x hx => ⟨?_, ?_⟩, κ / 2,
      half_pos hκ, infDist_add_mul_le_flow g hr hnorm hS.isClosed hSne hΦ.continuous hΦ0 V hder
        (fun x hx => by exact hx.2) (fun x hx u hu => (interior_subset hx.1 u hu).le)⟩
    · rw [mem_interior_iff_mem_nhds]
      exact eventually_forall_inner_lt g (fun x => g.finiteMinimizingDirectionsTo S x) hDbdd
        hDclosed V isOpen_univ hVc.continuousOn (mem_univ x) (fun u hu => by
          have := hκK x hx u hu
          linarith)
    · intro hxS
      have h0 : infDist x S = 0 := infDist_zero_of_mem hxS
      have : a ≤ infDist x S := hx.1
      linarith
  obtain ⟨hcont, hspec, e, he1, he2, he3, he4, he5⟩ := exists_hittingTime_halfBand_product
    hΦ.continuous hΦ0 hΦadd (continuous_infDist_pt S) hc hrate
  exact ⟨Φ, hΦ, hΦ0, hΦadd, hder, hcont, hspec, e, he1, he2, he3, he4, he5⟩

theorem exists_outward_flow_infDist_band_product [SigmaCompactSpace M] [CompleteSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {S : Set M} (hS : IsClosed S) (hSne : S.Nonempty) {A : Set M} (hA : IsClosed A)
    {a b c κ : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hc : c ∈ Icc a b)
    (hbandA : (fun x => infDist x S) ⁻¹' Icc a b ⊆ A) (v : (x : M) → TangentSpace I x)
    (hvR : ∀ x ∈ A, g.inner x (v x) (v x) < 2 ^ 2)
    (hvout : ∀ x ∈ A, ∀ u ∈ g.finiteMinimizingDirectionsTo S x, g.inner x (v x) u < -κ) :
    ∃ V : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M)) ∧
      (∀ x, g.inner x (V x) (V x) < 2 ^ 2) ∧
      ∃ Φ : ℝ → M → M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Φ q.1 q.2) ∧
        (∀ t x, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => Φ s x) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (V (Φ t x)))) ∧
        ∃ e : ({x : M // infDist x S = c} × Icc a b) ≃ₜ {x : M // infDist x S ∈ Icc a b},
          ∀ p, (e p : M) = Φ (Topology.Flow.FlowBand.hittingTime Φ (fun x => infDist x S) p.1 p.2) p.1 := by
  obtain ⟨V, hV, hVR, O, hO, hAO, hOout⟩ :=
    exists_contMDiff_outward_field_minimizingDirections g hr hnorm hS hA two_pos v hvR hvout
  obtain ⟨Φ, hΦ, -, -, hder, -, -, e, he1, -⟩ := exists_flow_infDist_band_product g hr hnorm hS hSne
    (n := ⊤) le_top V hV (B := 2) (fun x => (hVR x).le) hO ha hκ hc (hbandA.trans hAO)
    (fun x hx u hu => (hOout x hx u hu).le)
  exact ⟨V, hV, hVR, Φ, hΦ, hder, e, he1⟩

theorem exists_outward_flow_infDist_halfBand_product [SigmaCompactSpace M] [CompleteSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {S : Set M} (hS : IsCompact S) (hSne : S.Nonempty) {a c : ℝ} (ha : 0 < a) (hc : c ∈ Ici a)
    (v : (x : M) → TangentSpace I x)
    (hvunit : ∀ x, a ≤ infDist x S → g.inner x (v x) (v x) = 1)
    (hvout : ∀ x, a ≤ infDist x S →
      ∀ u ∈ g.finiteMinimizingDirectionsTo S x, g.inner x (v x) u < 0) :
    ∃ V : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M)) ∧
      (∀ x, g.inner x (V x) (V x) < 2 ^ 2) ∧
      ∃ Φ : ℝ → M → M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Φ q.1 q.2) ∧
        (∀ t x, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => Φ s x) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (V (Φ t x)))) ∧
        ∃ e : ({x : M // infDist x S = c} × Ici a) ≃ₜ {x : M // infDist x S ∈ Ici a},
          ∀ p, (e p : M) = Φ (Topology.Flow.FlowBand.hittingTime Φ (fun x => infDist x S) p.1 p.2) p.1 := by
  have hA : IsClosed {x : M | a ≤ infDist x S} := isClosed_le continuous_const (continuous_infDist_pt S)
  obtain ⟨V, hV, hVR, O, -, hAO, hOout⟩ :=
    exists_contMDiff_outward_field_minimizingDirections g hr hnorm hS.isClosed hA two_pos v
      (c := 0) (fun x hx => by rw [hvunit x hx]; norm_num)
      (fun x hx u hu => by rw [neg_zero]; exact hvout x hx u hu)
  obtain ⟨Φ, hΦ, -, -, hder, -, -, e, he1, -⟩ := exists_flow_infDist_halfBand_product g hr hnorm hS
    hSne (n := ⊤) le_top V hV (B := 2) (fun x => (hVR x).le) ha hc
    (fun x hx u hu => by have := hOout x (hAO hx) u hu; rwa [neg_zero] at this)
  exact ⟨V, hV, hVR, Φ, hΦ, hder, e, he1⟩

end DifferentialGeometry.Geometry.Comparison.FiniteSoul
section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem lt_inner_of_outward_field {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (x : M) {V u w : E}
    {ε : ℝ} (hε : 0 ≤ ε) (hV : g.inner x V V < 2 ^ 2) (hVu : g.inner x V u < -(3 / 4))
    (hwu : g.inner x (w + u) (w + u) < ε ^ 2) : 3 / 4 - 2 * ε < g.inner x w V := by
  set B : E →L[ℝ] E →L[ℝ] ℝ := g.inner x with hB
  have hsym : ∀ a b, B a b = B b a := fun a b => g.symm x a b
  have hnn : ∀ a, 0 ≤ B a a := fun a => by
    by_cases ha : a = 0
    · rw [ha, map_zero]
    · exact (g.pos x a ha).le
  change B V V < 2 ^ 2 at hV
  change B V u < -(3 / 4) at hVu
  change B (w + u) (w + u) < ε ^ 2 at hwu
  change 3 / 4 - 2 * ε < B w V
  have hcs := Bundle.ContMDiffRiemannianMetric.le_sqrt_mul_sqrt_of_psd B hsym hnn (-(w + u)) V
  have hneg : B (-(w + u)) (-(w + u)) = B (w + u) (w + u) := by
    simp only [map_neg, neg_apply, neg_neg]
  rw [hneg] at hcs
  have hs1 : Real.sqrt (B (w + u) (w + u)) < ε := by
    rw [Real.sqrt_lt' (by nlinarith [hnn (w + u)])]
    exact hwu
  have hs2 : Real.sqrt (B V V) < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    exact hV
  have hprod : Real.sqrt (B (w + u) (w + u)) * Real.sqrt (B V V) ≤ ε * 2 :=
    mul_le_mul hs1.le hs2.le (Real.sqrt_nonneg _) hε
  have hsplit : B w V = B (w + u) V - B u V := by
    simp only [map_add, add_apply]
    ring
  have hlin : B (-(w + u)) V = -B (w + u) V := by simp only [map_neg, neg_apply]
  rw [hlin] at hcs
  rw [hsplit, hsym u V]
  have hε' : 0 < ε := by
    rcases eq_or_lt_of_le hε with h | h
    · rw [← h] at hwu; nlinarith [hnn (w + u)]
    · exact h
  nlinarith

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem one_half_lt_inner_of_outward_field {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (x : M) {V u w : E}
    {ε : ℝ} (hε : 0 ≤ ε) (hε8 : ε ≤ 1 / 8) (hV : g.inner x V V < 2 ^ 2)
    (hVu : g.inner x V u < -(3 / 4)) (hwu : g.inner x (w + u) (w + u) < ε ^ 2) :
    1 / 2 < g.inner x w V := by
  have h := lt_inner_of_outward_field g x hε hV hVu hwu
  linarith

section Binding

variable [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

theorem exists_outward_field_seven_eighths [SigmaCompactSpace M] [CompleteSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {S A : Set M} (hS : IsClosed S) (hA : IsClosed A) (w : (x : M) → TangentSpace I x)
    (hwunit : ∀ x ∈ A, g.inner x (w x) (w x) = 1)
    (hwout : ∀ x ∈ A, ∀ u ∈ g.finiteMinimizingDirectionsTo S x, g.inner x (w x) u < -(7 / 8)) :
    ∃ V : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M)) ∧
      (∀ x, g.inner x (V x) (V x) < 2 ^ 2) ∧
      ∃ O : Set M, IsOpen O ∧ A ⊆ O ∧
        ∀ x ∈ O, ∀ u ∈ g.finiteMinimizingDirectionsTo S x, g.inner x (V x) u < -(3 / 4) :=
  exists_contMDiff_outward_field_minimizingDirections g hr hnorm hS hA two_pos w
    (fun x hx => by rw [hwunit x hx]; norm_num)
    (fun x hx u hu => (hwout x hx u hu).trans (by norm_num))

theorem exists_outward_field_margin_of_isCompact [SigmaCompactSpace M] [CompleteSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {S K : Set M} (hS : IsClosed S) (hK : IsCompact K) (w : (x : M) → TangentSpace I x)
    (hwunit : ∀ x ∈ K, g.inner x (w x) (w x) = 1)
    (hwout : ∀ x ∈ K, ∀ u ∈ g.finiteMinimizingDirectionsTo S x, g.inner x (w x) u < 0) :
    ∃ V : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M)) ∧
      (∀ x, g.inner x (V x) (V x) < 2 ^ 2) ∧
      ∃ c > 0, ∃ O : Set M, IsOpen O ∧ K ⊆ O ∧
        ∀ x ∈ O, ∀ u ∈ g.finiteMinimizingDirectionsTo S x, g.inner x (V x) u < -c := by
  have hDbdd : ∀ x, ∀ u ∈ g.finiteMinimizingDirectionsTo S x, g.inner x u u ≤ 1 :=
    fun _ _ hu => hu.1.le
  have hDclosed : ∀ (p : ℕ → TangentBundle I M) (pInf : TangentBundle I M),
      (∀ k, (p k).snd ∈ g.finiteMinimizingDirectionsTo S (p k).proj) →
        Tendsto p atTop (𝓝 pInf) → pInf.snd ∈ g.finiteMinimizingDirectionsTo S pInf.proj :=
    fun _ _ hp hlim => g.mem_finiteMinimizingDirectionsTo_of_tendsto hr hnorm hS hp hlim
  obtain ⟨V, hV, hVR, O₁, -, hKO₁, hO₁⟩ := exists_contMDiff_outward_field_minimizingDirections g hr
    hnorm hS hK.isClosed two_pos w (c := 0) (fun x hx => by rw [hwunit x hx]; norm_num)
    (fun x hx u hu => by rw [neg_zero]; exact hwout x hx u hu)
  obtain ⟨c', hc', hc'K⟩ := exists_margin_of_isCompact g (fun x => g.finiteMinimizingDirectionsTo S x)
    hDbdd hDclosed V hV.continuous hK (c := 0) (fun x hx u hu => hO₁ x (hKO₁ hx) u hu)
  refine ⟨V, hV, hVR, c' / 2, half_pos hc',
    interior {y | ∀ u ∈ g.finiteMinimizingDirectionsTo S y, g.inner y (V y) u < -(c' / 2)},
    isOpen_interior, fun x hx => ?_, fun x hx => interior_subset hx⟩
  rw [mem_interior_iff_mem_nhds]
  exact eventually_forall_inner_lt g (fun x => g.finiteMinimizingDirectionsTo S x) hDbdd hDclosed V
    isOpen_univ hV.continuous.continuousOn (mem_univ x) (fun u hu => by
      have := hc'K x hx u hu
      linarith)

theorem exists_outward_band_field [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
    [CompleteSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {S A : Set M} (hS : IsClosed S) (hSne : S.Nonempty) (hA : IsClosed A) {a b c : ℝ}
    (ha : 0 < a) (hc : c ∈ Icc a b) (hbandA : (fun x => infDist x S) ⁻¹' Icc a b ⊆ A)
    (w : (x : M) → TangentSpace I x) (hwunit : ∀ x ∈ A, g.inner x (w x) (w x) = 1)
    (hwout : ∀ x ∈ A, ∀ u ∈ g.finiteMinimizingDirectionsTo S x, g.inner x (w x) u < -(7 / 8)) :
    ∃ V : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M)) ∧
      (∀ x, g.inner x (V x) (V x) < 2 ^ 2) ∧
      ∃ O : Set M, IsOpen O ∧ A ⊆ O ∧
        (∀ x ∈ O, ∀ u ∈ g.finiteMinimizingDirectionsTo S x, g.inner x (V x) u < -(3 / 4)) ∧
      ∃ Φ : ℝ → M → M,
        ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Φ q.1 q.2) ∧ (∀ x, Φ 0 x = x) ∧
        (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
        (∀ t x, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => Φ s x) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (V (Φ t x)))) ∧
        (∀ x t, 0 ≤ t → (∀ s ∈ Icc 0 t, Φ s x ∈ O ∩ Sᶜ) →
          infDist x S + 3 / 4 * t ≤ infDist (Φ t x) S) ∧
        ContinuousOn (fun p : M × ℝ => Topology.Flow.FlowBand.hittingTime Φ (fun x => infDist x S) p.1 p.2)
          (((fun x => infDist x S) ⁻¹' Icc a b) ×ˢ Icc a b) ∧
        (∀ x, infDist x S ∈ Icc a b → ∀ s ∈ Icc a b,
          infDist (Φ (Topology.Flow.FlowBand.hittingTime Φ (fun x => infDist x S) x s) x) S = s ∧
          (∀ u ∈ uIcc 0 (Topology.Flow.FlowBand.hittingTime Φ (fun x => infDist x S) x s),
            infDist (Φ u x) S ∈ uIcc (infDist x S) s) ∧
          3 / 4 * |Topology.Flow.FlowBand.hittingTime Φ (fun x => infDist x S) x s| ≤ |s - infDist x S| ∧
          ∀ t, (∀ u ∈ uIcc 0 t, Φ u x ∈ O ∩ Sᶜ) → infDist (Φ t x) S = s →
            Topology.Flow.FlowBand.hittingTime Φ (fun x => infDist x S) x s = t) ∧
        ∃ e : ({x : M // infDist x S = c} × Icc a b) ≃ₜ {x : M // infDist x S ∈ Icc a b},
          (∀ p, (e p : M) = Φ (Topology.Flow.FlowBand.hittingTime Φ (fun x => infDist x S) p.1 p.2) p.1) ∧
          (∀ y, ((e.symm y).1 : M) = Φ (Topology.Flow.FlowBand.hittingTime Φ (fun x => infDist x S) y c) y) ∧
          (∀ y, ((e.symm y).2 : ℝ) = infDist (y : M) S) ∧
          (∀ p, infDist (e p : M) S = p.2) ∧
          ∀ x : {x : M // infDist x S = c}, (e (x, ⟨c, hc⟩) : M) = x := by
  obtain ⟨V, hV, hVR, O, hO, hAO, hOout⟩ :=
    exists_outward_field_seven_eighths g hr hnorm hS hA w hwunit hwout
  obtain ⟨Φ, hΦ, hΦ0, hΦadd, hder, -, -⟩ := exists_complete_flow_of_bounded_ENat g hnorm
    (n := ⊤) le_top V hV (B := 2) (fun x => (hVR x).le)
  have hUo : IsOpen (O ∩ Sᶜ) := hO.inter hS.isOpen_compl
  have hbandU : (fun x => infDist x S) ⁻¹' Icc a b ⊆ O ∩ Sᶜ := fun x hx =>
    ⟨hAO (hbandA hx), fun hxS => by
      have h0 : infDist x S = 0 := infDist_zero_of_mem hxS
      have : a ≤ infDist x S := hx.1
      linarith⟩
  have hκ : (0 : ℝ) < 3 / 4 := by norm_num
  have hrate := infDist_add_mul_le_flow g hr hnorm hS hSne hΦ.continuous hΦ0 V hder
    (U := O ∩ Sᶜ) (fun x hx => hx.2) (κ := 3 / 4) (fun x hx u hu => (hOout x hx.1 u hu).le)
  obtain ⟨hcont, hspec, e, he1, he2, he3, he4, he5⟩ :=
    DifferentialGeometry.Topology.Flow.FlowBand.exists_hittingTime_product
      hΦ.continuous hΦ0 hΦadd (continuous_infDist_pt S) hUo hκ hc hbandU hrate
  refine ⟨V, hV, hVR, O, hO, hAO, hOout, Φ, hΦ, hΦ0, hΦadd, hder, hrate, hcont,
    fun x hx s hs => ⟨(hspec x hx s hs).1, (hspec x hx s hs).2.1, (hspec x hx s hs).2.2,
      fun t htU hts => hittingTime_eq_of_forall_mem hΦ.continuous hΦ0 hΦadd
        (continuous_infDist_pt S) hUo hκ hbandU hrate hx hs htU hts⟩,
    e, he1, he2, he3, he4, he5⟩

theorem exists_band_field_inner_lower_bound_and_level_preserving_homeomorph [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
    [CompleteSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {S A : Set M} (hS : IsClosed S) (hSne : S.Nonempty) (hA : IsClosed A) {a b c : ℝ}
    (ha : 0 < a) (hc : c ∈ Icc a b) (hbandA : (fun x => infDist x S) ⁻¹' Icc a b ⊆ A)
    (w : (x : M) → TangentSpace I x) (hwunit : ∀ x ∈ A, g.inner x (w x) (w x) = 1)
    (hwout : ∀ x ∈ A, ∀ u ∈ g.finiteMinimizingDirectionsTo S x, g.inner x (w x) u < -(7 / 8)) :
    ∃ V : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M)) ∧
      ∃ O : Set M, IsOpen O ∧ A ⊆ O ∧
        (∀ x ∈ O, ∀ u ∈ g.finiteMinimizingDirectionsTo S x, ∀ (y : TangentSpace I x) (ε : ℝ), 0 ≤ ε →
          ε ≤ 1 / 8 → g.inner x (y + u) (y + u) < ε ^ 2 → 1 / 2 < g.inner x y (V x)) ∧
        ∃ e : ({x : M // infDist x S = c} × Icc a b) ≃ₜ {x : M // infDist x S ∈ Icc a b},
          ∀ y, ((e.symm y).2 : ℝ) = infDist (y : M) S := by
  obtain ⟨V, hV, hVR, O, hO, hAO, hOout, -, -, -, -, -, -, -, -, e, -, -, he3, -⟩ :=
    exists_outward_band_field g hr hnorm hS hSne hA ha hc hbandA w hwunit hwout
  exact ⟨V, hV, O, hO, hAO, fun x hx u hu y ε hε hε8 hyu =>
    one_half_lt_inner_of_outward_field g x hε hε8 (hVR x) (hOout x hx u hu) hyu, e, he3⟩

end Binding

end DifferentialGeometry.Geometry.Comparison.FiniteSoul

end

end

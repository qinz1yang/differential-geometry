module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlot
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryStageNativeOutput
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortInteriorMap
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSlimGraphApprox
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceAugmented
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSlimZeroComparison
public import DifferentialGeometry.Analysis.Normed.FiniteBlock

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupply

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
  θ W g δn n B oM)

theorem stageTags_two_eq_slimOrZeroTags :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    slimOrZeroTags S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero = S.stageTags 2 := by
  ext t
  rw [BoundarySupplyCore.mem_stageTags_two]
  simp only [slimOrZeroTags, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases t with j | j | j | k | bb <;> rfl

theorem blockProjection_eq_blockRestrict_stageTags_two (x : W.pieceInterior ⊤) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    Collapse.projectedGlobalMap S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero
      (slimOrZeroTags S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero) x =
      (DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 2) (S.interiorMapOn x) :
        DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²)) := by
  unfold Collapse.projectedGlobalMap
  rw [← S.interiorMapOn_eq_cgpGlobalMap]
  exact DifferentialGeometry.Analysis.blockRestrict_congr _ _ (S.stageTags_two_eq_slimOrZeroTags) _

def slimModelOf (a : S.SlimIdx) (sgn c zsgn zc : W.pieceInterior ⊤ → ℝ) :
    ℝ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²) :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  letI := S.family.instMetricN
  letI := S.family.instChartedN
  letI := S.family.instMetricC
  fullGraph S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero a sgn c zsgn zc

variable (a : S.SlimIdx) (sgn c zsgn zc : W.pieceInterior ⊤ → ℝ)

theorem slimModelOf_circle (j : S.CircleIdx) (u : ℝ) :
    S.slimModelOf a sgn c zsgn zc u (.inl j) = 0 :=
  rfl

theorem slimModelOf_edge (j : S.EdgeIdx) (u : ℝ) :
    S.slimModelOf a sgn c zsgn zc u (.inr (.inr (.inl j))) = 0 :=
  rfl

theorem slimModelOf_slim (j : S.SlimIdx) (u : ℝ) :
    S.slimModelOf a sgn c zsgn zc u (.inr (.inl j)) =
      (letI := inducedMetricSpace S.completion.metric
       letI := S.completion.complete
       slimModelBlock S.family.toLocalChartFamilyWithEdgeFamilyOn a sgn c j u) :=
  rfl

theorem slimModelOf_zero (k : S.ZeroIdx) (u : ℝ) :
    S.slimModelOf a sgn c zsgn zc u (S.zeroTag k) =
      (letI := inducedMetricSpace S.completion.metric
       letI := S.completion.complete
       letI := S.family.instMetricN
       letI := S.family.instChartedN
       letI := S.family.instMetricC
       slimZeroModelBlock S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero a zsgn zc k u) :=
  rfl

theorem slimModelOf_own (u : ℝ) :
    S.slimModelOf a sgn c zsgn zc u (.inr (.inl a)) = WithLp.toLp 2 (planeAxis u, 1) := by
  rw [slimModelOf_slim]
  simp [slimModelBlock]

theorem slimModelOf_blockRestrict (u : ℝ) :
    DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 2) (S.slimModelOf a sgn c zsgn zc u) =
      S.slimModelOf a sgn c zsgn zc u := by
  refine PiLp.ext fun t => ?_
  rw [DifferentialGeometry.Geometry.Metric.blockRestrict_apply]
  split_ifs with ht
  · rfl
  · rcases t with j | j | j | k | bb
    · exact (S.slimModelOf_circle a sgn c zsgn zc j u).symm
    · exact (ht (S.slimTag_mem_stageTags 2 j)).elim
    · exact (S.slimModelOf_edge a sgn c zsgn zc j u).symm
    · exact (ht (BoundarySupplyCore.mem_stageTags_two.mpr rfl)).elim
    · rfl

theorem contDiff_slimModelOf : ContDiff ℝ ∞ (S.slimModelOf a sgn c zsgn zc) :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  letI := S.family.instMetricN
  letI := S.family.instChartedN
  letI := S.family.instMetricC
  contDiff_piLp' (p := 2) (cont_diff_slim_full_tag S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero a sgn c zsgn zc)

theorem slimModelOf_bounds (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (hsgn : ∀ j, |sgn j| ≤ 1) (hzsgn : ∀ k, |zsgn k| ≤ 1) (u : ℝ) :
    ‖fderiv ℝ (S.slimModelOf a sgn c zsgn zc) u‖ ≤ sgpGraphBound ∧
      ‖fderiv ℝ (fderiv ℝ (S.slimModelOf a sgn c zsgn zc)) u‖ ≤ sgpGraphBound :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  letI := S.family.instMetricN
  letI := S.family.instChartedN
  letI := S.family.instMetricC
  have hs01 := zero_meeting_comparison S.family.toLocalChartFamilyWithRankBoundOn.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn hΛ hΔ hLΛ he hT hσs
    hσs1 ((Set.Finite.mem_toFinset _).mp a.2)
  have h := fullGraph_derivative_bounds S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero hΔ hΛ hLΛ a sgn
    c zsgn zc hsgn hzsgn
    (fun k hk hmt => (one_le_div_twenty hΔ hT).trans (hs01.2.2.2.2.1 k hk hmt).1)
    (fun k₁ hk₁ k₂ hk₂ h₁ h₂ => hs01.2.2.2.1 k₁ hk₁ k₂ hk₂ h₁ h₂) u
  ⟨h.1, h.2.1⟩

private theorem slimModelOf_eq_BPS :
    S.slimModelOf a sgn c zsgn zc =
      (letI := inducedMetricSpace S.completion.metric
       letI := S.completion.complete
       letI := S.family.instMetricN
       letI := S.family.instChartedN
       letI := S.family.instMetricC
       fullGraph S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero a sgn c zsgn zc) :=
  rfl

end BoundarySupply

theorem slim_row_supply {Δ β₂ eg : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (heg : 0 < eg) (heg1 : eg < 1 / 100) :
    ∃ θs : ℝ, 0 < θs ∧ θs < 1 ∧ ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
        {βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
        {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
        {g : SmoothRiemannianMetric W.model W.Carrier} {δn : ℝ} {n : ℕ}
        {B : NearlyCuspidalBoundary W g K δn}
        {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
        (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
          θ W g δn n B oM),
        β 2 = β₂ → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ → 1000000 * Δ * Λ < 1 / 100000 →
        e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T → 20 * Λz ≤ T →
        0 < σs → σs < θs ^ 2 / 10 ^ 6 → vs < θs / 100 →
        0 < ζ → ζ < θs ^ 2 / 10 ^ 6 → ζ < 1 / (100 * (1000000 * Δ)) →
        εr < θs / (100 * (1000000 * Δ)) →
        ∀ i : S.SlimIdx, ∃ sgn c zsgn zc : W.pieceInterior ⊤ → ℝ,
          (∀ j, |sgn j| ≤ 1) ∧ (∀ k, |zsgn k| ≤ 1) ∧
          ∀ x : W.pieceInterior ⊤,
            (letI := inducedMetricSpace S.completion.metric
             dist x i.1 < 1000000 * Δ * S.rho i.1) →
            |S.slimEta i.1 x| ≤ 8 * (100000 * Δ) →
            ‖(S.rho i.1)⁻¹ • DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 2) (S.interiorMapOn x) -
              S.slimModelOf i sgn c zsgn zc (S.slimEta i.1 x)‖ < eg ∧
            ∀ w : TangentSpace 𝓘(ℝ, E3) x,
              ‖(S.rho i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
                  (fun y => DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 2) (S.interiorMapOn y)) x w -
                fderiv ℝ (S.slimModelOf i sgn c zsgn zc) (S.slimEta i.1 x)
                  (mvfderiv 𝓘(ℝ, E3) (S.slimEta i.1) x w)‖ ≤
                eg * Real.sqrt ((S.rho i.1)⁻¹ ^ 2 * S.completion.metric.inner x w w) := by
  obtain ⟨θs, hθ, hθ1, Lc, η₀, hLc, hη₀, hrow⟩ := exists_slim_chart_model_approximation hΔ hβ₂ hβ₂1 heg heg1
  refine ⟨θs, hθ, hθ1, Lc, η₀, hLc, hη₀, ?_⟩
  intro K A β βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W _ g δn n B oM S
    hβ2 hβ1 hLmax hΛ hLΛ he hT hΛzT hσs hσθ hvθ hζ hζθ hζL hεr i
  have hi := (Set.Finite.mem_toFinset _).mp i.2
  let := inducedMetricSpace S.completion.metric
  let := S.completion.complete
  let := S.family.instMetricN
  let := S.family.instChartedN
  let := S.family.instMetricC
  let P := S.family.toLocalChartFamilyWithRankBoundOn.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn
  have h := @hrow (W.pieceInterior ⊤) (inducedMetricSpace S.completion.metric) _ _
    S.completion.complete _ S.completion.metric (inducedMetricSpace_hmetric S.completion.metric)
      (fun x => S.rho x) (fun x => S.rho_pos x) Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      vs ζ Λz _ _ _ _ P hβ2 hβ1 hLmax hΛ hLΛ he hT hΛzT hσs hσθ hvθ hζ hζθ hζL hεr i
  obtain ⟨sgn, c, zsgn, zc, hsg, hzs, hrest⟩ := h
  refine ⟨sgn, c, zsgn, zc, hsg, hzs, ?_⟩
  intro x hx hη
  have hx' : x ∈ (letI := inducedMetricSpace S.completion.metric
      ball i.1 (10 ^ 6 * Δ * S.rho i.1)) := by
    have h10 : (10 : ℝ) ^ 6 * Δ * S.rho i.1 = 1000000 * Δ * S.rho i.1 := by norm_num
    refine (?_ : (letI := inducedMetricSpace S.completion.metric; dist x i.1) <
      10 ^ 6 * Δ * S.rho i.1)
    rw [h10]
    exact hx
  have hη' : |(letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      (S.family.slim.centre i.1 hi).coord x)| ≤ 8 * 10 ^ 5 * Δ := by
    rw [← congrFun (S.slimEta_eq_coord_of_mem hi) x]
    linarith only [hη]
  have h5 := hrest x hx' hη'
  have hfun : Collapse.projectedGlobalMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero
      (slimOrZeroTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero) =
      (fun y => DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 2) (S.interiorMapOn y)) := by
    funext y
    exact S.blockProjection_eq_blockRestrict_stageTags_two y
  have heta : (P.slim.centre i.1 hi).coord = S.slimEta i.1 :=
    (S.slimEta_eq_coord_of_mem hi).symm
  have hmodel : fullGraph P.toLocalChartFamilyWithEdgeFamilyOn P.zero i sgn c zsgn zc =
      S.slimModelOf i sgn c zsgn zc :=
    (S.slimModelOf_eq_BPS i sgn c zsgn zc).symm
  refine ⟨?_, ?_⟩
  · have hvalA : (S.rho i.1)⁻¹ • Collapse.projectedGlobalMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero
        (slimOrZeroTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero) x =
        (S.rho i.1)⁻¹ • DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 2) (S.interiorMapOn x) := by
      rw [hfun]
    have hvalB : fullGraph P.toLocalChartFamilyWithEdgeFamilyOn P.zero i sgn c zsgn zc
        ((P.slim.centre i.1 hi).coord x) =
        S.slimModelOf i sgn c zsgn zc (S.slimEta i.1 x) := by
      rw [hmodel, congrFun heta x]
    exact (congrArg (fun t : ℝ => t < eg) (by rw [hvalA, hvalB])).mp h5.1
  · intro w
    have hA : (S.rho i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
        (Collapse.projectedGlobalMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero
          (slimOrZeroTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero)) x w =
        (S.rho i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
          (fun y => DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 2) (S.interiorMapOn y)) x w :=
      congrArg (fun F => (S.rho i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) F x w) hfun
    have hGH : (fullGraph P.toLocalChartFamilyWithEdgeFamilyOn P.zero i sgn c zsgn zc,
        (P.slim.centre i.1 hi).coord) =
        (S.slimModelOf i sgn c zsgn zc, S.slimEta i.1) :=
      Prod.ext hmodel heta
    have hB : fderiv ℝ
        (fullGraph P.toLocalChartFamilyWithEdgeFamilyOn P.zero i sgn c zsgn zc)
        ((P.slim.centre i.1 hi).coord x)
        (mvfderiv 𝓘(ℝ, E3) ((P.slim.centre i.1 hi).coord) x w) =
        fderiv ℝ (S.slimModelOf i sgn c zsgn zc) (S.slimEta i.1 x)
          (mvfderiv 𝓘(ℝ, E3) (S.slimEta i.1) x w) :=
      congrArg (fun p : (ℝ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²)) ×
          (W.pieceInterior ⊤ → ℝ) =>
        fderiv ℝ p.1 (p.2 x) (mvfderiv 𝓘(ℝ, E3) p.2 x w)) hGH
    exact (congrArg
      (fun t : ℝ => t ≤ eg * Real.sqrt ((S.rho i.1)⁻¹ ^ 2 * S.completion.metric.inner x w w))
      (congrArg₂ (fun a b => ‖a - b‖) hA hB)).mp (h5.2 w)

end DifferentialGeometry.Geometry.Collapse

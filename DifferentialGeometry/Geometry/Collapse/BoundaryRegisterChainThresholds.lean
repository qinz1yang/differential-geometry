module

public import DifferentialGeometry.Analysis.Logic.Dite
public import DifferentialGeometry.Geometry.Collapse.BoundaryEarlyStaged
public import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterExt
public import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterCore
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedTransfer
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPairData
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryStageChainExistence

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

attribute [local instance] BoundaryStandingSequence.conn

namespace BoundaryEarlyOver

variable {Θ : BoundaryParameterThresholds} (E : BoundaryEarlyOver Θ)

theorem a4_numerics {P : LocalChartFamilyParameters}
    (hEP : E.toBoundaryEarlyParams = P.toBdryParams) :
    E.β 2 ≤ 1 / 10000000 ∧ E.γ ≤ 1 / 2 ∧ E.γ + E.β 2 < 1 / 10 ∧ E.σc ≤ 1 / 4 ∧
      E.b ≤ 1 / (1000 * E.Δ) := by
  have eβ₂ : E.β₂ = P.β₂ := congrArg (fun q : BoundaryEarlyParams => q.β₂) hEP
  have eγ : E.γ = P.γ := congrArg (fun q : BoundaryEarlyParams => q.γ) hEP
  have eσc : E.σc = P.σc := congrArg (fun q : BoundaryEarlyParams => q.σc) hEP
  have hβ : E.β 2 ≤ 1 / 10000000 := by
    rw [E.β_two, eβ₂]
    exact P.β₂_le7
  have hγ : E.γ ≤ 1 / 20 := by
    rw [eγ]
    linarith [P.γ_le_γT, P.γT_le]
  have hΔ := E.Δ_pos
  have hb : E.b ≤ 1 / (1000 * E.Δ) := by
    have h3 := E.b'_lt
    rw [lt_div_iff₀ (by positivity)] at h3
    rw [le_div_iff₀ (by positivity)]
    have h12 : E.b ≤ E.b' / 10000000000 := by linarith [E.b_lt_s, E.s_lt_b']
    have hb0 := E.b_pos
    nlinarith [mul_le_mul_of_nonneg_right h12 (by positivity : (0 : ℝ) ≤ 1000 * E.Δ)]
  exact ⟨hβ, by linarith, by linarith, by rw [eσc]; linarith [P.sigma_c_le_one_over_ten_pow_ten], hb⟩

end BoundaryEarlyOver

theorem r1_of_theta_le {ϑ₀ θ : ℝ} {eg : Fin 3 → ℝ}
    (hϑ : ϑ₀ ≤ min (eg 0) (min (eg 1) (eg 2)) / (16 * bmConst)) (hθ : θ ≤ ϑ₀) :
    ∀ j, 16 * bmConst * θ ≤ eg j := by
  have hP0 : 0 < 16 * bmConst := by linarith [one_le_bmConst]
  intro j
  have h1 : θ * (16 * bmConst) ≤ min (eg 0) (min (eg 1) (eg 2)) :=
    (le_div_iff₀ hP0).1 (hθ.trans hϑ)
  have hj : min (eg 0) (min (eg 1) (eg 2)) ≤ eg j := by
    fin_cases j
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  linarith

namespace BoundaryStageChainWithBounds

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

end

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

attribute [local instance] BoundaryStandingSequence.conn

theorem exists_boundaryChainE_register (Kj : ℕ) {cadj : ℝ} (hcadj : 0 < cadj) :
    ∃ (Ξ Γ Sg eg c cw : Fin 3 → ℝ) (χ : BoundaryChainThresholds),
      BoundaryChainChoiceValidity Ξ Γ Sg eg c cw cadj ∧ (∀ j, χ.eg j = eg j / 2) ∧
      χ.ϑ₀ ≤ min (eg 0) (min (eg 1) (eg 2)) / (16 * bmConst) ∧
      ∀ {Θ : BoundaryParameterThresholds} (E : BoundaryEarlyOverX Θ χ) {V : ℝ}
        (R : BoundaryRegisterOverX E V) {K : ℕ} {A : ℝ → ℝ} {θ : ℝ}
        {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
        {g : SmoothRiemannianMetric W.model W.Carrier} {δn : ℝ} {n : ℕ}
        {B : NearlyCuspidalBoundary W g K δn}
        {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3},
        0 ≤ θ → θ ≤ χ.ϑ₀ →
        ∀ S : BoundarySupply K A E.β R.βd R.εN E.Λ E.w E.Δ E.σs E.σc E.μ E.b E.s E.b' E.s' E.ε
          E.γc E.βc R.Lmax E.τ E.γ R.δlocal E.εr E.e E.T V E.vs E.ζ E.Λz θ W g δn n B oM,
        S.SeparatedCollarZero →
        ∃ DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg,
          ∃ C : BoundaryStageChainWithBounds DP Kj Ξ c cw boundaryChainCutoffConst
              boundaryDerivBound cutoffKappa cadj,
            ∀ st, ∃ O, C.toChain.slot st = .active O := by
  classical
  have hthr := threeSplittingExclusionThreshold_pos.{0, 0}
  have hthr1 := threeSplittingExclusionThreshold_lt.{0, 0}
  obtain ⟨Ξ, Γ, Sg, eg, c, cw, hval, σ, hσ, -, η₂, γ₀, ηc, θt, hη₂, hγ₀, hηc, hθt, -, hP⟩ :=
    exists_stageChain_of_boundarySupply Kj (ν := threeSplittingExclusionThreshold.{0, 0} / 3)
      hcadj (by positivity) (by linarith only [hthr1])
  let Cβ : ℝ → ℝ → Prop := fun β₂ Δ => 0 < β₂ ∧ β₂ < 1 / 1000000 ∧ 1200 ≤ Δ
  have hrow' : ∀ (β₂ Δ : ℝ) (_ : Cβ β₂ Δ), _ := fun β₂ Δ h => hP β₂ h.1 h.2.1 Δ h.2.2
  choose η₁ θs Lc η₀ hη₁ hθs hθs1 hLc hη₀ hS using hrow'
  clear hθs1 hLc
  have hP0 : 0 < 16 * bmConst := by linarith only [one_le_bmConst]
  have hegpos : ∀ j, 0 < eg j := fun j => (hval.quality j).2.2.2.1
  let χ : BoundaryChainThresholds :=
    { ν := threeSplittingExclusionThreshold.{0, 0} / 3
      eg := fun j => eg j / 2
      σ := σ
      η₂ := η₂
      γ₀ := γ₀
      ηc := ηc
      θt := θt
      ϑ₀ := min (eg 0) (min (eg 1) (eg 2)) / (16 * bmConst)
      η₁ := fun β₂ Δ => if h : Cβ β₂ Δ then η₁ β₂ Δ h else 1
      Lc₁ := fun β₂ Δ => if h : Cβ β₂ Δ then Lc β₂ Δ h else 1
      η₀₁ := fun β₂ Δ => if h : Cβ β₂ Δ then η₀ β₂ Δ h else 1
      θs := fun β₂ Δ => if h : Cβ β₂ Δ then θs β₂ Δ h else 1
      Lc₂ := fun β₂ Δ => if h : Cβ β₂ Δ then Lc β₂ Δ h else 1
      η₀₂ := fun β₂ Δ => if h : Cβ β₂ Δ then η₀ β₂ Δ h else 1
      ν_pos := by positivity
      three_ν_le := by linarith only
      eg_pos := fun j => half_pos (hegpos j)
      σ_pos := hσ
      η₂_pos := hη₂
      γ₀_pos := hγ₀
      ηc_pos := hηc
      θt_pos := hθt
      ϑ₀_pos := div_pos (lt_min (hegpos 0) (lt_min (hegpos 1) (hegpos 2))) hP0
      η₁_pos := fun β₂ Δ => DifferentialGeometry.Analysis.dite_mem_of_both (fun x => 0 < x) (hη₁ β₂ Δ) one_pos
      η₀₁_pos := fun β₂ Δ => DifferentialGeometry.Analysis.dite_mem_of_both (fun x => 0 < x) (hη₀ β₂ Δ) one_pos
      θs_pos := fun β₂ Δ => DifferentialGeometry.Analysis.dite_mem_of_both (fun x => 0 < x) (hθs β₂ Δ) one_pos
      η₀₂_pos := fun β₂ Δ => DifferentialGeometry.Analysis.dite_mem_of_both (fun x => 0 < x) (hη₀ β₂ Δ) one_pos }
  refine ⟨Ξ, Γ, Sg, eg, c, cw, χ, hval, fun j => rfl, le_rfl, ?_⟩
  intro Θ E V R K A θ W _ g δn n B oM hθ0 hθ S hsep
  have hC : Cβ E.β₂ E.Δ := ⟨E.β₂_pos, E.β₂_lt6, by linarith only [E.one_hundred_million_lt_delta]⟩
  have e1 : χ.η₁ E.β₂ E.Δ = η₁ E.β₂ E.Δ hC := dite_eq_left hC
  have e2 : χ.Lc₁ E.β₂ E.Δ = Lc E.β₂ E.Δ hC := dite_eq_left hC
  have e3 : χ.η₀₁ E.β₂ E.Δ = η₀ E.β₂ E.Δ hC := dite_eq_left hC
  have e4 : χ.θs E.β₂ E.Δ = θs E.β₂ E.Δ hC := dite_eq_left hC
  have hstd := R.std_block
  have hchi := R.chi_block
  have s1 := hstd.1
  have s2 := hstd.2.1
  have s3 := hstd.2.2.1
  have s4 := hstd.2.2.2.1
  have s5 := hstd.2.2.2.2.1
  have s6 := hstd.2.2.2.2.2.1
  have s7 := hstd.2.2.2.2.2.2.1
  have s8 := hstd.2.2.2.2.2.2.2.1
  have s9 := hstd.2.2.2.2.2.2.2.2.1
  have s10 := hstd.2.2.2.2.2.2.2.2.2.1
  have s11 := hstd.2.2.2.2.2.2.2.2.2.2.1
  have s12 := hstd.2.2.2.2.2.2.2.2.2.2.2.1
  have s13 := hstd.2.2.2.2.2.2.2.2.2.2.2.2.1
  have s14 := hstd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have s15 := hstd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have s16 := hstd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have s17 := hstd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have s18 := hstd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have f1 := hchi.1
  have f2 := hchi.2.1
  have f3 := hchi.2.2.1
  have f5 := hchi.2.2.2.2.1
  have f6 := hchi.2.2.2.2.2.1
  have f7 := hchi.2.2.2.2.2.2.1
  have f8 := hchi.2.2.2.2.2.2.2.1
  have f9 := hchi.2.2.2.2.2.2.2.2.1
  have f10 := hchi.2.2.2.2.2.2.2.2.2.1
  have f11 := hchi.2.2.2.2.2.2.2.2.2.2.1
  have f12 := hchi.2.2.2.2.2.2.2.2.2.2.2.1
  have f13 := hchi.2.2.2.2.2.2.2.2.2.2.2.2.1
  have f14 := hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have f15 := hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have f16 := hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have f17 := hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have f18 := hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have f19 := hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have f20 := hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have f21 := le_of_le_of_eq hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e1
  have f22 := le_of_le_of_eq hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e1
  have f23 := hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have f24 := hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have f25 := hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have f26 := hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have f27 := hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have f28 := hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have f29 := hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have f30 := hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have f31 := hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have d1 := le_of_le_of_eq hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e3
  have d2 := hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have d3 := le_of_le_of_eq hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e3
  have d4 := le_of_eq_of_le e2.symm hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have d5 := hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have d6 := hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have d7 := hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have d8 := hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have d9 := hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have d10 := hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have d11 := hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have m1 := hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have m4 := lt_of_lt_of_eq hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg (fun t : ℝ => t ^ 2 / 10 ^ 6) e4)
  have m5 := lt_of_lt_of_eq hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg (fun t : ℝ => t / 100) e4)
  have m6 := lt_of_lt_of_eq hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg (fun t : ℝ => t ^ 2 / 10 ^ 6) e4)
  have m7 := hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have m8 := lt_of_lt_of_eq hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg (fun t : ℝ => t / (100 * (1000000 * E.Δ))) e4)
  have m9 := hchi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have f4' : 10 ^ 6 * E.Δ * E.Λ < 1 / 10 ^ 5 := by
    have e6 : (10 : ℝ) ^ 6 = 1000000 := by norm_num
    have e5 : (1 : ℝ) / 10 ^ 5 = 1 / 100000 := by norm_num
    rw [e6, e5]
    exact hchi.2.2.2.1
  exact hS E.β₂ E.Δ hC S s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18
    f1 f2 f3 f4' f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25
    f26 f27 f28 f29 f30 f31 s2 s5 s6 s7 s8 s9 d1 d2 d3 d4 d5 d6 f23 d7 d8 f26 d9 d10 d11 m1
    m4 m5 m6 m7 m8 m9 hθ0 (r1_of_theta_le le_rfl hθ) hsep

end DifferentialGeometry.Geometry.Collapse

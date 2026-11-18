module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainNumbers
public import DifferentialGeometry.Geometry.Fibration.StageChainWithAdjustmentBound

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

def registerCadj (K : ℕ) : ℝ :=
  closedC₃Bound (earlyDataShared K)

theorem registerCadj_le (K : ℕ) :
    registerCadj K ≤ 1 / 1000 ∧ registerCadj K ≤ 1 / 100000 ∧
      registerCadj K ≤ 1 / (10 ^ 5 * ((earlyDataShared K).P + 1)) := by
  unfold registerCadj closedC₃Bound
  refine ⟨(min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)), ?_, ?_⟩
  · refine (min_le_right _ _).trans ((min_le_left _ _).trans (le_of_eq ?_))
    norm_num
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem earlyDataShared_Ω (K : ℕ) : (earlyDataShared K).Ω = gafGraphOmega :=
  rfl

private theorem profile_bound_RGC {c P q : ℝ} (hc : 0 < c) (hq : q ≤ P)
    (hsmall : c * (10 ^ 5 * (P + 1)) < 1) :
    (1 + 2 * q) * (5 / 4 * c) < 1 / 1000 := by
  have hle : (1 + 2 * q) * (5 / 4 * c) ≤ (1 + 2 * P) * (5 / 4 * c) :=
    mul_le_mul_of_nonneg_right (by linarith only [hq]) (by positivity)
  nlinarith only [hc, hsmall, hle]

private theorem double_error_bound_RGC {e Ω : ℝ} (hΩ : 1 ≤ Ω)
    (he : e < 1 / (200 * Ω)) : 2 * e < 1 / (48 * Ω) := by
  have hΩp : 0 < Ω := lt_of_lt_of_le zero_lt_one hΩ
  rw [lt_div_iff₀ (mul_pos (by norm_num) hΩp)] at he
  rw [lt_div_iff₀ (mul_pos (by norm_num) hΩp)]
  nlinarith only [he]

private theorem accuracy_half_bound_RGC {Ξ Ω : ℝ} (hΩ : 1 ≤ Ω)
    (hΞ : Ξ < 1 / (1000 * (Ω + 1))) : Ξ < 1 / (2 * Ω) := by
  exact hΞ.trans_le
    (one_div_le_one_div_of_le (by positivity) (by linarith only [hΩ]))

private theorem one_sheet_bounds_RGC {e Ξ Ω S R rx : ℝ} (hΩ : 1 ≤ Ω)
    (hS : 0 < S) (hR : 0 < R) (heS : e < S / 1000)
    (hΞ : Ξ < 1 / (1000 * (Ω + 1))) (hrx : 9 / 20 * S * R ≤ rx) :
    (2 * e + 25 / 12 * (1 + Ω) * Ξ * S) * R < S * R / 100 ∧
      S * R / 100 < rx / 4 := by
  have hΞΩ : (1 + Ω) * Ξ < 1 / 1000 := by
    have h := (lt_div_iff₀ (by positivity)).mp hΞ
    linarith only [h]
  have hprod := mul_lt_mul_of_pos_right hΞΩ hS
  have hsum : 2 * e + 25 / 12 * (1 + Ω) * Ξ * S < S / 100 := by
    nlinarith only [hS, heS, hprod]
  constructor
  · calc
      _ < (S / 100) * R := mul_lt_mul_of_pos_right hsum hR
      _ = _ := by ring
  · have hSR : 0 < S * R := mul_pos hS hR
    nlinarith only [hrx, hSR]

namespace ClosedStage

variable {K : ℕ} (st : ClosedStage (earlyDataShared K))

theorem c_two_bounds :
    st.c 2 < registerCadj K ∧ st.c 2 < 1 / 1000 ∧ st.c 2 < 1 / 100000 ∧
      (1 + 2 * cgpProfileBound) * (5 / 4 * st.c 2) < 1 / 1000 := by
  obtain ⟨h1, h2, h3⟩ := registerCadj_le K
  have hc : st.c 2 < registerCadj K := st.c₃_lt
  have hc0 := st.c_pos 2
  refine ⟨hc, hc.trans_le h1, hc.trans_le h2, ?_⟩
  have hP1 : 1 ≤ (earlyDataShared K).P := (earlyDataShared K).one_le_P
  have hPc : cgpProfileBound ≤ (earlyDataShared K).P :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hlt : st.c 2 * (10 ^ 5 * ((earlyDataShared K).P + 1)) < 1 := by
    have h := hc.trans_le h3
    rwa [lt_div_iff₀ (by positivity)] at h
  exact profile_bound_RGC hc0 hPc hlt

theorem choice :
    (∀ j, (earlyDataShared K).Ξ j (st.Γ j) < 1 / (1000 * (gafGraphOmega + 1)) ∧
      st.e j < st.Sig j / 1000 ∧ 2 * st.e j < 1 / (48 * gafGraphOmega)) ∧
    (∀ j (Rr rx : ℝ), 0 < Rr → 9 / 20 * st.Sig j * Rr ≤ rx →
      (2 * st.e j + 25 / 12 * (1 + gafGraphOmega) * (earlyDataShared K).Ξ j (st.Γ j) *
          st.Sig j) * Rr < st.Sig j * Rr / 100 ∧
        st.Sig j * Rr / 100 < rx / 4 ∧
        (earlyDataShared K).Ξ j (st.Γ j) < 1 / (2 * gafGraphOmega)) ∧
    (∀ j (ν : ℝ), ν ≤ st.e j → ν + st.e j ≤ 1 / (48 * gafGraphOmega)) ∧
    (∀ j, st.Sig j < (earlyDataShared K).Ξ j (st.Γ j) / 10000) ∧
    (∀ j, 0 ≤ stageCwAt st j) := by
  have hΩ : 1 ≤ gafGraphOmega := one_le_gafGraphOmega
  have hΞ : ∀ j, (earlyDataShared K).Ξ j (st.Γ j) < 1 / (1000 * (gafGraphOmega + 1)) := by
    intro j
    have h := st.Ξ_lt j
    unfold closedAccuracyBound at h
    rw [earlyDataShared_Ω] at h
    exact h.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have he : ∀ j, st.e j < 1 / (200 * gafGraphOmega) := by
    intro j
    have h := st.e_lt j
    unfold closedErrorBound at h
    rw [earlyDataShared_Ω] at h
    exact h.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h2e : ∀ j, 2 * st.e j < 1 / (48 * gafGraphOmega) := by
    intro j
    exact double_error_bound_RGC hΩ (he j)
  have hΞ2 : ∀ j, (earlyDataShared K).Ξ j (st.Γ j) < 1 / (2 * gafGraphOmega) := fun j =>
    accuracy_half_bound_RGC hΩ (hΞ j)
  refine ⟨fun j => ⟨hΞ j, (st.stage_bounds j).2.2.2.2.2.2.2.2.2.2.2.1, h2e j⟩,
    fun j Rr rx hR hrx => ⟨?_, ?_, hΞ2 j⟩, fun j ν hν => by linarith only [hν, h2e j],
    fun j => (st.stage_bounds j).2.2.2.2.2.1, stageCwAt_nonneg st⟩
  · exact (one_sheet_bounds_RGC hΩ (st.Sig_pos j) hR
      (st.stage_bounds j).2.2.2.2.2.2.2.2.2.2.2.1 (hΞ j) hrx).1
  · exact (one_sheet_bounds_RGC hΩ (st.Sig_pos j) hR
      (st.stage_bounds j).2.2.2.2.2.2.2.2.2.2.2.1 (hΞ j) hrx).2

theorem roughData {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
    [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {Kf : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs Kf σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz}
    (C : StageChain P.toLocalChartAtlas K (fun j => (earlyDataShared K).Ξ j (st.Γ j)) st.Γ
      st.Sig st.e st.c (stageCwAt st))
    (hT05 : circleGraphApproximation P (st.e 0)) (hE06 : edgeGraphApproximation P.toLocalChartAtlasWithSlimValueAndZeroShell (st.e 1))
    (hS04 : slimGraphApproximation P.toLocalChartAtlasWithSlimValueAndZeroShell (st.e 2)) : RoughStratumCharts C := by
  obtain ⟨hos, hone, hrank, hsig, hcw⟩ := st.choice
  exact ⟨hT05, hE06, hS04, hos, hone, hrank, hsig, hcw⟩

theorem roughData_withRegisterBound {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {Kf : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs Kf σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz}
    (C : StageChain P.toLocalChartAtlas K (fun j => (earlyDataShared K).Ξ j (st.Γ j)) st.Γ
      st.Sig st.e st.c (stageCwAt st))
    (hR : RoughStratumCharts C) : RoughChartOutputWithAdjustmentBound C (registerCadj K) :=
  { hR with
    c_lt_adj := st.c_two_bounds.1
    c_two_lt := st.c_two_bounds.2.1 }

end ClosedStage

namespace StageChainWithPlanes

def withRegisterBound {K : ℕ} (st : ClosedStage (earlyDataShared K)) {X : Type}
    [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {Kf : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs Kf σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz}
    (C : StageChainWithPlanes P K (fun j => (earlyDataShared K).Ξ j (st.Γ j)) st.Γ st.Sig st.e st.c
      (stageCwAt st)) :
    StageChainWithAdjustmentBound P K (fun j => (earlyDataShared K).Ξ j (st.Γ j)) st.Γ st.Sig st.e st.c
      (stageCwAt st) (registerCadj K) :=
  C.toStageChainWithAdjustmentBound (st.roughData_withRegisterBound C.toChain C.rough)

theorem withRegisterBound_toStageChainWithPlanes {K : ℕ} (st : ClosedStage (earlyDataShared K))
    {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {Kf : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs Kf σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz}
    (C : StageChainWithPlanes P K (fun j => (earlyDataShared K).Ξ j (st.Γ j)) st.Γ st.Sig st.e st.c
      (stageCwAt st)) :
    (C.withRegisterBound st).toStageChainWithPlanes = C :=
  rfl

end StageChainWithPlanes

end DifferentialGeometry.Geometry.Collapse

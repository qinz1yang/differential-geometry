module

public import DifferentialGeometry.Geometry.Collapse.BoundaryRequestParameters
public import DifferentialGeometry.Geometry.Collapse.BoundaryEarlyStaged
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryCollapseZeroSublevelThresholds

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem exists_boundaryEarlyChoices_staged (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) (t : Collapse.LocalChartFamilyTolerances)
    (ϑ : Fin 3 → ℝ) (hϑ : ∀ j, 0 < ϑ j) (c₃ : ℝ) (hc₃ : 0 ≤ c₃) (Pstar : ℝ) (hP : 1 ≤ Pstar)
    (N : ℕ) (hN : Collapse.supportCountBound + 1 ≤ N) (Rq : Collapse.LocalChartFamilyCollarScaleToleranceBounds) :
    ∃ E : BoundaryEarlyChoices K hK A hA, E.ϑ = ϑ ∧ E.c₃ = c₃ ∧ E.Pstar = Pstar ∧ E.N = N ∧
      ∃ P : Collapse.LocalChartFamilyParameters, P.toLocalChartFamilyTolerances = t ∧ Rq.toStagedRequests.Meets P ∧ 3 * P.βc ≤ P.β 2 ∧
        E.toBoundaryEarlyParams = P.toBdryParams := by
  let Θ := bdryThresholds K hK A hA
  let RqB := Rq.withBdryCaps (ϑ 2) (hϑ 2)
  have ha₂ : 0 < Θ.a₂ := Θ.a₂_pos
  have h0 := Θ.chain
  obtain ⟨p1, rfl, h1a, h1γ, e1, h⟩ :=
    Collapse.c14_stage_circ t ha₂ (RqB.γ_pos t) h0
  obtain ⟨p2, rfl, h2βc, h2γc, e2σ, e2Δ, h⟩ := Collapse.exists_collar_parameter_refinement p1
    (fun g => min (RqB.βc g.toLocalChartFamilyCircleParameters)
      (Collapse.c14β₂Value RqB g / 3))
    (fun g => lt_min (RqB.βc_pos _)
      (div_pos (Collapse.c14β₂Value_pos _ g) zero_lt_three))
    (RqB.γc_pos p1) h
  have h2 : p2.βc ≤ min p2.β₀ (min (RqB.β₂ p2.toGc)
      (min (1 / 10000000) (p2.γT / 20))) / 3 :=
    h2βc.trans (min_le_right _ _)
  obtain ⟨p3, rfl, h3β₂, h3v, h⟩ :=
    Collapse.exists_exclusion_parameter_refinement p2 (RqB.β₂_pos p2.toGc) h
  have h3βc : 3 * p3.βc ≤ p3.β₂ := by
    rw [h3v]
    linarith only [h2]
  obtain ⟨p4, rfl, h4Δ, e4τ, e4bc, h⟩ :=
    Collapse.c14_stage_scale p3 (RqB.Δ p3) h
  obtain ⟨p5, rfl, h5σc, h5ε, h5μ, h5τ, h5s, h5b', h5s', e5a, e5b, h⟩ := Collapse.c14_stage_edge p4
    (RqB.σc_pos p4) (RqB.ε_pos p4)
    (RqB.μ_pos p4) (RqB.τ_pos p4)
    (RqB.s_pos p4) (RqB.b'_pos p4)
    (RqB.s'_pos p4)
    (fun σc ε μ τ hσc hσcle hσclt hε hεlt hμ hμle hτ hτle hτsqrt hεle8 hμle8
      s b' s' hs hslt hsb' hss' hb' hs' hb'τ hs'τ => by
      obtain ⟨a₀, b₁, ha₀, hb₁, hσ⟩ := h σc ε μ τ hσc hσcle hσclt hε hεlt hμ hμle
        hτ hτle hτsqrt hεle8 hμle8 s b' s' hs hslt hsb' hss' hb' hs' hb'τ hs'τ
      exact ⟨a₀, b₁, ha₀, hb₁, fun σ hσpos hσa₂ hσthr hσa₀ =>
        hσ σ hσpos (hσa₂.trans_eq h1a) hσthr hσa₀⟩)
  obtain ⟨p6, rfl, h6Λ, e6w, h⟩ :=
    Collapse.c14_stage_lip p5 (RqB.Λ_pos p5) h
  obtain ⟨p7, rfl, h7w, e7bd, h⟩ :=
    Collapse.c14_stage_vol p6 (RqB.w_pos p6) h
  obtain ⟨p8, rfl, h8b, h⟩ :=
    Collapse.c14_stage_split p7 (RqB.b_pos p7) h
  obtain ⟨p9, rfl, h9σs, h9vs, e9b, h⟩ := Collapse.c14_stage_slim p8
    (RqB.σs_pos p8) (RqB.vs_pos p8)
    h
  obtain ⟨p10, rfl, h10ζ, h10β, h⟩ := Collapse.c14_stage_beta p9
    (RqB.ζ_pos p9) (RqB.β₁_pos p9)
    h
  obtain ⟨p11, rfl, h11cap, e11r, e11d, e11z⟩ :=
    Collapse.c14_stage_zero_dep p10 (RqB.cap_pos p10) h
  obtain ⟨P, rfl, h12T, h12e, -⟩ := Collapse.c14_stage p11
    (RqB.T p11) (RqB.e_pos p11)
    (Q := fun _ _ => True) (fun _ _ _ _ _ _ => trivial)
  have hM : RqB.toStagedRequests.Meets P :=
    ⟨h1γ, h2γc, h2βc.trans (min_le_left _ _), h3β₂, h4Δ, h5σc, h5ε, h5μ, h5τ, h5s, h5b', h5s',
      h6Λ, h7w, h8b, h9σs, h9vs, h10ζ, h10β, h11cap, h12T, h12e⟩
  obtain ⟨hMR, hw2, hvs8⟩ := Collapse.LocalChartFamilyCollarScaleToleranceBounds.meets_of_withBdryCaps hM
  have hcap := Collapse.boundaryVolumeCap_pos
  have hϑ2 := hϑ 2
  refine ⟨{ toBoundaryEarlyParams := P.toBdryParams
            γ_pos := P.γ_pos
            γ_lt := P.γ_lt
            βc_pos := P.βc_pos
            βc_lt := P.βc_lt
            γc_pos := P.γc_pos
            γc_lt := P.γc_lt
            β₂_pos := P.β₂_pos
            β₂_le := P.β₂_le.trans_eq e1
            β₂_lt := P.β₂_lt
            Δ_gt := P.Δ_gt
            Δ_ge := e2Δ.symm.trans_le P.Δ₀_le
            σc_pos := P.σc_pos
            σc_le := P.σc_le.trans_eq e2σ
            σc_lt := P.σc_lt
            ε_pos := P.ε_pos
            ε_lt := P.ε_lt
            μ_pos := P.μ_pos
            μ_le := P.μ_le
            τ_pos := P.τ_pos
            τ_le := P.τ_le.trans_eq e4τ
            τ_sqrt := P.τ_sqrt
            ε_le8 := P.ε_le8
            μ_le8 := P.μ_le8
            s_pos := P.s_pos
            s_lt := P.s_lt
            s_lt_b' := P.s_lt_b'
            s_lt_s' := P.s_lt_s'
            b'_lt := P.b'_lt
            s'_lt := P.s'_lt
            b'_lt_τ := P.b'_lt_τ
            s'_lt_τ := P.s'_lt_τ
            σ_pos := P.σ_pos
            σ_le_a₂ := P.σ_le_a₂.trans_eq h1a
            σ_le_thr := P.σ_le_thr
            σ_le_a₀ := P.σ_le_a₀.trans_eq e5a
            Λ_pos := P.Λ_pos
            Λ_c1 := P.Λ_c1
            Λ_c2 := P.Λ_c2
            Λ_c3 := P.Λ_c3
            budget := P.budget
            Λ_c5 := P.Λ_c5
            Λ_c6 := P.Λ_c6
            w_pos := P.w_pos
            w_lt := P.w_lt.trans_eq e6w
            w_lt_pi := P.w_lt_pi
            b_pos := P.b_pos
            b_lt_s := P.b_lt_s
            b_lt_bc₀ := P.b_lt_bc₀.trans_eq e4bc
            b_lt_b₁ := P.b_lt_b₁.trans_eq e5b
            b_inv := P.b_inv
            b_lt_bd₀ := P.b_lt_bd₀.trans_eq e7bd
            σs_pos := P.σs_pos
            σs_le := P.σs_le
            vs_pos := P.vs_pos
            β_two := P.β_two
            β₁_pos := P.β₁_pos
            β₁_lt_b₀ := P.β₁_lt_b₀.trans_eq e9b
            β₁_lt := P.β₁_lt
            β_three := P.β_three.le
            β₁_lt_ζ := P.β₁_lt_ζ
            ζ_lt := P.ζ_lt
            cap_pos := P.cap_pos
            T_pos := P.T_pos
            T_ge := (mul_le_mul_of_nonneg_left e11z.symm.le (by norm_num)).trans P.T_Λz
            e_pos := P.e_pos
            e_lt := P.e_lt
            ϑ := ϑ
            ϑ_pos := hϑ
            c₃ := c₃
            c₃_nonneg := hc₃
            Pstar := Pstar
            one_le_Pstar := hP
            N := N
            N_ge := hN
            w_lt_cap := hw2.trans_lt (half_lt_self hcap)
            vs_lt_ϑ := hvs8.trans_lt (by linarith only [hϑ2]) }, rfl, rfl, rfl, rfl, P, rfl, hMR,
    by rw [P.β_two]; exact h3βc, rfl⟩

theorem exists_bdry_staged_early_continuation (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) (t : Collapse.LocalChartFamilyTolerances)
    (ϑ : Fin 3 → ℝ) (hϑ : ∀ j, 0 < ϑ j) (c₃ : ℝ) (hc₃ : 0 ≤ c₃) (Pstar : ℝ) (hP : 1 ≤ Pstar)
    (N : ℕ) (hN : Collapse.supportCountBound + 1 ≤ N) (Rq : Collapse.LocalChartFamilyCollarScaleToleranceBounds) :
    ∃ E : BoundaryEarlyChoices K hK A hA, E.ϑ = ϑ ∧
      (∃ P : Collapse.LocalChartFamilyParameters, P.toLocalChartFamilyTolerances = t ∧ Rq.toStagedRequests.Meets P ∧
        E.toBoundaryEarlyParams = P.toBdryParams) ∧
      ∀ S : Collapse.BoundaryStandingSequence K A (bdryThresholds K hK A hA).δStar,
      ∃ V : ℝ, E.T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < E.δ' ∧ ∀ Lmax : ℝ, 0 < Lmax →
      ∀ βd εN : ℝ, 0 < βd → 0 < εN → ∀ᶠ n in atTop,
        @Collapse.BoundaryCollarCompletionWithOrientation (S.W n) (S.conn n) (S.g n) K A
          (Collapse.boundaryCounterexampleRatio S.δ₀ (n + 1)) (S.B n) ((n + 1 : ℕ) : ℝ) E.Λ E.w E.β E.Δ
          E.σs E.σc E.μ E.b E.s E.b' E.s' E.ε E.γc E.βc Lmax E.τ E.γ δ E.εr E.e E.T V E.vs E.ζ
          E.Λz βd εN := by
  obtain ⟨E, hϑE, -, -, -, P, hPt, hM, -, hEP⟩ :=
    exists_boundaryEarlyChoices_staged K hK A hA t ϑ hϑ c₃ hc₃ Pstar hP N hN Rq
  exact ⟨E, hϑE, ⟨P, hPt, hM, hEP⟩, fun S => bdry_early_continuation E S⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

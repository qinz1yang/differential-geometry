module

public import DifferentialGeometry.Geometry.Collapse.BoundaryParameterThresholds
public import DifferentialGeometry.Analysis.Logic.Dite
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryCollapseZeroSublevels

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

namespace BoundaryEarlyOver

variable {Θ : Collapse.BoundaryParameterThresholds}

end BoundaryEarlyOver

attribute [local instance] Collapse.BoundaryStandingSequence.conn

theorem exists_bdryThresholds (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) :
    ∃ Θ : Collapse.BoundaryParameterThresholds, ∀ (E : Collapse.BoundaryEarlyOver Θ)
      (S : Collapse.BoundaryStandingSequence K A Θ.δStar),
      ∃ V : ℝ, E.T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < E.δ' ∧ ∀ Lmax : ℝ, 0 < Lmax →
      ∀ βd εN : ℝ, 0 < βd → 0 < εN → ∀ᶠ n in atTop,
        Collapse.BoundaryCollarCompletionWithOrientation (S.W n) (S.g n) K A (Collapse.boundaryCounterexampleRatio S.δ₀ (n + 1))
          (S.B n) ((n + 1 : ℕ) : ℝ) E.Λ E.w E.β E.Δ E.σs E.σc E.μ E.b E.s E.b' E.s' E.ε E.γc E.βc
          Lmax E.τ E.γ δ E.εr E.e E.T V E.vs E.ζ E.Λz βd εN := by
  classical
  obtain ⟨δStar, hδStar, a₂, ha₂, hP⟩ := boundary_decomposition_zero_sublevels_succ K hK A hA
  let C1 : ℝ → Prop := fun γ => 0 < γ ∧ γ < 1 / 10
  have hP1 : ∀ (γ : ℝ) (hc : C1 γ), _ := fun γ hc => hP γ hc.1 hc.2
  have hS1 := fun (γ : ℝ) (hc : C1 γ) => Classical.choose_spec (hP1 γ hc)
  let β₀ (γ : ℝ) (hc : C1 γ) := Classical.choose (hP1 γ hc)
  have hβ₀ := fun (γ : ℝ) (hc : C1 γ) => (hS1 γ hc).1
  have hβ₀a := fun (γ : ℝ) (hc : C1 γ) => (hS1 γ hc).2.1
  have hP := fun (γ : ℝ) (hc : C1 γ) => (hS1 γ hc).2.2
  let B0 : ℝ → ℝ := fun γ => if hc : C1 γ then β₀ γ hc else a₂
  let C2 : Collapse.BdryParamsCollar → Prop := fun p =>
    C1 p.γ ∧ (0 < p.βc ∧ p.βc < p.γc / 1000 ∧ 0 < p.γc ∧ p.γc < 1 / 100)
  have hP2 : ∀ (p : Collapse.BdryParamsCollar) (hc : C2 p), _ := fun p hc =>
    hP p.γ hc.1 p.βc p.γc hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2
  have hS2 := fun (p : Collapse.BdryParamsCollar) (hc : C2 p) =>
    Classical.choose_spec (hP2 p hc)
  let σ₀ (p : Collapse.BdryParamsCollar) (hc : C2 p) := Classical.choose (hP2 p hc)
  have hσ₀ := fun (p : Collapse.BdryParamsCollar) (hc : C2 p) => (hS2 p hc).1
  have hS2b := fun (p : Collapse.BdryParamsCollar) (hc : C2 p) => (hS2 p hc).2
  let Δ₀ (p : Collapse.BdryParamsCollar) (hc : C2 p) := Classical.choose (hS2b p hc)
  have hS2c := fun (p : Collapse.BdryParamsCollar) (hc : C2 p) =>
    Classical.choose_spec (hS2b p hc)
  have hΔ₀ := fun (p : Collapse.BdryParamsCollar) (hc : C2 p) => (hS2c p hc).1
  have hP := fun (p : Collapse.BdryParamsCollar) (hc : C2 p) => (hS2c p hc).2
  let S0 : Collapse.BdryParamsCollar → ℝ := fun p => if hc : C2 p then σ₀ p hc else 1
  let D0 : Collapse.BdryParamsCollar → ℝ := fun p => if hc : C2 p then Δ₀ p hc else 1
  let C3 : Collapse.BdryParamsScale → Prop := fun p =>
    C2 p.toBdryParamsCollar ∧ (0 < p.β₂ ∧ p.β₂ ≤ B0 p.γ ∧ p.β₂ < 1 / 100 ∧
      100 / p.β₂ < p.Δ ∧ D0 p.toBdryParamsCollar ≤ p.Δ)
  have hP3 : ∀ (p : Collapse.BdryParamsScale) (hc : C3 p), _ := fun p hc =>
    hP p.toBdryParamsCollar hc.1 p.β₂ p.Δ hc.2.1
      ((hc.2.2.1).trans_eq (dite_eq_left hc.1.1)) hc.2.2.2.1 hc.2.2.2.2.1
      ((dite_eq_left hc.1).symm.trans_le hc.2.2.2.2.2)
  have hS3 := fun (p : Collapse.BdryParamsScale) (hc : C3 p) =>
    Classical.choose_spec (hP3 p hc)
  let τ₀ (p : Collapse.BdryParamsScale) (hc : C3 p) := Classical.choose (hP3 p hc)
  have hτ₀ := fun (p : Collapse.BdryParamsScale) (hc : C3 p) => (hS3 p hc).1
  have hS3b := fun (p : Collapse.BdryParamsScale) (hc : C3 p) => (hS3 p hc).2
  let bc₀ (p : Collapse.BdryParamsScale) (hc : C3 p) := Classical.choose (hS3b p hc)
  have hS3c := fun (p : Collapse.BdryParamsScale) (hc : C3 p) =>
    Classical.choose_spec (hS3b p hc)
  have hbc₀ := fun (p : Collapse.BdryParamsScale) (hc : C3 p) => (hS3c p hc).1
  have hP := fun (p : Collapse.BdryParamsScale) (hc : C3 p) => (hS3c p hc).2
  let T0 : Collapse.BdryParamsScale → ℝ := fun p => if hc : C3 p then τ₀ p hc else 1
  let BC : Collapse.BdryParamsScale → ℝ := fun p => if hc : C3 p then bc₀ p hc else 1
  let C4 : Collapse.BdryParamsEdge → Prop := fun p =>
    C3 p.toBdryParamsScale ∧
    (0 < p.σc ∧ p.σc ≤ S0 p.toBdryParamsCollar ∧ p.σc < 1 ∧ 0 < p.ε ∧ p.ε < 1 / 100 ∧
      0 < p.μ ∧ p.μ ≤ 1 / 1000000 ∧ 0 < p.τ ∧ p.τ ≤ T0 p.toBdryParamsScale ∧
      140 * Real.sqrt p.τ < p.ε ^ 2 / 20 ∧ p.ε ≤ 1 / 10 ^ 8 ∧ p.μ ≤ 1 / 10 ^ 8) ∧
    (0 < p.s ∧ p.s < 1 / 100 ∧ p.s < p.b' / 100000 ∧ p.s < p.s' / 100000 ∧
      p.b' < 1 / (1000000 * p.Δ) ∧ p.s' < 1 / (1000000 * p.Δ) ∧
      p.b' < p.τ * p.Δ / 1000000000 ∧ p.s' < p.τ * p.Δ / 1000000000)
  have hP4 : ∀ (p : Collapse.BdryParamsEdge) (hc : C4 p), _ := fun p hc =>
    hP p.toBdryParamsScale hc.1 p.σc p.ε p.μ p.τ hc.2.1.1
      ((hc.2.1.2.1).trans_eq (dite_eq_left hc.1.1)) hc.2.1.2.2.1 hc.2.1.2.2.2.1
      hc.2.1.2.2.2.2.1 hc.2.1.2.2.2.2.2.1 hc.2.1.2.2.2.2.2.2.1 hc.2.1.2.2.2.2.2.2.2.1
      ((hc.2.1.2.2.2.2.2.2.2.2.1).trans_eq (dite_eq_left hc.1))
      hc.2.1.2.2.2.2.2.2.2.2.2.1 hc.2.1.2.2.2.2.2.2.2.2.2.2.1 hc.2.1.2.2.2.2.2.2.2.2.2.2.2
      p.s p.b' p.s' hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1
      hc.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2
  have hS4 := fun (p : Collapse.BdryParamsEdge) (hc : C4 p) => Classical.choose_spec (hP4 p hc)
  let a₀ (p : Collapse.BdryParamsEdge) (hc : C4 p) := Classical.choose (hP4 p hc)
  let b₁ (p : Collapse.BdryParamsEdge) (hc : C4 p) := Classical.choose (hS4 p hc)
  have hS4b := fun (p : Collapse.BdryParamsEdge) (hc : C4 p) =>
    Classical.choose_spec (hS4 p hc)
  have ha₀ := fun (p : Collapse.BdryParamsEdge) (hc : C4 p) => (hS4b p hc).1
  have hb₁ := fun (p : Collapse.BdryParamsEdge) (hc : C4 p) => (hS4b p hc).2.1
  have hP := fun (p : Collapse.BdryParamsEdge) (hc : C4 p) => (hS4b p hc).2.2
  let A0 : Collapse.BdryParamsEdge → ℝ := fun p => if hc : C4 p then a₀ p hc else 1
  let B1 : Collapse.BdryParamsEdge → ℝ := fun p => if hc : C4 p then b₁ p hc else 1
  let C5 : Collapse.BdryParamsLip → Prop := fun p =>
    C4 p.toBdryParamsEdge ∧
    (0 < p.σ ∧ p.σ ≤ a₂ ∧ p.σ ≤ Collapse.threeSplittingExclusionThreshold.{0, 0} ∧
      p.σ ≤ A0 p.toBdryParamsEdge) ∧
    (0 < p.Λ ∧ p.Δ * p.Λ * 2000000 ≤ 1 / 100 ∧ p.Λ < 1 / (1000000 * p.Δ) ∧
      100 * p.Δ * p.Λ ≤ 1 / 1000000 ∧
      2 * p.ε + 300 * p.Δ * p.Λ + Real.sqrt (504000 / p.Δ + 3780 * p.τ) < p.γc / 1000 ∧
      p.Λ < p.s' / (100000000 * p.Δ ^ 2) ∧ 100 * p.Δ * p.Λ ≤ 1 / 10 ^ 8)
  have hP5 : ∀ (p : Collapse.BdryParamsLip) (hc : C5 p), _ := fun p hc =>
    hP p.toBdryParamsEdge hc.1 p.σ hc.2.1.1 hc.2.1.2.1 hc.2.1.2.2.1
      ((hc.2.1.2.2.2).trans_eq (dite_eq_left hc.1)) p.Λ hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1
      hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2
  have hS5 := fun (p : Collapse.BdryParamsLip) (hc : C5 p) => Classical.choose_spec (hP5 p hc)
  let w₀ (p : Collapse.BdryParamsLip) (hc : C5 p) := Classical.choose (hP5 p hc)
  have hw₀ := fun (p : Collapse.BdryParamsLip) (hc : C5 p) => (hS5 p hc).1
  have hP := fun (p : Collapse.BdryParamsLip) (hc : C5 p) => (hS5 p hc).2
  let W0 : Collapse.BdryParamsLip → ℝ := fun p => if hc : C5 p then w₀ p hc else 1
  let C6 : Collapse.BdryParamsVol → Prop := fun p =>
    C5 p.toBdryParamsLip ∧
    (0 < p.w ∧ p.w < W0 p.toBdryParamsLip ∧ p.w < 4 * Real.pi / 3)
  have hP6 : ∀ (p : Collapse.BdryParamsVol) (hc : C6 p), _ := fun p hc =>
    hP p.toBdryParamsLip hc.1 p.w hc.2.1 ((hc.2.2.1).trans_eq (dite_eq_left hc.1))
      hc.2.2.2
  have hS6 := fun (p : Collapse.BdryParamsVol) (hc : C6 p) => Classical.choose_spec (hP6 p hc)
  let bd₀ (p : Collapse.BdryParamsVol) (hc : C6 p) := Classical.choose (hP6 p hc)
  have hbd₀ := fun (p : Collapse.BdryParamsVol) (hc : C6 p) => (hS6 p hc).1
  have hP := fun (p : Collapse.BdryParamsVol) (hc : C6 p) => (hS6 p hc).2
  let BD : Collapse.BdryParamsVol → ℝ := fun p => if hc : C6 p then bd₀ p hc else 1
  let C7 : Collapse.BdryParamsSlim → Prop := fun p =>
    C6 p.toBdryParamsVol ∧
    (0 < p.b ∧ p.b < p.s / 100000 ∧ p.b < BC p.toBdryParamsScale ∧
      p.b < B1 p.toBdryParamsEdge ∧ 100 * p.Δ < p.b⁻¹ ∧ p.b < BD p.toBdryParamsVol) ∧
    (0 < p.σs ∧ p.σs ≤ 1 / 100 ∧ 0 < p.vs)
  have hP7 : ∀ (p : Collapse.BdryParamsSlim) (hc : C7 p), _ := fun p hc =>
    hP p.toBdryParamsVol hc.1 p.b hc.2.1.1 hc.2.1.2.1
      ((hc.2.1.2.2.1).trans_eq (dite_eq_left hc.1.1.1.1))
      ((hc.2.1.2.2.2.1).trans_eq (dite_eq_left hc.1.1.1)) hc.2.1.2.2.2.2.1
      ((hc.2.1.2.2.2.2.2).trans_eq (dite_eq_left hc.1)) p.σs p.vs hc.2.2.1 hc.2.2.2.1
      hc.2.2.2.2
  have hS7 := fun (p : Collapse.BdryParamsSlim) (hc : C7 p) => Classical.choose_spec (hP7 p hc)
  let b₀ (p : Collapse.BdryParamsSlim) (hc : C7 p) := Classical.choose (hP7 p hc)
  have hb₀ := fun (p : Collapse.BdryParamsSlim) (hc : C7 p) => (hS7 p hc).1
  have hP := fun (p : Collapse.BdryParamsSlim) (hc : C7 p) => (hS7 p hc).2
  let BZ : Collapse.BdryParamsSlim → ℝ := fun p => if hc : C7 p then b₀ p hc else 1
  let C8 : Collapse.BdryParamsZero → Prop := fun p =>
    C7 p.toBdryParamsSlim ∧
    (p.β 2 = p.β₂ ∧ 0 < p.β 1 ∧ p.β 1 < BZ p.toBdryParamsSlim ∧ p.β 1 < 1 ∧
      p.β 3 ≤ Collapse.threeSplittingExclusionThreshold.{0, 0}) ∧
    (p.β 1 < p.ζ ∧ p.ζ < 1 ∧ 0 < p.cap)
  have hP8 : ∀ (p : Collapse.BdryParamsZero) (hc : C8 p), _ := fun p hc =>
    hP p.toBdryParamsSlim hc.1 p.β hc.2.1.1 hc.2.1.2.1
      ((hc.2.1.2.2.1).trans_eq (dite_eq_left hc.1)) hc.2.1.2.2.2.1 hc.2.1.2.2.2.2 p.ζ p.cap
      hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2
  have hS8 := fun (p : Collapse.BdryParamsZero) (hc : C8 p) => Classical.choose_spec (hP8 p hc)
  let εr (p : Collapse.BdryParamsZero) (hc : C8 p) := Classical.choose (hP8 p hc)
  let δ' (p : Collapse.BdryParamsZero) (hc : C8 p) := Classical.choose (hS8 p hc)
  have hS8b := fun (p : Collapse.BdryParamsZero) (hc : C8 p) =>
    Classical.choose_spec (hS8 p hc)
  let Λ' (p : Collapse.BdryParamsZero) (hc : C8 p) := Classical.choose (hS8b p hc)
  have hS8c := fun (p : Collapse.BdryParamsZero) (hc : C8 p) =>
    Classical.choose_spec (hS8b p hc)
  have hεr := fun (p : Collapse.BdryParamsZero) (hc : C8 p) => (hS8c p hc).1
  have hεr4 := fun (p : Collapse.BdryParamsZero) (hc : C8 p) => (hS8c p hc).2.1
  have hεrcap := fun (p : Collapse.BdryParamsZero) (hc : C8 p) => (hS8c p hc).2.2.1
  have hδ' := fun (p : Collapse.BdryParamsZero) (hc : C8 p) => (hS8c p hc).2.2.2.1
  have hΛ' := fun (p : Collapse.BdryParamsZero) (hc : C8 p) => (hS8c p hc).2.2.2.2.1
  have hP := fun (p : Collapse.BdryParamsZero) (hc : C8 p) => (hS8c p hc).2.2.2.2.2
  let ER : Collapse.BdryParamsZero → ℝ := fun p =>
    if hc : C8 p then εr p hc else if 0 < p.cap then min (1 / 8) (p.cap / 2) else 1 / 8
  let DP : Collapse.BdryParamsZero → ℝ := fun p => if hc : C8 p then δ' p hc else 1
  let LZ : Collapse.BdryParamsZero → ℝ := fun p => if hc : C8 p then Λ' p hc else 1
  have hnum8pos : (0 : ℝ) < 1 / 8 := by norm_num
  have hnum8lt : (1 : ℝ) / 8 < 1 / 4 := by norm_num
  have hERpos : ∀ p, 0 < ER p := fun p => by
    refine DifferentialGeometry.Analysis.dite_mem_of_both (fun x => 0 < x) (fun hc => hεr p hc) ?_
    split_ifs with h
    · exact lt_min hnum8pos (half_pos h)
    · exact hnum8pos
  have hERlt : ∀ p, ER p < 1 / 4 := fun p => by
    refine DifferentialGeometry.Analysis.dite_mem_of_both (fun x => x < 1 / 4) (fun hc => hεr4 p hc) ?_
    split_ifs
    · exact (min_le_left _ _).trans_lt hnum8lt
    · exact hnum8lt
  have hERcap : ∀ p : Collapse.BdryParamsZero, 0 < p.cap → ER p < p.cap := fun p hcap => by
    refine DifferentialGeometry.Analysis.dite_mem_of_both (fun x => x < p.cap) (fun hc => hεrcap p hc) ?_
    show (if 0 < p.cap then min (1 / 8) (p.cap / 2) else 1 / 8) < p.cap
    rw [ite_eq_left hcap]
    exact (min_le_right _ _).trans_lt (half_lt_self hcap)
  refine ⟨⟨δStar, a₂, B0, S0, D0, T0, BC, A0, B1, W0, BD, BZ, ER, DP, LZ, hδStar, ha₂,
    fun γ => DifferentialGeometry.Analysis.dite_mem_of_both (fun x => 0 < x) (hβ₀ γ) ha₂,
    fun γ => DifferentialGeometry.Analysis.dite_mem_of_both (fun x => x ≤ a₂) (hβ₀a γ) le_rfl,
    fun p => DifferentialGeometry.Analysis.dite_mem_of_both (fun x => 0 < x) (hσ₀ p) one_pos,
    fun p => DifferentialGeometry.Analysis.dite_mem_of_both (fun x => 0 < x) (hΔ₀ p) one_pos,
    fun p => DifferentialGeometry.Analysis.dite_mem_of_both (fun x => 0 < x) (hτ₀ p) one_pos,
    fun p => DifferentialGeometry.Analysis.dite_mem_of_both (fun x => 0 < x) (hbc₀ p) one_pos,
    fun p => DifferentialGeometry.Analysis.dite_mem_of_both (fun x => 0 < x) (ha₀ p) one_pos,
    fun p => DifferentialGeometry.Analysis.dite_mem_of_both (fun x => 0 < x) (hb₁ p) one_pos,
    fun p => DifferentialGeometry.Analysis.dite_mem_of_both (fun x => 0 < x) (hw₀ p) one_pos,
    fun p => DifferentialGeometry.Analysis.dite_mem_of_both (fun x => 0 < x) (hbd₀ p) one_pos,
    fun p => DifferentialGeometry.Analysis.dite_mem_of_both (fun x => 0 < x) (hb₀ p) one_pos,
    hERpos, hERlt, hERcap,
    fun p => DifferentialGeometry.Analysis.dite_mem_of_both (fun x => 0 < x) (hδ' p) one_pos,
    fun p => DifferentialGeometry.Analysis.dite_mem_of_both (fun x => 0 < x) (hΛ' p) one_pos⟩, fun E S => ?_⟩
  have hc1 : C1 E.γ := ⟨E.γ_pos, E.γ_lt⟩
  have hc2 : C2 E.toBdryParamsCollar := ⟨hc1, E.βc_pos, E.βc_lt, E.γc_pos, E.γc_lt⟩
  have hc3 : C3 E.toBdryParamsScale := ⟨hc2, E.β₂_pos, E.β₂_le, E.β₂_lt, E.Δ_gt, E.Δ_ge⟩
  have hc4 : C4 E.toBdryParamsEdge :=
    ⟨hc3, ⟨E.σc_pos, E.σc_le, E.σc_lt, E.ε_pos, E.ε_lt, E.μ_pos, E.μ_le, E.τ_pos, E.τ_le,
      E.τ_sqrt, E.ε_le8, E.μ_le8⟩,
      ⟨E.s_pos, E.s_lt, E.s_lt_b', E.s_lt_s', E.b'_lt, E.s'_lt, E.b'_lt_τ, E.s'_lt_τ⟩⟩
  have hc5 : C5 E.toBdryParamsLip :=
    ⟨hc4, ⟨E.σ_pos, E.σ_le_a₂, E.σ_le_thr, E.σ_le_a₀⟩,
      ⟨E.Λ_pos, E.Λ_c1, E.Λ_c2, E.Λ_c3, E.budget, E.Λ_c5, E.Λ_c6⟩⟩
  have hc6 : C6 E.toBdryParamsVol := ⟨hc5, E.w_pos, E.w_lt, E.w_lt_pi⟩
  have hc7 : C7 E.toBdryParamsSlim :=
    ⟨hc6, ⟨E.b_pos, E.b_lt_s, E.b_lt_bc₀, E.b_lt_b₁, E.b_inv, E.b_lt_bd₀⟩,
      ⟨E.σs_pos, E.σs_le, E.vs_pos⟩⟩
  have hc8 : C8 E.toBdryParamsZero :=
    ⟨hc7, ⟨E.β_two, E.β₁_pos, E.β₁_lt_b₀, E.β₁_lt, E.β_three⟩, ⟨E.β₁_lt_ζ, E.ζ_lt, E.cap_pos⟩⟩
  have eLZ : LZ E.toBdryParamsZero = Λ' E.toBdryParamsZero hc8 := dite_eq_left hc8
  have hT : 20 * Λ' E.toBdryParamsZero hc8 ≤ E.T := by
    simpa only [← eLZ] using E.T_ge
  obtain ⟨V, hTV, δ, hδ, hδδ', hev⟩ := hP E.toBdryParamsZero hc8 E.T E.T_pos hT E.e E.e_pos
    E.e_lt S.δ₀ S.δ₀_pos S.δ₀_le S.W S.g S.B S.coll S.der
  have eDP : E.δ' = δ' E.toBdryParamsZero hc8 := dite_eq_left hc8
  have eER : E.εr = εr E.toBdryParamsZero hc8 := dite_eq_left hc8
  have eΛz : E.Λz = Λ' E.toBdryParamsZero hc8 := dite_eq_left hc8
  refine ⟨V, hTV, δ, hδ, hδδ'.trans_eq eDP.symm, fun Lmax hLmax βd εN hβd hεN => ?_⟩
  simpa only [eER, eΛz] using hev Lmax hLmax βd εN hβd hεN

def bdryThresholds (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) :
    Collapse.BoundaryParameterThresholds :=
  Classical.choose (exists_bdryThresholds K hK A hA)

abbrev BoundaryEarlyChoices (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) : Type :=
  Collapse.BoundaryEarlyOver (bdryThresholds K hK A hA)

theorem bdry_early_continuation {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w}
    (E : BoundaryEarlyChoices K hK A hA)
    (S : Collapse.BoundaryStandingSequence K A (bdryThresholds K hK A hA).δStar) :
    ∃ V : ℝ, E.T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < E.δ' ∧ ∀ Lmax : ℝ, 0 < Lmax →
      ∀ βd εN : ℝ, 0 < βd → 0 < εN → ∀ᶠ n in atTop,
        Collapse.BoundaryCollarCompletionWithOrientation (S.W n) (S.g n) K A (Collapse.boundaryCounterexampleRatio S.δ₀ (n + 1))
          (S.B n) ((n + 1 : ℕ) : ℝ) E.Λ E.w E.β E.Δ E.σs E.σc E.μ E.b E.s E.b' E.s' E.ε E.γc E.βc
          Lmax E.τ E.γ δ E.εr E.e E.T V E.vs E.ζ E.Λz βd εN :=
  Classical.choose_spec (exists_bdryThresholds K hK A hA) E S

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

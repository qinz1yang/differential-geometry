import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartPacketsC14Staged
import DifferentialGeometry.Geometry.Fibration.CircleGramExternalApplications
import DifferentialGeometry.Geometry.Fibration.EdgeZeroComparisonApplications
import DifferentialGeometry.Geometry.Fibration.ZeroConstantComparison

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

local instance instMetricN_FAM2b {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
    (P : LocalChartPackets X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedN_FAM2b {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
    (P : LocalChartPackets X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricC_FAM2b {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
    (P : LocalChartPackets X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem C14PreScale.one_le_Δ (p : C14PreScale) : 1 ≤ p.Δ := by
  linarith [p.Δ_gt6]

theorem C14PreScale.Δ_pos (p : C14PreScale) : 0 < p.Δ := by
  linarith [p.Δ_gt6]

theorem C14PreExcl.β₂_lt6 (p : C14PreExcl) : p.β₂ < 1 / 1000000 :=
  p.β₂_le7.trans_lt (by norm_num)

theorem C14PreExcl.β₂_lt_one (p : C14PreExcl) : p.β₂ < 1 :=
  p.β₂_lt.trans (by norm_num)

theorem C14Tol.slimZeroAccuracy_pos (t : C14Tol) : 0 < t.θs ^ 2 / (2 * 10 ^ 6) := by
  have := t.θs_pos
  positivity

theorem C14Tol.slimZeroAccuracy_lt (t : C14Tol) : t.θs ^ 2 / (2 * 10 ^ 6) < t.θs ^ 2 / 10 ^ 6 := by
  have : 0 < t.θs ^ 2 := by have := t.θs_pos; positivity
  apply div_lt_div_of_pos_left this (by positivity) (by norm_num)

theorem threeSplittingExclusionThreshold_div_three_pos_and_lt_one :
    0 < threeSplittingExclusionThreshold.{0, 0} / 3 ∧
      threeSplittingExclusionThreshold.{0, 0} / 3 < 1 := by
  have h0 := threeSplittingExclusionThreshold_pos.{0, 0}
  have h1 := threeSplittingExclusionThreshold_lt.{0, 0}
  constructor <;> linarith

def sgp03Lc (p : C14PreScale) : ℝ :=
  (zero_derivative_value_comparison_row (C14PreScale.one_le_Δ p) p.β₂_pos
    (C14PreExcl.β₂_lt_one p.toC14PreExcl) p.θs_pos p.θs_lt
    (C14Tol.slimZeroAccuracy_pos p.toC14Tol) (C14Tol.slimZeroAccuracy_lt p.toC14Tol)).choose

def sgp03η₀ (p : C14PreScale) : ℝ :=
  (zero_derivative_value_comparison_row (C14PreScale.one_le_Δ p) p.β₂_pos
    (C14PreExcl.β₂_lt_one p.toC14PreExcl) p.θs_pos p.θs_lt
    (C14Tol.slimZeroAccuracy_pos p.toC14Tol) (C14Tol.slimZeroAccuracy_lt p.toC14Tol)).choose_spec.choose

theorem sgp03η₀_pos (p : C14PreScale) : 0 < sgp03η₀ p :=
  (zero_derivative_value_comparison_row (C14PreScale.one_le_Δ p) p.β₂_pos
    (C14PreExcl.β₂_lt_one p.toC14PreExcl) p.θs_pos p.θs_lt
    (C14Tol.slimZeroAccuracy_pos p.toC14Tol)
    (C14Tol.slimZeroAccuracy_lt p.toC14Tol)).choose_spec.choose_spec.2.1

def sgp03StagedRq : C14StagedRequests :=
  { C14StagedRequests.trivial with
    σs := fun p => p.θs ^ 2 / (2 * 10 ^ 6)
    vs := fun p => p.θs / 200
    ζ := fun p => min (p.θs ^ 2 / (2 * 10 ^ 6)) (1 / (200 * (1000000 * p.Δ)))
    β₁ := fun p => sgp03η₀ p.toC14PreScale
    cap := fun p => p.θs / (100 * (1000000 * p.Δ))
    Lmax := fun P _ => sgp03Lc P.toC14PreScale
    σs_pos := fun p => C14Tol.slimZeroAccuracy_pos p.toC14Tol
    vs_pos := fun p => by have := p.θs_pos; positivity
    ζ_pos := fun p => by
      have := p.θs_pos
      have := C14PreScale.Δ_pos p.toC14PreScale
      positivity
    β₁_pos := fun p => sgp03η₀_pos p.toC14PreScale
    cap_pos := fun p => by
      have := p.θs_pos
      have := C14PreScale.Δ_pos p.toC14PreScale
      positivity }

theorem C14Pre.slim_zero_comparison (P : C14Pre) (hP : sgp03StagedRq.Meets P)
    {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {K : ℕ} {Lmax δ V : ℝ}
    (F : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ P.Λ P.β P.Δ P.σs K P.σc P.μ P.b P.s P.b' P.s'
      P.ε P.γc P.βc Lmax P.τ P.γ δ P.εr P.e P.T V P.vs P.ζ P.Λz)
    (hL : sgp03StagedRq.Lmax P V ≤ Lmax) :
    ∀ i (hi : i ∈ F.slim.centres), ∀ k (hk : k ∈ F.zero.centres),
      (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
        ((F.zero.zero k hk).radial y)) ∩ ball i (95 / 100 * (1000000 * P.Δ) * ρ i)).Nonempty →
      ∃ a₀ : ℝ, (a₀ = 1 ∨ a₀ = -1) ∧
        (∀ x ∈ ball i (30 * (1000000 * P.Δ) * ρ i),
          |(ρ i)⁻¹ * (dist k x - dist k i) - a₀ * sgpRaw F.slim i x| <
            P.θs ^ 2 / (2 * 10 ^ 6)) ∧
        (∀ x ∈ ball i (95 / 100 * (1000000 * P.Δ) * ρ i), ∀ w : TangentSpace 𝓘(ℝ, E3) x,
          |(F.zero.zero k hk).radius / ρ i *
              mvfderiv 𝓘(ℝ, E3) (F.zero.zero k hk).radial x w -
            a₀ * mvfderiv 𝓘(ℝ, E3) (F.slim.centre i hi).coord x w| ≤
            P.θs * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w)) ∧
        ∀ x ∈ ball i (95 / 100 * (1000000 * P.Δ) * ρ i),
          |(F.zero.zero k hk).radius / ρ i * (F.zero.zero k hk).radial x -
            (a₀ * (F.slim.centre i hi).coord x +
              (F.zero.zero k hk).radius / ρ i * (F.zero.zero k hk).radial i)| < P.θs := by
  have hspec := (zero_derivative_value_comparison_row (C14PreScale.one_le_Δ P.toC14PreScale) P.β₂_pos
    (C14PreExcl.β₂_lt_one P.toC14PreExcl) P.θs_pos P.θs_lt
    (C14Tol.slimZeroAccuracy_pos P.toC14Tol)
    (C14Tol.slimZeroAccuracy_lt P.toC14Tol)).choose_spec.choose_spec.2.2
  have hΔ := C14PreScale.Δ_pos P.toC14PreScale
  have hθ := P.θs_pos
  have hθ2 : 0 < P.θs ^ 2 := by positivity
  have hσs : P.σs < P.θs ^ 2 / 10 ^ 6 :=
    hP.σs_le.trans_lt (C14Tol.slimZeroAccuracy_lt P.toC14Tol)
  have hvs : P.vs < P.θs / 100 := by
    have h : P.vs ≤ P.θs / 200 := hP.vs_le
    linarith
  have hζ : P.ζ ≤ min (P.θs ^ 2 / (2 * 10 ^ 6)) (1 / (200 * (1000000 * P.Δ))) := hP.ζ_le
  have hζ0 : 0 < P.ζ := P.β₁_pos.trans P.β₁_lt_ζ
  have hζθ : P.ζ < P.θs ^ 2 / 10 ^ 6 :=
    (hζ.trans (min_le_left _ _)).trans_lt (C14Tol.slimZeroAccuracy_lt P.toC14Tol)
  have hζL : P.ζ < 1 / (100 * (1000000 * P.Δ)) := by
    refine (hζ.trans (min_le_right _ _)).trans_lt ?_
    rw [div_lt_div_iff_of_pos_left one_pos (by positivity) (by positivity)]
    nlinarith
  have hεr : P.εr < P.θs / (100 * (1000000 * P.Δ)) := P.εr_lt_cap.trans_le hP.cap_le
  exact hspec X g hmetric ρ hρ P.Λ P.β P.σs K P.σc P.μ P.b P.s P.b' P.s' P.ε P.γc P.βc Lmax
    P.τ P.γ δ P.εr P.e P.T V P.vs P.ζ P.Λz F.toLocalChartPacketsRVZ P.β_two hP.β₁_le hL
    P.Λ_pos.le P.LΛ_lt P.e_lt P.T_Δ P.T_Λz P.σs_pos hσs hvs hζ0 hζθ hζL hεr

def egp04Lc (p : C14PreScale) : ℝ :=
  (edgeComparison_row (C14PreScale.one_le_Δ p) p.β₂_pos (C14PreExcl.β₂_lt6 p.toC14PreExcl)
    p.θe_pos p.θe_lt).choose

def egp04η₀ (p : C14PreScale) : ℝ :=
  (edgeComparison_row (C14PreScale.one_le_Δ p) p.β₂_pos (C14PreExcl.β₂_lt6 p.toC14PreExcl)
    p.θe_pos p.θe_lt).choose_spec.choose

theorem egp04η₀_pos (p : C14PreScale) : 0 < egp04η₀ p :=
  (edgeComparison_row (C14PreScale.one_le_Δ p) p.β₂_pos (C14PreExcl.β₂_lt6 p.toC14PreExcl)
    p.θe_pos p.θe_lt).choose_spec.choose_spec.2.1

def egp04StagedRq : C14StagedRequests :=
  { C14StagedRequests.trivial with
    σc := fun p => p.θe ^ 2 / 10 ^ 8
    μ := fun p => p.θe / (200 * p.Δ)
    b := fun p => egp04η₀ p.toC14PreScale
    σs := fun p => p.θe ^ 2 / 10 ^ 8
    vs := fun p => p.θe / 200
    ζ := fun p => min (p.θe ^ 2 / 10 ^ 8) (1 / (1000 * (1000000 * p.Δ)))
    β₁ := fun p => egp04η₀ p.toC14PreScale
    cap := fun p => p.θe / (100 * (1000000 * p.Δ))
    Lmax := fun P _ => egp04Lc P.toC14PreScale
    σc_pos := fun p => by have := p.θe_pos; positivity
    μ_pos := fun p => by
      have := p.θe_pos
      have := C14PreScale.Δ_pos p
      positivity
    b_pos := fun p => egp04η₀_pos p.toC14PreScale
    σs_pos := fun p => by have := p.θe_pos; positivity
    vs_pos := fun p => by have := p.θe_pos; positivity
    ζ_pos := fun p => by
      have := p.θe_pos
      have := C14PreScale.Δ_pos p.toC14PreScale
      positivity
    β₁_pos := fun p => egp04η₀_pos p.toC14PreScale
    cap_pos := fun p => by
      have := p.θe_pos
      have := C14PreScale.Δ_pos p.toC14PreScale
      positivity }

theorem C14Pre.edge_zero_comparison (P : C14Pre) (hP : egp04StagedRq.Meets P)
    {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {K : ℕ} {Lmax δ V : ℝ}
    (F : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ P.Λ P.β P.Δ P.σs K P.σc P.μ P.b P.s P.b' P.s'
      P.ε P.γc P.βc Lmax P.τ P.γ δ P.εr P.e P.T V P.vs P.ζ P.Λz)
    (hL : egp04StagedRq.Lmax P V ≤ Lmax) :
    ∀ i ∈ F.edge.centres,
      (∀ j ∈ egpEdgeList F.toLocalChartFamily i, ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
        ∀ x ∈ ball i (20 * P.Δ * ρ i),
          |ρ j / ρ i * F.edge.coord j x -
              (a * F.edge.coord i x + ρ j / ρ i * egpRaw F.edge j i)| < P.θe ∧
            ∀ w : TangentSpace 𝓘(ℝ, E3) x, (ρ i)⁻¹ ^ 2 * g.inner x w w = 1 →
              |ρ j / ρ i * mvfderiv 𝓘(ℝ, E3) (F.edge.coord j) x w -
                a * mvfderiv 𝓘(ℝ, E3) (F.edge.coord i) x w| < P.θe) ∧
      (∀ j (hj : j ∈ F.slim.centres),
        (tsupport (F.slim.cutoff j) ∩ ball i (20 * P.Δ * ρ i)).Nonempty →
        ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ ∀ x ∈ ball i (20 * P.Δ * ρ i),
          |ρ j / ρ i * (F.slim.centre j hj).coord x -
              (a * F.edge.coord i x + ρ j / ρ i * sgpRaw F.slim j i)| < P.θe ∧
            ∀ w : TangentSpace 𝓘(ℝ, E3) x, (ρ i)⁻¹ ^ 2 * g.inner x w w = 1 →
              |ρ j / ρ i * mvfderiv 𝓘(ℝ, E3) (F.slim.centre j hj).coord x w -
                a * mvfderiv 𝓘(ℝ, E3) (F.edge.coord i) x w| < P.θe) ∧
      ∀ k (hk : k ∈ F.zero.centres),
        (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
          ((F.zero.zero k hk).radial y)) ∩ ball i (20 * P.Δ * ρ i)).Nonempty →
        ∃ a₀ : ℝ, (a₀ = 1 ∨ a₀ = -1) ∧ ∀ x ∈ ball i (20 * P.Δ * ρ i),
          |(F.zero.zero k hk).radius / ρ i * (F.zero.zero k hk).radial x -
              (a₀ * F.edge.coord i x +
                (F.zero.zero k hk).radius / ρ i * (F.zero.zero k hk).radial i)| < P.θe ∧
            ∀ w : TangentSpace 𝓘(ℝ, E3) x, (ρ i)⁻¹ ^ 2 * g.inner x w w = 1 →
              |(F.zero.zero k hk).radius / ρ i *
                  mvfderiv 𝓘(ℝ, E3) (F.zero.zero k hk).radial x w -
                a₀ * mvfderiv 𝓘(ℝ, E3) (F.edge.coord i) x w| < P.θe := by
  have hspec := (edgeComparison_row (C14PreScale.one_le_Δ P.toC14PreScale) P.β₂_pos
    (C14PreExcl.β₂_lt6 P.toC14PreExcl) P.θe_pos P.θe_lt).choose_spec.choose_spec.2.2
  have hΔ := C14PreScale.Δ_pos P.toC14PreScale
  have hθ := P.θe_pos
  have hμ : P.μ ≤ P.θe / (200 * P.Δ) := hP.μ_le
  have hμΔ : P.μ * P.Δ < P.θe / 100 := by
    have := (le_div_iff₀ (by positivity)).mp hμ
    nlinarith
  have hvs : P.vs < P.θe / 100 := by
    have h : P.vs ≤ P.θe / 200 := hP.vs_le
    linarith
  have hζ : P.ζ ≤ min (P.θe ^ 2 / 10 ^ 8) (1 / (1000 * (1000000 * P.Δ))) := hP.ζ_le
  have hζ0 : 0 < P.ζ := P.β₁_pos.trans P.β₁_lt_ζ
  have hεr : P.εr < P.θe / (100 * (1000000 * P.Δ)) := P.εr_lt_cap.trans_le hP.cap_le
  exact hspec X g hmetric ρ hρ P.Λ P.β P.σs K P.σc P.μ P.b P.s P.b' P.s' P.ε P.γc P.βc Lmax
    P.τ P.γ δ P.εr P.e P.T V P.vs P.ζ P.Λz F.toLocalChartPacketsRVZ hP.b_le
    (P.s_lt6.trans_le (by norm_num)) hP.β₁_le hL P.Λ_pos.le P.LΛ_lt
    (P.μ_le.trans (by norm_num)) (P.τ_le30.trans (by norm_num)) hP.σc_le hμΔ P.σs_pos hP.σs_le
    hvs P.e_lt P.T_Δ P.T_Λz hζ0 (hζ.trans (min_le_left _ _)) (hζ.trans (min_le_right _ _)) hεr

def tcp03σ (t : C14Tol) : ℝ :=
  (exists_coisometric_zero_comparison t.θ2_pos t.θ2_lt threeSplittingExclusionThreshold_div_three_pos_and_lt_one.1
    threeSplittingExclusionThreshold_div_three_pos_and_lt_one.2).choose

def tcp03η₂ (t : C14Tol) : ℝ :=
  (exists_coisometric_zero_comparison t.θ2_pos t.θ2_lt threeSplittingExclusionThreshold_div_three_pos_and_lt_one.1
    threeSplittingExclusionThreshold_div_three_pos_and_lt_one.2).choose_spec.2.2.choose

def tcp03γ₀ (t : C14Tol) : ℝ :=
  (exists_coisometric_zero_comparison t.θ2_pos t.θ2_lt threeSplittingExclusionThreshold_div_three_pos_and_lt_one.1
    threeSplittingExclusionThreshold_div_three_pos_and_lt_one.2).choose_spec.2.2.choose_spec.2.choose

def tcp03η₁ (t : C14Tol) : ℝ :=
  (exists_coisometric_zero_comparison t.θ2_pos t.θ2_lt threeSplittingExclusionThreshold_div_three_pos_and_lt_one.1
    threeSplittingExclusionThreshold_div_three_pos_and_lt_one.2).choose_spec.2.2.choose_spec.2.choose_spec.2.choose

theorem tcp03σ_pos (t : C14Tol) : 0 < tcp03σ t :=
  (exists_coisometric_zero_comparison t.θ2_pos t.θ2_lt threeSplittingExclusionThreshold_div_three_pos_and_lt_one.1
    threeSplittingExclusionThreshold_div_three_pos_and_lt_one.2).choose_spec.1

theorem tcp03η₂_pos (t : C14Tol) : 0 < tcp03η₂ t :=
  (exists_coisometric_zero_comparison t.θ2_pos t.θ2_lt threeSplittingExclusionThreshold_div_three_pos_and_lt_one.1
    threeSplittingExclusionThreshold_div_three_pos_and_lt_one.2).choose_spec.2.2.choose_spec.1

theorem tcp03γ₀_pos (t : C14Tol) : 0 < tcp03γ₀ t :=
  (exists_coisometric_zero_comparison t.θ2_pos t.θ2_lt threeSplittingExclusionThreshold_div_three_pos_and_lt_one.1
    threeSplittingExclusionThreshold_div_three_pos_and_lt_one.2).choose_spec.2.2.choose_spec.2.choose_spec.1

theorem tcp03η₁_pos (t : C14Tol) : 0 < tcp03η₁ t :=
  (exists_coisometric_zero_comparison t.θ2_pos t.θ2_lt threeSplittingExclusionThreshold_div_three_pos_and_lt_one.1
    threeSplittingExclusionThreshold_div_three_pos_and_lt_one.2).choose_spec.2.2.choose_spec.2.choose_spec.2.choose_spec.1

def tcp03StagedRq : C14StagedRequests :=
  { C14StagedRequests.trivial with
    γ := fun t => tcp03γ₀ t
    β₂ := fun p => min (tcp03η₂ p.toC14Tol) (tcp03σ p.toC14Tol / 3)
    ζ := fun p => p.θ2 ^ 2 / 1000
    β₁ := fun p => tcp03η₁ p.toC14Tol
    cap := fun p => p.θ2 / 100
    Lmax := fun P _ => (tcp03σ P.toC14Tol)⁻¹
    γ_pos := fun t => tcp03γ₀_pos t
    β₂_pos := fun p => by
      have := tcp03η₂_pos p.toC14Tol
      have := tcp03σ_pos p.toC14Tol
      positivity
    ζ_pos := fun p => by have := p.θ2_pos; positivity
    β₁_pos := fun p => tcp03η₁_pos p.toC14Tol
    cap_pos := fun p => by have := p.θ2_pos; positivity }

theorem C14Pre.circle_zero_comparison (P : C14Pre) (hP : tcp03StagedRq.Meets P)
    {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {K : ℕ} {Lmax δ V : ℝ}
    (F : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ P.Λ P.β P.Δ P.σs K P.σc P.μ P.b P.s P.b' P.s'
      P.ε P.γc P.βc Lmax P.τ P.γ δ P.εr P.e P.T V P.vs P.ζ P.Λz)
    (hL : tcp03StagedRq.Lmax P V ≤ Lmax) :
    ∀ i (hi : i ∈ F.circle.centres), ∀ k (hk : k ∈ F.zero.centres),
      (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
        ((F.zero.zero k hk).radial y)) ∩ ball i (10 * ρ i)).Nonempty →
      ∃ A₀ : ℝ² →L[ℝ] ℝ¹,
        A₀.comp (ContinuousLinearMap.adjoint A₀) = ContinuousLinearMap.id ℝ _ ∧
        (∀ x, dist x i < 1000 * ρ i →
          ‖EuclideanSpace.single 0 ((ρ i)⁻¹ * (dist k x - dist k i)) -
            A₀ (circleRaw F.toLocalChartPackets i x)‖ < P.θ2 ^ 2 / 2000) ∧
        ∀ x ∈ ball i (10 * ρ i),
          ‖EuclideanSpace.single 0 ((F.zero.zero k hk).radius / ρ i *
                ((F.zero.zero k hk).radial x - (F.zero.zero k hk).radial i)) -
              A₀ (cgpCircleCoord F.toLocalChartFamily i hi x)‖ ≤ P.θ2 / 2 ∧
          ∀ w : TangentSpace 𝓘(ℝ, E3) x,
            ‖EuclideanSpace.single 0 ((F.zero.zero k hk).radius / ρ i *
                  mvfderiv 𝓘(ℝ, E3) (F.zero.zero k hk).radial x w) -
                A₀ (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord F.toLocalChartFamily i hi) x w)‖ ≤
              P.θ2 / 2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := by
  have hthr := threeSplittingExclusionThreshold_lt.{0, 0}
  have hβ₂ : P.β₂ ≤ min (tcp03η₂ P.toC14Tol) (tcp03σ P.toC14Tol / 3) := hP.β₂_le
  have hν : 3 * (threeSplittingExclusionThreshold.{0, 0} / 3) ≤ P.β 3 := by
    rw [P.β_three]; linarith
  have hβ3 : P.β 3 < 1 := by rw [P.β_three]; linarith
  have hσ : 3 * P.β 2 ≤ tcp03σ P.toC14Tol := by
    rw [P.β_two]; have := hβ₂.trans (min_le_right _ _); linarith
  have hη₂ : P.β 2 ≤ tcp03η₂ P.toC14Tol := by
    rw [P.β_two]; exact hβ₂.trans (min_le_left _ _)
  have hζ0 : 0 < P.ζ := P.β₁_pos.trans P.β₁_lt_ζ
  exact (exists_coisometric_zero_comparison P.θ2_pos P.θ2_lt threeSplittingExclusionThreshold_div_three_pos_and_lt_one.1
    threeSplittingExclusionThreshold_div_three_pos_and_lt_one.2).choose_spec.2.2.choose_spec.2.choose_spec.2.choose_spec.2
    F.toLocalChartPacketsZ P.Λ_pos.le (C14PreScale.one_le_Δ P.toC14PreScale)
    P.LΛ_lt P.e_lt P.T_Δ hν hβ3 hσ hη₂ hP.γ_le hP.β₁_le hζ0 hP.ζ_le
    (P.εr_lt_cap.trans_le hP.cap_le).le P.T_Λz hL

theorem C14Pre.gram (P : C14Pre)
    {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {K : ℕ} {Lmax δ V : ℝ}
    (F : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ P.Λ P.β P.Δ P.σs K P.σc P.μ P.b P.s P.b' P.s'
      P.ε P.γc P.βc Lmax P.τ P.γ δ P.εr P.e P.T V P.vs P.ζ P.Λz)
    {j : X} (hj : j ∈ F.circle.centres) {x : X} (hx : x ∈ ball j (200 * ρ j)) :
    letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    ‖(mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord F.toLocalChartFamily j hj) x).comp
        (ContinuousLinearMap.adjoint
          (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord F.toLocalChartFamily j hj) x)) -
      ContinuousLinearMap.id ℝ ℝ²‖ < P.γT / 4 := by
  obtain ⟨hT, hT1, hγ, h7, hβT⟩ := C14Pre.gram_numerics P
  exact LocalChartFamilyWithZeroCurvatureAndEdgeSections.gram_external F hT hT1 hγ h7 hβT hj hx

theorem C14Pre.gram_right_inverse (P : C14Pre)
    {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {K : ℕ} {Lmax δ V : ℝ}
    (F : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ P.Λ P.β P.Δ P.σs K P.σc P.μ P.b P.s P.b' P.s'
      P.ε P.γc P.βc Lmax P.τ P.γ δ P.εr P.e P.T V P.vs P.ζ P.Λz)
    {j : X} (hj : j ∈ F.circle.centres) {x : X} (hx : x ∈ ball j (200 * ρ j)) :
    letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    (∀ ξ : ℝ², ‖ξ‖ = 1 → 9 / 10 < ‖ContinuousLinearMap.adjoint
          (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord F.toLocalChartFamily j hj) x) ξ‖) ∧
    ∃ R : ℝ² →L[ℝ] TangentSpace 𝓘(ℝ, E3) x,
      (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord F.toLocalChartFamily j hj) x).comp R =
        ContinuousLinearMap.id ℝ ℝ² ∧ ‖R‖ < 2 := by
  obtain ⟨-, hT1, hγ, h7, -⟩ := C14Pre.gram_numerics P
  have hd : P.γ + P.β 2 < 1 / 10 := by linarith
  obtain ⟨h1, R, hR, -, hR2⟩ := LocalChartFamilyWithZeroCurvatureAndEdgeSections.gram_right_inverse F h7 hd hj hx
  exact ⟨h1, R, hR, hR2⟩

def c14RowsRq : C14StagedRequests :=
  sgp03StagedRq.inf (egp04StagedRq.inf tcp03StagedRq)

end DifferentialGeometry.Geometry.Collapse

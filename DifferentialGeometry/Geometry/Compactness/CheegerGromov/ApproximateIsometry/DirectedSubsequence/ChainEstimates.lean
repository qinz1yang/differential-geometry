module

public import DifferentialGeometry.Analysis.Estimates.IteratedApproximationError
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.BallImage
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Composition.ReverseBounds
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Congruence
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Identity
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.ZeroOrder
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric.Proper
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Addition
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

public section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.DirectedSubsequence


open scoped _root_.Manifold ContDiff _root_.Topology BigOperators ENNReal
open _root_.Bundle _root_.Manifold

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

section Endpoint

lemma sepNextC0_nonneg {c0 cov δ : ℝ} (hc0 : 0 ≤ c0) (hδ : 0 ≤ δ)
    (hfeed : 0 ≤ Analysis.Estimates.sepEnvelope c0 cov) : 0 ≤ Analysis.Estimates.sepNextC0 c0 cov δ := by
  unfold Analysis.Estimates.sepNextC0
  have h : 0 ≤ δ * (1 + Analysis.Estimates.sepEnvelope c0 cov) := mul_nonneg hδ (by linarith)
  linarith

lemma sepNextCov_nonneg {c0 cov δ B : ℝ} (hfeed : 0 ≤ Analysis.Estimates.sepEnvelope c0 cov)
    (hδ : 0 ≤ δ) (hB : 0 ≤ B) : 0 ≤ Analysis.Estimates.sepNextCov c0 cov δ B := by
  unfold Analysis.Estimates.sepNextCov
  have h : 0 ≤ δ * B := mul_nonneg hδ hB
  linarith

variable {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem chain_metric_approximation_on_buffered_radii
    (P : ∀ k, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k)) (σ : ℕ → ℕ)
    (r R : ℕ → ℝ) (ρ μ : ℕ → ℕ → ℝ) (N : ℕ)
    (hRpos : ∀ s, 0 < R s) (hρpos : ∀ s l, 0 < ρ s l)
    (hμpos : ∀ s l, 0 < μ s l)
    (hrρ : ∀ s l, r s < ρ s l)
    (hρμ : ∀ s l, ρ s (l + 1) < μ s l)
    (hμρ : ∀ s l, μ s l < ρ s l)
    (hμR : ∀ s l, μ s l ≤ R s)
    (heta : ∀ s, N ≤ s → 2 * (1 / 2 : ℝ) ^ s < 1)
    (hforward : ∀ s, N ≤ s → ∀ l,
      Real.sqrt (1 + 2 * (1 / 2 : ℝ) ^ s) * μ s l < R (s + l))
    (hreverse : ∀ s, N ≤ s → ∀ l,
      Real.sqrt (1 + (1 / 2 : ℝ) ^ (s + 1)) * μ s l < ρ (s + 1) l) :
    letI : ∀ j, TopologicalSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).topology
    letI : ∀ j, ChartedSpace H (X.obj (σ j)).M := fun j => (X.obj (σ j)).charted
    letI : ∀ j, IsManifold I ∞ (X.obj (σ j)).M := fun j => (X.obj (σ j)).smooth
    letI : ∀ j, T2Space (X.obj (σ j)).M := fun j => (X.obj (σ j)).t2
    letI : ∀ j, SigmaCompactSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).sigmaCompact
    letI : ∀ j, MetricSpace (X.obj (σ j)).M := fun j => (P (σ j)).ms
    ∀ Ψ : ∀ j, PartialDiffeomorph I I (X.obj (σ j)).M (X.obj (σ (j + 1))).M ∞,
    (∀ j, Ψ j (X.obj (σ j)).basepoint = (X.obj (σ (j + 1))).basepoint) →
    (∀ j, Nonempty (MetricApproximation.PartialDiffeomorphMetricApproximation (I := I)
      (Metric.closedBall (X.obj (σ j)).basepoint (R j)) ((1 / 2 : ℝ) ^ (j + 1)) j
      (Ψ j) (X.obj (σ j)).metric (X.obj (σ (j + 1))).metric)) →
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ p : ℕ, ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∀ l : ℕ,
      Nonempty (MetricApproximation.PartialDiffeomorphMetricApproximation (I := I)
        (Metric.closedBall ((X.obj (σ j)).basepoint) (r j)) ε p
        (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ j l)
        (X.obj (σ j)).metric (X.obj (σ (j + l))).metric) := by
  classical
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : ∀ j, TopologicalSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).topology
  let : ∀ j, ChartedSpace H (X.obj (σ j)).M := fun j => (X.obj (σ j)).charted
  let : ∀ j, IsManifold I ∞ (X.obj (σ j)).M := fun j => (X.obj (σ j)).smooth
  let : ∀ j, T2Space (X.obj (σ j)).M := fun j => (X.obj (σ j)).t2
  let : ∀ j, SigmaCompactSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).sigmaCompact
  let : ∀ j, MetricSpace (X.obj (σ j)).M := fun j => (P (σ j)).ms
  let : ∀ j, IsManifold I 1 (X.obj (σ j)).M := fun j =>
    IsManifold.of_le (I := I) (M := (X.obj (σ j)).M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let : ∀ j, IsManifold I 2 (X.obj (σ j)).M := fun j =>
    IsManifold.of_le (I := I) (M := (X.obj (σ j)).M) (n := (∞ : WithTop ℕ∞))
      (by decide : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let : ∀ j, IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.obj (σ j)).M := fun j => by
    change IsManifold I ∞ (X.obj (σ j)).M; infer_instance
  let hRB : ∀ j, Bundle.RiemannianBundle (fun x : (X.obj (σ j)).M => TangentSpace I x) :=
    fun j => (X.obj (σ j)).riemBundle
  have hRiem : ∀ j, IsRiemannianManifold I (X.obj (σ j)).M := fun j =>
    (P (σ j)).isRiemannianManifold (X.obj (σ j))
  have hProper : ∀ j, ProperSpace (X.obj (σ j)).M := fun j => (P (σ j)).proper
  intro Ψ hΨbase hΨdata ε hε hε1 p
  have hΨsource : ∀ j, Metric.closedBall (X.obj (σ j)).basepoint (R j) ⊆ (Ψ j).source :=
    fun j => (Classical.choice (hΨdata j)).source_sub
  let C : ℝ := (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.exists_uniform_iterated_covariant_derivative_add_norm_bound.{u, uE, uH} (I := I) p).choose
  have hC0 : 0 ≤ C := (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.exists_uniform_iterated_covariant_derivative_add_norm_bound.{u, uE, uH} (I := I) p).choose_spec.1
  let B : ℝ := max C 2
  have hBpos : 0 < B := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right C 2)
  obtain ⟨jε, hjε⟩ := Analysis.Estimates.sepTailBudget B ε hε
  obtain ⟨jβ, hjβ⟩ := Analysis.Estimates.sepTailBudget B (1 / 2) (by norm_num)
  refine ⟨max (max (max jε jβ) p) N, fun j hj => ?_⟩
  have hjN : N ≤ j := le_trans (Nat.le_max_right _ _) hj
  have hjold : max (max jε jβ) p ≤ j := le_trans (Nat.le_max_left _ _) hj
  have hjεj : jε ≤ j := le_trans (Nat.le_trans (Nat.le_max_left jε jβ)
    (Nat.le_max_left (max jε jβ) p)) hjold
  have hjβj : jβ ≤ j := le_trans (Nat.le_trans (Nat.le_max_right jε jβ)
    (Nat.le_max_left (max jε jβ) p)) hjold
  have hpj : p ≤ j := le_trans (Nat.le_max_right (max jε jβ) p) hjold
  suffices hacc : ∀ (l s : ℕ), j ≤ s → ∃ c0 cov : ℝ,
      0 ≤ c0 ∧ 0 ≤ cov ∧ c0 ≤ ε ∧ cov ≤ ε ∧ c0 ≤ 1 / 2 ∧ cov ≤ 1 / 2 ∧
      c0 ≤ 2 * Analysis.Estimates.sepTail s l ∧ cov ≤ Analysis.Estimates.sepBeta B * Analysis.Estimates.sepTail s l ∧
      Nonempty (MetricApproximation.PartialDiffeomorphMetricApproximationBounds (I := I)
        (Metric.ball ((X.obj (σ s)).basepoint) (ρ s l)) c0 cov p
        (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s l)
        (X.obj (σ s)).metric (X.obj (σ (s + l))).metric) ∧
      (∀ m (hm : s + l = m), Nonempty (MetricApproximation.PartialDiffeomorphMetricApproximationBounds (I := I)
        (Metric.ball ((X.obj (σ s)).basepoint) (ρ s l)) c0 cov p
        (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ l s m hm)
        (X.obj (σ s)).metric (X.obj (σ m)).metric)) by
    intro l
    obtain ⟨c0, cov, _hc0non, _hcovnon, hc0e, hcove, _, _, _, _, ⟨⟨D⟩, _⟩⟩ :=
      hacc l j le_rfl
    have hlt : r j < ρ j l := hrρ j l
    exact ⟨(D.mono (Metric.closedBall_subset_ball hlt) le_rfl le_rfl).toMetricApproximation hε hε1 hc0e hcove⟩
  intro l
  induction l with
  | zero =>
      intro s _hs
      refine ⟨0, 0, le_rfl, le_rfl, le_of_lt hε, le_of_lt hε, by norm_num, by norm_num,
        ?_, ?_, ?_⟩
      · simp [Analysis.Estimates.sepTail]
      · simp [Analysis.Estimates.sepTail]
      · exact ⟨
          MetricApproximation.partial_diffeomorph_metric_approximation_bounds_refl (I := I)
            (Metric.ball ((X.obj (σ s)).basepoint) (ρ s 0))
            (X.obj (σ s)).metric p,
          fun m hm => by
            cases hm
            exact MetricApproximation.partial_diffeomorph_metric_approximation_bounds_refl (I := I)
              (Metric.ball ((X.obj (σ s)).basepoint) (ρ s 0))
              (X.obj (σ s)).metric p⟩
  | succ l ih =>
      intro s hs
      obtain ⟨c0F, covF, hc0F0, hcovF0, _hc0Fe, _hcovFe, hc0F2, hcovF2,
        hc0Fbudget, hcovFbudget, ⟨⟨DforAcc⟩, DrevAtSAll⟩⟩ := ih s hs
      obtain ⟨DrevAtS⟩ := DrevAtSAll (s + l) rfl
      obtain ⟨c0R, covR, hc0R0, hcovR0, _hc0Re, _hcovRe, hc0R2, hcovR2,
        hc0Rbudget, hcovRbudget, ⟨⟨DforTail⟩, DrevTailAll⟩⟩ :=
        ih (s + 1) (le_trans hs (Nat.le_succ s))
      have htail_index : s + 1 + l = s + (l + 1) := Nat.add_right_comm s 1 l
      obtain ⟨DrevTail⟩ := DrevTailAll (s + (l + 1)) htail_index
      let δF : ℝ := (1 / 2 : ℝ) ^ (s + l + 1)
      let δR : ℝ := (1 / 2 : ℝ) ^ (s + 1)
      have hδF0 : 0 ≤ δF := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _
      have hδR0 : 0 ≤ δR := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _
      let c0NF : ℝ := Analysis.Estimates.sepNextC0 c0F covF δF
      let covNF : ℝ := Analysis.Estimates.sepNextCov c0F covF δF B
      let c0NR : ℝ := Analysis.Estimates.sepNextC0 c0R covR δR
      let covNR : ℝ := Analysis.Estimates.sepNextCov c0R covR δR B
      let c0Next : ℝ := max c0NF c0NR
      let covNext : ℝ := max covNF covNR
      have hβpos : 0 < Analysis.Estimates.sepBeta B := Analysis.Estimates.sepBeta_pos B
      have hβ4 : (4 : ℝ) ≤ Analysis.Estimates.sepBeta B := Analysis.Estimates.sepBeta_four B
      have hTF0 : 0 ≤ Analysis.Estimates.sepTail s l := Analysis.Estimates.sepTail_nonneg s l
      have hTR0 : 0 ≤ Analysis.Estimates.sepTail (s + 1) l := Analysis.Estimates.sepTail_nonneg (s + 1) l
      have hTFsmall : Analysis.Estimates.sepTail s l ≤ 1 / Analysis.Estimates.sepBeta B := by
        have hsmall : Analysis.Estimates.sepBeta B * Analysis.Estimates.sepTail s l ≤ 1 :=
          le_trans (hjβ s (le_trans hjβj hs) l) (by norm_num)
        rw [le_div_iff₀ hβpos]
        simpa only [one_mul, mul_comm] using hsmall
      have hTRsmall : Analysis.Estimates.sepTail (s + 1) l ≤ 1 / Analysis.Estimates.sepBeta B := by
        have hs1 : j ≤ s + 1 := le_trans hs (Nat.le_succ s)
        have hsmall : Analysis.Estimates.sepBeta B * Analysis.Estimates.sepTail (s + 1) l ≤ 1 :=
          le_trans (hjβ (s + 1) (le_trans hjβj hs1) l) (by norm_num)
        rw [le_div_iff₀ hβpos]
        simpa only [one_mul, mul_comm] using hsmall
      have hc0NFbudget : c0NF ≤ 2 * Analysis.Estimates.sepTail s (l + 1) := by
        dsimp [c0NF]
        calc
          Analysis.Estimates.sepNextC0 c0F covF δF ≤ 2 * (Analysis.Estimates.sepTail s l + δF) :=
            Analysis.Estimates.sepNextC0_le hTF0 hδF0 hc0F0 hc0Fbudget hcovFbudget hTFsmall
          _ = 2 * Analysis.Estimates.sepTail s (l + 1) := by
            dsimp [δF]
            rw [Analysis.Estimates.sepTail_succ]
      have hcovNFbudget : covNF ≤ Analysis.Estimates.sepBeta B * Analysis.Estimates.sepTail s (l + 1) := by
        dsimp [covNF]
        calc
          Analysis.Estimates.sepNextCov c0F covF δF B ≤ Analysis.Estimates.sepBeta B * (Analysis.Estimates.sepTail s l + δF) :=
            Analysis.Estimates.sepNextCov_le hTF0 hδF0 hc0F0 hc0Fbudget hcovFbudget hTFsmall
          _ = Analysis.Estimates.sepBeta B * Analysis.Estimates.sepTail s (l + 1) := by
            dsimp [δF]
            rw [Analysis.Estimates.sepTail_succ]
      have hc0NRbudget : c0NR ≤ 2 * Analysis.Estimates.sepTail s (l + 1) := by
        dsimp [c0NR]
        calc
          Analysis.Estimates.sepNextC0 c0R covR δR ≤ 2 * (Analysis.Estimates.sepTail (s + 1) l + δR) :=
            Analysis.Estimates.sepNextC0_le hTR0 hδR0 hc0R0 hc0Rbudget hcovRbudget hTRsmall
          _ = 2 * Analysis.Estimates.sepTail s (l + 1) := by
            dsimp [δR]
            rw [Analysis.Estimates.sepTail_succ_left]
            exact congrArg (fun t : ℝ => 2 * t) (add_comm _ _)
      have hcovNRbudget : covNR ≤ Analysis.Estimates.sepBeta B * Analysis.Estimates.sepTail s (l + 1) := by
        dsimp [covNR]
        calc
          Analysis.Estimates.sepNextCov c0R covR δR B ≤ Analysis.Estimates.sepBeta B * (Analysis.Estimates.sepTail (s + 1) l + δR) :=
            Analysis.Estimates.sepNextCov_le hTR0 hδR0 hc0R0 hc0Rbudget hcovRbudget hTRsmall
          _ = Analysis.Estimates.sepBeta B * Analysis.Estimates.sepTail s (l + 1) := by
            dsimp [δR]
            rw [Analysis.Estimates.sepTail_succ_left]
            exact congrArg (fun t : ℝ => Analysis.Estimates.sepBeta B * t) (add_comm _ _)
      have hc0NextBudget : c0Next ≤ 2 * Analysis.Estimates.sepTail s (l + 1) := by
        dsimp [c0Next]
        exact max_le hc0NFbudget hc0NRbudget
      have hcovNextBudget : covNext ≤ Analysis.Estimates.sepBeta B * Analysis.Estimates.sepTail s (l + 1) := by
        dsimp [covNext]
        exact max_le hcovNFbudget hcovNRbudget
      have hfeedF0 : 0 ≤ Analysis.Estimates.sepEnvelope c0F covF :=
        Analysis.Estimates.sepEnvelope_nonneg hc0F0 (lt_of_le_of_lt hc0F2 (by norm_num))
      have hfeedR0 : 0 ≤ Analysis.Estimates.sepEnvelope c0R covR :=
        Analysis.Estimates.sepEnvelope_nonneg hc0R0 (lt_of_le_of_lt hc0R2 (by norm_num))
      have hc0NF0 : 0 ≤ c0NF := sepNextC0_nonneg hc0F0 hδF0 hfeedF0
      have hcovNF0 : 0 ≤ covNF := sepNextCov_nonneg hfeedF0 hδF0 hBpos.le
      have hc0NR0 : 0 ≤ c0NR := sepNextC0_nonneg hc0R0 hδR0 hfeedR0
      have hcovNR0 : 0 ≤ covNR := sepNextCov_nonneg hfeedR0 hδR0 hBpos.le
      have hc0Next0 : 0 ≤ c0Next := by
        dsimp [c0Next]
        exact le_max_of_le_left hc0NF0
      have hcovNext0 : 0 ≤ covNext := by
        dsimp [covNext]
        exact le_max_of_le_left hcovNF0
      have htailNext0 : 0 ≤ Analysis.Estimates.sepTail s (l + 1) := Analysis.Estimates.sepTail_nonneg s (l + 1)
      have htailNextε : Analysis.Estimates.sepBeta B * Analysis.Estimates.sepTail s (l + 1) ≤ ε :=
        hjε s (le_trans hjεj hs) (l + 1)
      have htailNextHalf : Analysis.Estimates.sepBeta B * Analysis.Estimates.sepTail s (l + 1) ≤ 1 / 2 :=
        hjβ s (le_trans hjβj hs) (l + 1)
      have htwoTail_le_betaTail :
          2 * Analysis.Estimates.sepTail s (l + 1) ≤ Analysis.Estimates.sepBeta B * Analysis.Estimates.sepTail s (l + 1) := by
        have h2β : (2 : ℝ) ≤ Analysis.Estimates.sepBeta B := le_trans (by norm_num) hβ4
        exact mul_le_mul_of_nonneg_right h2β htailNext0
      have hc0Nextε : c0Next ≤ ε := by
        exact le_trans hc0NextBudget (le_trans htwoTail_le_betaTail htailNextε)
      have hcovNextε : covNext ≤ ε := by
        exact le_trans hcovNextBudget htailNextε
      have hc0NextHalf : c0Next ≤ 1 / 2 := by
        exact le_trans hc0NextBudget (le_trans htwoTail_le_betaTail htailNextHalf)
      have hcovNextHalf : covNext ≤ 1 / 2 := by
        exact le_trans hcovNextBudget htailNextHalf
      let Rcur : ℝ := ρ s l
      let Rnext : ℝ := ρ s (l + 1)
      let Rmid : ℝ := μ s l
      have hRnext_pos : 0 < Rnext := by
        exact hρpos s (l + 1)
      have hRmid_pos : 0 < Rmid := by
        exact hμpos s l
      have hRnext_lt_Rmid : Rnext < Rmid := by
        exact hρμ s l
      have hRmid_lt_Rcur : Rmid < Rcur := by
        exact hμρ s l
      let U₁ : TopologicalSpace.Opens (X.obj (σ s)).M :=
        ⟨Metric.ball ((X.obj (σ s)).basepoint) Rmid,
          (P (σ s)).isOpen_ball (X.obj (σ s)) ((X.obj (σ s)).basepoint) Rmid⟩
      let K₂ : TopologicalSpace.Opens (X.obj (σ (s + l))).M :=
        ⟨Metric.ball ((X.obj (σ (s + l))).basepoint) (R (s + l)),
          (P (σ (s + l))).isOpen_ball (X.obj (σ (s + l)))
            ((X.obj (σ (s + l))).basepoint) (R (s + l))⟩
      have hU₁_nonempty : Nonempty U₁ :=
        ⟨⟨(X.obj (σ s)).basepoint, Metric.mem_ball_self hRmid_pos⟩⟩
      have hK₂_nonempty : Nonempty K₂ :=
        ⟨⟨(X.obj (σ (s + l))).basepoint,
          Metric.mem_ball_self (hRpos (s + l))⟩⟩
      have hU₁_source : (U₁ : Set (X.obj (σ s)).M) ⊆
          (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s l).source := by
        intro x hx
        exact DforAcc.source_sub (_root_.Metric.ball_subset_ball hRmid_lt_Rcur.le hx)
      have hK₂_source : (K₂ : Set (X.obj (σ (s + l))).M) ⊆ (Ψ (s + l)).source := by
        intro y hy
        exact hΨsource (s + l) (Metric.ball_subset_closedBall hy)
      have D₁mid : MetricApproximation.PartialDiffeomorphMetricApproximationBounds (I := I) (U₁ : Set (X.obj (σ s)).M) c0F covF p
          (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s l)
          (X.obj (σ s)).metric (X.obj (σ (s + l))).metric :=
        DforAcc.mono (_root_.Metric.ball_subset_ball hRmid_lt_Rcur.le) le_rfl le_rfl
      obtain ⟨DstepF⟩ := hΨdata (s + l)
      have hp_stepF : p ≤ s + l :=
        le_trans hpj (le_trans hs (Nat.le_add_right s l))
      have D₂openF : MetricApproximation.PartialDiffeomorphMetricApproximationBounds (I := I) (K₂ : Set (X.obj (σ (s + l))).M)
          δF δF p (Ψ (s + l))
          (X.obj (σ (s + l))).metric (X.obj (σ (s + l + 1))).metric := by
        dsimp [δF]
        exact ((DstepF.monoOrder hp_stepF).mono Metric.ball_subset_closedBall le_rfl
          DstepF.forward.eps_lt_one).toSeparateBounds
      have hclosed_mid_sub :
          Metric.closedEBall ((X.obj (σ s)).basepoint) (ENNReal.ofReal Rmid) ⊆
            Metric.ball ((X.obj (σ s)).basepoint) Rcur := by
        rw [Metric.closedEBall_ofReal hRmid_pos.le]
        exact Metric.closedBall_subset_ball hRmid_lt_Rcur
      have hc0Feta : c0F ≤ 2 * (1 / 2 : ℝ) ^ s :=
        le_trans hc0Fbudget (mul_le_mul_of_nonneg_left (Analysis.Estimates.sepTail_le_half_pow s l) (by norm_num))
      have heta0 : 0 < 2 * (1 / 2 : ℝ) ^ s :=
        mul_pos (by norm_num) (pow_pos (by norm_num) _)
      have heta1 : 2 * (1 / 2 : ℝ) ^ s < 1 := heta s (le_trans hjN hs)
      have hdata_mid : MetricApproximation.MapMetricApproximationOn (I := I)
          (Metric.closedEBall ((X.obj (σ s)).basepoint) (ENNReal.ofReal Rmid))
          (2 * (1 / 2 : ℝ) ^ s) 0
          (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s l :
            (X.obj (σ s)).M → (X.obj (σ (s + l))).M)
          (X.obj (σ s)).metric (X.obj (σ (s + l))).metric :=
        (DforAcc.forward.mono hclosed_mid_sub le_rfl le_rfl).toMetricApproximationZero
          heta0 heta1 hc0Feta
      have hsrc_mid :
          Metric.closedEBall ((X.obj (σ s)).basepoint) (ENNReal.ofReal Rmid) ⊆
            (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s l).source :=
        fun x hx => DforAcc.source_sub (hclosed_mid_sub hx)
      have hcenter :
          (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s l :
              (X.obj (σ s)).M → (X.obj (σ (s + l))).M)
              ((X.obj (σ s)).basepoint)
            = (X.obj (σ (s + l))).basepoint :=
        DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp_base (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ
          (fun i => (X.obj (σ i)).basepoint) hΨbase s l
      have himg_mid :
          (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s l :
              (X.obj (σ s)).M → (X.obj (σ (s + l))).M) ''
              Metric.ball ((X.obj (σ s)).basepoint) Rmid ⊆
            Metric.ball ((X.obj (σ (s + l))).basepoint) (R (s + l)) := by
        have htmp :
            (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s l :
                (X.obj (σ s)).M → (X.obj (σ (s + l))).M) ''
                Metric.ball ((X.obj (σ s)).basepoint) Rmid ⊆
              Metric.ball
                ((DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s l :
                    (X.obj (σ s)).M → (X.obj (σ (s + l))).M)
                  ((X.obj (σ s)).basepoint))
                (R (s + l)) :=
          MetricApproximation.MapMetricApproximationOn.image_metric_ball_subset (I := I)
            (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s l)
            (by
              intro x v
              exact (DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.isMetricNorm_of_riemannianBundle
                (I := I) (X.obj (σ s)).metric) x v)
            (by
              intro x v
              exact (DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.isMetricNorm_of_riemannianBundle
                (I := I) (X.obj (σ (s + l))).metric) x v)
            hRmid_pos le_rfl heta0.le
            (hforward s (le_trans hjN hs) l)
            hdata_mid hsrc_mid
        intro y hy
        simpa only [hcenter] using htmp hy
      have hKcompactF : IsCompact
          (Metric.closedBall ((X.obj (σ s)).basepoint) Rnext) := by
        have hcompact :
            @IsCompact (X.obj (σ s)).M
              (P (σ s)).ms.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
              (Metric.closedBall ((X.obj (σ s)).basepoint) Rnext) := by
          let : MetricSpace (X.obj (σ s)).M := (P (σ s)).ms
          have : ProperSpace (X.obj (σ s)).M := (P (σ s)).proper
          exact isCompact_closedBall ((X.obj (σ s)).basepoint) Rnext
        rw [CheegerGromov.Pointed.Metric.ProperMetricOn.top_eq (X.obj (σ s)) (P (σ s))] at hcompact
        exact hcompact
      have hKU₁F : Metric.closedBall ((X.obj (σ s)).basepoint) Rnext ⊆
          (U₁ : Set (X.obj (σ s)).M) :=
        Metric.closedBall_subset_ball hRnext_lt_Rmid
      have hqF1 : Analysis.Estimates.sepEnvelope c0F covF ≤ 1 :=
        Analysis.Estimates.sepEnvelope_le_one hc0F2 (le_trans hcovF2 (by norm_num : (1 / 2 : ℝ) ≤ 1))
      have hC_le_B : C ≤ B := by
        dsimp [B]
        exact le_max_left C 2
      have hcovF_out : Analysis.Estimates.sepEnvelope c0F covF + δF * C ≤ covNext := by
        exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hC_le_B hδF0))
          (le_max_left covNF covNR)
      have hFclosedSep : MetricApproximation.MapMetricApproximationBoundsOn (I := I)
          (Metric.closedBall ((X.obj (σ s)).basepoint) Rnext) c0Next covNext p
          (_root_.PartialDiffeomorph.trans (I := I)
            (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s l) (Ψ (s + l)) :
              (X.obj (σ s)).M → (X.obj (σ (s + l + 1))).M)
          (X.obj (σ s)).metric (X.obj (σ (s + l + 1))).metric :=
        MetricApproximation.PartialDiffeomorphMetricApproximationBounds.transForward (I := I)
          (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s l) (Ψ (s + l))
          hU₁_source hK₂_source himg_mid hKcompactF hKU₁F hc0F2
          hfeedF0 hqF1 (le_max_left _ _) (le_max_right _ _)
          hδF0 le_rfl le_rfl C hC0
          (by
            dsimp [c0Next, c0NF, Analysis.Estimates.sepNextC0]
            exact le_max_left _ _)
          hcovF_out
          ((DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.exists_uniform_iterated_covariant_derivative_add_norm_bound.{u, uE, uH} (I := I) p).choose_spec.2)
          (X.obj (σ s)).metric (X.obj (σ (s + l))).metric (X.obj (σ (s + l + 1))).metric
          D₁mid D₂openF
      obtain ⟨DstepR⟩ := hΨdata s
      have hp_stepR : p ≤ s := le_trans hpj hs
      have DstepR_p := DstepR.monoOrder hp_stepR
      have hRmid_le_step : Rmid ≤ R s := hμR s l
      have hU₁_sub_step :
          (U₁ : Set (X.obj (σ s)).M) ⊆
            Metric.closedBall ((X.obj (σ s)).basepoint) (R s) := by
        intro x hx
        exact _root_.Metric.closedBall_subset_closedBall hRmid_le_step (Metric.ball_subset_closedBall hx)
      have DstepRopen : MetricApproximation.PartialDiffeomorphMetricApproximationBounds (I := I) (U₁ : Set (X.obj (σ s)).M)
          δR δR p (Ψ s)
          (X.obj (σ s)).metric (X.obj (σ (s + 1))).metric := by
        dsimp [δR]
        exact (DstepR_p.mono hU₁_sub_step le_rfl DstepR.forward.eps_lt_one).toSeparateBounds
      let Ktail : TopologicalSpace.Opens (X.obj (σ (s + 1))).M :=
        ⟨Metric.ball ((X.obj (σ (s + 1))).basepoint)
            (ρ (s + 1) l),
          (P (σ (s + 1))).isOpen_ball (X.obj (σ (s + 1)))
            ((X.obj (σ (s + 1))).basepoint)
            (ρ (s + 1) l)⟩
      have hKtail_nonempty : Nonempty Ktail := by
        dsimp [Ktail]
        exact (P (σ (s + 1))).ball_nonempty (X.obj (σ (s + 1)))
          ((X.obj (σ (s + 1))).basepoint) (hρpos (s + 1) l)
      have DtailR_Ktail : MetricApproximation.PartialDiffeomorphMetricApproximationBounds (I := I) (Ktail : Set (X.obj (σ (s + 1))).M)
          c0R covR p
          (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ l (s + 1) (s + (l + 1))
            htail_index)
          (X.obj (σ (s + 1))).metric (X.obj (σ (s + (l + 1)))).metric := by
        exact DrevTail
      have hKtail_source : (Ktail : Set (X.obj (σ (s + 1))).M) ⊆
          (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ l (s + 1) (s + (l + 1))
            htail_index).source :=
        DtailR_Ktail.source_sub
      let KmidE : Set (X.obj (σ s)).M :=
        Metric.closedEBall ((X.obj (σ s)).basepoint) (ENNReal.ofReal Rmid)
      have hclosed_mid_step : KmidE ⊆
            Metric.closedBall ((X.obj (σ s)).basepoint) (R s) := by
        dsimp [KmidE]
        rw [Metric.closedEBall_ofReal hRmid_pos.le]
        exact _root_.Metric.closedBall_subset_closedBall hRmid_le_step
      have hsrc_step_mid : KmidE ⊆ (Ψ s).source :=
        fun x hx => hΨsource s (hclosed_mid_step hx)
      have hstep_image_radius :
          Real.sqrt (1 + δR) * Rmid < ρ (s + 1) l :=
        hreverse s (le_trans hjN hs) l
      have himg_step_mid :
          (Ψ s : (X.obj (σ s)).M → (X.obj (σ (s + 1))).M) '' (U₁ : Set (X.obj (σ s)).M) ⊆
            (Ktail : Set (X.obj (σ (s + 1))).M) := by
        have htmp :
            (Ψ s : (X.obj (σ s)).M → (X.obj (σ (s + 1))).M) ''
                Metric.ball ((X.obj (σ s)).basepoint) Rmid ⊆
              Metric.ball ((Ψ s : (X.obj (σ s)).M → (X.obj (σ (s + 1))).M)
                  ((X.obj (σ s)).basepoint))
                (ρ (s + 1) l) :=
          MetricApproximation.MapMetricApproximationOn.image_metric_ball_subset_of_closedEBall_subset (I := I) (Ψ s)
            (by
              intro x v
              exact (DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.isMetricNorm_of_riemannianBundle
                (I := I) (X.obj (σ s)).metric) x v)
            (by
              intro x v
              exact (DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.isMetricNorm_of_riemannianBundle
                (I := I) (X.obj (σ (s + 1))).metric) x v)
            hRmid_pos le_rfl hδR0 hstep_image_radius hclosed_mid_step DstepR_p.forward
            hsrc_step_mid
        intro y hy
        change y ∈ Metric.ball ((X.obj (σ (s + 1))).basepoint) (ρ (s + 1) l)
        simpa only [hΨbase s] using htmp hy
      have hqR1 : Analysis.Estimates.sepEnvelope c0R covR ≤ 1 :=
        Analysis.Estimates.sepEnvelope_le_one hc0R2 (le_trans hcovR2 (by norm_num : (1 / 2 : ℝ) ≤ 1))
      have hcovR_out : Analysis.Estimates.sepEnvelope c0R covR + δR * C ≤ covNext := by
        exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hC_le_B hδR0))
          (le_max_right covNF covNR)
      have hRclosedSep : MetricApproximation.MapMetricApproximationBoundsOn (I := I)
          ((_root_.PartialDiffeomorph.trans (I := I) (Ψ s)
              (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ l (s + 1) (s + (l + 1))
                htail_index) :
                (X.obj (σ s)).M → (X.obj (σ (s + (l + 1)))).M) ''
            Metric.closedBall ((X.obj (σ s)).basepoint) Rnext) c0Next covNext p
          ((_root_.PartialDiffeomorph.trans (I := I) (Ψ s)
              (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ l (s + 1) (s + (l + 1))
                htail_index)).symm :
                (X.obj (σ (s + (l + 1)))).M → (X.obj (σ s)).M)
          (X.obj (σ (s + (l + 1)))).metric (X.obj (σ s)).metric :=
        MetricApproximation.PartialDiffeomorphMetricApproximationBounds.transReverse (I := I)
          (Ψ s) (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ l (s + 1) (s + (l + 1))
            htail_index)
          DstepRopen.source_sub hKtail_source himg_step_mid hKcompactF hKU₁F hc0R2
          hfeedR0 hqR1 (le_max_left _ _) (le_max_right _ _)
          hδR0 le_rfl le_rfl C hC0
          (by
            dsimp [c0Next, c0NR, Analysis.Estimates.sepNextC0]
            exact le_max_right _ _)
          hcovR_out
          ((DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.exists_uniform_iterated_covariant_derivative_add_norm_bound.{u, uE, uH} (I := I) p).choose_spec.2)
          (X.obj (σ s)).metric (X.obj (σ (s + 1))).metric (X.obj (σ (s + (l + 1)))).metric
          DstepRopen DtailR_Ktail
      refine ⟨c0Next, covNext, hc0Next0, hcovNext0, hc0Nextε, hcovNextε,
        hc0NextHalf, hcovNextHalf, hc0NextBudget, hcovNextBudget, ?_⟩
      have hfoldF_eq :
          (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s (l + 1) :
              (X.obj (σ s)).M → (X.obj (σ (s + (l + 1)))).M)
            =
          (_root_.PartialDiffeomorph.trans (I := I)
            (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s l) (Ψ (s + l)) :
              (X.obj (σ s)).M → (X.obj (σ (s + l + 1))).M) := by
        rfl
      have hfoldR_eq :
          (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ (l + 1) s
              (s + (l + 1)) rfl :
              (X.obj (σ s)).M → (X.obj (σ (s + (l + 1)))).M)
            =
          (_root_.PartialDiffeomorph.trans (I := I) (Ψ s)
            (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ l
              (s + 1) (s + (l + 1)) htail_index) :
              (X.obj (σ s)).M → (X.obj (σ (s + (l + 1)))).M) := by
        rfl
      have hsrcFchain : Metric.closedBall ((X.obj (σ s)).basepoint) Rnext ⊆
          (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s (l + 1)).source := by
        intro x hx
        exact ⟨hU₁_source (hKU₁F hx), hK₂_source (himg_mid (Set.mem_image_of_mem _ (hKU₁F hx)))⟩
      have hsrcRchain : Metric.closedBall ((X.obj (σ s)).basepoint) Rnext ⊆
          (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ (l + 1) s
            (s + (l + 1)) rfl).source := by
        intro x hx
        exact ⟨DstepRopen.source_sub (hKU₁F hx),
          hKtail_source (himg_step_mid (Set.mem_image_of_mem _ (hKU₁F hx)))⟩
      have hfoldR_symm_eq :
          ((DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ (l + 1) s
              (s + (l + 1)) rfl).symm :
              (X.obj (σ (s + (l + 1)))).M → (X.obj (σ s)).M)
            =
          ((_root_.PartialDiffeomorph.trans (I := I) (Ψ s)
            (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ l
              (s + 1) (s + (l + 1)) htail_index)).symm :
              (X.obj (σ (s + (l + 1)))).M → (X.obj (σ s)).M) := by
        rfl
      have hFclosed : MetricApproximation.MapMetricApproximationBoundsOn (I := I)
          (Metric.closedBall ((X.obj (σ s)).basepoint) Rnext) c0Next covNext p
          (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s (l + 1) :
            (X.obj (σ s)).M → (X.obj (σ (s + (l + 1)))).M)
          (X.obj (σ s)).metric (X.obj (σ (s + (l + 1)))).metric :=
        hFclosedSep.congrEq hfoldF_eq
      have hRclosed : MetricApproximation.MapMetricApproximationBoundsOn (I := I)
          ((DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ (l + 1) s
              (s + (l + 1)) rfl :
              (X.obj (σ s)).M → (X.obj (σ (s + (l + 1)))).M) ''
            Metric.closedBall ((X.obj (σ s)).basepoint) Rnext) c0Next covNext p
          ((DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ (l + 1) s
            (s + (l + 1)) rfl).symm :
            (X.obj (σ (s + (l + 1)))).M → (X.obj (σ s)).M)
          (X.obj (σ (s + (l + 1)))).metric (X.obj (σ s)).metric := by
        exact hRclosedSep
      have hLR_eq :
          (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ (l + 1) s
              (s + (l + 1)) rfl :
              (X.obj (σ s)).M → (X.obj (σ (s + (l + 1)))).M)
            =
          (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s (l + 1) :
              (X.obj (σ s)).M → (X.obj (σ (s + (l + 1)))).M) :=
        (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp_eq_right (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ (l + 1) s).symm
      have hRightForward : MetricApproximation.MapMetricApproximationBoundsOn (I := I)
          (Metric.closedBall ((X.obj (σ s)).basepoint) Rnext) c0Next covNext p
          (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ (l + 1) s
            (s + (l + 1)) rfl :
            (X.obj (σ s)).M → (X.obj (σ (s + (l + 1)))).M)
          (X.obj (σ s)).metric (X.obj (σ (s + (l + 1)))).metric :=
        hFclosed.congrEq hLR_eq
      have hRightClosed :
          MetricApproximation.PartialDiffeomorphMetricApproximationBounds (I := I)
            (Metric.closedBall ((X.obj (σ s)).basepoint) Rnext) c0Next covNext p
            (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ (l + 1) s
              (s + (l + 1)) rfl)
            (X.obj (σ s)).metric (X.obj (σ (s + (l + 1)))).metric :=
        MetricApproximation.PartialDiffeomorphMetricApproximationBounds.ofParts hsrcRchain hRightForward hRclosed
      have hU₁_sourceRchain : (U₁ : Set (X.obj (σ s)).M) ⊆
          (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ (l + 1) s
            (s + (l + 1)) rfl).source := by
        intro x hx
        exact ⟨DstepRopen.source_sub hx,
          hKtail_source (himg_step_mid (Set.mem_image_of_mem _ hx))⟩
      have hU₁_sourceFchain : (U₁ : Set (X.obj (σ s)).M) ⊆
          (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s (l + 1)).source := by
        intro x hx
        exact ⟨hU₁_source hx, hK₂_source (himg_mid (Set.mem_image_of_mem _ hx))⟩
      have hNonempty_source_s : Nonempty (X.obj (σ s)).M := ⟨(X.obj (σ s)).basepoint⟩
      have hrev_germ_final :
          ∀ y ∈ (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s (l + 1) :
                (X.obj (σ s)).M → (X.obj (σ (s + (l + 1)))).M) ''
                Metric.closedBall ((X.obj (σ s)).basepoint) Rnext,
            ((DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ (l + 1) s
                (s + (l + 1)) rfl).symm :
                (X.obj (σ (s + (l + 1)))).M → (X.obj (σ s)).M)
              =ᶠ[nhds y]
            ((DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s (l + 1)).symm :
                (X.obj (σ (s + (l + 1)))).M → (X.obj (σ s)).M) := by
        have hgermU :=
          DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.symm_eventuallyEq_on_image_of_eq (I := I)
            (Φ := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s (l + 1))
            (Ψ := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ (l + 1) s
              (s + (l + 1)) rfl)
            hU₁_sourceFchain hU₁_sourceRchain hLR_eq
        intro y hy
        exact hgermU y (Set.image_mono hKU₁F hy)
      have hR_on_left_zone : MetricApproximation.MapMetricApproximationBoundsOn (I := I)
          ((DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s (l + 1) :
              (X.obj (σ s)).M → (X.obj (σ (s + (l + 1)))).M) ''
            Metric.closedBall ((X.obj (σ s)).basepoint) Rnext) c0Next covNext p
          ((DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ (l + 1) s
            (s + (l + 1)) rfl).symm :
            (X.obj (σ (s + (l + 1)))).M → (X.obj (σ s)).M)
          (X.obj (σ (s + (l + 1)))).metric (X.obj (σ s)).metric := by
        simpa only [hLR_eq] using hRclosed
      have hLeftReverse : MetricApproximation.MapMetricApproximationBoundsOn (I := I)
          ((DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s (l + 1) :
              (X.obj (σ s)).M → (X.obj (σ (s + (l + 1)))).M) ''
            Metric.closedBall ((X.obj (σ s)).basepoint) Rnext) c0Next covNext p
          ((DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s (l + 1)).symm :
            (X.obj (σ (s + (l + 1)))).M → (X.obj (σ s)).M)
          (X.obj (σ (s + (l + 1)))).metric (X.obj (σ s)).metric :=
        hR_on_left_zone.congr (fun y hy => (hrev_germ_final y hy).symm)
      have hLeftClosed :
          MetricApproximation.PartialDiffeomorphMetricApproximationBounds (I := I)
            (Metric.closedBall ((X.obj (σ s)).basepoint) Rnext) c0Next covNext p
            (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s (l + 1))
            (X.obj (σ s)).metric (X.obj (σ (s + (l + 1)))).metric :=
        MetricApproximation.PartialDiffeomorphMetricApproximationBounds.ofParts hsrcFchain hFclosed hLeftReverse
      have hLeftOpen :
          MetricApproximation.PartialDiffeomorphMetricApproximationBounds (I := I)
            (Metric.ball ((X.obj (σ s)).basepoint) Rnext) c0Next covNext p
            (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ s (l + 1))
            (X.obj (σ s)).metric (X.obj (σ (s + (l + 1)))).metric :=
        hLeftClosed.mono Metric.ball_subset_closedBall le_rfl le_rfl
      have hRightOpen :
          MetricApproximation.PartialDiffeomorphMetricApproximationBounds (I := I)
            (Metric.ball ((X.obj (σ s)).basepoint) Rnext) c0Next covNext p
            (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainCompOfAddEq (I := I) (Mf := fun i => (X.obj (σ i)).M) Ψ (l + 1) s
              (s + (l + 1)) rfl)
            (X.obj (σ s)).metric (X.obj (σ (s + (l + 1)))).metric :=
        hRightClosed.mono Metric.ball_subset_closedBall le_rfl le_rfl
      exact ⟨⟨hLeftOpen⟩, fun m hm => by
        cases hm
        exact ⟨hRightOpen⟩⟩

end Endpoint


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.DirectedSubsequence

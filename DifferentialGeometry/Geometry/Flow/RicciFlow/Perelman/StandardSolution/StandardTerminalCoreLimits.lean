module

public import DifferentialGeometry.Geometry.Curvature.RiemannRicciNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCoreMaps
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompleteReferenceLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardTerminalCompactMetricBounds
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts

@[expose] public section

noncomputable section
open DifferentialGeometry.Geometry.Neck.StandardCap

open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.StandardCap DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.RicciFlow
abbrev StandardTerminalCoreLimits.E3 := EuclideanSpace ℝ (Fin 3)
abbrev StandardTerminalCoreLimits.E4 := EuclideanSpace ℝ (Fin 4)
abbrev StandardTerminalCoreLimits.S3 := Metric.sphere (0 : StandardTerminalCoreLimits.E4) 1

private theorem ricci_bound_of_mixed_zero
    (τ : ℝ) (hτ : 0 < τ)
    (Z : SolutionOn (I := 𝓡 3) (M := StandardTerminalCoreLimits.S3) (RealTimeInterval.closed 0 τ hτ.le))
    (B : ℝ)
    (hRm : ∀ t ∈ Icc 0 τ, ∀ y : StandardTerminalCoreLimits.S3,
      Real.sqrt (normSq0S (Z.base.metric t) y 4 (nablaKRm04Field Z t 0 y)) ≤ B) :
    ∀ t ∈ Icc 0 τ, ∀ y : StandardTerminalCoreLimits.S3, ricciNorm Z t y ≤ 81 * B ^ 2 := by
  intro t ht y
  have hRsq := (Real.sqrt_le_iff.mp (hRm t ht y)).2
  have hh := ricTower_normSq_le Z t 0 y
  norm_num only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat,
    Nat.reduceAdd, pow_succ, pow_zero] at hh
  change ricciNorm Z t y ≤ 81 *
    normSq0S (Z.base.metric t) y 4 (nablaKRm04Field Z t 0 y) at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hRsq (by norm_num))

private theorem sqrt_rm_bound_of_ricci_bound
    (g : SmoothRiemannianMetric (𝓡 3) StandardTerminalCoreLimits.E3)
    (x : StandardTerminalCoreLimits.E3) (B : ℝ) (hB : 0 ≤ B)
    (hRic : normSq0S g x 2 (metricRicci g x) ≤ 81 * B ^ 2) :
    Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ 567 * B := by
  have hsqrt : Real.sqrt (normSq0S g x 2 (metricRicci g x)) ≤ 9 * B := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (by norm_num) hB, ?_⟩
    calc
      normSq0S g x 2 (metricRicci g x) ≤ 81 * B ^ 2 := hRic
      _ = (9 * B) ^ 2 := by ring
  have hthree := sqrt_normSq_metricRm04_le_ricci_three g x
    (by change Module.finrank ℝ StandardTerminalCoreLimits.E3 = 3; exact finrank_euclideanSpace_fin)
  calc
    Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤
        63 * Real.sqrt (normSq0S g x 2 (metricRicci g x)) := hthree
    _ ≤ 63 * (9 * B) := mul_le_mul_of_nonneg_left hsqrt (by norm_num)
    _ = 567 * B := by ring

private theorem compact_core_limit_rm_bound
    (g : SmoothRiemannianMetric (𝓡 3) StandardTerminalCoreLimits.E3)
    (north : StandardTerminalCoreLimits.S3) (τ : ℝ) (hτ : 0 < τ)
    (Z : ℕ → SolutionOn (I := 𝓡 3) (M := StandardTerminalCoreLimits.S3)
      (RealTimeInterval.closed 0 τ hτ.le))
    (hZ : ∀ j, IsSolutionOn (Z j)) (B Λ : ℝ) (hB : 0 ≤ B) (hΛ : 1 ≤ Λ)
    (hRm : ∀ j, ∀ t ∈ Icc 0 τ, ∀ y : StandardTerminalCoreLimits.S3,
      Real.sqrt (normSq0S ((Z j).base.metric t) y 4 (nablaKRm04Field (Z j) t 0 y)) ≤ B) :
    let Φ := compactCorePointedMaps g north Z hZ
    let hsrc := compactCorePointedMaps_sourceSigma g north Z hZ
    let htgt := compactCorePointedMaps_targetSigma g north Z hZ
    ∀ (bf : BumpFamily Φ) (co : FlowMetricConvergenceData Φ g bf hsrc htgt 0 τ),
      (∀ stage t, t ∈ Icc 0 τ →
        letI : TopologicalSpace (SourceDomain Φ stage) := sourceDomTop Φ stage
        letI : ChartedSpace StandardTerminalCoreLimits.E3 (SourceDomain Φ stage) := sourceDomCharted Φ stage
        letI : IsManifold (𝓡 3) ∞ (SourceDomain Φ stage) := sourceDomSmooth Φ stage
        ∀ (y : SourceDomain Φ stage) (v : TangentSpace (𝓡 3) y),
          Λ⁻¹ * g.inner y.val v v ≤ (sourceMetric Φ hsrc htgt stage t).inner y v v) →
      (∀ q : ℕ, ∃ Cq : ℝ, ∀ stage t, t ∈ Icc 0 τ → ∀ x ∈ bf.grow stage,
        metricCovDerivNorm q (gSeqExt Φ g bf hsrc htgt stage t) g x ≤ Cq) →
      ∀ t ∈ Icc 0 τ, ∀ x : StandardTerminalCoreLimits.E3,
        Real.sqrt (normSq0S (co.gInf t) x 4 (metricRm04 (co.gInf t) x)) ≤ 567 * B := by
  intro Φ hsrc htgt bf co hbound hcovTail t ht x
  have hRicSeq := fun j => ricci_bound_of_mixed_zero τ hτ (Z j) B (hRm j)
  have hlow : 0 < Λ⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hΛ)
  have hconv := co.ricNorm_convergence_at Φ g bf hsrc htgt 0 τ Λ⁻¹ hlow hbound hcovTail ht x
  have hRic : normSq0S (co.gInf t) x 2 (metricRicci (co.gInf t) x) ≤ 81 * B ^ 2 := by
    apply le_of_tendsto hconv
    exact Filter.Eventually.of_forall (fun j => hRicSeq (co.φ j) t ht _)
  exact sqrt_rm_bound_of_ricci_bound (co.gInf t) x B hB hRic

private theorem exists_compact_core_reference_limit
    (g : SmoothRiemannianMetric (𝓡 3) StandardTerminalCoreLimits.E3)
    (north : StandardTerminalCoreLimits.S3) (τ : ℝ) (hτ : 0 < τ)
    (Z : ℕ → SolutionOn (I := 𝓡 3) (M := StandardTerminalCoreLimits.S3)
      (RealTimeInterval.closed 0 τ hτ.le))
    (hZ : ∀ j, IsSolutionOn (Z j)) (hg : RiemannianMetricComplete g)
    (hzero : ∀ j, (Z j).base.metric 0 =
      compactDoubleTruncationMetric north (compactCapApproximationRadius (j + 2))
        (compactCapApproximationRadius_large (j + 2)) g)
    (B Λ : ℝ) (hB : 0 ≤ B) (hΛ : 1 ≤ Λ)
    (C L : ℕ → ℝ) (hC : ∀ N, 0 ≤ C N) (hL : ∀ N, 0 ≤ L N)
    (he : ∀ j, ∀ t ∈ Icc 0 τ,
      MetricUniformEquivalentOn univ ((Z j).base.metric 0) ((Z j).base.metric t) Λ)
    (hc : ∀ j N, ∀ t ∈ Icc 0 τ, ∀ x : StandardTerminalCoreLimits.S3,
      metricCovDerivNorm N ((Z j).base.metric t) ((Z j).base.metric 0) x ≤ C N)
    (hl : ∀ j N, ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ x : StandardTerminalCoreLimits.S3,
      metricDerivNorm N ((Z j).base.metric s) ((Z j).base.metric t)
        ((Z j).base.metric 0) x ≤ L N * |s - t|)
    (hRm : ∀ j, ∀ t ∈ Icc 0 τ, ∀ y : StandardTerminalCoreLimits.S3,
      Real.sqrt (normSq0S ((Z j).base.metric t) y 4 (nablaKRm04Field (Z j) t 0 y)) ≤ B) :
    let Φ := compactCorePointedMaps g north Z hZ
    let hsrc := compactCorePointedMaps_sourceSigma g north Z hZ
    let htgt := compactCorePointedMaps_targetSigma g north Z hZ
    ∃ bf : BumpFamily Φ,
    ∃ co : FlowMetricConvergenceData Φ g bf hsrc htgt 0 τ,
      (∀ stage t, t ∈ Icc 0 τ →
        letI : TopologicalSpace (SourceDomain Φ stage) := sourceDomTop Φ stage
        letI : ChartedSpace StandardTerminalCoreLimits.E3 (SourceDomain Φ stage) := sourceDomCharted Φ stage
        letI : IsManifold (𝓡 3) ∞ (SourceDomain Φ stage) := sourceDomSmooth Φ stage
        ∀ (y : SourceDomain Φ stage) (v : TangentSpace (𝓡 3) y),
          Λ⁻¹ * g.inner y.val v v ≤
            (sourceMetric Φ hsrc htgt stage t).inner y v v) ∧
      (∀ q : ℕ, ∃ Cq : ℝ, ∀ stage t, t ∈ Icc 0 τ → ∀ x ∈ bf.grow stage,
        metricCovDerivNorm q (gSeqExt Φ g bf hsrc htgt stage t) g x ≤ Cq) ∧
      co.gInf 0 = g ∧
      (∀ t ∈ Icc 0 τ, RiemannianMetricComplete (co.gInf t)) ∧
      (∀ (r : ℕ) (x₀ : StandardTerminalCoreLimits.E3) (i j : Fin (Module.finrank ℝ StandardTerminalCoreLimits.E3)),
        ContinuousOn
          (fun p : ℝ × StandardTerminalCoreLimits.E3 => iteratedFDeriv ℝ r (chartGramOnE (co.gInf p.1) x₀ i j) p.2)
          (Icc 0 τ ×ˢ interior (extChartAt (𝓡 3) x₀).target)) ∧
      (∀ (x₀ : StandardTerminalCoreLimits.E3) (i j : Fin (Module.finrank ℝ StandardTerminalCoreLimits.E3)),
        ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × StandardTerminalCoreLimits.E3 => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (co.gInf p.1) x₀ p.2 i j)
          (Icc 0 τ ×ˢ (trivializationAt StandardTerminalCoreLimits.E3 (TangentSpace (𝓡 3)) x₀).baseSet)) ∧
      (∀ t ∈ Ioo 0 τ, ∀ (x : StandardTerminalCoreLimits.E3) (v w : TangentSpace (𝓡 3) x),
        HasDerivAt (fun r => (co.gInf r).inner x v w)
          (-2 * ricciTensor (co.gInf t) x v w) t) ∧
      (∀ K : Set StandardTerminalCoreLimits.E3, IsCompact K → ∀ p : ℕ, ∃ Lp : ℝ, 0 ≤ Lp ∧
        ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ a : ℕ, a ≤ p → ∀ x ∈ K,
          metricDerivNorm a (co.gInf s) (co.gInf t) g x ≤ Lp * |s - t|) ∧
      ∀ t ∈ Icc 0 τ, ∀ x : StandardTerminalCoreLimits.E3,
        Real.sqrt (normSq0S (co.gInf t) x 4 (metricRm04 (co.gInf t) x)) ≤ 567 * B := by
  intro Φ hsrc htgt
  have hi := compactCorePointedMaps_initial g north Z hZ hzero
  obtain ⟨hesrc, hbounds⟩ :=
    compactCorePointedMaps_reference_bounds g north Z hZ hzero τ Λ C L hC hL he hc hl
  obtain ⟨bf, co, hbound, hcovTail, hinit, hcomplete, hjlim, hglim, hplim, hllim⟩ :=
    exists_complete_closed_reference_limit Φ τ hτ subset_rfl subset_rfl
      hg.complete hsrc htgt Λ hΛ hi hesrc hbounds
  refine ⟨bf, co, hbound, hcovTail, hinit, hcomplete, hjlim, hglim, hplim, hllim, ?_⟩
  exact compact_core_limit_rm_bound g north τ hτ Z hZ B Λ hB hΛ hRm bf co hbound hcovTail

theorem standard_uniform_terminal_core_limits :
    ∃ α : ℝ, 0 < α ∧ ∃ Λ : ℝ, 1 ≤ Λ ∧ ∃ C L D A : ℕ → ℝ,
      (∀ N, 0 ≤ C N) ∧ (∀ N, 0 ≤ L N) ∧ (∀ N, 0 ≤ D N) ∧ (∀ N, 0 < A N) ∧
      ∃ ell : ℝ, 0 < ell ∧ ∃ τ : ℝ, ∃ hτ : 0 < τ, ∃ B : ℕ → ℝ,
      (∀ N, 0 ≤ B N) ∧ ∃ ΛZ : ℝ, 1 ≤ ΛZ ∧ ∃ CZ LZ : ℕ → ℝ,
      (∀ N, 0 ≤ CZ N) ∧ (∀ N, 0 ≤ LZ N) ∧
      ∀ S : PartialStandardSolution, ∀ T : ℝ, 0 < T → T ≤ α →
        ENNReal.ofReal T ≤ S.lifetime →
        ∃ G : ℝ → SmoothRiemannianMetric (𝓡 3) StandardTerminalCoreLimits.E3,
          (∀ t ∈ Ico 0 T, G t = S.metric t) ∧
          G 0 = DifferentialGeometry.RicciFlow.StandardCap.metric ∧
          (∀ t ∈ Icc 0 T, RiemannianMetricComplete (G t)) ∧
          (∀ t ∈ Icc 0 T, MetricUniformEquivalentOn univ DifferentialGeometry.RicciFlow.StandardCap.metric (G t) Λ) ∧
          (∀ N : ℕ, ∀ t ∈ Icc 0 T, ∀ x : StandardTerminalCoreLimits.E3,
            metricCovDerivNorm N (G t) DifferentialGeometry.RicciFlow.StandardCap.metric x ≤ C N) ∧
          (∀ N : ℕ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ x : StandardTerminalCoreLimits.E3,
            metricDerivNorm N (G s) (G t) DifferentialGeometry.RicciFlow.StandardCap.metric x ≤ L N * |s - t|) ∧
          (∀ (r : ℕ) (x₀ : StandardTerminalCoreLimits.E3) (i j : Fin (Module.finrank ℝ StandardTerminalCoreLimits.E3)),
            ContinuousOn
              (fun p : ℝ × StandardTerminalCoreLimits.E3 => iteratedFDeriv ℝ r (chartGramOnE (G p.1) x₀ i j) p.2)
              (Icc 0 T ×ˢ interior (extChartAt (𝓡 3) x₀).target)) ∧
          (∀ t ∈ Ico 0 T, ∀ (x : StandardTerminalCoreLimits.E3) (v w : TangentSpace (𝓡 3) x),
            HasDerivWithinAt (fun s => (G s).inner x v w)
              (-2 * ricciTensor (G t) x v w) (Ici 0) t) ∧
          (∀ (x₀ : StandardTerminalCoreLimits.E3) (i j : Fin (Module.finrank ℝ StandardTerminalCoreLimits.E3)),
            ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
              (fun p : ℝ × StandardTerminalCoreLimits.E3 => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (G p.1) x₀ p.2 i j)
              (Icc 0 T ×ˢ (trivializationAt StandardTerminalCoreLimits.E3 (TangentSpace (𝓡 3)) x₀).baseSet)) ∧
          (∀ t ∈ Icc 0 T, ∀ (x : StandardTerminalCoreLimits.E3) (v w : TangentSpace (𝓡 3) x),
            HasDerivWithinAt (fun s => (G s).inner x v w)
              (-2 * ricciTensor (G t) x v w) (Icc 0 T) t) ∧
          (∀ (R : ℝ) (hR : 2 < R),
            RiemannianMetricComplete (metricTruncation (G T) R hR) ∧
            (∀ (x : StandardTerminalCoreLimits.E3) (v : TangentSpace (𝓡 3) x),
              ell * DifferentialGeometry.RicciFlow.StandardCap.metric.inner x v v ≤
                (metricTruncation (G T) R hR).inner x v v) ∧
            (∀ (x : StandardTerminalCoreLimits.E3), ‖x‖ ≤ R - 2 → ∀ (v w : TangentSpace (𝓡 3) x),
              (metricTruncation (G T) R hR).inner x v w = (G T).inner x v w) ∧
            (∀ (x : StandardTerminalCoreLimits.E3), R - 1 ≤ ‖x‖ → ∀ (v w : TangentSpace (𝓡 3) x),
              (metricTruncation (G T) R hR).inner x v w =
                DifferentialGeometry.RicciFlow.StandardCap.metric.inner x v w)) ∧
          (∀ (R : ℝ) (hR : 2 < R), transitionEnd + 4 ≤ R →
            (∀ N j : ℕ, j ≤ N → ∀ x : StandardTerminalCoreLimits.E3,
              metricDerivNorm j (metricTruncation (G T) R hR)
                DifferentialGeometry.RicciFlow.StandardCap.metric DifferentialGeometry.RicciFlow.StandardCap.metric x ≤ D N) ∧
            (∀ k : ℕ, ∀ x : StandardTerminalCoreLimits.E3,
              Real.sqrt (normSq0S (metricTruncation (G T) R hR) x (4 + k)
                (iterCov (metricTruncation (G T) R hR) 4
                  (metricRm04 (metricTruncation (G T) R hR)) k x)) ≤ A k)) ∧
          (∀ (north : StandardTerminalCoreLimits.S3) (R : ℝ) (hR : max transitionEnd 2 + 2 ≤ R),
            transitionEnd + 4 ≤ R →
            ∃ Z : SolutionOn (I := 𝓡 3) (M := StandardTerminalCoreLimits.S3) (RealTimeInterval.closed 0 τ hτ.le),
              IsSolutionOn Z ∧ Z.base.metric 0 = compactDoubleTruncationMetric north R hR (G T) ∧
              (∀ t ∈ Icc 0 τ, RiemannianMetricComplete (Z.base.metric t)) ∧
              (∀ (x₀ : StandardTerminalCoreLimits.S3) (i j : Fin (Module.finrank ℝ StandardTerminalCoreLimits.E3)),
                ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
                  (fun p : ℝ × StandardTerminalCoreLimits.S3 => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (Z.base.metric p.1) x₀ p.2 i j)
                  (Icc 0 τ ×ˢ (trivializationAt StandardTerminalCoreLimits.E3 (TangentSpace (𝓡 3)) x₀).baseSet)) ∧
              (∀ t ∈ Icc 0 τ, ∀ (x : StandardTerminalCoreLimits.S3) (v w : TangentSpace (𝓡 3) x),
                HasDerivWithinAt (fun r => (Z.base.metric r).inner x v w)
                  (-2 * ricciTensor (Z.base.metric t) x v w) (Ici 0) t) ∧
              (∀ N a b : ℕ, a + 2 * b ≤ N → ∀ t ∈ Icc 0 τ, ∀ x : StandardTerminalCoreLimits.S3,
                Real.sqrt (normSq0S (Z.base.metric t) x (4 + a)
                  (iteratedCovariantTimeDerivWithin Z.base.metric
                    (fun r => nablaKRm04Field Z r a x) (Icc 0 τ) b t)) ≤ B N) ∧
              (∀ x ∈ Metric.ball (0 : StandardTerminalCoreLimits.E3) (R + 1), ∀ v w : StandardTerminalCoreLimits.E3,
                (Z.base.metric 0).inner (compactDoubleCapMap north R x)
                  (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north R) x v)
                  (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north R) x w) =
                    (metricTruncation (G T) R (by linarith [le_max_right transitionEnd 2])).inner x v w) ∧
              (∀ (x : StandardTerminalCoreLimits.E3), ‖x‖ ≤ R - 2 → ∀ v w : StandardTerminalCoreLimits.E3,
                (Z.base.metric 0).inner (compactDoubleCapMap north R x)
                  (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north R) x v)
                  (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north R) x w) =
                    (G T).inner x v w) ∧
              (∀ t ∈ Icc 0 τ, MetricUniformEquivalentOn univ
                (Z.base.metric 0) (Z.base.metric t) ΛZ) ∧
              (∀ N : ℕ, ∀ t ∈ Icc 0 τ, ∀ x : StandardTerminalCoreLimits.S3,
                metricCovDerivNorm N (Z.base.metric t) (Z.base.metric 0) x ≤ CZ N) ∧
              ∀ N : ℕ, ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ x : StandardTerminalCoreLimits.S3,
                metricDerivNorm N (Z.base.metric s) (Z.base.metric t)
                  (Z.base.metric 0) x ≤ LZ N * |s - t|) ∧
          ∀ north : StandardTerminalCoreLimits.S3,
            ∃ Z : ℕ → SolutionOn (I := 𝓡 3) (M := StandardTerminalCoreLimits.S3) (RealTimeInterval.closed 0 τ hτ.le),
            ∃ hZ : ∀ j, IsSolutionOn (Z j),
              (∀ stage : ℕ,
                let R := compactCapApproximationRadius (stage + 2)
                let hR := compactCapApproximationRadius_large (stage + 2)
                (Z stage).base.metric 0 = compactDoubleTruncationMetric north R hR (G T) ∧
              (∀ t ∈ Icc 0 τ, RiemannianMetricComplete ((Z stage).base.metric t)) ∧
              (∀ (x₀ : StandardTerminalCoreLimits.S3) (i j : Fin (Module.finrank ℝ StandardTerminalCoreLimits.E3)),
                ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
                  (fun p : ℝ × StandardTerminalCoreLimits.S3 => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix ((Z stage).base.metric p.1) x₀ p.2 i j)
                  (Icc 0 τ ×ˢ (trivializationAt StandardTerminalCoreLimits.E3 (TangentSpace (𝓡 3)) x₀).baseSet)) ∧
              (∀ t ∈ Icc 0 τ, ∀ (x : StandardTerminalCoreLimits.S3) (v w : TangentSpace (𝓡 3) x),
                HasDerivWithinAt (fun r => ((Z stage).base.metric r).inner x v w)
                  (-2 * ricciTensor ((Z stage).base.metric t) x v w) (Ici 0) t) ∧
              (∀ N a b : ℕ, a + 2 * b ≤ N → ∀ t ∈ Icc 0 τ, ∀ x : StandardTerminalCoreLimits.S3,
                Real.sqrt (normSq0S ((Z stage).base.metric t) x (4 + a)
                  (iteratedCovariantTimeDerivWithin (Z stage).base.metric
                    (fun r => nablaKRm04Field (Z stage) r a x) (Icc 0 τ) b t)) ≤ B N) ∧
              (∀ x ∈ Metric.ball (0 : StandardTerminalCoreLimits.E3) (R + 1), ∀ v w : StandardTerminalCoreLimits.E3,
                ((Z stage).base.metric 0).inner (compactDoubleCapMap north R x)
                  (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north R) x v)
                  (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north R) x w) =
                    (metricTruncation (G T) R (by linarith [le_max_right transitionEnd 2])).inner x v w) ∧
              (∀ (x : StandardTerminalCoreLimits.E3), ‖x‖ ≤ R - 2 → ∀ v w : StandardTerminalCoreLimits.E3,
                ((Z stage).base.metric 0).inner (compactDoubleCapMap north R x)
                  (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north R) x v)
                  (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north R) x w) =
                    (G T).inner x v w) ∧
              (∀ t ∈ Icc 0 τ, MetricUniformEquivalentOn univ
                ((Z stage).base.metric 0) ((Z stage).base.metric t) ΛZ) ∧
              (∀ N : ℕ, ∀ t ∈ Icc 0 τ, ∀ x : StandardTerminalCoreLimits.S3,
                metricCovDerivNorm N ((Z stage).base.metric t) ((Z stage).base.metric 0) x ≤ CZ N) ∧
              ∀ N : ℕ, ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ x : StandardTerminalCoreLimits.S3,
                metricDerivNorm N ((Z stage).base.metric s) ((Z stage).base.metric t)
                  ((Z stage).base.metric 0) x ≤ LZ N * |s - t|) ∧
              let Φ := compactCorePointedMaps (G T) north Z hZ
              let hsrc := compactCorePointedMaps_sourceSigma (G T) north Z hZ
              let htgt := compactCorePointedMaps_targetSigma (G T) north Z hZ
              ∃ bf : BumpFamily Φ,
              ∃ co : FlowMetricConvergenceData Φ (G T) bf hsrc htgt 0 τ,
                (∀ stage t, t ∈ Icc 0 τ →
                  letI : TopologicalSpace (SourceDomain Φ stage) := sourceDomTop Φ stage
                  letI : ChartedSpace StandardTerminalCoreLimits.E3 (SourceDomain Φ stage) := sourceDomCharted Φ stage
                  letI : IsManifold (𝓡 3) ∞ (SourceDomain Φ stage) := sourceDomSmooth Φ stage
                  ∀ (y : SourceDomain Φ stage) (v : TangentSpace (𝓡 3) y),
                    ΛZ⁻¹ * (G T).inner y.val v v ≤
                      (sourceMetric Φ hsrc htgt stage t).inner y v v) ∧
                (∀ q : ℕ, ∃ Cq : ℝ, ∀ stage t, t ∈ Icc 0 τ → ∀ x ∈ bf.grow stage,
                  metricCovDerivNorm q (gSeqExt Φ (G T) bf hsrc htgt stage t) (G T) x ≤ Cq) ∧
                co.gInf 0 = G T ∧
                (∀ t ∈ Icc 0 τ, RiemannianMetricComplete (co.gInf t)) ∧
                (∀ (r : ℕ) (x₀ : StandardTerminalCoreLimits.E3) (i j : Fin (Module.finrank ℝ StandardTerminalCoreLimits.E3)),
                  ContinuousOn
                    (fun p : ℝ × StandardTerminalCoreLimits.E3 => iteratedFDeriv ℝ r (chartGramOnE (co.gInf p.1) x₀ i j) p.2)
                    (Icc 0 τ ×ˢ interior (extChartAt (𝓡 3) x₀).target)) ∧
                (∀ (x₀ : StandardTerminalCoreLimits.E3) (i j : Fin (Module.finrank ℝ StandardTerminalCoreLimits.E3)),
                  ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
                    (fun p : ℝ × StandardTerminalCoreLimits.E3 => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (co.gInf p.1) x₀ p.2 i j)
                    (Icc 0 τ ×ˢ (trivializationAt StandardTerminalCoreLimits.E3 (TangentSpace (𝓡 3)) x₀).baseSet)) ∧
                (∀ t ∈ Ioo 0 τ, ∀ (x : StandardTerminalCoreLimits.E3) (v w : TangentSpace (𝓡 3) x),
                  HasDerivAt (fun r => (co.gInf r).inner x v w)
                    (-2 * ricciTensor (co.gInf t) x v w) t) ∧
                (∀ K : Set StandardTerminalCoreLimits.E3, IsCompact K → ∀ p : ℕ, ∃ Lp : ℝ, 0 ≤ Lp ∧
                  ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ a : ℕ, a ≤ p → ∀ x ∈ K,
                    metricDerivNorm a (co.gInf s) (co.gInf t) (G T) x ≤ Lp * |s - t|) ∧
                ∀ t ∈ Icc 0 τ, ∀ x : StandardTerminalCoreLimits.E3,
                  Real.sqrt (normSq0S (co.gInf t) x 4 (metricRm04 (co.gInf t) x)) ≤ 567 * B 0 := by
  classical
  obtain ⟨α, hα, Λ, hΛ, C, L, D, A, hC, hL, hD, hA, ell, hell,
    τ, hτ, B, hB, ΛZ, hΛZ, CZ, LZ, hCZ, hLZ, hfamily⟩ :=
      standard_uniform_terminal_compact_metric_bounds
  refine ⟨α, hα, Λ, hΛ, C, L, D, A, hC, hL, hD, hA, ell, hell,
    τ, hτ, B, hB, ΛZ, hΛZ, CZ, LZ, hCZ, hLZ, ?_⟩
  intro S T hT hTα hTS
  obtain ⟨G, hEq, hzero, hc, he, hCov, hLip, hj, hpde, hgram, hclosed,
    htrunc, hjets, hflows⟩ := hfamily S T hT hTα hTS
  refine ⟨G, hEq, hzero, hc, he, hCov, hLip, hj, hpde, hgram, hclosed,
    htrunc, hjets, hflows, ?_⟩
  intro north
  let hstage := fun j : ℕ => hflows north (compactCapApproximationRadius (j + 2))
    (compactCapApproximationRadius_large (j + 2)) (compactCapCoreApproximationRadius_large j)
  obtain ⟨Z, hdata⟩ := Classical.axiomOfChoice hstage
  have hZ : ∀ j, IsSolutionOn (Z j) := fun j => (hdata j).1
  have hz := fun j => (hdata j).2.1
  have hm := fun j => (hdata j).2.2.2.2.2.1
  have hmetrics := fun j => (hdata j).2.2.2.2.2.2.2.2
  have heZ := fun j => (hmetrics j).1
  have hcZ := fun j => (hmetrics j).2.1
  have hlZ := fun j => (hmetrics j).2.2
  refine ⟨Z, hZ, (fun j => (hdata j).2), ?_⟩
  exact exists_compact_core_reference_limit (G T) north τ hτ Z hZ (hc T ⟨hT.le, le_rfl⟩)
    hz (B 0) ΛZ (hB 0) hΛZ CZ LZ hCZ hLZ heZ hcZ hlZ
    (fun j => hm j 0 0 0 (by norm_num))
end DifferentialGeometry.RicciFlow

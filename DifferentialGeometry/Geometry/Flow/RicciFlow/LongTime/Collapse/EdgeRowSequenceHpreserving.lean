module

public import DifferentialGeometry.Geometry.Comparison.Splitting.ThreeManifold
public import DifferentialGeometry.Geometry.Collapse.EdgeRowSequence
public import DifferentialGeometry.Geometry.Collapse.EdgeRowSlabHpreserving
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Order.ENatWithTop
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.EdgeRowSequence
public import DifferentialGeometry.Analysis.LinearAlgebra.Rank
public import DifferentialGeometry.Topology.Compactness.Sublevel
public import DifferentialGeometry.Geometry.Collapse.EdgeRowEstimates

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Function Filter Metric Manifold
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

open DifferentialGeometry.Analysis DifferentialGeometry.Topology
open DifferentialGeometry.Manifold DifferentialGeometry.Manifold.RegularLevel
open DifferentialGeometry.Analysis.Calculus.MapConvergence
open DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Geodesic.Convergence
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Operator

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

theorem eventually_edgeSourceSlab_disk_bundle_Hpreserving
    {N : Type} [MetricSpace N] [ChartedSpace E3 N] [IsManifold 𝓘(ℝ, E3) ∞ N] [ProperSpace N]
    [ConnectedSpace N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)] [IsRiemannianManifold 𝓘(ℝ, E3) N]
    {M : ℕ → Type} [∀ i, MetricSpace (M i)] [∀ i, ChartedSpace E3 (M i)]
    [∀ i, IsManifold 𝓘(ℝ, E3) ∞ (M i)]
    [∀ i, SigmaCompactSpace (M i)]
    [∀ i, RiemannianBundle (fun x : M i => TangentSpace 𝓘(ℝ, E3) x)]
    [∀ i, IsRiemannianManifold 𝓘(ℝ, E3) (M i)] [∀ i, CompleteSpace (M i)]
    [∀ i, IsContinuousRiemannianBundle E3 (fun x : M i => TangentSpace 𝓘(ℝ, E3) x)]
    {k : ℕ} (hk : 3 ≤ k)
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) (((k : ℕ∞) : ℕ∞ω) + 1) E3
      (TangentSpace 𝓘(ℝ, E3) : N → Type _))
    (hGnorm : ∀ (x : N) (w : TangentSpace 𝓘(ℝ, E3) x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x w w)))
    (hGsec : ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, E3) x), 0 ≤ G.sectionalCurvature x v w)
    (oN : ManifoldOrientation (𝓡 3) N 3)
    (g : ∀ i, SmoothRiemannianMetric 𝓘(ℝ, E3) (M i)) (hEnorm : ∀ i, IsMetricNorm (g i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    (q : N) (j : ∀ i, PartialDiffeomorph 𝓘(ℝ, E3) 𝓘(ℝ, E3) N (M i) ((k + 2 : ℕ) : ℕ∞ω))
    (hexh : ∀ C : Set N, IsCompact C → ∀ᶠ i in atTop, C ⊆ (j i).source)
    (hconv : ∀ (x : N) (L : Set E3), IsCompact L → L ⊆ (extChartAt 𝓘(ℝ, E3) x).target →
      MapCPConvergenceOn L 1
        (fun i => pullbackMetricCoefficients (g i)
          ((j i : N → M i) ∘ (extChartAt 𝓘(ℝ, E3) x).symm))
        (DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing.chartCoeff G x))
    (hdist : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball q R, ∀ y ∈ ball q R,
      |dist (j i x) (j i y) - dist x y| < ε)
    (hcover : ∀ a b : ℝ, 0 < a → a < b → ∀ᶠ i in atTop,
      ball (j i q) a ⊆ (j i : N → M i) '' ball q b)
    (hcov : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ y ∈ ball (j i q) R,
      ∃ x ∈ ball q (R + 1), dist (j i x) y < ε)
    {W : Type} [MetricSpace W] (e : N ≃ᵢ WithLp 2 (ℝ × W)) {w₀ : W}
    (heq : e q = WithLp.toLp 2 ((0 : ℝ), w₀))
    {Δ σ ε μ τ κs : ℝ} {Λ : ℝ≥0} (hΔ : 1 ≤ Δ) (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 10 ^ 10) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 10 ^ 8) (hμ : 0 < μ)
    (hμ1 : μ ≤ 1 / 10 ^ 8) (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 10 ^ 30) (hΛ : 100 * Δ * Λ ≤ 1 / 10 ^ 8)
    (hκs : 0 < κs) (hκsΔ : κs * Δ ≤ 1 / 100)
    (Q : ∀ i, M i → WithLp 2 (ℝ × ℝ)) (A : ∀ i, Set (M i)) (U F f ρ : ∀ i, M i → ℝ)
    (hU : ∀ C : Set N, IsCompact C →
      TendstoUniformlyOn (fun i x => U i (j i x)) (fun x => (e x).fst) atTop C)
    (hQU : ∀ i z, (Q i z).fst = U i z)
    (hQp : ∀ i, Q i (j i q) = 0)
    (hQdist : ∀ i, ∀ x ∈ ball (j i q) (200 * Δ), ∀ y ∈ ball (j i q) (200 * Δ),
      |dist (Q i x) (Q i y) - dist x y| ≤ τ * Δ)
    (hheight : ∀ i, ∀ x ∈ ball (j i q) (200 * Δ), 0 ≤ (Q i x).snd)
    (hQcover : ∀ i, ∀ z : WithLp 2 (ℝ × ℝ), |z.fst| ≤ 100 * Δ → z.snd ∈ Icc 0 (100 * Δ) →
      ∃ x ∈ ball (j i q) (200 * Δ), dist (Q i x) z ≤ τ * Δ)
    (hAc : ∀ i, IsClosed (A i)) (hpA : ∀ i, j i q ∈ A i)
    (hborder : ∀ i, ∀ a ∈ A i ∩ ball (j i q) (190 * Δ), (Q i a).snd ≤ τ * Δ)
    (hbordercover : ∀ i, ∀ t : ℝ, |t| ≤ 100 * Δ →
      ∃ a ∈ A i ∩ ball (j i q) (190 * Δ), dist (Q i a) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * Δ)
    (hsec : ∀ i, ∀ z ∈ ball (j i q) (1000 * Δ), Comparison.SectionalBoundedBelowAt (g i) z (-κs ^ 2))
    (hF : ∀ i x, |F i x - infDist x (A i)| < μ * Δ)
    (OF : ∀ i, Set (M i)) (hOF : ∀ i, IsOpen (OF i))
    (hCO : ∀ i, closedBall (j i q) (20 * Δ) ∩
      {y | 3 / 4 * Δ ≤ infDist y (A i) ∧ infDist y (A i) ≤ 21 / 2 * Δ} ⊆ OF i)
    (hFs : ∀ i, ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (F i) (OF i))
    (hFgrad : ∀ i, ∀ y ∈ closedBall (j i q) (20 * Δ) ∩
        {y | 3 / 4 * Δ ≤ infDist y (A i) ∧ infDist y (A i) ≤ 21 / 2 * Δ},
      ∀ v ∈ ContMDiffRiemannianMetric.finiteMinimizingDirectionsTo (g i) (A i) y,
        Real.sqrt ((g i).inner y (gradFun (g i) (F i) y + v) (gradFun (g i) (F i) y + v)) < ε)
    (hquot : ∀ i, ∀ y ∈ closedBall (j i q) (20 * Δ) ∩
        {y | 3 / 4 * Δ ≤ infDist y (A i) ∧ infDist y (A i) ≤ 21 / 2 * Δ},
      Real.sqrt ((g i).inner y (gradFun (g i) (fun z => F i z / ρ i z) y - gradFun (g i) (F i) y)
        (gradFun (g i) (fun z => F i z / ρ i z) y - gradFun (g i) (F i) y)) ≤ 100 * Δ * Λ)
    (hHs : ∀ i, ∀ x ∈ ball (j i q) (20 * Δ), infDist x (A i) < 41 / 4 * Δ →
      ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (Collapse.edgeRowHeight Δ (F i) (ρ i)) x)
    (hρ : ∀ i, LipschitzWith Λ (ρ i)) (hρp : ∀ i, ρ i (j i q) = 1)
    (hρs : ∀ i, ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (ρ i) (ball (j i q) (100 * Δ)))
    (Of : ∀ i, Set (M i)) (hOf : ∀ i, IsOpen (Of i))
    (hOfb : ∀ i, closedBall (j i q) (100 * Δ) ⊆ Of i)
    (hfs : ∀ i, ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (f i) (Of i))
    (hflip : ∀ i, LipschitzWith (Real.toNNReal (1 + σ)) (f i))
    (hfval : ∀ i, ∀ x ∈ ball (j i q) (100 * Δ), |f i x - U i x| < μ * Δ)
    (hftest : ∀ i, ∀ x ∈ ball (j i q) (100 * Δ), ∀ x' ∈ ball (j i q) (1000 * Δ),
      100 * Δ < dist x x' → ∀ w : TangentSpace 𝓘(ℝ, E3) x, (g i).inner x w w = 1 →
      intrinsicGeodesic (g i) (hEnorm i) x w (dist x x') = x' →
      |mvfderiv 𝓘(ℝ, E3) (f i) x w - (U i x' - U i x) / dist x x'| < σ) :
    ∀ᶠ i in atTop,
      ∃ O : TopologicalSpace.Opens (M i),
      (O : Set (M i)) ⊆ ball (j i q) (20 * Δ) ∧
      (∀ y ∈ ball (j i q) (100 * Δ), |f i y| ≤ 4 * Δ → Collapse.edgeRowHeight Δ (F i) (ρ i) y ≤ 4 * Δ → y ∈ O) ∧
      ∀ (a₀ b₀ : ℝ), -(4 * Δ) < a₀ → ∀ (h0 : (0 : ℝ) ∈ Ioo a₀ b₀), b₀ < 4 * Δ →
      letI := chartedSpaceTransHomeomorph (M := O) Manifold.euclideanThreeProdHomeomorph
      letI : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ O := Manifold.edgeSource_isManifold
      ∃ (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ (fun y : O => f i y))
        (hB : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
          (fun y : O => 4 * Δ - Collapse.edgeRowHeight Δ (F i) (ρ i) y))
        (hreg : ∀ y : O, f i y = 0 → 0 ≤ 4 * Δ - Collapse.edgeRowHeight Δ (F i) (ρ i) y →
          Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) (fun y : O => f i y) y))
        (hregb : ∀ y : O, f i y = 0 → 4 * Δ - Collapse.edgeRowHeight Δ (F i) (ρ i) y = 0 →
          Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
            (fun y : O => ((f i y, 4 * Δ - Collapse.edgeRowHeight Δ (F i) (ρ i) y) : ℝ × ℝ)) y)),
        letI := regularSublevelChartedSpace finrank_real_prod_euclideanTwo hΨ hB hreg hregb
        let Q₀ : TopologicalSpace.Opens ℝ := ⟨Ioo a₀ b₀, isOpen_Ioo⟩
        Nonempty (ClosedCell 2 ≃ₘ⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯
          {y : O // f i y = 0 ∧ 0 ≤ 4 * Δ - Collapse.edgeRowHeight Δ (F i) (ρ i) y}) ∧
        CompactSpace {y : O // f i y = 0 ∧ 0 ≤ 4 * Δ - Collapse.edgeRowHeight Δ (F i) (ρ i) y} ∧
        ConnectedSpace {y : O // f i y = 0 ∧ 0 ≤ 4 * Δ - Collapse.edgeRowHeight Δ (F i) (ρ i) y} ∧
        (∃ Θ' : {y : O // f i y = 0 ∧ 0 ≤ 4 * Δ - Collapse.edgeRowHeight Δ (F i) (ρ i) y} × Q₀ → O,
          ContMDiff ((𝓡∂ (1 + 1)).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ Θ' ∧
          (∀ p, f i (Θ' p) = p.2 ∧ 0 ≤ 4 * Δ - Collapse.edgeRowHeight Δ (F i) (ρ i) (Θ' p)) ∧
          (∀ x, Θ' (x, ⟨0, h0⟩) = x) ∧ Injective Θ' ∧
          (∃ r' : ℝ, 0 < r' ∧ (∀ p, 4 * Δ - Collapse.edgeRowHeight Δ (F i) (ρ i) p.1 < r' → Collapse.edgeRowHeight Δ (F i) (ρ i) (Θ' p) = Collapse.edgeRowHeight Δ (F i) (ρ i) p.1) ∧
            ∃ (U : Set O) (hU : IsOpen U),
            ∃ D : ℝ → (⟨U, hU⟩ : TopologicalSpace.Opens O) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯
                (⟨U, hU⟩ : TopologicalSpace.Opens O),
              ContMDiff (𝓘(ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
                (fun q : ℝ × (⟨U, hU⟩ : TopologicalSpace.Opens O) => D q.1 q.2) ∧
              D 0 = Diffeomorph.refl _ _ ∞ ∧ (∀ s t, (D s).trans (D t) = D (s + t)) ∧
              (∀ p, ∃ hp : (p.1 : O) ∈ U, Θ' p = (D (p.2 : ℝ) ⟨p.1, hp⟩ : O)) ∧
              (∀ z : (⟨U, hU⟩ : TopologicalSpace.Opens O), f i (z : O) = 0 →
                -r' ≤ 4 * Δ - Collapse.edgeRowHeight Δ (F i) (ρ i) (z : O) → ∀ t ∈ Ioo a₀ b₀, f i (D t z : O) = t) ∧
              ∀ (z : (⟨U, hU⟩ : TopologicalSpace.Opens O)) (t : ℝ), |4 * Δ - Collapse.edgeRowHeight Δ (F i) (ρ i) (z : O)| < r' →
                Collapse.edgeRowHeight Δ (F i) (ρ i) (D t z : O) = Collapse.edgeRowHeight Δ (F i) (ρ i) (z : O)) ∧
          ∃ O' : Set O, IsOpen O' ∧
            (∀ y : O, f i y ∈ Ioo a₀ b₀ → 0 ≤ 4 * Δ - Collapse.edgeRowHeight Δ (F i) (ρ i) y → y ∈ O') ∧
            ∃ R : O → O, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ R O' ∧
              ∀ (y : O) (hy : f i y ∈ Ioo a₀ b₀),
                0 ≤ 4 * Δ - Collapse.edgeRowHeight Δ (F i) (ρ i) y →
                ∃ hR : f i (R y) = 0 ∧ 0 ≤ 4 * Δ - Collapse.edgeRowHeight Δ (F i) (ρ i) (R y),
                  Θ' (⟨R y, hR⟩, ⟨f i y, hy⟩) = y) ∧
        ∀ y : {y : O // f i y = 0 ∧ 0 ≤ 4 * Δ - Collapse.edgeRowHeight Δ (F i) (ρ i) y},
          (𝓡∂ (1 + 1)).IsBoundaryPoint y ↔ Collapse.edgeRowHeight Δ (F i) (ρ i) y = 4 * Δ := by
  have hΔ0 : 0 < Δ := by linarith
  have hΔi : 0 < Δ⁻¹ := inv_pos.mpr hΔ0
  have hk2 : (2 : ℕ∞) ≤ (k : ℕ∞) := by exact_mod_cast (show 2 ≤ k by omega)
  have _ : CompleteSpace N := complete_of_proper
  have _ : SecondCountableTopology N := secondCountable_of_proper
  obtain ⟨S, mS, cS, _iS, ψ, κ0, Θ, _hcS, _hconnS, ⟨oS⟩, hsecS, hRS, he, hpull, hvert⟩ :=
    Comparison.Splitting.exists_productChart_of_metricSplitting G hk2 hGnorm hGsec oN e
  let _ := mS
  let _ := cS
  let _ : RiemannianBundle (fun x : S => TangentSpace (𝓡 2) x) := ⟨κ0.toRiemannianMetric⟩
  obtain ⟨_hRiemS, hκnorm⟩ := hRS
  let κ : ContMDiffRiemannianMetric (𝓡 2) (((k : ℕ∞) : ℕ∞ω) + 1) E2
      (TangentSpace (𝓡 2) : S → Type _) :=
    { κ0 with contMDiff := by rw [withTop_natCast_add_one]; exact κ0.contMDiff }
  have _ : ProperSpace S := Manifold.properSpace_of_isRiemannianManifold (𝓡 2)
  have hcoord : TendstoUniformlyOn (fun i x => (Q i (j i x)).fst) (fun x => (e x).fst) atTop
      (closedBall q (100 * Δ)) := by
    have h := hU _ (isCompact_closedBall q (100 * Δ))
    simp only [← hQU] at h
    exact h
  obtain ⟨eW, heW0, -, -, -, heWnn, heWdist, heWdense⟩ :=
    Metric.exists_endpoint_model_of_metric_approximation (fun i => (j i : N → M i)) q hdist hcov e heq hΔ hτ
      (by linarith) Q hQp hQdist hheight hQcover hcoord
  have hδε : 20 * τ ≤ (1 / 1000 : ℝ) ^ 2 / 24000000 := by
    have h1 : (1 / 1000 : ℝ) ^ 2 / 24000000 = 1 / 24000000000000 := by norm_num
    rw [h1]
    have h2 : (20 : ℝ) / 10 ^ 30 ≤ 1 / 24000000000000 := by norm_num
    linarith
  have hm : (2 : WithTop ℕ∞) ≤ ((k + 2 : ℕ) : ℕ∞ω) := by exact_mod_cast (show 2 ≤ k + 2 by omega)
  obtain ⟨s₀, FS, h, Wh, b, hψs₀, hhdef, hmod, hGgrad, hGval⟩ :=
    edgeRowModelSurface hk G hGnorm κ (fun x w => hκnorm x w) (fun x v w => hsecS x v w) oS e ψ hm
      Θ he hpull hΔ0 w₀ eW (εm := 1 / 1000) (δ := 20 * τ) (μ := μ) (by norm_num) (by norm_num)
      (by positivity) hδε hμ (by linarith) heW0 heWnn heWdist heWdense
  obtain ⟨hW, hW9, hh, h4, hb, hrange, hQ, hGN, hdir⟩ := hmod
  have hℓ : (0 : ℝ) < 200 * Δ := by positivity
  obtain ⟨V, hVdir, hVcont, -⟩ := exists_vertical_field_eventually_inverse_directions_close hk2 G
    hGnorm g hmetric (by omega : 2 ≤ k + 2) q j hexh hconv hdist hcover e hℓ
    (isCompact_singleton (x := q))
  have hΘV : ∀ p : ℝ × S,
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p ((1 : ℝ), (0 : E2)) = V (Θ p) := fun p =>
    Collapse.mfderiv_edgeCylinder_eq_verticalField G e Θ (fun p => hvert p (200 * Δ) hℓ) V hVdir p
  have hΘfst : ∀ p : ℝ × S, (e (Θ p)).fst = p.1 := fun p => by
    rw [he]
    rfl
  have hΘrad : ∀ p : ℝ × S,
      dist (e (Θ p)).snd w₀ = Δ * @dist S (mS.rescale Δ⁻¹ hΔi).toDist p.2 s₀ := by
    intro p
    rw [MetricSpace.rescale_dist, he, ← hψs₀]
    change dist (ψ p.2) (ψ s₀) = _
    rw [ψ.dist_eq, ← mul_assoc, mul_inv_cancel₀ hΔ0.ne', one_mul]
  have hεN : (0 : ℝ) ≤ 1 / 1000 / 25 := by norm_num
  have hbudget : ε + 100 * Δ * Λ + 1 / 1000 / 25 ≤ 1 / 2000 := by linarith
  have _hlcS : LocallyCompactSpace S := inferInstance
  have _hscS : SecondCountableTopology S := inferInstance
  let _ : MetricSpace S := mS.rescale Δ⁻¹ hΔi
  exact Collapse.eventually_edgeSourceSlab_disk_bundle_of_model_Hpreserving hk G hGnorm hGsec g hEnorm hmetric q j hexh
    hconv hdist hcover e heq hΔ hhdef hW hW9 hh h4 hb hrange hQ κ Θ hΘfst hΘrad hpull V hVdir
    hVcont hΘV hGN hdir hσ hσ1 hε hεN hbudget hμ hμ1 hτ hτ1 hΛ hκs hκsΔ hGgrad hGval Q A U F f ρ
    hU hQU hQp hQdist hheight hQcover hAc hpA hborder hbordercover hsec hF OF hOF hCO hFs hFgrad
    hquot hHs hρ hρp hρs Of hOf hOfb hfs hflip hfval hftest

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

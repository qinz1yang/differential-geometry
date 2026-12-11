module

public import DifferentialGeometry.Analysis.LinearAlgebra.Rank
public import DifferentialGeometry.Geometry.Collapse.EdgeRowSequence
public import DifferentialGeometry.Geometry.Collapse.EdgeRowSlabHpreserving
public import DifferentialGeometry.Topology.Compactness.Sublevel
public import DifferentialGeometry.Geometry.Collapse.EdgeRowEstimates
public import DifferentialGeometry.Analysis.Calculus.Threshold
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite.LConsMergeNoncompact
public import DifferentialGeometry.Geometry.Collapse.SimultaneousAnnularProduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.EdgeRowSequenceHpreserving
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Order.ENatWithTop

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Function Filter Metric Manifold WithLp
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

open DifferentialGeometry.Analysis DifferentialGeometry.Topology
open DifferentialGeometry.Manifold DifferentialGeometry.Manifold.RegularLevel
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

theorem edgeSourceSlab_disk_bundle_threshold_Hpreserving {Δ σ ε μ τ : ℝ} {Λ : ℝ≥0} (hΔ : 1 ≤ Δ)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 10 ^ 10) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 10 ^ 8) (hμ : 0 < μ)
    (hμ1 : μ ≤ 1 / 10 ^ 8) (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 10 ^ 30)
    (hΛ : 100 * Δ * Λ ≤ 1 / 10 ^ 8) (K : ℕ) (hK : 5 ≤ K) {r v : ℝ} (hr : 0 < r) (hv : 0 < v)
    (A : ℝ → ℝ) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b < b₀ →
      ∀ (M : Type) [MetricSpace M] [ChartedSpace E3 M] [IsManifold 𝓘(ℝ, E3) ∞ M]
        [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ, E3) M)] [CompleteSpace M]
        [ConnectedSpace M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
        [IsRiemannianManifold 𝓘(ℝ, E3) M]
        [IsContinuousRiemannianBundle E3 (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
        (g : SmoothRiemannianMetric 𝓘(ℝ, E3) M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g),
        ManifoldOrientation (𝓡 3) M 3 → ∀ p : M,
        ENNReal.ofReal v ≤ riemannianVolumeMeasure 𝓘(ℝ, E3) M g (ball p r) →
        (∀ R, 0 < R → R < b⁻¹ → ∀ k ≤ K, ∀ y ∈ ball p R, curvDerivNorm k g y ≤ A R) →
        (∀ y ∈ ball p b⁻¹, SectionalBoundedBelowAt g y (-b ^ 2)) →
        ∀ (Y : Type) [MetricSpace Y] (y₀ : Y)
          (α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) b)
          (Q : M → WithLp 2 (ℝ × ℝ)) (E : Set M) (F f ρ : M → ℝ) (OF Of : Set M),
        (∀ z, (Q z).fst = (α.toFun z).fst) → Q p = 0 →
        (∀ x ∈ ball p (200 * Δ), ∀ y ∈ ball p (200 * Δ),
          |dist (Q x) (Q y) - dist x y| ≤ τ * Δ) →
        (∀ x ∈ ball p (200 * Δ), 0 ≤ (Q x).snd) →
        (∀ z : WithLp 2 (ℝ × ℝ), |z.fst| ≤ 100 * Δ → z.snd ∈ Icc 0 (100 * Δ) →
          ∃ x ∈ ball p (200 * Δ), dist (Q x) z ≤ τ * Δ) →
        IsClosed E → p ∈ E →
        (∀ a ∈ E ∩ ball p (190 * Δ), (Q a).snd ≤ τ * Δ) →
        (∀ t : ℝ, |t| ≤ 100 * Δ →
          ∃ a ∈ E ∩ ball p (190 * Δ), dist (Q a) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * Δ) →
        (∀ x, |F x - infDist x E| < μ * Δ) →
        IsOpen OF →
        closedBall p (20 * Δ) ∩ {y | 3 / 4 * Δ ≤ infDist y E ∧ infDist y E ≤ 21 / 2 * Δ} ⊆ OF →
        ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ F OF →
        (∀ y ∈ closedBall p (20 * Δ) ∩ {y | 3 / 4 * Δ ≤ infDist y E ∧ infDist y E ≤ 21 / 2 * Δ},
          ∀ u ∈ ContMDiffRiemannianMetric.finiteMinimizingDirectionsTo g E y,
            Real.sqrt (g.inner y (gradFun g F y + u) (gradFun g F y + u)) < ε) →
        (∀ y ∈ closedBall p (20 * Δ) ∩ {y | 3 / 4 * Δ ≤ infDist y E ∧ infDist y E ≤ 21 / 2 * Δ},
          Real.sqrt (g.inner y (gradFun g (fun z => F z / ρ z) y - gradFun g F y)
            (gradFun g (fun z => F z / ρ z) y - gradFun g F y)) ≤ 100 * Δ * Λ) →
        (∀ x ∈ ball p (20 * Δ), infDist x E < 41 / 4 * Δ →
          ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (Collapse.edgeRowHeight Δ F ρ) x) →
        LipschitzWith Λ ρ → ρ p = 1 → ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ ρ (ball p (100 * Δ)) →
        IsOpen Of → closedBall p (100 * Δ) ⊆ Of → ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ f Of →
        LipschitzWith (Real.toNNReal (1 + σ)) f →
        (∀ x ∈ ball p (100 * Δ), |f x - (α.toFun x).fst| < μ * Δ) →
        (∀ x ∈ ball p (100 * Δ), ∀ x' ∈ ball p (1000 * Δ), 100 * Δ < dist x x' →
          ∀ w : TangentSpace 𝓘(ℝ, E3) x, g.inner x w w = 1 →
          intrinsicGeodesic g hEnorm x w (dist x x') = x' →
          |mvfderiv 𝓘(ℝ, E3) f x w - ((α.toFun x').fst - (α.toFun x).fst) / dist x x'| < σ) →
        ∃ O : TopologicalSpace.Opens M,
        (O : Set M) ⊆ ball p (20 * Δ) ∧
        (∀ y ∈ ball p (100 * Δ), |f y| ≤ 4 * Δ → Collapse.edgeRowHeight Δ F ρ y ≤ 4 * Δ → y ∈ O) ∧
        ∀ (a₀ b₀ : ℝ), -(4 * Δ) < a₀ → ∀ (h0 : (0 : ℝ) ∈ Ioo a₀ b₀), b₀ < 4 * Δ →
        letI := chartedSpaceTransHomeomorph (M := O) Manifold.euclideanThreeProdHomeomorph
        letI : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ O := Manifold.edgeSource_isManifold
        ∃ (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ (fun y : O => f y))
          (hB : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
            (fun y : O => 4 * Δ - Collapse.edgeRowHeight Δ F ρ y))
          (hreg : ∀ y : O, f y = 0 → 0 ≤ 4 * Δ - Collapse.edgeRowHeight Δ F ρ y →
            Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) (fun y : O => f y) y))
          (hregb : ∀ y : O, f y = 0 → 4 * Δ - Collapse.edgeRowHeight Δ F ρ y = 0 →
            Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
              (fun y : O => ((f y, 4 * Δ - Collapse.edgeRowHeight Δ F ρ y) : ℝ × ℝ)) y)),
          letI := regularSublevelChartedSpace finrank_real_prod_euclideanTwo hΨ hB hreg hregb
          let Q₀ : TopologicalSpace.Opens ℝ := ⟨Ioo a₀ b₀, isOpen_Ioo⟩
          Nonempty (ClosedCell 2 ≃ₘ⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯
            {y : O // f y = 0 ∧ 0 ≤ 4 * Δ - Collapse.edgeRowHeight Δ F ρ y}) ∧
          CompactSpace {y : O // f y = 0 ∧ 0 ≤ 4 * Δ - Collapse.edgeRowHeight Δ F ρ y} ∧
          ConnectedSpace {y : O // f y = 0 ∧ 0 ≤ 4 * Δ - Collapse.edgeRowHeight Δ F ρ y} ∧
          (∃ Θ' : {y : O // f y = 0 ∧ 0 ≤ 4 * Δ - Collapse.edgeRowHeight Δ F ρ y} × Q₀ → O,
            ContMDiff ((𝓡∂ (1 + 1)).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ Θ' ∧
            (∀ p, f (Θ' p) = p.2 ∧ 0 ≤ 4 * Δ - Collapse.edgeRowHeight Δ F ρ (Θ' p)) ∧
            (∀ x, Θ' (x, ⟨0, h0⟩) = x) ∧ Injective Θ' ∧
            (∃ r' : ℝ, 0 < r' ∧ (∀ p, 4 * Δ - Collapse.edgeRowHeight Δ F ρ p.1 < r' → Collapse.edgeRowHeight Δ F ρ (Θ' p) = Collapse.edgeRowHeight Δ F ρ p.1) ∧
              ∃ (U : Set O) (hU : IsOpen U),
              ∃ D : ℝ → (⟨U, hU⟩ : TopologicalSpace.Opens O) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯
                  (⟨U, hU⟩ : TopologicalSpace.Opens O),
                ContMDiff (𝓘(ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
                  (fun q : ℝ × (⟨U, hU⟩ : TopologicalSpace.Opens O) => D q.1 q.2) ∧
                D 0 = Diffeomorph.refl _ _ ∞ ∧ (∀ s t, (D s).trans (D t) = D (s + t)) ∧
                (∀ p, ∃ hp : (p.1 : O) ∈ U, Θ' p = (D (p.2 : ℝ) ⟨p.1, hp⟩ : O)) ∧
                (∀ z : (⟨U, hU⟩ : TopologicalSpace.Opens O), f (z : O) = 0 →
                  -r' ≤ 4 * Δ - Collapse.edgeRowHeight Δ F ρ (z : O) → ∀ t ∈ Ioo a₀ b₀, f (D t z : O) = t) ∧
                ∀ (z : (⟨U, hU⟩ : TopologicalSpace.Opens O)) (t : ℝ), |4 * Δ - Collapse.edgeRowHeight Δ F ρ (z : O)| < r' →
                  Collapse.edgeRowHeight Δ F ρ (D t z : O) = Collapse.edgeRowHeight Δ F ρ (z : O)) ∧
            ∃ O' : Set O, IsOpen O' ∧
              (∀ y : O, f y ∈ Ioo a₀ b₀ → 0 ≤ 4 * Δ - Collapse.edgeRowHeight Δ F ρ y → y ∈ O') ∧
              ∃ R : O → O, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ R O' ∧
                ∀ (y : O) (hy : f y ∈ Ioo a₀ b₀),
                  0 ≤ 4 * Δ - Collapse.edgeRowHeight Δ F ρ y →
                  ∃ hR : f (R y) = 0 ∧ 0 ≤ 4 * Δ - Collapse.edgeRowHeight Δ F ρ (R y),
                    Θ' (⟨R y, hR⟩, ⟨f y, hy⟩) = y) ∧
          ∀ y : {y : O // f y = 0 ∧ 0 ≤ 4 * Δ - Collapse.edgeRowHeight Δ F ρ y},
            (𝓡∂ (1 + 1)).IsBoundaryPoint y ↔ Collapse.edgeRowHeight Δ F ρ y = 4 * Δ := by
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 2 := ⟨K - 2, by omega⟩
  have hk : 3 ≤ k := by omega
  refine DifferentialGeometry.Analysis.exists_threshold_of_sequence (c := 1 / (1000 * Δ)) (by positivity)
    fun β hβ0 hβ hβc hneg => ?_
  choose M hn0 using fun n => not_forall.mp (hneg n)
  choose iMet hn1 using fun n => not_forall.mp (hn0 n)
  choose iCh hn2 using fun n => not_forall.mp (hn1 n)
  choose iMan hn3 using fun n => not_forall.mp (hn2 n)
  choose iSig hn4 using fun n => not_forall.mp (hn3 n)
  choose iT2 hn5 using fun n => not_forall.mp (hn4 n)
  choose iCo hn6 using fun n => not_forall.mp (hn5 n)
  choose iCon hn7 using fun n => not_forall.mp (hn6 n)
  choose iRB hn8 using fun n => not_forall.mp (hn7 n)
  choose iRM hn9 using fun n => not_forall.mp (hn8 n)
  choose iCRB hn10 using fun n => not_forall.mp (hn9 n)
  choose g hn11 using fun n => not_forall.mp (hn10 n)
  choose hEnorm hn12 using fun n => not_forall.mp (hn11 n)
  choose o hn13 using fun n => not_forall.mp (hn12 n)
  choose p hn14 using fun n => not_forall.mp (hn13 n)
  choose hvol hn15 using fun n => not_forall.mp (hn14 n)
  choose hcurv hn16 using fun n => not_forall.mp (hn15 n)
  choose hsec hn17 using fun n => not_forall.mp (hn16 n)
  choose Y hn18 using fun n => not_forall.mp (hn17 n)
  choose iY hn19 using fun n => not_forall.mp (hn18 n)
  choose y₀ hn20 using fun n => not_forall.mp (hn19 n)
  choose α hn21 using fun n => not_forall.mp (hn20 n)
  choose Q hn22 using fun n => not_forall.mp (hn21 n)
  choose E hn23 using fun n => not_forall.mp (hn22 n)
  choose F hn24 using fun n => not_forall.mp (hn23 n)
  choose f hn25 using fun n => not_forall.mp (hn24 n)
  choose ρ hn26 using fun n => not_forall.mp (hn25 n)
  choose OF hn27 using fun n => not_forall.mp (hn26 n)
  choose Of hn28 using fun n => not_forall.mp (hn27 n)
  choose hQU hn29 using fun n => not_forall.mp (hn28 n)
  choose hQp hn30 using fun n => not_forall.mp (hn29 n)
  choose hQdist hn31 using fun n => not_forall.mp (hn30 n)
  choose hheight hn32 using fun n => not_forall.mp (hn31 n)
  choose hQcover hn33 using fun n => not_forall.mp (hn32 n)
  choose hEc hn34 using fun n => not_forall.mp (hn33 n)
  choose hpE hn35 using fun n => not_forall.mp (hn34 n)
  choose hborder hn36 using fun n => not_forall.mp (hn35 n)
  choose hbordercover hn37 using fun n => not_forall.mp (hn36 n)
  choose hF hn38 using fun n => not_forall.mp (hn37 n)
  choose hOF hn39 using fun n => not_forall.mp (hn38 n)
  choose hCO hn40 using fun n => not_forall.mp (hn39 n)
  choose hFs hn41 using fun n => not_forall.mp (hn40 n)
  choose hFgrad hn42 using fun n => not_forall.mp (hn41 n)
  choose hquot hn43 using fun n => not_forall.mp (hn42 n)
  choose hHs hn44 using fun n => not_forall.mp (hn43 n)
  choose hρ hn45 using fun n => not_forall.mp (hn44 n)
  choose hρp hn46 using fun n => not_forall.mp (hn45 n)
  choose hρs hn47 using fun n => not_forall.mp (hn46 n)
  choose hOf hn48 using fun n => not_forall.mp (hn47 n)
  choose hOfb hn49 using fun n => not_forall.mp (hn48 n)
  choose hfs hn50 using fun n => not_forall.mp (hn49 n)
  choose hflip hn51 using fun n => not_forall.mp (hn50 n)
  choose hfval hn52 using fun n => not_forall.mp (hn51 n)
  choose hftest hC using fun n => not_forall.mp (hn52 n)
  have hmetric : ∀ n a b, riemannianEDistOf (g n) a b = ENNReal.ofReal (dist a b) :=
    fun n => DifferentialGeometry.Geometry.Collapse.simultaneousMetricAlignment (g n) (hEnorm n)
  have hball : ∀ n R, riemannianBallOf (g n) (p n) R = ball (p n) R :=
    fun n R => DifferentialGeometry.Geometry.Metric.riemannianBallOf_eq_ball_of_isMetricNorm
      (g n) (hEnorm n) (p n) R
  have hL : Tendsto (fun n => (β n)⁻¹) atTop atTop :=
    (tendsto_nhdsWithin_iff.mpr ⟨hβ, Eventually.of_forall hβ0⟩).inv_tendsto_nhdsGT_zero
  have hη : Tendsto (fun n => β n ^ 2) atTop (𝓝 0) := by
    simpa using hβ.pow 2
  obtain ⟨φ, hφ, N, mN, cN, _hMN, G, q, j, oN, _hprop, _hconn, _hRiem, -, hbase, hexh, hconv, hdist,
      hcover, hcov, -, hsecG, W, mW, w, -, -, e, he, hU⟩ :=
    exists_lcons_merge_noncompact_oriented (k + 2) (by omega) hr hv A g hmetric p o
      (Eventually.of_forall fun n => by rw [hball]; exact hvol n)
      (fun R hR => by
        filter_upwards [hL.eventually (eventually_gt_atTop R)] with n hn k' hk' y hy
        rw [hball] at hy
        exact hcurv n R hR hn k' hk' y hy)
      hη hL (Eventually.of_forall fun n y hy => by rw [hball] at hy; exact hsec n y hy) α hβ
  let _ := mN
  let _ := cN
  let _ : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x) := ⟨G.toRiemannianMetric⟩
  let _ := mW
  let G' : ContMDiffRiemannianMetric 𝓘(ℝ, E3) (((k : ℕ∞) : ℕ∞ω) + 1) E3
      (TangentSpace 𝓘(ℝ, E3) : N → Type _) :=
    { G with contMDiff := by rw [withTop_natCast_add_one]; exact G.contMDiff }
  have hGnorm : ∀ (x : N) (u : TangentSpace 𝓘(ℝ, E3) x),
      ‖u‖ₑ = ENNReal.ofReal (Real.sqrt (G'.inner x u u)) := by
    intro x u
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  have hpt : ∀ i, j i q = p (φ i) := fun i => (hbase i).2
  have hβφ : ∀ i, β (φ i) ≤ 1 / (1000 * Δ) := fun i => (hβc (φ i)).le
  have hsec' : ∀ i, ∀ z ∈ ball (j i q) (1000 * Δ),
      SectionalBoundedBelowAt (g (φ i)) z (-(1 / (100 * Δ)) ^ 2) := by
    intro i z hz
    rw [hpt i] at hz
    have hb0 := hβ0 (φ i)
    have hbinv : 1000 * Δ ≤ (β (φ i))⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hb0, inv_eq_one_div]
      exact hβφ i
    have hz' : z ∈ ball (p (φ i)) (β (φ i))⁻¹ := _root_.Metric.ball_subset_ball hbinv hz
    refine (hsec (φ i) z hz').mono ?_
    have h1 : β (φ i) ≤ 1 / (100 * Δ) := (hβφ i).trans (by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hΔ0])
    have h2 : β (φ i) ^ 2 ≤ (1 / (100 * Δ)) ^ 2 := pow_le_pow_left₀ hb0.le h1 2
    linarith only [h2]
  have hκsΔ : 1 / (100 * Δ) * Δ ≤ 1 / 100 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    exact le_of_eq (by ring)
  have hEv := eventually_edgeSourceSlab_disk_bundle_Hpreserving (M := fun i => M (φ i)) hk G' hGnorm
    (fun x u w => hsecG x u w) oN (fun i => g (φ i)) (fun i => hEnorm (φ i))
    (fun i => hmetric (φ i)) q j hexh
    (fun x L hL hLt => (hconv x L hL hLt).mono_order (by omega)) hdist
    (fun a b ha hab => by
      filter_upwards [hcover a b ha hab] with i hi
      exact (hpt i).symm ▸ hi)
    (fun R ε' hε' => by
      filter_upwards [hcov R ε' hε'] with i hi
      exact (hpt i).symm ▸ hi)
    e he hΔ hσ hσ1 hε hε1 hμ hμ1 hτ hτ1 hΛ (by positivity : (0 : ℝ) < 1 / (100 * Δ)) hκsΔ
    (fun i => Q (φ i)) (fun i => E (φ i)) (fun i z => ((α (φ i)).toFun z).fst)
    (fun i => F (φ i)) (fun i => f (φ i)) (fun i => ρ (φ i))
    (fun C hC => hU C hC.isBounded) (fun i => hQU (φ i))
    (fun i => (hpt i).symm ▸ hQp (φ i)) (fun i => (hpt i).symm ▸ hQdist (φ i))
    (fun i => (hpt i).symm ▸ hheight (φ i)) (fun i => (hpt i).symm ▸ hQcover (φ i))
    (fun i => hEc (φ i)) (fun i => (hpt i).symm ▸ hpE (φ i))
    (fun i => (hpt i).symm ▸ hborder (φ i))
    (fun i => (hpt i).symm ▸ hbordercover (φ i)) hsec' (fun i => hF (φ i))
    (fun i => OF (φ i)) (fun i => hOF (φ i)) (fun i => (hpt i).symm ▸ hCO (φ i))
    (fun i => hFs (φ i)) (fun i => (hpt i).symm ▸ hFgrad (φ i))
    (fun i => (hpt i).symm ▸ hquot (φ i)) (fun i => (hpt i).symm ▸ hHs (φ i))
    (fun i => hρ (φ i)) (fun i => (hpt i).symm ▸ hρp (φ i))
    (fun i => (hpt i).symm ▸ hρs (φ i)) (fun i => Of (φ i)) (fun i => hOf (φ i))
    (fun i => (hpt i).symm ▸ hOfb (φ i)) (fun i => hfs (φ i)) (fun i => hflip (φ i))
    (fun i => (hpt i).symm ▸ hfval (φ i)) (fun i => (hpt i).symm ▸ hftest (φ i))
  obtain ⟨i, hi⟩ := hEv.exists
  exact hC (φ i) (hpt i ▸ hi)

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

module

public import DifferentialGeometry.Geometry.Comparison.Splitting.ThreeManifold
public import DifferentialGeometry.Geometry.Collapse.SimultaneousAnnularProduction
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite.LConsMergeNoncompact
public import DifferentialGeometry.Geometry.Collapse.EdgeDiskCollar
public import DifferentialGeometry.Geometry.Collapse.LocalExport.EdgeProductModel
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite.BufferComparison
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Calculus.Threshold
public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianHausdorffVolume
public import DifferentialGeometry.Analysis.Order.ENatWithTop
public import DifferentialGeometry.Analysis.LinearAlgebra.Rank
public import DifferentialGeometry.Topology.Subtype
public import DifferentialGeometry.Geometry.Collapse.EdgeGeometry
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamilyApplications
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithEdgeDisk
public import DifferentialGeometry.Geometry.Collapse.LocalExport.EdgeCoarseKernels
public import DifferentialGeometry.Geometry.Collapse.EdgeFullCollarFamilyExistence

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite

public section

set_option autoImplicit false

noncomputable section

section MoveEdgeDiskCollarComparison

open Bundle Set Function Filter Metric Manifold WithLp
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Analysis DifferentialGeometry.Topology
open DifferentialGeometry.Manifold DifferentialGeometry.Manifold.RegularLevel
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite
open DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Approximation

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

attribute [local instance] EdgeProductModel.instMetricN EdgeProductModel.instChartedN
  EdgeProductModel.instManifoldN EdgeProductModel.instProperN EdgeProductModel.instConnectedN
  EdgeProductModel.instBundleN EdgeProductModel.instRiemannianN EdgeProductModel.instMetricS
  EdgeProductModel.instChartedS EdgeProductModel.instManifoldS EdgeProductModel.instBundleS
  EdgeProductModel.instRiemannianS EdgeChart.instY

theorem edgeChart_productModel_threshold {Δ μ τ : ℝ} {Λ : ℝ≥0} (hΔ : 1 ≤ Δ) (hμ1 : μ ≤ 1 / 10 ^ 8)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 10 ^ 30) (hΛ : 100 * Δ * Λ ≤ 1 / 10 ^ 8) (K : ℕ) (hK : 5 ≤ K)
    {r v : ℝ} (hr : 0 < r) (hv : 0 < v) (A : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b < b₀ →
      ∀ (M : Type) [MetricSpace M] [ChartedSpace E3 M] [IsManifold 𝓘(ℝ, E3) ∞ M]
        [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ, E3) M)] [CompleteSpace M]
        [ConnectedSpace M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
        [IsRiemannianManifold 𝓘(ℝ, E3) M]
        [IsContinuousRiemannianBundle E3 (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
        (g : SmoothRiemannianMetric 𝓘(ℝ, E3) M) (hEnorm : IsMetricNorm g),
        ∀ o : ManifoldOrientation (𝓡 3) M 3, ∀ p : M,
        ENNReal.ofReal v ≤ riemannianVolumeMeasure 𝓘(ℝ, E3) M g (ball p r) →
        (∀ R, 0 < R → R < b⁻¹ → ∀ k ≤ K, ∀ y ∈ ball p R, Curvature.CurvatureOperator.Derivatives.curvDerivNorm k g y ≤ A R) →
        (∀ y ∈ ball p b⁻¹, Comparison.SectionalBoundedBelowAt g y (-b ^ 2)) →
        ∀ (σ γ β : ℝ) (E : Set M) (ρ F : M → ℝ) (c : EdgeChart g hEnorm Δ σ μ b γ β E ρ F),
        c.center = p → c.Qn p = 0 →
        (∀ x ∈ ball p (200 * Δ), ∀ y ∈ ball p (200 * Δ),
          |dist (c.Qn x) (c.Qn y) - dist x y| ≤ τ * Δ) →
        (∀ x ∈ ball p (200 * Δ), 0 ≤ (c.Qn x).snd) →
        (∀ a ∈ E ∩ ball p (190 * Δ), (c.Qn a).snd ≤ τ * Δ) →
        (∀ t : ℝ, |t| ≤ 100 * Δ →
          ∃ a ∈ E ∩ ball p (190 * Δ), dist (c.Qn a) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * Δ) →
        (∀ x, |F x - infDist x E| < μ * Δ) → LipschitzWith Λ ρ →
        ∃ Z : EdgeProductModel c K,
          (∃ oN : ManifoldOrientation (𝓡 3) Z.N 3, ∀ (x : Z.N) (hx : x ∈ Z.j.source),
            Orientation.map (Fin 3)
              ((Z.j.isLocalDiffeomorphAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (K : ℕ∞ω) hx).mfderivToContinuousLinearEquiv
                (by exact_mod_cast (show K ≠ 0 by omega))).toLinearEquiv (oN.orientation x) =
              o.orientation (Z.j x)) ∧
          closedBall (Z.Θ (0, Z.s₀)) R ⊆ Z.j.source ∧
          (∀ x ∈ closedBall (Z.Θ (0, Z.s₀)) R, ∀ y ∈ closedBall (Z.Θ (0, Z.s₀)) R,
            |dist (Z.j x) (Z.j y) - dist x y| < δ) ∧
          (∀ x ∈ closedBall (Z.Θ (0, Z.s₀)) R,
            |(c.split.toFun (Z.j x)).fst - (Z.Θ.symm x).1| < δ) ∧
          ∃ (T : Finset Z.N) (L : Z.N → Set E3),
            (∀ x ∈ T, IsCompact (L x) ∧ L x ⊆ (extChartAt 𝓘(ℝ, E3) x).target ∧
              (extChartAt 𝓘(ℝ, E3) x).symm '' L x ⊆ Z.j.source ∧
              ∀ k ≤ K - 1, ∀ y ∈ L x, Calculus.MapConvergence.mapDerivNorm k
                (pullbackMetricCoefficients g ((Z.j : Z.N → M) ∘ (extChartAt 𝓘(ℝ, E3) x).symm))
                (FiniteMetric.Smoothing.chartCoeff Z.G x) y ≤ δ) ∧
            ∀ x ∈ closedBall (Z.Θ (0, Z.s₀)) R, ∃ x' ∈ T, x ∈ (extChartAt 𝓘(ℝ, E3) x').source ∧
              extChartAt 𝓘(ℝ, E3) x' x ∈ interior (L x') := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 2 := ⟨K - 2, by omega⟩
  have hk : 3 ≤ k := by omega
  refine DifferentialGeometry.Analysis.exists_threshold_of_sequence (c := 1) one_pos fun bs hb0 hbs _ hneg => ?_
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
  choose σ hn18 using fun n => not_forall.mp (hn17 n)
  choose γ hn19 using fun n => not_forall.mp (hn18 n)
  choose β hn20 using fun n => not_forall.mp (hn19 n)
  choose E hn21 using fun n => not_forall.mp (hn20 n)
  choose ρ hn22 using fun n => not_forall.mp (hn21 n)
  choose F hn23 using fun n => not_forall.mp (hn22 n)
  choose c hn24 using fun n => not_forall.mp (hn23 n)
  choose hcp hn25 using fun n => not_forall.mp (hn24 n)
  choose hQp hn26 using fun n => not_forall.mp (hn25 n)
  choose hQdist hn27 using fun n => not_forall.mp (hn26 n)
  choose hheight hn28 using fun n => not_forall.mp (hn27 n)
  choose hborder hn29 using fun n => not_forall.mp (hn28 n)
  choose hbordercover hn30 using fun n => not_forall.mp (hn29 n)
  choose hF hn31 using fun n => not_forall.mp (hn30 n)
  choose hρL hC using fun n => not_forall.mp (hn31 n)
  have hmetric : ∀ n a b, riemannianEDistOf (g n) a b = ENNReal.ofReal (dist a b) :=
    fun n => DifferentialGeometry.Geometry.Collapse.simultaneousMetricAlignment (g n) (hEnorm n)
  have hball : ∀ n R, riemannianBallOf (g n) ((c n).center) R = ball ((c n).center) R :=
    fun n R => DifferentialGeometry.Geometry.Metric.riemannianBallOf_eq_ball_of_isMetricNorm
      (g n) (hEnorm n) _ R
  have hL : Tendsto (fun n => (bs n)⁻¹) atTop atTop :=
    (tendsto_nhdsWithin_iff.mpr ⟨hbs, Eventually.of_forall hb0⟩).inv_tendsto_nhdsGT_zero
  have hη : Tendsto (fun n => bs n ^ 2) atTop (𝓝 0) := by
    simpa using hbs.pow 2
  let _ : ∀ n, MetricSpace (c n).Y := fun n => (c n).instY
  obtain ⟨φ, -, N, mN, cN, hMN, G, q, j, oN, hprop, hconn, hRiem, -, hbase, hexh, hconv, hdist,
      hcover, -, hor, hsecG, W, mW, w, -, -, e, he, hU⟩ :=
    exists_lcons_merge_noncompact_oriented (k + 2) (by omega) hr hv A g hmetric
      (fun n => (c n).center) o
      (Eventually.of_forall fun n => by
        beta_reduce
        rw [hball, hcp n]
        exact hvol n)
      (fun R hR => by
        filter_upwards [hL.eventually (eventually_gt_atTop R)] with n hn k' hk' y hy
        rw [hball, hcp n] at hy
        exact hcurv n R hR hn k' hk' y hy)
      hη hL (Eventually.of_forall fun n y hy => by
        rw [hball, hcp n] at hy
        exact hsec n y hy)
      (fun n => (c n).split) hbs
  let _ := mN
  let _ := cN
  let _ : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x) := ⟨G.toRiemannianMetric⟩
  let _ := mW
  have _ : CompleteSpace N := complete_of_proper
  have _ : SecondCountableTopology N := secondCountable_of_proper
  let G' : ContMDiffRiemannianMetric 𝓘(ℝ, E3) (((k : ℕ∞) : ℕ∞ω) + 1) E3
      (TangentSpace 𝓘(ℝ, E3) : N → Type _) :=
    { G with contMDiff := by rw [withTop_natCast_add_one]; exact G.contMDiff }
  have hGnorm : ∀ (x : N) (u : TangentSpace 𝓘(ℝ, E3) x),
      ‖u‖ₑ = ENNReal.ofReal (Real.sqrt (G'.inner x u u)) := by
    intro x u
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  have hk2 : (2 : ℕ∞) ≤ (k : ℕ∞) := by exact_mod_cast (show 2 ≤ k by omega)
  obtain ⟨S, mS, cS, iS, ψ, κ0, Θ, -, -, ⟨oS⟩, hsecS, hRS, heΘ, hpull, -⟩ :=
    Comparison.Splitting.exists_productChart_of_metricSplitting G' hk2 hGnorm (fun x u w => hsecG x u w) oN e
  let _ := mS
  let _ := cS
  let _ : RiemannianBundle (fun x : S => TangentSpace (𝓡 2) x) := ⟨κ0.toRiemannianMetric⟩
  obtain ⟨hRiemS, hκnorm⟩ := hRS
  have hΘx : ∀ x : N, e x = WithLp.toLp 2 ((Θ.symm x).1, ψ (Θ.symm x).2) := fun x => by
    rw [← heΘ, Θ.apply_symm_apply]
  have hΘq : Θ (0, ψ.symm w) = q := by
    apply e.injective
    rw [heΘ, he, IsometryEquiv.apply_symm_apply]
  have hdistΘ : ∀ a b : ℝ × S, dist (Θ a) (Θ b) = dist (WithLp.toLp 2 a) (WithLp.toLp 2 b) := by
    intro a b
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [← e.dist_eq, heΘ, heΘ, WithLp.prod_dist_eq_add h2, WithLp.prod_dist_eq_add h2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, ψ.dist_eq]
  have hpt : ∀ i, j i q = (c (φ i)).center := fun i => (hbase i).2
  have hB : IsCompact (closedBall q R) := isCompact_closedBall q R
  obtain ⟨T, Lp, hLp, hLcov, hcmp⟩ := eventually_buffer_chart_comparison (fun i => g (φ i)) G j
    hexh hconv hB hδ
  have hdB := eventually_abs_dist_sub_lt_of_isBounded (fun i => (j i : N → M (φ i))) q hdist
    hB.isBounded hδ
  have hsp := Metric.tendstoUniformlyOn_iff.mp (hU _ hB.isBounded) δ hδ
  have hcoord : TendstoUniformlyOn (fun i x => ((c (φ i)).Qn (j i x)).fst) (fun x => (e x).fst)
      atTop (closedBall q (100 * Δ)) :=
    (hU _ isBounded_closedBall).congr
      (Eventually.of_forall fun i x _ => ((c (φ i)).Qn_fst _).symm)
  have hτ' : τ ≤ 1 / 10000 := hτ1.trans (by norm_num)
  have hh : 20 * Real.sqrt τ < 1 / 10 := by
    have h1 : Real.sqrt τ < 1 / 200 := (Real.sqrt_lt' (by norm_num)).mpr
      (lt_of_le_of_lt hτ1 (by norm_num))
    linarith only [h1]
  have hB5 := eventually_edgeSourceSlab_mem_image (fun i => (j i : N → M (φ i))) q hdist
    (fun a b' ha hab => by
      filter_upwards [hcover a b' ha hab] with i hi
      rw [hpt i]
      exact hi)
    e he hΔ0 (hμ1.trans (by norm_num) : μ ≤ 1 / 1000) hτ.le hτ' (le_refl (1 / 1000 : ℝ)) hh (by norm_num)
    (hΛ.trans (by norm_num)) (fun i => (c (φ i)).Qn) (fun i => E (φ i)) (fun i => F (φ i))
    (fun i => (c (φ i)).coord) (fun i => ρ (φ i))
    (fun i => by rw [hpt i, hcp]; exact hQp (φ i))
    (fun i => by rw [hpt i, hcp]; exact hQdist (φ i))
    (fun i => by rw [hpt i, hcp]; exact hheight (φ i))
    hcoord
    (fun i => by rw [hpt i]; exact (c (φ i)).center_mem)
    (fun i => by rw [hpt i, hcp]; exact hborder (φ i))
    (fun i => by rw [hpt i, hcp]; exact hbordercover (φ i))
    (fun i x => (hF (φ i) x).le)
    (fun i x hx => by
      rw [hpt i] at hx
      rw [(c (φ i)).Qn_fst]
      exact ((c (φ i)).value x hx).le)
    (fun i => hρL (φ i)) (fun i => by rw [hpt i]; exact (c (φ i)).rho_center)
  obtain ⟨i, ⟨⟨⟨⟨⟨⟨hsrcB, hpatch⟩, hdBi⟩, hspi⟩, hori⟩, hB5i⟩, hsrc7⟩⟩ :=
    (((((hcmp.and hdB).and hsp).and hor).and hB5).and
      (hexh _ (isCompact_closedBall q (7 * Δ)))).exists
  let Z : EdgeProductModel (c (φ i)) (k + 2) :=
    { N := N
      instMetricN := mN
      instChartedN := cN
      instManifoldN := hMN
      instProperN := hprop
      instConnectedN := hconn
      instBundleN := ⟨G.toRiemannianMetric⟩
      instRiemannianN := hRiem
      G := G
      enorm := hGnorm
      sectional_nonneg := hsecG
      S := S
      instMetricS := mS
      instChartedS := cS
      instManifoldS := iS
      instBundleS := ⟨κ0.toRiemannianMetric⟩
      instRiemannianS := hRiemS
      κ := κ0
      enormS := hκnorm
      sectional_nonnegS := hsecS
      orientationS := oS
      Θ := Θ
      dist_Θ := hdistΘ
      product_metric := hpull
      j := j i
      s₀ := ψ.symm w
      base_mem := by rw [hΘq]; exact (hbase i).1
      j_base := by rw [hΘq]; exact hpt i
      slab := fun y hy hfy hHy => by
        have hy' : y ∈ ball (j i q) (100 * Δ) := by rw [hpt i]; exact hy
        obtain ⟨x, hxq, hjx, ht, hs⟩ := hB5i y hy' hfy ((edgeRowHeight_le_iff hΔ0).mp hHy)
        rw [hΘx x] at ht hs
        refine ⟨Θ.symm x, ht, ?_, ?_, ?_⟩
        · rw [← ψ.dist_eq, IsometryEquiv.apply_symm_apply]
          exact hs
        · rw [Θ.apply_symm_apply]
          exact hsrc7 (ball_subset_closedBall.trans (_root_.Metric.closedBall_subset_closedBall (by linarith only [hΔ]))
            hxq)
        · rw [Θ.apply_symm_apply]
          exact hjx }
  have hZq : Z.Θ (0, Z.s₀) = q := hΘq
  apply hC (φ i)
  refine ⟨Z, ⟨oN, hori⟩, ?_, ?_, ?_, T, Lp, ?_, ?_⟩
  · rw [hZq]
    exact hsrcB
  · rw [hZq]
    exact hdBi
  · rw [hZq]
    intro x hx
    have h1 := hspi x hx
    rw [dist_comm, Real.dist_eq, hΘx x] at h1
    exact h1
  · intro x hx
    exact ⟨(hLp x hx).1, (hLp x hx).2, (hpatch x hx).1, (hpatch x hx).2⟩
  · rw [hZq]
    exact hLcov

end DifferentialGeometry.Geometry.Collapse
end MoveEdgeDiskCollarComparison

section MoveEdgeDiskCollarFibre

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Metric.Approximation
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Packet

variable {M : Type*} [mM : MetricSpace M] [ChartedSpace E3 M] [IsManifold 𝓘(ℝ, E3) ∞ M]
  [SigmaCompactSpace M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E3 (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E3) M} {hEnorm : IsMetricNorm g}
  {Δ σ μ b γ β : ℝ} {A : Set M} {ρ F : M → ℝ}

theorem EdgeDiskCollarModel.tsupport_cutoff_subset_ball_of_eq
    (P : EdgeDiskCollarModel g hEnorm Δ σ μ b γ β A ρ F) {c : EdgeChart g hEnorm Δ σ μ b γ β A ρ F}
    (hP : P.toEdgeChart = c) (hΔ : 0 < Δ) :
    tsupport ((Subtype.val : ball c.center (100 * Δ) → M).extend
      (fun x => edgeCoordinateProfile (c.coord x.val / Δ) *
        edgeHeightProfile (F x.val / (Δ * ρ x.val))) 0) ⊆ ball c.center (13 * Δ) := by
  subst hP
  exact P.tsupport_cutoff_subset_ball hΔ

theorem EdgeDiskCollarModel.fibre_closedCell_of_eq
    (P : EdgeDiskCollarModel g hEnorm Δ σ μ b γ β A ρ F) {c : EdgeChart g hEnorm Δ σ μ b γ β A ρ F}
    (hP : P.toEdgeChart = c) (hΔ : 0 < Δ) :
    Nonempty ({y : M // y ∈ ball c.center (100 * Δ) ∧ c.coord y = 0 ∧
        edgeRowHeight Δ F ρ y ≤ 4 * Δ} ≃ₜ ClosedCell 2) ∧
      CompactSpace {y : M // y ∈ ball c.center (100 * Δ) ∧ c.coord y = 0 ∧
        edgeRowHeight Δ F ρ y ≤ 4 * Δ} ∧
      ConnectedSpace {y : M // y ∈ ball c.center (100 * Δ) ∧ c.coord y = 0 ∧
        edgeRowHeight Δ F ρ y ≤ 4 * Δ} := by
  subst hP
  exact P.fibre_homeomorph_closedCell hΔ

end Packet

namespace LocalChartAtlasWithEdgeDisk

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

theorem edge_tsupport_cutoff_subset_ball
    (L : LocalChartAtlasWithEdgeDisk X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΔ : 0 < Δ) {j : X} (hj : j ∈ L.edge.centres) :
    tsupport (L.edge.cutoff j) ⊆ ball j (13 * Δ * ρ j) := by
  have hc := L.edge.chart_center j hj
  have hD := L.edgeDisk j hj
  unfold EdgeFamily.cutoff
  rw [dite_eq_left hj]
  let C := L.edge.chart j hj
  have hsig : SigmaCompactSpace X := inferInstance
  let hMc : CompleteSpace X := complete_of_compact
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  have hc' : C.center = j := hc
  obtain ⟨P, hP⟩ := hD
  intro x hx
  have hx' : x ∈ ball C.center (13 * Δ) := P.tsupport_cutoff_subset_ball_of_eq hP hΔ hx
  rw [hc'] at hx'
  have hd : (ρ j)⁻¹ * @dist X mX.toDist x j < 13 * Δ := hx'
  have h := (inv_mul_lt_iff₀ (hρ j)).mp hd
  exact (show @dist X mX.toDist x j < 13 * Δ * ρ j by linarith)

theorem edge_zeroFibre_closedCell
    (L : LocalChartAtlasWithEdgeDisk X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΔ : 0 < Δ) {j : X} (hj : j ∈ L.edge.centres) :
    let c := L.edge.chart j hj
    let Fs := L.edge.smoothing
    let hMc : CompleteSpace X := complete_of_compact
    letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
      Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
    letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
      radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : CompleteSpace X :=
      (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
    Nonempty ({y : X // y ∈ ball j (100 * Δ) ∧ c.coord y = 0 ∧
        edgeRowHeight Δ (fun x => Fs x / ρ j) (fun x => ρ x / ρ j) y ≤ 4 * Δ} ≃ₜ ClosedCell 2) ∧
      CompactSpace {y : X // y ∈ ball j (100 * Δ) ∧ c.coord y = 0 ∧
        edgeRowHeight Δ (fun x => Fs x / ρ j) (fun x => ρ x / ρ j) y ≤ 4 * Δ} ∧
      ConnectedSpace {y : X // y ∈ ball j (100 * Δ) ∧ c.coord y = 0 ∧
        edgeRowHeight Δ (fun x => Fs x / ρ j) (fun x => ρ x / ρ j) y ≤ 4 * Δ} := by
  have hsig : SigmaCompactSpace X := inferInstance
  have hc := L.edge.chart_center j hj
  have hD := L.edgeDisk j hj
  intro c Fs hMc
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  have hc' : c.center = j := hc
  obtain ⟨P, hP⟩ := hD
  have h := P.fibre_closedCell_of_eq hP hΔ
  rw [hc'] at h
  exact h

end LocalChartAtlasWithEdgeDisk

end DifferentialGeometry.Geometry.Collapse
end MoveEdgeDiskCollarFibre

section MoveEdgeLowSmoothingCharts

open Bundle Filter Manifold Set Metric
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.Approximation DifferentialGeometry.Analysis

universe u w uE uH uM

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem exists_edge_full_collar_cover_with_low_collar_smoothing {β γ : ℝ} (hβ : 0 < β) (hβγ : β < γ / 1000)
    (hγ : 0 < γ) (hγ1 : γ < 1 / 100) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∃ Δ₀ : ℝ, 0 < Δ₀ ∧ ∀ Δ : ℝ, Δ₀ ≤ Δ → 1 ≤ Δ →
      ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ b₀ : ℝ, 0 < b₀ ∧
      ∀ (σ ε μ τ κ b s b' s' : ℝ) (Λ : ℝ≥0), 0 ≤ σ → σ ≤ σ₀ → 0 < ε → ε < 1 / 100 →
        0 < μ → μ ≤ 1 / 1000000 → 0 < τ → τ ≤ τ₀ → 140 * Real.sqrt τ < ε ^ 2 / 20 →
        0 ≤ κ → κ ≤ κ₀ → 0 < b → b < b₀ → b < 1 / 100 → 100 * Δ < b⁻¹ →
        100 * Δ * Λ ≤ 1 / 1000000 →
        2 * ε + 300 * Δ * Λ + Real.sqrt (504000 / Δ + 3780 * τ) < γ / 1000 →
        (Λ : ℝ) < 1 / (1000000 * Δ) → (Λ : ℝ) < s' / (100000000 * Δ ^ 2) →
        b' < 1 / (1000000 * Δ) → s' < 1 / (1000000 * Δ) →
        b' < τ * Δ / 1000000000 → s' < τ * Δ / 1000000000 →
        s < b' / 100000 → s < s' / 100000 → b < s / 100000 →
      ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
        (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type uM) [m : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [SigmaCompactSpace M] [hM : CompleteSpace M]
        [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
        [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
        (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
        (ρ : M → ℝ) (hρpos : ∀ x, 0 < ρ x) (J : Finset M),
      J.Nonempty →
      (∀ p ∈ J, @isEdgePoint.{uM, w} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) p Δ b s) →
      (∀ p ∈ J, ∀ z ∈ ball p (10000 * (Δ * ρ p)),
        Comparison.SectionalBoundedBelowAt g z (-(κ / ρ p) ^ 2)) →
      (∀ p ∈ J, ∀ z ∈ ball p (b⁻¹ * ρ p), Comparison.SectionalBoundedBelowAt g z (-(b / ρ p) ^ 2)) →
      LipschitzWith Λ ρ → ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ →
      let A : Set M := closure
        {x | @isEdgePoint.{uM, w} M (m.rescale (ρ x)⁻¹ (inv_pos.mpr (hρpos x))) x Δ b' s'}
      ∃ F : M → ℝ, (∀ x, 0 ≤ F x) ∧ LipschitzWith (Real.toNNReal (1 + ε)) F ∧
        ∀ p ∈ J, (∀ x, |F x - infDist x A| < μ * (Δ * ρ p)) ∧
        (have hmetric := DifferentialGeometry.Geometry.Collapse.simultaneousMetricAlignment g hEnorm
        letI := m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
        letI := radialScaledBundle g (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
        letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
          Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ p)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos p)) 2) g).toContinuousRiemannianMetric)
        letI : IsRiemannianManifold I M :=
          radialScaledManifold (m := m) g hmetric (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
        letI : CompleteSpace M :=
          (m.rescale_completeSpace_iff (ρ p)⁻¹ (inv_pos.mpr (hρpos p))).mpr hM
        let gR : SmoothRiemannianMetric I M :=
          scaleMetric ((ρ p)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos p)) 2) g
        (∀ x, |F x / ρ p - infDist x A| < μ * Δ) ∧
        (∃ OF : Set M, IsOpen OF ∧
          closedBall p (20 * Δ) ∩ {y | 3 / 4 * Δ ≤ infDist y A ∧ infDist y A ≤ 21 / 2 * Δ} ⊆ OF ∧
          ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => F x / ρ p) OF) ∧
        (∀ y ∈ closedBall p (20 * Δ) ∩ {y | 3 / 4 * Δ ≤ infDist y A ∧ infDist y A ≤ 21 / 2 * Δ},
          ∀ u ∈ ContMDiffRiemannianMetric.finiteMinimizingDirectionsTo gR A y,
            Real.sqrt (gR.inner y (gradFun gR (fun x => F x / ρ p) y + u)
              (gradFun gR (fun x => F x / ρ p) y + u)) < ε) ∧
        (∀ y ∈ closedBall p (20 * Δ) ∩ {y | 3 / 4 * Δ ≤ infDist y A ∧ infDist y A ≤ 21 / 2 * Δ},
          Real.sqrt (gR.inner y
            (gradFun gR (fun z => F z / ρ p / (ρ z / ρ p)) y - gradFun gR (fun x => F x / ρ p) y)
            (gradFun gR (fun z => F z / ρ p / (ρ z / ρ p)) y - gradFun gR (fun x => F x / ρ p) y))
            ≤ 100 * Δ * Λ) ∧
        ∀ x ∈ ball p (20 * Δ), infDist x A < 41 / 4 * Δ →
          ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (edgeRowHeight Δ (fun x => F x / ρ p) (fun x => ρ x / ρ p)) x) ∧
        ∃ (Y : Type w) (mY : MetricSpace Y), letI := mY
          ∃ (q : Y) (Fp : @KleinerLottApproximation.KleinerLottApprox M (WithLp 2 (ℝ × Y))
              (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _ p (WithLp.toLp 2 ((0 : ℝ), q)) b)
            (Qn : M → WithLp 2 (ℝ × ℝ)),
          (letI := m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
            ∀ z, (Qn z).fst = (Fp.toFun z).fst) ∧
          (letI := m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p));
            (Qn p = 0 ∧
            (∀ x ∈ ball p (200 * Δ), ∀ y ∈ ball p (200 * Δ),
              (|dist (Qn x) (Qn y) - dist x y| ≤ τ * Δ)) ∧
            (∀ x ∈ ball p (200 * Δ), 0 ≤ (Qn x).snd) ∧
            (∀ z : WithLp 2 (ℝ × ℝ), (|z.fst| ≤ 100 * Δ) → z.snd ∈ Icc 0 (100 * Δ) →
              ∃ x ∈ ball p (200 * Δ), dist (Qn x) z ≤ τ * Δ) ∧
            (∀ a ∈ A ∩ ball p (190 * Δ), (Qn a).snd ≤ τ * Δ) ∧
            (∀ t : ℝ, (|t| ≤ 100 * Δ) → ∃ a ∈ A ∩ ball p (190 * Δ),
              dist (Qn a) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * Δ))) ∧
          (have hmetric := DifferentialGeometry.Geometry.Collapse.simultaneousMetricAlignment g hEnorm
          letI := m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
          letI := radialScaledBundle g (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
          letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
            Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ p)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos p)) 2) g).toContinuousRiemannianMetric)
          letI : IsRiemannianManifold I M :=
            radialScaledManifold (m := m) g hmetric (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
          letI : CompleteSpace M :=
            (m.rescale_completeSpace_iff (ρ p)⁻¹ (inv_pos.mpr (hρpos p))).mpr hM
          let gR : SmoothRiemannianMetric I M :=
            scaleMetric ((ρ p)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos p)) 2) g
          have hnR : IsMetricNorm (I := I) (M := M) gR := isMetricNorm_of_riemannianBundle gR
          ∀ f : M → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (ball p (100 * Δ)) →
          LipschitzWith (Real.toNNReal (1 + σ)) f →
          (∀ x ∈ ball p (100 * Δ), |f x - (Fp.toFun x).fst| ≤ μ * Δ) →
          (∀ x ∈ ball p (100 * Δ), ∀ x' ∈ ball p (1000 * Δ), 100 * Δ < dist x x' →
            ∀ w : TangentSpace I x, gR.inner x w w = 1 →
            intrinsicGeodesic gR hnR x w (dist x x') = x' →
            |mvfderiv (I := I) f x w - ((Fp.toFun x').fst - (Fp.toFun x).fst) / dist x x'| < σ) →
          (ball p (3 * Δ) ⊆ edgeDiskDomain p Δ (fun x => f x.val)
              (fun x => F x / ρ p) (fun x => ρ x / ρ p) ∧
            EqOn ((Subtype.val : ball p (100 * Δ) → M).extend
              (fun x => edgeCoordinateProfile (f x.val / Δ) *
                edgeHeightProfile (F x.val / ρ p / (Δ * (ρ x.val / ρ p)))) 0) 1
              (ball p (3 * Δ))) ∧
          ∀ x ∈ ball p (100 * Δ), |f x| ≤ 10 * Δ →
            Δ / 10 ≤ F x / ρ p / (ρ x / ρ p) → F x / ρ p / (ρ x / ρ p) ≤ 10 * Δ →
          ∃ hq : 99 / 100 ≤ ρ x / ρ p ∧ ρ x / ρ p ≤ 101 / 100,
            (letI := (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))).rescale (ρ x / ρ p)⁻¹
              (inv_pos.mpr (lt_of_lt_of_le (by norm_num) hq.1));
              ∃ Φ : KleinerLottApproximation.KleinerLottApprox x (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) β,
                ∀ y, Φ.toFun y = @planeComparisonMap M
                  (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) Qn p x Δ (ρ x / ρ p) y) ∧
            let J := Comparison.Toponogov.edgeReferenceCoordinates ![f, fun z => F z / ρ p / (ρ z / ρ p)]
            ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ J (ball x (300 * (ρ x / ρ p))) ∧
            (∀ y ∈ ball x (100 * (ρ x / ρ p)), Function.Surjective (mvfderiv (I := I) J y)) ∧
            (∀ y ∈ ball x (100 * (ρ x / ρ p)), ∀ z ∈ ball x (100 * (ρ x / ρ p)),
              ‖J y - J z‖ ≤ (1 + γ) * (dist y z / (ρ x / ρ p))) ∧
            (∀ y ∈ ball x (100 * (ρ x / ρ p)), infDist (J y) (ball (J x) 100) < 100 * γ) ∧
            (∀ v ∈ ball (J x) 100, ∃ y ∈ ball x (100 * (ρ x / ρ p)), ‖J y - v‖ < 100 * γ) ∧
            ∀ y ∈ ball x (100 * (ρ x / ρ p)), ∀ z ∈ ball x (100 * (ρ x / ρ p) / γ),
              ρ x / ρ p < dist y z →
              ∀ W : TangentSpace I y, gR.inner y W W = 1 →
              intrinsicGeodesic gR hnR y W (dist y z) = z →
              ‖(ρ x / ρ p) • mvfderiv (I := I) J y W - (dist y z / (ρ x / ρ p))⁻¹ •
                (planeReferenceIsometry (planeComparisonMap Qn p x Δ (ρ x / ρ p) z) -
                  planeReferenceIsometry (planeComparisonMap Qn p x Δ (ρ x / ρ p) y))‖ < γ) := by
  obtain ⟨σ₀, hσ₀, Δ₀, hΔ₀, hfam⟩ := exists_edge_full_collar_family_with_low_collar_smoothing.{uE, uH, uM, w}
    hβ hβγ hγ hγ1
  refine ⟨σ₀, hσ₀, Δ₀, hΔ₀, fun Δ hΔ hΔ1 => ?_⟩
  obtain ⟨τ₀, hτ₀, κ₀, hκ₀, b₀, hb₀, hΔfam⟩ := hfam Δ hΔ
  refine ⟨min τ₀ (1 / 20000), lt_min hτ₀ (by norm_num), κ₀, hκ₀, b₀, hb₀, ?_⟩
  intro σ ε μ τ κ b s b' s' Λ hσ hσσ₀ hε hε1 hμ hμ1 hτ hττ₀ hθ hκ hκκ₀ hb hbb₀ hb100 hsource
    hlam hbudget hscale hend hb'domain hs'domain hb'error hs'error hsb' hss' hbs
    E _ _ _ _ H _ I _ M m _ _ _ hM _ _ _ g hEnorm ρ hρpos J hJ hJE hsec hsecb hρ hρs A
  have hτsmall : τ < 1 / 10000 :=
    (hττ₀.trans (min_le_right _ _)).trans_lt (by norm_num)
  have hQex : ∀ p ∈ J, ∃ Q : M → WithLp 2 (ℝ × ℝ), Q p = 0 ∧
      (∀ x ∈ ball p (200 * (Δ * ρ p)), ∀ y ∈ ball p (200 * (Δ * ρ p)),
        |dist (Q x) (Q y) - dist x y| ≤ τ * (Δ * ρ p)) ∧
      (∀ x ∈ ball p (200 * (Δ * ρ p)), 0 ≤ (Q x).snd) ∧
      (∀ z : WithLp 2 (ℝ × ℝ), |z.fst| ≤ 100 * (Δ * ρ p) →
        z.snd ∈ Icc 0 (100 * (Δ * ρ p)) →
          ∃ x ∈ ball p (200 * (Δ * ρ p)), dist (Q x) z ≤ τ * (Δ * ρ p)) ∧
      p ∈ A ∧ (∀ a ∈ A ∩ ball p (190 * (Δ * ρ p)), (Q a).snd ≤ τ * (Δ * ρ p)) ∧
      (∀ t : ℝ, |t| ≤ 100 * (Δ * ρ p) → ∃ a ∈ A ∩ ball p (190 * (Δ * ρ p)),
          dist (Q a) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * (Δ * ρ p)) ∧
      ∃ (Y : Type w) (mY : MetricSpace Y), letI := mY
        ∃ (q : Y) (Fp : @KleinerLottApproximation.KleinerLottApprox M (WithLp 2 (ℝ × Y))
            (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _ p (WithLp.toLp 2 ((0 : ℝ), q)) b),
          letI := m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
          ∀ z, (Q z).fst = ρ p * (Fp.toFun z).fst := fun p hp =>
    exists_physical_coarse_border_chart_with_splitting (X := M) hρ hρpos hΔ1 hτ hτsmall hscale
      hend hb'domain hs'domain hb'error hs'error hsb' hss' hbs p (hJE p hp)
  choose! Q hQ using hQex
  obtain ⟨F, hF0, hFL, hcent⟩ := hΔfam σ ε μ τ κ b Λ hσ hσσ₀ hε hε1 hμ hμ1 hτ
    (hττ₀.trans (min_le_left _ _)) hθ hκ hκκ₀ hb hbb₀ hlam hbudget E H I M g hEnorm A J Q ρ
    hρpos hJ isClosed_closure (fun p hp => (hQ p hp).1) (fun p hp => (hQ p hp).2.1)
    (fun p hp => (hQ p hp).2.2.1) (fun p hp => (hQ p hp).2.2.2.1)
    (fun p hp => (hQ p hp).2.2.2.2.1) (fun p hp => (hQ p hp).2.2.2.2.2.1)
    (fun p hp => (hQ p hp).2.2.2.2.2.2.1) hsec hρ hρs
  refine ⟨F, hF0, hFL, fun p hp => ⟨(hcent p hp).1, (hcent p hp).2.1, ?_⟩⟩
  have hr : 0 < ρ p := hρpos p
  obtain ⟨Y, mY, q, Fp, hrel⟩ := (hQ p hp).2.2.2.2.2.2.2
  refine ⟨Y, mY, q, Fp, fun z => (ρ p)⁻¹ • Q p z, fun z => ?_,
    normalized_coarse_border (Q p) hr (hQ p hp).1 (hQ p hp).2.1 (hQ p hp).2.2.1
      (hQ p hp).2.2.2.1 (hQ p hp).2.2.2.2.2.1 (hQ p hp).2.2.2.2.2.2.1, ?_⟩
  · change (ρ p)⁻¹ * (Q p z).fst = _
    rw [hrel z, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  have hsecbR := Curvature.CurvatureRadius.radialScaled_sectional_bound g (r := b⁻¹) hr (hsecb p hp)
  have hvalR := radialScaled_value_clause (A := A) hr (hcent p hp).1
  have hscale' : Δ * (Λ : ℝ) ≤ 1 / 1000000 := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 1000000 * Δ)).mp hscale
    nlinarith
  have hρ' := DifferentialGeometry.Geometry.Metric.Scaling.lipschitzWith_normalized_scale hρ hr
  have hpA : p ∈ A := (hQ p hp).2.2.2.2.1
  intro hmetric gR hnR f hfs hfL hfval htest
  refine ⟨?_, fun x hx hfx hη hη' => ?_⟩
  · let _ := m.rescale (ρ p)⁻¹ (inv_pos.mpr hr)
    exact ball_subset_edgeDiskDomain_and_cutoff_one Fp hΔ1 hb100 hμ1 hsource
      (fun x => ρ x / ρ p) (fun x => F x / ρ p) hρ' (fun x => div_pos (hρpos x) hr)
      (div_self hr.ne') hscale' A hpA (fun x _ => hvalR x) (fun x => f x.val)
      (fun x => hfval x.val x.property)
  · have hQα : letI := m.rescale (ρ p)⁻¹ (inv_pos.mpr hr)
        ∀ z ∈ ball p (200 * Δ), (Q p z).fst = ρ p * (Fp.toFun z).fst := fun z _ => hrel z
    exact (hcent p hp).2.2 Y q Fp hsecbR hQα f hfs hfL hfval htest x hx hfx hη hη'

theorem exists_edgeCharts_at_edge_points_with_low_collar_smoothing {β γ : ℝ} (hβ : 0 < β) (hβγ : β < γ / 1000)
    (hγ : 0 < γ) (hγ1 : γ < 1 / 100) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∃ Δ₀ : ℝ, 0 < Δ₀ ∧ ∀ Δ : ℝ, Δ₀ ≤ Δ → 1 ≤ Δ →
      ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ b₀ : ℝ, 0 < b₀ ∧
      ∀ (σ ε μ τ κ s b' s' : ℝ), 0 < σ → σ ≤ σ₀ → 0 < ε → ε < 1 / 100 →
        0 < μ → μ ≤ 1 / 1000000 → 0 < τ → τ ≤ τ₀ → 140 * Real.sqrt τ < ε ^ 2 / 20 →
        0 ≤ κ → κ ≤ κ₀ →
        b' < 1 / (1000000 * Δ) → s' < 1 / (1000000 * Δ) →
        b' < τ * Δ / 1000000000 → s' < τ * Δ / 1000000000 →
        s < b' / 100000 → s < s' / 100000 →
      ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ (Λ : ℝ≥0), 100 * Δ * Λ ≤ 1 / 1000000 →
        2 * ε + 300 * Δ * Λ + Real.sqrt (504000 / Δ + 3780 * τ) < γ / 1000 →
        (Λ : ℝ) < 1 / (1000000 * Δ) → (Λ : ℝ) < s' / (100000000 * Δ ^ 2) → ∀ b : ℝ, 0 < b → b < b₀ → b < b₁ → b < 1 / 100 → 100 * Δ < b⁻¹ →
        b < s / 100000 →
      ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
        (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type uM) [m : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [SigmaCompactSpace M] [hM : CompleteSpace M]
        [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
        [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
        (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
        (ρ : M → ℝ) (hρpos : ∀ x, 0 < ρ x) (J : Finset M),
      J.Nonempty →
      (∀ p ∈ J, @isEdgePoint.{uM, 0} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) p Δ b s) →
      (∀ p ∈ J, ∀ z ∈ ball p (10000 * (Δ * ρ p)),
        Comparison.SectionalBoundedBelowAt g z (-(κ / ρ p) ^ 2)) →
      (∀ p ∈ J, ∀ z ∈ ball p (b⁻¹ * ρ p), Comparison.SectionalBoundedBelowAt g z (-(b / ρ p) ^ 2)) →
      LipschitzWith Λ ρ → ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ →
      let A : Set M := closure
        {x | @isEdgePoint.{uM, 0} M (m.rescale (ρ x)⁻¹ (inv_pos.mpr (hρpos x))) x Δ b' s'}
      ∃ F : M → ℝ, (∀ x, 0 ≤ F x) ∧ LipschitzWith (Real.toNNReal (1 + ε)) F ∧
        ∀ p ∈ J, (∀ x, |F x - infDist x A| < μ * (Δ * ρ p)) ∧
          (have hmetric := DifferentialGeometry.Geometry.Collapse.simultaneousMetricAlignment g hEnorm
          letI := m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
          letI := radialScaledBundle g (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
          letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
            Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ p)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos p)) 2) g).toContinuousRiemannianMetric)
          letI : IsRiemannianManifold I M :=
            radialScaledManifold (m := m) g hmetric (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
          letI : CompleteSpace M :=
            (m.rescale_completeSpace_iff (ρ p)⁻¹ (inv_pos.mpr (hρpos p))).mpr hM
          let gR : SmoothRiemannianMetric I M :=
            scaleMetric ((ρ p)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos p)) 2) g
          have hnR : IsMetricNorm (I := I) (M := M) gR := isMetricNorm_of_riemannianBundle gR
          ∃ c : EdgeChart gR hnR Δ σ μ b γ β A (fun x => ρ x / ρ p) (fun x => F x / ρ p),
            c.center = p ∧
            (c.Qn p = 0 ∧
            (∀ x ∈ ball p (200 * Δ), ∀ y ∈ ball p (200 * Δ),
              (|dist (c.Qn x) (c.Qn y) - dist x y| ≤ τ * Δ)) ∧
            (∀ x ∈ ball p (200 * Δ), 0 ≤ (c.Qn x).snd) ∧
            (∀ z : WithLp 2 (ℝ × ℝ), (|z.fst| ≤ 100 * Δ) → z.snd ∈ Icc 0 (100 * Δ) →
              ∃ x ∈ ball p (200 * Δ), dist (c.Qn x) z ≤ τ * Δ) ∧
            (∀ a ∈ A ∩ ball p (190 * Δ), (c.Qn a).snd ≤ τ * Δ) ∧
            (∀ t : ℝ, (|t| ≤ 100 * Δ) → ∃ a ∈ A ∩ ball p (190 * Δ),
              dist (c.Qn a) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * Δ)) ∧
            (∀ x, |F x / ρ p - infDist x A| < μ * Δ) ∧
            (∃ OF : Set M, IsOpen OF ∧
              closedBall p (20 * Δ) ∩ {y | 3 / 4 * Δ ≤ infDist y A ∧ infDist y A ≤ 21 / 2 * Δ} ⊆ OF ∧
              ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => F x / ρ p) OF) ∧
            (∀ y ∈ closedBall p (20 * Δ) ∩ {y | 3 / 4 * Δ ≤ infDist y A ∧ infDist y A ≤ 21 / 2 * Δ},
              ∀ u ∈ ContMDiffRiemannianMetric.finiteMinimizingDirectionsTo gR A y,
                Real.sqrt (gR.inner y (gradFun gR (fun x => F x / ρ p) y + u)
                  (gradFun gR (fun x => F x / ρ p) y + u)) < ε) ∧
            (∀ y ∈ closedBall p (20 * Δ) ∩ {y | 3 / 4 * Δ ≤ infDist y A ∧ infDist y A ≤ 21 / 2 * Δ},
              Real.sqrt (gR.inner y
                (gradFun gR (fun z => F z / ρ p / (ρ z / ρ p)) y - gradFun gR (fun x => F x / ρ p) y)
                (gradFun gR (fun z => F z / ρ p / (ρ z / ρ p)) y - gradFun gR (fun x => F x / ρ p) y))
                ≤ 100 * Δ * Λ) ∧
            ∀ x ∈ ball p (20 * Δ), infDist x A < 41 / 4 * Δ →
              ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (edgeRowHeight Δ (fun x => F x / ρ p) (fun x => ρ x / ρ p)) x) := by
  obtain ⟨σ₀, hσ₀, Δ₀, hΔ₀, h44⟩ := exists_edge_full_collar_cover_with_low_collar_smoothing
    hβ hβγ hγ hγ1
  refine ⟨min σ₀ (1 / 2), lt_min hσ₀ (by norm_num), Δ₀, hΔ₀, fun Δ hΔ hΔ1 => ?_⟩
  obtain ⟨τ₀, hτ₀, κ₀, hκ₀, b₀, hb₀, h44Δ⟩ := h44 Δ hΔ hΔ1
  refine ⟨min τ₀ (1 / 20000), lt_min hτ₀ (by norm_num), κ₀, hκ₀, b₀, hb₀, ?_⟩
  intro σ ε μ τ κ s b' s' hσ hσσ₀ hε hε1 hμ hμ1 hτ hττ₀ hθ hκ hκκ₀
    hb'domain hs'domain hb'error hs'error hsb' hss'
  have hΔ0 : 0 < Δ := by linarith
  obtain ⟨b₁, hb₁, h19⟩ := Comparison.exists_rankOne_coordinate_value_tolerance
    (L := 100 * Δ) (T := 1000 * Δ) (e := μ * Δ) (σ := σ) (by positivity) (by linarith)
    (by positivity) hσ ((hσσ₀.trans (min_le_right _ _)).trans_lt (by norm_num))
  refine ⟨b₁, hb₁, fun Λ hlam hbudget hscale hend => ?_⟩
  intro b hb hbb₀ hbb₁ hb100 hsource hbs E _ _ _ _ H _ I _ M m _ _ _ hM _ _ _ g hEnorm ρ hρpos J
    hJ hJE hsec hsecb hρ hρs A
  have hτsmall : τ < 1 / 10000 := (hττ₀.trans (min_le_right _ _)).trans_lt (by norm_num)
  obtain ⟨F, hF0, hFL, hcent⟩ := h44Δ σ ε μ τ κ b s b' s' Λ hσ.le
    (hσσ₀.trans (min_le_left _ _)) hε hε1 hμ hμ1 hτ (hττ₀.trans (min_le_left _ _)) hθ hκ hκκ₀ hb
    hbb₀ hb100 hsource hlam hbudget hscale hend hb'domain hs'domain hb'error hs'error hsb' hss' hbs
    E H I M g hEnorm ρ hρpos J hJ hJE hsec hsecb hρ hρs
  refine ⟨F, hF0, hFL, fun p hp => ⟨(hcent p hp).1, ?_⟩⟩
  have hr : 0 < ρ p := hρpos p
  have hpA : p ∈ A := (exists_coarse_border_chart_of_isEdgePoint hρ hρpos hΔ1 hτ hτsmall hscale hend
    hb'domain hs'domain hb'error hs'error hsb' hss' hbs p (hJE p hp)).choose_spec.2.2.2.2.1
  have hL := (hcent p hp).2.1
  obtain ⟨Y, mY, q, Fp, Qn, hQn, hQprops, hcl⟩ := (hcent p hp).2.2
  have hsecbR := Curvature.CurvatureRadius.radialScaled_sectional_bound g (r := b⁻¹) hr (hsecb p hp)
  have hmetric := DifferentialGeometry.Geometry.Collapse.simultaneousMetricAlignment g hEnorm
  let _ := m.rescale (ρ p)⁻¹ (inv_pos.mpr hr)
  let _ := radialScaledBundle g (ρ p)⁻¹ (inv_pos.mpr hr)
  let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ p)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hr) 2) g).toContinuousRiemannianMetric)
  let _ : IsRiemannianManifold I M := radialScaledManifold (m := m) g hmetric (ρ p)⁻¹ (inv_pos.mpr hr)
  let _ : CompleteSpace M := (m.rescale_completeSpace_iff (ρ p)⁻¹ (inv_pos.mpr hr)).mpr hM
  let gR : SmoothRiemannianMetric I M :=
    scaleMetric ((ρ p)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hr) 2) g
  have hnR : IsMetricNorm (I := I) (M := M) gR := isMetricNorm_of_riemannianBundle gR
  obtain ⟨η, O, hO, hLO, hη, hηp, hηl, hval, -, -, htest⟩ :=
    h19 b hb hbb₁ E H I M gR hnR Y p q Fp hsecbR
  have hcl' := hcl η (hη.mono (ball_subset_closedBall.trans hLO)) hηl
    (fun x hx => (hval x hx).le) htest
  exact ⟨{ center := p
           rho_center := div_self hr.ne'
           center_mem := hpA
           Y := Y
           instY := mY
           q := q
           split := Fp
           Qn := Qn
           Qn_fst := hQn
           coord := η
           domain := O
           isOpen_domain := hO
           closedBall_subset_domain := hLO
           contMDiffOn_coord := hη
           coord_center := hηp
           lipschitz := hηl
           value := hval
           test := htest
           disk_subset := hcl'.1.1
           cutoff_eq_one := hcl'.1.2
           collar := hcl'.2 }, rfl, hQprops, hL⟩

end DifferentialGeometry.Geometry.Collapse
end MoveEdgeLowSmoothingCharts

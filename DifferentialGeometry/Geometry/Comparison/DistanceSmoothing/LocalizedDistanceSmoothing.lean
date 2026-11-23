module

public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.GlobalSmoothing
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.ChartDistanceDini
public import DifferentialGeometry.Geometry.Comparison.DistanceGradient
public import DifferentialGeometry.Analysis.InnerProductSpace.ChordAngle
public import DifferentialGeometry.Geometry.Comparison.AdaptedStabilityRiemannian
public import DifferentialGeometry.Geometry.Comparison.FiniteMetric.FirstVariation
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.FiniteLocalApproximation

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem exists_local_distance_approximation (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) {Y U : Set M} (hY : IsClosed Y) (hYne : Y.Nonempty)
    (hU : IsOpen U) (hUY : Disjoint U Y) {θ L : ℝ} (hθL : 2 * θ < L)
    (hdiam : ∀ q ∈ U, ∀ u ∈ minimizingDirectionsTo g hEnorm Y q,
      ∀ u' ∈ minimizingDirectionsTo g hEnorm Y q, Real.sqrt (g.inner q (u - u') (u - u')) < θ)
    {b : M} (hb : b ∈ U) :
    ∃ W : Set M, IsOpen W ∧ b ∈ W ∧ W ⊆ U ∧ IsCompact (closure W) ∧
      ∀ η > 0, ∃ f' : M → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f' W ∧
        (∀ x ∈ W, |f' x - Metric.infDist x Y| ≤ η) ∧
        ∀ x ∈ W, ∀ x' ∈ W, |(f' x - Metric.infDist x Y) - (f' x' - Metric.infDist x' Y)| ≤
          L * dist x x' := by
  have : ProperSpace M := ⟨soul_isCompact_closedBall (I := I) g hEnorm⟩
  have hpos : ∀ q ∈ U, 0 < Metric.infDist q Y := fun q hq =>
    (hY.notMem_iff_infDist_pos hYne).1 (Set.disjoint_left.mp hUY hq)
  obtain ⟨-, u₀, -, -, -, hu₀, -⟩ :=
    DifferentialGeometry.Geometry.Collapse.infDist_upper_support_of_isClosed g hEnorm hY hYne (hpos b hb)
  have hθpos : 0 < θ := by
    have := hdiam b hb u₀ hu₀ u₀ hu₀
    simpa using this
  set a : ℝ := (2 * θ + L) / 4 with ha
  have hθa : θ < a := by rw [ha]; linarith
  have hapos : 0 < a := hθpos.trans hθa
  set κ : ℝ := L / (2 * a) with hκ
  have hκ1 : 1 < κ := by
    rw [hκ, one_lt_div (by positivity)]
    rw [ha]; linarith
  have h2aκ : 2 * a * κ = L := by rw [hκ]; field_simp
  set N := metricSeminormAt g b with hN
  set φ := extChartAt I b with hφ
  set ℓ : E →L[ℝ] ℝ := -metricFormAt g b u₀ with hℓ
  have husc := eventually_minimizingDirectionsTo_chart_close g hEnorm hY b (u₀ := u₀) (a := a)
    (fun u hu => (hdiam b hb u hu u₀ hu₀).trans hθa)
  obtain ⟨r₁, hr₁, hr₁src, hchart⟩ := exists_ball_metricSeminormAt_chart_sub_le g hEnorm b hκ1
  set A : Set M := {z | z ∈ U ∧ z ∈ (chartAt H b).source ∧
    ∀ u ∈ minimizingDirectionsTo g hEnorm Y z, ∀ w : E,
      |g.inner z u ((trivializationAt E (TangentSpace I) b).symmL ℝ z w) -
          metricFormAt g b u₀ w| ≤ a * N w} with hA
  have hAnhds : A ∈ 𝓝 b := by
    filter_upwards [hU.mem_nhds hb, (chartAt H b).open_source.mem_nhds (mem_chart_source H b),
      husc] with z h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hpre : φ.target ∩ φ.symm ⁻¹' A ∈ 𝓝 (φ b) :=
    inter_mem (extChartAt_target_mem_nhds b)
      ((continuousAt_extChartAt_symm b).preimage_mem_nhds (by rwa [extChartAt_to_inv]))
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.mem_nhds_iff.mp hpre
  set B : Set E := Metric.ball (φ b) ρ₀ with hB
  let h : E → ℝ := fun y => Metric.infDist (φ.symm y) Y - ℓ y
  have hcont : ContinuousOn h B := by
    refine ContinuousOn.sub ?_ ℓ.continuous.continuousOn
    exact ((Metric.continuous_infDist_pt Y).comp_continuousOn (continuousOn_extChartAt_symm b)).mono
      (fun y hy => (hball hy).1)
  have hdini : ∀ y ∈ B, ∀ w : E, ∀ c, a * N w < c →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), h (y + t • w) - h y ≤ t * c := by
    intro y hy w c hc
    obtain ⟨hyt, hyA⟩ := hball hy
    set z := φ.symm y with hz
    have hφz : φ z = y := φ.right_inv hyt
    have hzsrc : z ∈ (chartAt H b).source := hyA.2.1
    have hev := eventually_infDist_chart_increment_le g hEnorm hY hYne b hzsrc (hpos z hyA.1) w
      (c := c + ℓ w) (by
        intro u hu
        have h1 := hyA.2.2 u hu w
        have h2 : ℓ w = -metricFormAt g b u₀ w := rfl
        rw [h2]
        have h3 := (abs_le.mp h1).1
        linarith)
    filter_upwards [hev] with t ht
    rw [hφz] at ht
    simp only [h, map_add, map_smul, smul_eq_mul]
    linarith
  have hlip := abs_sub_le_seminorm_of_eventually_increment_le N (convex_ball _ _) hcont hdini
  refine ⟨(chartAt H b).source ∩ φ ⁻¹' Metric.ball (φ b) (ρ₀ / 2) ∩ Metric.ball b r₁,
    ((isOpen_extChartAt_preimage b Metric.isOpen_ball).inter Metric.isOpen_ball),
    ⟨⟨mem_chart_source H b, Metric.mem_ball_self (by positivity)⟩, Metric.mem_ball_self hr₁⟩,
    ?_, ?_, ?_⟩
  · intro x hx
    have hxs : x ∈ φ.source := by rw [hφ, extChartAt_source]; exact hx.1.1
    have hmem : φ x ∈ B := _root_.Metric.ball_subset_ball (by linarith) hx.1.2
    have := (hball hmem).2
    rw [Set.mem_preimage, φ.left_inv hxs] at this
    exact this.1
  · exact (isCompact_closedBall b r₁).of_isClosed_subset isClosed_closure
      ((closure_mono inter_subset_right).trans Metric.closure_ball_subset_closedBall)
  · intro η hη
    set C : ℝ := Real.sqrt ‖metricFormAt g b‖ with hC
    have hC0 : 0 ≤ C := Real.sqrt_nonneg _
    set r : ℝ := min (ρ₀ / 2) (η / (a * C + 1)) with hr
    have hrpos : 0 < r := lt_min (by positivity) (by positivity)
    have hδ : ∀ z : E, ‖z‖ ≤ r → N z ≤ C * r := fun z hz =>
      (metricSeminormAt_le_mul_norm g b z).trans (mul_le_mul_of_nonneg_left hz hC0)
    obtain ⟨h', hsmooth, hl, hv⟩ := exists_contDiff_seminorm_lipschitz_approx N
      (metricSeminormAt_le_mul_norm g b) hapos.le hlip hrpos hδ
    have haδ : a * (C * r) ≤ η := by
      have hr2 : r ≤ η / (a * C + 1) := min_le_right _ _
      have h1 : a * C * r ≤ a * C * (η / (a * C + 1)) :=
        mul_le_mul_of_nonneg_left hr2 (by positivity)
      have h2 : a * C * (η / (a * C + 1)) ≤ η := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      nlinarith
    have hsub : ∀ x ∈ (chartAt H b).source ∩ φ ⁻¹' Metric.ball (φ b) (ρ₀ / 2) ∩
        Metric.ball b r₁, Metric.closedBall (φ x) r ⊆ B := by
      intro x hx y hy
      rw [Metric.mem_closedBall] at hy
      have h1 : dist (φ x) (φ b) < ρ₀ / 2 := hx.1.2
      have h2 : r ≤ ρ₀ / 2 := min_le_left _ _
      rw [hB, Metric.mem_ball]
      linarith [dist_triangle y (φ x) (φ b)]
    have hhx : ∀ x ∈ (chartAt H b).source, h (φ x) = Metric.infDist x Y - ℓ (φ x) := by
      intro x hx
      have hxs : x ∈ φ.source := by rw [hφ, extChartAt_source]; exact hx
      simp only [h, φ.left_inv hxs]
    refine ⟨fun x => h' (φ x) + ℓ (φ x), ?_, ?_, ?_⟩
    · have hs : ContDiff ℝ ∞ (fun y => h' y + ℓ y) := hsmooth.add ℓ.contDiff
      exact hs.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt.mono
        (fun x hx => hx.1.1))
    · intro x hx
      have := hv (φ x) (hsub x hx)
      rw [hhx x hx.1.1] at this
      calc |h' (φ x) + ℓ (φ x) - Metric.infDist x Y|
          = |h' (φ x) - (Metric.infDist x Y - ℓ (φ x))| := by ring_nf
        _ ≤ a * (C * r) := this
        _ ≤ η := haδ
    · intro x hx x' hx'
      have h1 := hl (φ x) (φ x') (hsub x hx) (hsub x' hx')
      have h2 := hlip (φ x) ((hsub x hx) (Metric.mem_closedBall_self hrpos.le))
        (φ x') ((hsub x' hx') (Metric.mem_closedBall_self hrpos.le))
      rw [hhx x hx.1.1, hhx x' hx'.1.1] at h2
      have h3 := hchart x' hx'.2 x hx.2
      rw [dist_comm x' x] at h3
      calc |(h' (φ x) + ℓ (φ x) - Metric.infDist x Y) -
            (h' (φ x') + ℓ (φ x') - Metric.infDist x' Y)|
          = |(h' (φ x) - h' (φ x')) -
              ((Metric.infDist x Y - ℓ (φ x)) - (Metric.infDist x' Y - ℓ (φ x')))| := by
            ring_nf
        _ ≤ |h' (φ x) - h' (φ x')| +
              |(Metric.infDist x Y - ℓ (φ x)) - (Metric.infDist x' Y - ℓ (φ x'))| := abs_sub _ _
        _ ≤ a * N (φ x - φ x') + a * N (φ x - φ x') := add_le_add h1 h2
        _ = 2 * a * N (φ x - φ x') := by ring
        _ ≤ 2 * a * (κ * dist x x') := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = L * dist x x' := by rw [← h2aκ]; ring

end DifferentialGeometry.Geometry.Collapse

end

end

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal ENNReal Bundle
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem exists_localized_distance_smoothing (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) {ε : ℝ} (hε : 0 < ε) {Y U C : Set M} (hY : IsClosed Y)
    (hYne : Y.Nonempty) (hU : IsOpen U) (hUY : U ⊆ Yᶜ)
    (hdiam : ∀ q ∈ U, ∀ v ∈ minimizingDirectionsTo g hEnorm Y q,
      ∀ v' ∈ minimizingDirectionsTo g hEnorm Y q, Real.sqrt (g.inner q (v - v') (v - v')) < ε / 4)
    (hC : IsCompact C) (hCU : C ⊆ U) {e : ℝ} (he : 0 < e) :
    ∃ F : M → ℝ, ∃ O : Set M, IsOpen O ∧ C ⊆ O ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F O ∧
      (∀ x, |F x - Metric.infDist x Y| < e) ∧ (∀ x, x ∉ U → F x = Metric.infDist x Y) ∧
      (∀ x y, |(F x - Metric.infDist x Y) - (F y - Metric.infDist y Y)| ≤ ε * dist x y) ∧
      LipschitzWith (Real.toNNReal (1 + ε)) F := by
  have hdisj : Disjoint U Y := Set.subset_compl_iff_disjoint_right.mp hUY
  have hloc : ∀ b ∈ U, ∃ W : Set M, IsOpen W ∧ b ∈ W ∧ W ⊆ U ∧ IsCompact (closure W) ∧
      ∀ η > 0, ∃ f' : M → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f' W ∧
        (∀ x ∈ W, |f' x - Metric.infDist x Y| ≤ η) ∧
        (∀ x ∈ W, ∀ x' ∈ W, |(f' x - Metric.infDist x Y) - (f' x' - Metric.infDist x' Y)| ≤
          3 * ε / 4 * dist x x') ∧
        (∀ x ∈ W, ∀ x' ∈ W, |f' x - f' x'| ≤ (3 * ε / 4 + 1) * dist x x') := by
    intro b hb
    obtain ⟨W, hWo, hbW, hWU, hWc, happ⟩ := exists_local_distance_approximation g hEnorm hY hYne
      hU hdisj (θ := ε / 4) (L := 3 * ε / 4) (by linarith) hdiam hb
    refine ⟨W, hWo, hbW, hWU, hWc, fun η hη => ?_⟩
    obtain ⟨f', hsm, hcl, hd⟩ := happ η hη
    refine ⟨f', hsm, hcl, hd, fun x hx x' hx' => ?_⟩
    have h1 := hd x hx x' hx'
    have h2 : |Metric.infDist x Y - Metric.infDist x' Y| ≤ 1 * dist x x' := by
      rw [← Real.dist_eq]; exact (Metric.lipschitz_infDist_pt Y).dist_le_mul x x'
    calc |f' x - f' x'| = |((f' x - Metric.infDist x Y) - (f' x' - Metric.infDist x' Y)) +
          (Metric.infDist x Y - Metric.infDist x' Y)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ 3 * ε / 4 * dist x x' + 1 * dist x x' := add_le_add h1 h2
      _ = (3 * ε / 4 + 1) * dist x x' := by ring
  obtain ⟨F, O, hO, hCO, hFO, hclose, hout, hdiff, hlipF⟩ :=
    exists_smoothing_of_local_approximations g hEnorm (Metric.lipschitz_infDist_pt Y) hU hC hCU
      (by positivity) hloc he (ε' := ε / 4) (by positivity)
  refine ⟨F, O, hO, hCO, hFO, hclose, hout, fun x y => ?_, ?_⟩
  · have := hdiff x y
    calc _ ≤ (3 * ε / 4 + ε / 4) * dist x y := this
      _ = ε * dist x y := by ring
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    have hmax : max ((1 : ℝ≥0) : ℝ) (3 * ε / 4 + 1) = 3 * ε / 4 + 1 :=
      max_eq_right (by simp only [NNReal.coe_one, le_add_iff_nonneg_left]; positivity)
    have := hlipF x y
    rw [hmax] at this
    calc _ ≤ (3 * ε / 4 + 1 + ε / 4) * dist x y := this
      _ = (1 + ε) * dist x y := by ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem sqrt_inner_sub_le_arccos (g : SmoothRiemannianMetric I M) {q : M}
    {v v' : TangentSpace I q} (hv : g.inner q v v = 1) (hv' : g.inner q v' v' = 1) :
    Real.sqrt (g.inner q (v - v') (v - v')) ≤ Real.arccos (g.inner q v v') := by
  have _ : FiniteDimensional ℝ E := inferInstance
  let _ : Bundle.RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  have hinner (x y : TangentSpace I q) : inner ℝ x y = g.inner q x y := rfl
  have hnorm (x : TangentSpace I q) : ‖x‖ = Real.sqrt (g.inner q x x) := by
    rw [norm_eq_sqrt_real_inner, hinner x x]
  have hvnorm : ‖v‖ = 1 := by rw [hnorm, hv, Real.sqrt_one]
  have hv'norm : ‖v'‖ = 1 := by rw [hnorm, hv', Real.sqrt_one]
  have h := DifferentialGeometry.Analysis.InnerProductSpace.norm_sub_le_arccos_inner
    hvnorm hv'norm
  rw [hnorm (v - v'), hinner v v'] at h
  exact h

theorem exists_localized_distance_smoothing_of_arccos (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) {ε : ℝ} (hε : 0 < ε) {Y U C : Set M} (hY : IsClosed Y)
    (hYne : Y.Nonempty) (hU : IsOpen U) (hUY : U ⊆ Yᶜ)
    (hdir : ∀ q ∈ U, ∀ v ∈ minimizingDirectionsTo g hEnorm Y q,
      ∀ v' ∈ minimizingDirectionsTo g hEnorm Y q, Real.arccos (g.inner q v v') < ε / 4)
    (hC : IsCompact C) (hCU : C ⊆ U) {e : ℝ} (he : 0 < e) :
    ∃ F : M → ℝ, ∃ O : Set M, IsOpen O ∧ C ⊆ O ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F O ∧
      (∀ x, |F x - Metric.infDist x Y| < e) ∧ (∀ x, x ∉ U → F x = Metric.infDist x Y) ∧
      (∀ x y, |(F x - Metric.infDist x Y) - (F y - Metric.infDist y Y)| ≤ ε * dist x y) ∧
      LipschitzWith (Real.toNNReal (1 + ε)) F :=
  exists_localized_distance_smoothing g hEnorm hε hY hYne hU hUY
    (fun q hq v hv v' hv' => (sqrt_inner_sub_le_arccos g hv.1 hv'.1).trans_lt
      (hdir q hq v hv v' hv')) hC hCU he

theorem exists_theta_localized_distance_smoothing (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ > 0, θ = ε / 4 ∧ ∀ (Y : Set M), Y.Nonempty → IsClosed Y → ∀ (U : Set M), IsOpen U →
      U ⊆ Yᶜ → (∀ q ∈ U, ∀ v ∈ minimizingDirectionsTo g hEnorm Y q,
        ∀ v' ∈ minimizingDirectionsTo g hEnorm Y q, Real.arccos (g.inner q v v') < θ) →
      ∀ (C : Set M), IsCompact C → C ⊆ U → ∀ e > 0, ∃ F : M → ℝ,
        (∃ K, LipschitzWith K F) ∧ (∃ W, IsOpen W ∧ C ⊆ W ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F W) ∧
        (∀ x, |F x - Metric.infDist x Y| < e) ∧ (∀ x, x ∉ U → F x = Metric.infDist x Y) ∧
        LipschitzWith (Real.toNNReal ε) (fun x => F x - Metric.infDist x Y) := by
  refine ⟨ε / 4, by positivity, rfl, fun Y hYne hY U hU hUY hdir C hC hCU e he => ?_⟩
  obtain ⟨F, O, hO, hCO, hFO, hclose, hout, hdiff, hlip⟩ :=
    exists_localized_distance_smoothing_of_arccos g hEnorm hε hY hYne hU hUY hdir hC hCU he
  refine ⟨F, ⟨_, hlip⟩, ⟨O, hO, hCO, hFO⟩, hclose, hout, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  rw [Real.dist_eq, Real.coe_toNNReal _ hε.le]
  exact hdiff x y

theorem exists_localized_point_distance_smoothing (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) {ε : ℝ} (hε : 0 < ε) {p : M} {U C : Set M} (hU : IsOpen U)
    (hpU : p ∉ U)
    (hdiam : ∀ q ∈ U, ∀ v ∈ minimizingDirectionsTo g hEnorm {p} q,
      ∀ v' ∈ minimizingDirectionsTo g hEnorm {p} q,
        Real.sqrt (g.inner q (v - v') (v - v')) < ε / 4)
    (hC : IsCompact C) (hCU : C ⊆ U) {e : ℝ} (he : 0 < e) :
    ∃ F : M → ℝ, ∃ O : Set M, IsOpen O ∧ C ⊆ O ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F O ∧
      (∀ x, |F x - Metric.infDist x {p}| < e) ∧ (∀ x, x ∉ U → F x = Metric.infDist x {p}) ∧
      (∀ x y, |(F x - Metric.infDist x {p}) - (F y - Metric.infDist y {p})| ≤ ε * dist x y) ∧
      LipschitzWith (Real.toNNReal (1 + ε)) F :=
  exists_localized_distance_smoothing g hEnorm hε isClosed_singleton (singleton_nonempty p) hU
    (Set.subset_compl_singleton_iff.mpr hpU) hdiam hC hCU he

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem radial_adapted_of_lipschitz_comparison (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) (p q : M) {η φ Φ : M → ℝ} {γ t ε ζ : ℝ}
    (hγ : 0 < γ) (ht : 0 ≤ t) (hε : 0 ≤ ε) (hζ : γ + (t + ε) ≤ ζ)
    (hηs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η (Metric.ball q 1))
    (hφs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ φ (Metric.ball q 1)) (hφq : φ q = 0)
    (hηdiff : ∀ x y, |(η x - dist x p) - (η y - dist y p)| ≤ ε * dist x y)
    (hcomp : ∀ x y, |((dist p x - dist p q) - φ x) -
      ((dist p y - dist p q) - φ y)| ≤ t * dist x y)
    (hφlip : ∀ x ∈ Metric.ball q 1, ∀ y ∈ Metric.ball q 1,
      |φ x - φ y| ≤ (1 + γ) * dist x y)
    (hφ1 : ∀ x ∈ Metric.ball q 1, Metric.infDist (φ x) (Ioo (-1 : ℝ) 1) ≤ γ)
    (hφ2 : ∀ s ∈ Ioo (-1 : ℝ) 1, Metric.infDist s (φ '' Metric.ball q 1) ≤ γ)
    (hφtest : ∀ x ∈ Metric.ball q 1, ∀ y ∈ Metric.ball q γ⁻¹, 1 < dist x y →
      ∀ w : TangentSpace I x, g.inner x w w = 1 →
      intrinsicGeodesic g hEnorm x w (dist x y) = y →
      |mvfderiv (I := I) φ x w - (Φ y - Φ x) / dist x y| < γ) :
    (∀ x ∈ Metric.ball q 1, ∀ y ∈ Metric.ball q 1,
      |(η x - η q) - (η y - η q)| ≤ (1 + ζ) * dist x y) ∧
    (∀ x ∈ Metric.ball q 1, Metric.infDist (η x - η q) (Ioo (-1 : ℝ) 1) ≤ ζ) ∧
    (∀ s ∈ Ioo (-1 : ℝ) 1,
      Metric.infDist s ((fun x => η x - η q) '' Metric.ball q 1) ≤ ζ) ∧
    ∀ x ∈ Metric.ball q 1, ∀ y ∈ Metric.ball q ζ⁻¹, 1 < dist x y →
      ∀ w : TangentSpace I x, g.inner x w w = 1 →
      intrinsicGeodesic g hEnorm x w (dist x y) = y →
      |mvfderiv (I := I) (fun x => η x - η q) x w - (Φ y - Φ x) / dist x y| < ζ := by
  apply adapted_of_lipschitz_perturbation g hEnorm q hγ (add_nonneg ht hε) hζ
    hφs (hηs.sub contMDiffOn_const) hφq (sub_self _) hφlip hφ1 hφ2 hφtest
  intro x _hx y _hy
  have hsplit : ((η x - η q) - φ x) - ((η y - η q) - φ y) =
      ((η x - dist x p) - (η y - dist y p)) +
        (((dist p x - dist p q) - φ x) - ((dist p y - dist p q) - φ y)) := by
    rw [dist_comm x p, dist_comm y p]
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans ((add_le_add (hηdiff x y) (hcomp x y)).trans_eq (by ring))

end DifferentialGeometry.Geometry.Comparison

namespace DifferentialGeometry.Geometry.Comparison

open Bundle.ContMDiffRiemannianMetric
open DifferentialGeometry.Geometry.Comparison.DistanceSmoothing
open DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

theorem exists_localized_distance_smoothing_finite [CompleteSpace M] {r : ℕ∞}
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {ε : ℝ} (hε : 0 < ε) {Y U C : Set M} (hY : IsClosed Y)
    (hYne : Y.Nonempty) (hU : IsOpen U) (hUY : U ⊆ Yᶜ)
    (hdiam : ∀ q ∈ U, ∀ v ∈ finiteMinimizingDirectionsTo g Y q,
      ∀ v' ∈ finiteMinimizingDirectionsTo g Y q, Real.sqrt (g.inner q (v - v') (v - v')) < ε / 4)
    (hC : IsCompact C) (hCU : C ⊆ U) {e : ℝ} (he : 0 < e) :
    ∃ F : M → ℝ, ∃ O : Set M, IsOpen O ∧ C ⊆ O ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F O ∧
      (∀ x, |F x - Metric.infDist x Y| < e) ∧ (∀ x, x ∉ U → F x = Metric.infDist x Y) ∧
      (∀ x y, |(F x - Metric.infDist x Y) - (F y - Metric.infDist y Y)| ≤ ε * dist x y) ∧
      LipschitzWith (Real.toNNReal (1 + ε)) F := by
  have hdisj : Disjoint U Y := Set.subset_compl_iff_disjoint_right.mp hUY
  have hloc : ∀ b ∈ U, ∃ W : Set M, IsOpen W ∧ b ∈ W ∧ W ⊆ U ∧ IsCompact (closure W) ∧
      ∀ η > 0, ∃ f' : M → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f' W ∧
        (∀ x ∈ W, |f' x - Metric.infDist x Y| ≤ η) ∧
        (∀ x ∈ W, ∀ x' ∈ W, |(f' x - Metric.infDist x Y) - (f' x' - Metric.infDist x' Y)| ≤
          3 * ε / 4 * dist x x') ∧
        (∀ x ∈ W, ∀ x' ∈ W, |f' x - f' x'| ≤ (3 * ε / 4 + 1) * dist x x') := by
    intro b hb
    obtain ⟨W, hWo, hbW, hWU, hWc, happ⟩ := exists_local_distance_approximation_finite g hr hnorm hY hYne
      hU hdisj (θ := ε / 4) (L := 3 * ε / 4) (by linarith) hdiam hb
    refine ⟨W, hWo, hbW, hWU, hWc, fun η hη => ?_⟩
    obtain ⟨f', hsm, hcl, hd⟩ := happ η hη
    refine ⟨f', hsm, hcl, hd, fun x hx x' hx' => ?_⟩
    have h1 := hd x hx x' hx'
    have h2 : |Metric.infDist x Y - Metric.infDist x' Y| ≤ 1 * dist x x' := by
      rw [← Real.dist_eq]; exact (Metric.lipschitz_infDist_pt Y).dist_le_mul x x'
    calc |f' x - f' x'| = |((f' x - Metric.infDist x Y) - (f' x' - Metric.infDist x' Y)) +
          (Metric.infDist x Y - Metric.infDist x' Y)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ 3 * ε / 4 * dist x x' + 1 * dist x x' := add_le_add h1 h2
      _ = (3 * ε / 4 + 1) * dist x x' := by ring
  obtain ⟨F, O, hO, hCO, hFO, hclose, hout, hdiff, hlipF⟩ :=
    exists_smoothing_of_local_approximations_finite g hr hnorm (Metric.lipschitz_infDist_pt Y) hU hC hCU
      (by positivity) hloc he (ε' := ε / 4) (by positivity)
  refine ⟨F, O, hO, hCO, hFO, hclose, hout, fun x y => ?_, ?_⟩
  · have := hdiff x y
    calc _ ≤ (3 * ε / 4 + ε / 4) * dist x y := this
      _ = ε * dist x y := by ring
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    have hmax : max ((1 : ℝ≥0) : ℝ) (3 * ε / 4 + 1) = 3 * ε / 4 + 1 :=
      max_eq_right (by simp only [NNReal.coe_one, le_add_iff_nonneg_left]; positivity)
    have := hlipF x y
    rw [hmax] at this
    calc _ ≤ (3 * ε / 4 + 1 + ε / 4) * dist x y := this
      _ = (1 + ε) * dist x y := by ring

omit [NeZero (Module.finrank ℝ E)] in
theorem mfderiv_le_neg_inner_add_finite [CompleteSpace M] {r : ℕ∞}
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {Y : Set M} (hY : IsClosed Y) (hYne : Y.Nonempty) {F : M → ℝ} {x : M} (hx : x ∉ Y)
    (hF : MDifferentiableAt I 𝓘(ℝ, ℝ) F x) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ y, |(F y - Metric.infDist y Y) - (F x - Metric.infDist x Y)| ≤ L * dist y x)
    {v : TangentSpace I x} (hv : v ∈ finiteMinimizingDirectionsTo g Y x) (w : E) :
    mvfderiv (I := I) F x w ≤ -g.inner x v w + L * finiteMetricSeminormAt g x w := by
  have _ := hYne
  have h := DifferentialGeometry.Geometry.Comparison.abs_mvfderiv_add_inner_le_of_lipschitz_infDist
    (g := g) (r := r) hr hnorm hY hx hF hL hlip hv (w := w)
  have h1 := (abs_le.mp h).2
  rw [finiteMetricSeminormAt_apply]
  linarith

omit [NeZero (Module.finrank ℝ E)] in
theorem abs_mfderiv_add_inner_le_of_lipschitz_finite [CompleteSpace M] {r : ℕ∞}
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {Y : Set M} (hY : IsClosed Y) (hYne : Y.Nonempty) {F : M → ℝ} {x : M} (hx : x ∉ Y)
    (hF : MDifferentiableAt I 𝓘(ℝ, ℝ) F x) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ y, |(F y - Metric.infDist y Y) - (F x - Metric.infDist x Y)| ≤ L * dist y x)
    {v : TangentSpace I x} (hv : v ∈ finiteMinimizingDirectionsTo g Y x) (w : TangentSpace I x) :
    |mvfderiv (I := I) F x w + g.inner x v w| ≤ L * Real.sqrt (g.inner x w w) := by
  have _ := hYne
  exact DifferentialGeometry.Geometry.Comparison.abs_mvfderiv_add_inner_le_of_lipschitz_infDist
    (g := g) (r := r) hr hnorm hY hx hF hL hlip hv w


end DifferentialGeometry.Geometry.Comparison

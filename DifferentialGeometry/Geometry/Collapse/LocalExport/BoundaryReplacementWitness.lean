module

public import DifferentialGeometry.Geometry.Collapse.BoundaryZeroSublevelChartFamily
public import DifferentialGeometry.Geometry.Collapse.EdgeChart

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Metric.Approximation
open DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Generic

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

theorem LocalChartFamilyWithEdgeFamilyOn.exists_edgeB_border_chart
    (F : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      U₁ U₂ Ue₁ Ue₂)
    (hΔ : 0 < Δ) {j : X} (hj : j ∈ F.edgeB.centres) :
    ∃ Q : X → WithLp 2 (ℝ × ℝ), Q j = 0 ∧ (∀ x, 0 ≤ (Q x).snd) ∧
      (∀ x y, (ρ j)⁻¹ * dist x j < 200 * Δ → (ρ j)⁻¹ * dist y j < 200 * Δ →
        |dist (Q x) (Q y) - (ρ j)⁻¹ * dist x y| ≤ τ * Δ) ∧
      (∀ z ∈ closure {y : X | @isEdgePoint.{0, 0} X (mX.rescale (ρ y)⁻¹ (inv_pos.mpr (hρ y)))
          y Δ b' s'}, (ρ j)⁻¹ * dist z j < 190 * Δ → (Q z).snd ≤ τ * Δ) ∧
      (∀ t : ℝ, |t| ≤ 100 * Δ → ∃ a ∈ closure {y : X | @isEdgePoint.{0, 0} X
          (mX.rescale (ρ y)⁻¹ (inv_pos.mpr (hρ y))) y Δ b' s'},
        (ρ j)⁻¹ * dist a j < 190 * Δ ∧ dist (Q a) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * Δ) ∧
      (∀ x, (ρ j)⁻¹ * dist x j < 100 * Δ → |F.edgeB.coord j x - (Q x).fst| < μ * Δ) := by
  have hco := F.edgeB_coarse j hj
  have hcen := F.edgeB.chart_center j hj
  have hcoordeq := F.edgeB.coord_eq_coordOfMem_of_mem hj
  let C := F.edgeB.chart j hj
  let hMc : CompleteSpace X := ‹CompleteSpace X›
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  have hcen' : C.center = j := hcen
  obtain ⟨h0, hdist, hnn, -, hlow, hcov⟩ := hco
  let Qn : X → WithLp 2 (ℝ × ℝ) := C.Qn
  let Q : X → WithLp 2 (ℝ × ℝ) := fun x => WithLp.toLp 2 ((Qn x).fst, max 0 (Qn x).snd)
  have hQ : ∀ x, (ρ j)⁻¹ * @dist X mX.toDist x j < 200 * Δ → Q x = Qn x := by
    intro x hx
    have h := hnn x hx
    change WithLp.toLp 2 ((Qn x).fst, max 0 (Qn x).snd) = Qn x
    rw [max_eq_right h]
    rfl
  refine ⟨Q, ?_, fun x => le_max_left _ _, ?_, ?_, ?_, ?_⟩
  · rw [hQ j (by rw [@dist_self X mX.toPseudoMetricSpace j, mul_zero]; positivity)]
    exact h0
  · intro x y hx hy
    rw [hQ x hx, hQ y hy]
    exact hdist x hx y hy
  · intro z hz hzj
    rw [hQ z (by linarith)]
    exact hlow z ⟨hz, hzj⟩
  · intro t ht
    obtain ⟨a, ⟨haA, haB⟩, hd⟩ := hcov t ht
    have haB' : (ρ j)⁻¹ * @dist X mX.toDist a j < 190 * Δ := haB
    refine ⟨a, haA, haB', ?_⟩
    rw [hQ a (by linarith)]
    exact hd
  · intro x hx
    rw [hQ x (by linarith)]
    have hx' : x ∈ ball C.center (100 * Δ) := by rw [hcen']; exact hx
    have hv := C.value x hx'
    rw [← C.Qn_fst x] at hv
    rw [hcoordeq]
    unfold EdgeFamilyOn.coordOfMem
    exact hv

theorem LocalChartFamilyWithEdgeFamilyOn.edgeB_enclosure
    (F : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      U₁ U₂ Ue₁ Ue₂)
    (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8) (hlam : 100 * Δ * Λ ≤ 1 / 10 ^ 8)
    {j : X} (hj : j ∈ F.edgeB.centres) {x : X} {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 5)
    (hx : x ∈ ball j (100 * Δ * ρ j)) (hfx : |F.edgeB.coord j x| ≤ a * Δ)
    (htx : F.edgeB.smoothing x / ρ x ≤ a * Δ) :
    dist x j < 8 * Δ * ρ j ∧ (a ≤ 21 / 5 → dist x j < 6 * Δ * ρ j) :=
  dist_lt_of_coord_height_le F hΔ hμ hτ hlam hj ha0 ha hx hfx htx

theorem LocalChartFamilyWithEdgeFamilyOn.border_witness
    (F : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      U₁ U₂ Ue₁ Ue₂)
    (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hlam : 100 * Δ * Λ ≤ 1 / 10 ^ 8) {i : X} (hi : i ∈ F.edgeB.centres) {q : X}
    (hq : q ∈ ball i (100 * Δ * ρ i)) (hηq : |F.edgeB.coord i q| ≤ 401 / 100 * Δ)
    (htq : F.edgeB.smoothing q / ρ q ≤ 401 / 100 * Δ) :
    ∃ q' : X, @isEdgePoint.{0, 0} X (mX.rescale (ρ q')⁻¹ (inv_pos.mpr (hρ q'))) q' Δ b' s' ∧
      dist q' i < 41 / 10 * Δ * ρ i ∧ dist q q' < 42 / 10 * Δ * ρ i ∧
      |F.edgeB.coord i q' - F.edgeB.coord i q| < Δ / 100 ∧
      F.edgeB.smoothing q' / ρ q' < Δ / 100 := by
  obtain ⟨Q, hQ0, hQnn, hQd, hQlow, hQcov, hQval⟩ := F.exists_edgeB_border_chart hΔ hi
  exact (fun _ : 0 ≤ Λ => exists_weak_edge_point_of_coarse_border_chart
    (F := F.edgeB) (Λ := Λ) (hlip := F.lipschitz_scale) (hi := hi) (Q := Q)
    hQ0 hQnn hQd hQlow hQcov hQval hΔ hμ hτ hlam hq hηq htq) hΛ

theorem BoundaryLocalChartFamilyWithZeroSublevelTypes.strong_candidate
    (F : BoundaryLocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM) (hΔ : 2 ≤ Δ) (hΛ : 0 ≤ Λ) (hμ : μ ≤ 1 / 10 ^ 8)
    (hτ : τ ≤ 1 / 10 ^ 8) (hlam : 100 * Δ * Λ ≤ 1 / 10 ^ 8) {i : X} (hi : i ∈ F.edgeB.centres)
    (h1 : i ∈ SplittingRankStrata.scaledSplittingStratum.{0, 0} ρ hρ β 1)
    (hns : ¬ (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
      Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
      Nonempty (@KleinerLottApproximation.KleinerLottApprox X (WithLp 2 (ℝ × Z))
        (mX.rescale (ρ i)⁻¹ (inv_pos.mpr (hρ i))) _ i (WithLp.toLp 2 ((0 : ℝ), z)) (β 1))))
    {q : X} (hq : q ∈ ball i (100 * Δ * ρ i))
    (hηq : |F.edgeB.coord i q| ≤ 401 / 100 * Δ)
    (htq : F.edgeB.smoothing q / ρ q ≤ 401 / 100 * Δ) :
    ∃ q' a : X, @isEdgePoint.{0, 0} X (mX.rescale (ρ q')⁻¹ (inv_pos.mpr (hρ q'))) q' Δ b' s' ∧
      dist q' i < 41 / 10 * Δ * ρ i ∧ dist q q' < 42 / 10 * Δ * ρ i ∧
      |F.edgeB.coord i q' - F.edgeB.coord i q| < Δ / 100 ∧
      F.edgeB.smoothing q' / ρ q' < Δ / 100 ∧
      @isEdgePoint.{0, 0} X (mX.rescale (ρ a)⁻¹ (inv_pos.mpr (hρ a))) a Δ b s ∧
      dist q' a < ρ a ∧ ρ a ≤ 101 / 100 * ρ i ∧ dist q a < 5 * Δ * ρ i ∧ ρ i < 2 * ρ q := by
  have hΔ0 : 0 < Δ := by linarith
  have hri := hρ i
  obtain ⟨q', hq'E, hq'i, hqq', hcoord, htq'⟩ :=
    F.toLocalChartFamilyWithEdgeFamilyOn.border_witness hΔ0 hΛ hμ hτ hlam hi hq hηq htq
  have hiU : i ∈ U₁ := F.edgeB_domain i hi (mem_ball_self (by positivity))
  have hq'i10 : dist q' i < 10 * Δ * ρ i := by nlinarith
  obtain ⟨a, haE, hq'a⟩ := F.weak_edge_density i hiU h1 hns q' hq'E hq'i10
  have hra := hρ a
  have hΛ1 : Λ ≤ 1 / 10 ^ 10 := by nlinarith
  have hΔΛ : Δ * Λ ≤ 1 / 10 ^ 10 := by nlinarith
  have hlip := F.lipschitz_scale
  have hai : dist a i < ρ a + 41 / 10 * Δ * ρ i := by
    have h := dist_triangle a q' i
    rw [dist_comm a q'] at h
    linarith
  have hρa : ρ a ≤ 101 / 100 * ρ i := by
    have h1 := hlip.dist_le_mul a i
    rw [Real.coe_toNNReal _ hΛ, Real.dist_eq] at h1
    have h2 : Λ * dist a i ≤ Λ * (ρ a + 41 / 10 * Δ * ρ i) := mul_le_mul_of_nonneg_left hai.le hΛ
    have h3 : Λ * ρ a ≤ 1 / 10 ^ 10 * ρ a := mul_le_mul_of_nonneg_right hΛ1 hra.le
    have h4 : Δ * Λ * ρ i ≤ 1 / 10 ^ 10 * ρ i := mul_le_mul_of_nonneg_right hΔΛ hri.le
    have h5 : Λ * (ρ a + 41 / 10 * Δ * ρ i) = Λ * ρ a + 41 / 10 * (Δ * Λ * ρ i) := by ring
    linarith [(abs_le.mp h1).2]
  have hqa : dist q a < 5 * Δ * ρ i := by
    have h := dist_triangle q q' a
    have h2 : 101 / 100 * ρ i < 8 / 10 * Δ * ρ i := by nlinarith
    linarith
  have hρq : ρ i < 2 * ρ q := by
    have h1 := hlip.dist_le_mul q i
    rw [Real.coe_toNNReal _ hΛ, Real.dist_eq] at h1
    have hqi : dist q i < 100 * Δ * ρ i := hq
    have h2 : Λ * dist q i ≤ Λ * (100 * Δ * ρ i) := mul_le_mul_of_nonneg_left hqi.le hΛ
    have h4 : Δ * Λ * ρ i ≤ 1 / 10 ^ 10 * ρ i := mul_le_mul_of_nonneg_right hΔΛ hri.le
    have h5 : Λ * (100 * Δ * ρ i) = 100 * (Δ * Λ * ρ i) := by ring
    have := hρ q
    linarith [(abs_le.mp h1).1]
  exact ⟨q', a, hq'E, hq'i, hqq', hcoord, htq', haE, hq'a, hρa, hqa, hρq⟩

end Generic

section Carrier

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

theorem tail_request {D ρq n Δ : ℝ} (hn : 1140 * Δ ≤ 35 * n) (hρq : 0 < ρq)
    (hD : 35 ≤ D) (hbcp : n * D / (D + 3) < D / ρq) : 10 * Δ * ρq < D / 3 := by
  have hD0 : 0 < D := by linarith
  have hnρ : n * ρq < D + 3 := by
    rw [div_lt_div_iff₀ (by linarith) hρq] at hbcp
    nlinarith
  have h1 : 1140 * Δ * ρq ≤ 35 * n * ρq := mul_le_mul_of_nonneg_right hn hρq.le
  linarith

theorem distance_to_boundary_gt_of_dist_lt (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier)
    (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))
    (hle : ∀ (x : W.pieceInterior ⊤) (v : TangentSpace (𝓡 3) x),
      (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x v v ≤ ĝ.inner x v v)
    (q a : W.pieceInterior ⊤) {ρq ρi Δ : ℝ} (hΔ : 0 < Δ) :
    letI := inducedMetricSpace ĝ
    dist q a < 5 * Δ * ρi → ρi < 2 * ρq →
      10 * Δ * ρq < (distanceToBoundary W g q).toReal / 3 →
      ENNReal.ofReal 35 ≤ distanceToBoundary W g q →
      ENNReal.ofReal (2 / 3 * (distanceToBoundary W g q).toReal) < distanceToBoundary W g a ∧
        ENNReal.ofReal (70 / 3) < distanceToBoundary W g a := by
  let _ : MetricSpace (W.pieceInterior ⊤) := inducedMetricSpace ĝ
  intro hqa hρ hreq h35
  have hD : ∀ p x : W.pieceInterior ⊤,
      distanceToBoundary W g p.val ≤ distanceToBoundary W g x.val + ENNReal.ofReal (dist p x) := by
    intro p x
    have hdist : riemannianEDistOf g p.val x.val ≤ ENNReal.ofReal (dist p x) := by
      rw [← inducedMetricSpace_hmetric ĝ p x]
      exact DifferentialGeometry.Geometry.Boundary.riemannianEDistOf_val_le_completion W g ĝ hle p x
    exact (distanceToBoundary_le_add W g p.val x.val).trans (add_le_add_right hdist _)
  exact DifferentialGeometry.Geometry.Boundary.distance_to_boundary_gt_of_dist_lt
    (fun x : W.pieceInterior ⊤ => distanceToBoundary W g x.val) hD q a hΔ hqa hρ hreq h35

theorem BoundaryLocalChartFamilyWithZeroSublevelTypes.strong_witness (W : CompactCarrier.{0})
    [ConnectedSpace W.Carrier] (g : SmoothRiemannianMetric W.model W.Carrier)
    (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))
    (hle : ∀ (x : W.pieceInterior ⊤) (v : TangentSpace (𝓡 3) x),
      (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x v v ≤ ĝ.inner x v v)
    (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {n : ℝ}
    (hbcp : ∀ p, 0 < distanceToBoundary W g p →
      n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
        (distanceToBoundary W g p).toReal / ρ p)
    {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (hΔ : 2 ≤ Δ) (hΛ : 0 ≤ Λ) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hlam : 100 * Δ * Λ ≤ 1 / 10 ^ 8) (hn : 1140 * Δ ≤ 35 * n)
    (oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3) :
    letI := inducedMetricSpace ĝ
    ∀ [CompleteSpace (W.pieceInterior ⊤)]
      (F : BoundaryLocalChartFamilyWithZeroSublevelTypes (W.pieceInterior ⊤) ĝ (inducedMetricSpace_hmetric ĝ)
        (fun x => ρ x) (fun x => hρ x) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz {x | ENNReal.ofReal 10 < distanceToBoundary W g x}
        {x | ENNReal.ofReal 20 ≤ distanceToBoundary W g x}
        {x | ENNReal.ofReal 20 < distanceToBoundary W g x}
        {x | ENNReal.ofReal 35 ≤ distanceToBoundary W g x} oM)
      (i : W.pieceInterior ⊤), i ∈ F.edgeB.centres →
      i ∈ SplittingRankStrata.scaledSplittingStratum.{0, 0} (fun x : W.pieceInterior ⊤ => ρ x) (fun x => hρ x) β 1 →
      ¬ (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
        Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
        Nonempty (@KleinerLottApproximation.KleinerLottApprox (W.pieceInterior ⊤) (WithLp 2 (ℝ × Z))
          ((inducedMetricSpace ĝ).rescale (ρ i)⁻¹ (inv_pos.mpr (hρ i))) _ i
          (WithLp.toLp 2 ((0 : ℝ), z)) (β 1))) →
      ∀ q : W.pieceInterior ⊤, dist q i < 100 * Δ * ρ i →
        |F.edgeB.coord i q| ≤ 401 / 100 * Δ →
        F.edgeB.smoothing q / ρ q ≤ 401 / 100 * Δ →
        ENNReal.ofReal 35 ≤ distanceToBoundary W g q →
        ∃ q' a : W.pieceInterior ⊤, @isEdgePoint.{0, 0} (W.pieceInterior ⊤)
            ((inducedMetricSpace ĝ).rescale (ρ q')⁻¹ (inv_pos.mpr (hρ q'))) q' Δ b' s' ∧
          dist q' i < 41 / 10 * Δ * ρ i ∧ dist q q' < 42 / 10 * Δ * ρ i ∧
          |F.edgeB.coord i q' - F.edgeB.coord i q| < Δ / 100 ∧
          F.edgeB.smoothing q' / ρ q' < Δ / 100 ∧
          @isEdgePoint.{0, 0} (W.pieceInterior ⊤)
            ((inducedMetricSpace ĝ).rescale (ρ a)⁻¹ (inv_pos.mpr (hρ a))) a Δ b s ∧
          dist q' a < ρ a ∧ ENNReal.ofReal (70 / 3) < distanceToBoundary W g a ∧
          ∃ j ∈ F.edgeB.centres, dist a j < Δ * ρ j := by
  let _ : MetricSpace (W.pieceInterior ⊤) := inducedMetricSpace ĝ
  intro _ F i hi h1 hns q hq hηq htq hq35
  obtain ⟨q', a, hq'E, hq'i, hqq', hcoord, htq', haE, hq'a, -, hqa, hρq⟩ :=
    F.strong_candidate hΔ hΛ hμ hτ hlam hi h1 hns (mem_ball.mpr hq) hηq htq
  have hΔ0 : 0 < Δ := by linarith
  have hD0 : 0 < distanceToBoundary W g q :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) hq35
  have hb := hbcp q.val hD0
  have hqt : distanceToBoundary W g q ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.toReal_top] at hb
    simp at hb
  have h35r : 35 ≤ (distanceToBoundary W g q).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hqt).mp hq35
  have hreq := tail_request hn (hρ q) h35r hb
  obtain ⟨-, h703⟩ := distance_to_boundary_gt_of_dist_lt W g ĝ hle q a hΔ0 hqa hρq hreq hq35
  have haU : a ∈ {x : W.pieceInterior ⊤ | ENNReal.ofReal 20 < distanceToBoundary W g x} := by
    refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by norm_num)) h703
  obtain ⟨j, hj, haj⟩ := F.edgeB.covers_strong a haU haE
  exact ⟨q', a, hq'E, hq'i, hqq', hcoord, htq', haE, hq'a, h703, j, hj, haj⟩

end Carrier

end DifferentialGeometry.Geometry.Collapse

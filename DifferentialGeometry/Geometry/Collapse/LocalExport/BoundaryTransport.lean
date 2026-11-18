module

public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankLocality
public import DifferentialGeometry.Geometry.Metric.Scaling.Rescale
public import DifferentialGeometry.Geometry.Metric.Approximation.EdgePoint
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRegionalBinding
public import DifferentialGeometry.Geometry.Metric.LocalIsometry

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Manifold Bundle Filter
open scoped ContDiff Manifold Topology ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

section Transport

variable (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
  (g : SmoothRiemannianMetric W.model W.Carrier)
  (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))

theorem scaledSplittingRank_eq_of_eqOn_complement
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g x →
      ĝ.inner x = (pieceInteriorMetric W g ⊤).inner x)
    (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) (β : ℕ → ℝ) {n : ℝ}
    (hbcp : ∀ p, 0 < distanceToBoundary W g p →
      n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
        (distanceToBoundary W g p).toReal / ρ p)
    (hn : 32 * (1 + |(β 0)⁻¹| + |(β 1)⁻¹| + |(β 2)⁻¹| + |(β 3)⁻¹|) ≤ n) :
    ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 5 < distanceToBoundary W g x →
      @scaledSplittingRank.{0, 0} (W.pieceInterior ⊤) (inducedMetricSpace ĝ)
          (fun y => ρ y) (fun y => hρ y) β x =
        @scaledSplittingRank.{0, 0} W.Carrier (inducedMetricSpace g) ρ hρ β x.val := by
  intro x hx
  set R : ℝ := 1 + |(β 0)⁻¹| + |(β 1)⁻¹| + |(β 2)⁻¹| + |(β 3)⁻¹| with hR
  have h0 := abs_nonneg (β 0)⁻¹
  have h1 := abs_nonneg (β 1)⁻¹
  have h2 := abs_nonneg (β 2)⁻¹
  have h3 := abs_nonneg (β 3)⁻¹
  have hRpos : 0 < R := by rw [hR]; linarith
  have hβR : ∀ k ≤ 3, (β k)⁻¹ ≤ R := by
    intro k hk
    interval_cases k
    · exact (le_abs_self _).trans (by rw [hR]; linarith)
    · exact (le_abs_self _).trans (by rw [hR]; linarith)
    · exact (le_abs_self _).trans (by rw [hR]; linarith)
    · exact (le_abs_self _).trans (by rw [hR]; linarith)
  have hb := ofReal_buffer_lt_distanceToBoundary W g ρ hρ hbcp (C := 4 * R / 3)
    (by positivity) (by linarith) x hx
  have he : 3 * (4 * R / 3) * ρ x + 4 = 4 * (R * ρ x) + 4 := by ring
  rw [he] at hb
  exact scaledSplittingRank_cut_eq W g ĝ (by norm_num) heq ρ hρ β hRpos hβR x hb.le

theorem subtype_image_ball_eq_riemannianBall_and_edist_eq
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g x →
      ĝ.inner x = (pieceInteriorMetric W g ⊤).inner x)
    (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {n C : ℝ} (hC : 0 ≤ C)
    (hbcp : ∀ p, 0 < distanceToBoundary W g p →
      n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
        (distanceToBoundary W g p).toReal / ρ p)
    (hn : 32 * C ≤ n) :
    letI := inducedMetricSpace ĝ
    ∀ j : W.pieceInterior ⊤, ENNReal.ofReal 5 < distanceToBoundary W g j →
      Subtype.val '' Metric.ball j (4 * C * ρ j) = riemannianBallOf g j.val (4 * C * ρ j) ∧
      ∀ y ∈ Metric.ball j (C * ρ j), ∀ z ∈ Metric.ball j (C * ρ j),
        riemannianEDistOf g y.val z.val = edist y z := by
  let _ := inducedMetricSpace ĝ
  intro j hj
  have hb := ofReal_buffer_lt_distanceToBoundary W g ρ hρ hbcp (C := 4 * C / 3)
    (by positivity) (by linarith) j hj
  have he : 3 * (4 * C / 3) * ρ j + 4 = 4 * C * ρ j + 4 := by ring
  rw [he] at hb
  have hr : 0 ≤ 4 * C * ρ j := by have := hρ j; positivity
  refine ⟨?_, fun y hy z hz => ?_⟩
  · rw [inducedMetricSpace_ball ĝ j _]
    exact image_val_riemannianBallOf_cut W g ĝ (by norm_num) heq j hr hb.le
  · rw [inducedMetricSpace_ball ĝ j _] at hy hz
    have h4 : C * ρ j = 4 * C * ρ j / 4 := by ring
    rw [h4] at hy hz
    rw [inducedMetricSpace_edist ĝ y z]
    exact (riemannianEDistOf_cut_eq W g ĝ (by norm_num) heq j hr hb.le hy hz).symm

theorem infDist_weakEdge_completion_eq
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g x →
      ĝ.inner x = (pieceInteriorMetric W g ⊤).inner x)
    (hle : ∀ (x : W.pieceInterior ⊤) (v : TangentSpace (𝓡 3) x),
      (pieceInteriorMetric W g ⊤).inner x v v ≤ ĝ.inner x v v)
    (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {Λ Δ β σ n : ℝ} (hΔ : 0 < Δ) (hβ : 0 < β)
    (hΛ : 0 ≤ Λ) (hΔΛ : 600 * Δ * Λ ≤ 1)
    (hlip : ∀ x y, ENNReal.ofReal |ρ x - ρ y| ≤ ENNReal.ofReal Λ * riemannianEDistOf g x y)
    (hbcp : ∀ p, 0 < distanceToBoundary W g p →
      n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
        (distanceToBoundary W g p).toReal / ρ p)
    (hn : 32 * (600 * Δ + 2 * β⁻¹) ≤ n)
    (j : W.pieceInterior ⊤) (hj : ENNReal.ofReal 5 < distanceToBoundary W g j)
    (hjA : j ∈ closure {y : W.pieceInterior ⊤ |
      @isEdgePoint.{0, 0} _ ((inducedMetricSpace ĝ).rescale (ρ y)⁻¹ (inv_pos.mpr (hρ y)))
        y Δ β σ}) :
    letI := inducedMetricSpace ĝ
    ∀ x ∈ Metric.ball j (200 * Δ * ρ j),
      Metric.infDist x (closure {y : W.pieceInterior ⊤ |
          @isEdgePoint.{0, 0} _ ((inducedMetricSpace ĝ).rescale (ρ y)⁻¹
            (inv_pos.mpr (hρ y))) y Δ β σ}) =
        @Metric.infDist W.Carrier (inducedMetricSpace g).toPseudoMetricSpace
          x.val (@closure W.Carrier _ {y : W.Carrier |
            @isEdgePoint.{0, 0} _ ((inducedMetricSpace g).rescale (ρ y)⁻¹
              (inv_pos.mpr (hρ y))) y Δ β σ}) := by
  let mN : MetricSpace (W.pieceInterior ⊤) := inducedMetricSpace ĝ
  intro x hx
  let : PseudoMetricSpace (W.pieceInterior ⊤) := (inducedMetricSpace ĝ).toPseudoMetricSpace
  let : MetricSpace (W.pieceInterior ⊤) := inducedMetricSpace ĝ
  let : MetricSpace W.Carrier := inducedMetricSpace g
  have hρj := hρ j
  have hβi : 0 < β⁻¹ := inv_pos.mpr hβ
  set Rb : ℝ := (600 * Δ + 2 * β⁻¹) * ρ j with hRb
  have hRb0 : 0 ≤ Rb := by positivity
  have hb := ofReal_buffer_lt_distanceToBoundary W g ρ hρ hbcp
    (C := 4 * (600 * Δ + 2 * β⁻¹) / 3) (by positivity) (by linarith only [hn]) j hj
  have he : 3 * (4 * (600 * Δ + 2 * β⁻¹) / 3) * ρ j + 4 = 4 * Rb + 4 := by rw [hRb]; ring
  rw [he] at hb
  have hb1 : ENNReal.ofReal (Rb + 4) ≤ distanceToBoundary W g j :=
    (ENNReal.ofReal_le_ofReal (by linarith only [hRb0])).trans hb.le
  have hballN : ∀ r, ball j r = riemannianBallOf ĝ j r := fun r => inducedMetricSpace_ball ĝ j r
  have hdN : ∀ y z : W.pieceInterior ⊤, dist y z = (riemannianEDistOf ĝ y z).toReal :=
    fun y z => inducedMetricSpace_dist ĝ y z
  have hdist : ∀ y ∈ ball j Rb, ∀ z ∈ ball j Rb,
      @dist W.Carrier (inducedMetricSpace g).toDist y.val z.val = dist y z := by
    intro y hy z hz
    rw [hballN] at hy hz
    have h4 : Rb = 4 * Rb / 4 := by ring
    rw [h4] at hy hz
    rw [inducedMetricSpace_dist g, hdN,
      riemannianEDistOf_cut_eq W g ĝ (by norm_num) heq j
        (mul_nonneg (by norm_num) hRb0) hb.le hy hz]
  have himage : Subtype.val '' ball j Rb =
      @ball W.Carrier (inducedMetricSpace g).toPseudoMetricSpace j.val Rb := by
    rw [hballN, inducedMetricSpace_ball g j.val _]
    exact image_val_riemannianBallOf_cut W g ĝ (by norm_num) heq j hRb0 hb1
  have hlipN := lipschitzWith_comp_val_completion W g ĝ hle hlip
  have hbud : ∀ y ∈ ball j (3 * (200 * Δ * ρ j)),
      3 * (200 * Δ * ρ j) + β⁻¹ * ρ y ≤ Rb := by
    intro y hy
    have hl := hlipN.dist_le_mul y j
    rw [Real.coe_toNNReal _ hΛ, Real.dist_eq] at hl
    have hyj : dist y j < 3 * (200 * Δ * ρ j) := hy
    have hρy : ρ y ≤ 2 * ρ j := by
      have h1 : ρ y - ρ j ≤ Λ * dist y j := (le_abs_self _).trans hl
      have h2 : Λ * dist y j ≤ Λ * (3 * (200 * Δ * ρ j)) :=
        mul_le_mul_of_nonneg_left hyj.le hΛ
      have h3 : Λ * (3 * (200 * Δ * ρ j)) ≤ ρ j := by
        calc
          Λ * (3 * (200 * Δ * ρ j)) = (600 * Δ * Λ) * ρ j := by ring
          _ ≤ 1 * ρ j := mul_le_mul_of_nonneg_right hΔΛ hρj.le
          _ = ρ j := one_mul _
      linarith only [h1, h2, h3]
    have h4 : β⁻¹ * ρ y ≤ β⁻¹ * (2 * ρ j) := mul_le_mul_of_nonneg_left hρy hβi.le
    calc
      3 * (200 * Δ * ρ j) + β⁻¹ * ρ y ≤
          3 * (200 * Δ * ρ j) + β⁻¹ * (2 * ρ j) := add_le_add le_rfl h4
      _ = Rb := by rw [hRb]; ring
  let S' : Set (W.pieceInterior ⊤) := {y : W.pieceInterior ⊤ |
    @isEdgePoint.{0, 0} _ ((inducedMetricSpace ĝ).rescale (ρ y)⁻¹ (inv_pos.mpr (hρ y)))
      y Δ β σ}
  let S : Set W.Carrier := {y : W.Carrier |
    @isEdgePoint.{0, 0} _ ((inducedMetricSpace g).rescale (ρ y)⁻¹ (inv_pos.mpr (hρ y)))
      y Δ β σ}
  have htrans : ∀ y ∈ ball j (3 * (200 * Δ * ρ j)), (y ∈ S' ↔ Subtype.val y ∈ S) := by
    intro y hy
    have hb' := hbud y hy
    have hyRb : y ∈ ball j Rb := by
      rw [mem_ball] at hy ⊢
      have hpos : 0 < β⁻¹ * ρ y := mul_pos hβi (hρ y)
      linarith
    have hsub : ball y (β⁻¹ * ρ y) ⊆ ball j Rb := fun z hz => by
      rw [mem_ball] at hz hy ⊢
      calc dist z j ≤ dist z y + dist y j := dist_triangle _ _ _
        _ < β⁻¹ * ρ y + 3 * (200 * Δ * ρ j) := add_lt_add hz hy
        _ ≤ Rb := by linarith
    have hdist' : ∀ x ∈ ball y (β⁻¹ * ρ y), ∀ z ∈ ball y (β⁻¹ * ρ y),
        @dist W.Carrier (inducedMetricSpace g).toDist x.val z.val = dist x z :=
      fun x hx z hz => hdist x (hsub hx) z (hsub hz)
    have hjRb : j ∈ ball j Rb := by
      have hposRb : 0 < Rb := by rw [hRb]; positivity
      exact mem_ball_self hposRb
    have himage' : Subtype.val '' ball y (β⁻¹ * ρ y) =
        @ball W.Carrier (inducedMetricSpace g).toPseudoMetricSpace y.val (β⁻¹ * ρ y) := by
      apply Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩
        rw [mem_ball, hdist z (hsub hz) y hyRb]
        exact hz
      · intro w hw
        have hwj : w ∈ @ball W.Carrier (inducedMetricSpace g).toPseudoMetricSpace (↑j) Rb := by
          rw [mem_ball] at hw hy ⊢
          calc @dist W.Carrier (inducedMetricSpace g).toDist w ↑j ≤
              @dist W.Carrier (inducedMetricSpace g).toDist w ↑y +
                @dist W.Carrier (inducedMetricSpace g).toDist ↑y ↑j := dist_triangle _ _ _
            _ = @dist W.Carrier (inducedMetricSpace g).toDist w ↑y + dist y j := by
              rw [hdist y hyRb j hjRb]
            _ < β⁻¹ * ρ y + 3 * (200 * Δ * ρ j) := add_lt_add hw hy
            _ ≤ Rb := by linarith
        rw [← himage] at hwj
        obtain ⟨z, hz, rfl⟩ := hwj
        refine ⟨z, ?_, rfl⟩
        rw [mem_ball, ← hdist z hz y hyRb]
        exact hw
    exact isEdgePoint_rescale_iff_of_ballIsometry (inducedMetricSpace g) (inducedMetricSpace ĝ)
      Subtype.val rfl (hρ y) (hρ y) rfl (inv_pos.mpr hβ) hdist' himage' le_rfl
  exact DifferentialGeometry.Geometry.Metric.infDist_eq_of_ball_isometry (M := W.Carrier)
    (M' := W.pieceInterior ⊤) Subtype.val (fun y => ρ y) (fun y => hρ y.val)
    (a := 200 * Δ * ρ j) (R := Rb) (β := β) (S := S) (S' := S')
    (by positivity) hβ hdist himage hbud htrans hjA x hx

end Transport

end DifferentialGeometry.Geometry.Collapse

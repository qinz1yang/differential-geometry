module

public import DifferentialGeometry.Geometry.Collapse.InducedVolumeComparison
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPairData
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRegionalBinding
public import DifferentialGeometry.Geometry.Metric.Approximation.EdgePoint
public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankLocality
public import DifferentialGeometry.Geometry.Metric.Approximation.StrongEdgeSelection
public import DifferentialGeometry.Geometry.Metric.Covering.SupportPacking
public import DifferentialGeometry.Geometry.Metric.LocalIsometry
public import DifferentialGeometry.Geometry.Metric.Scaling.Rescale
public import DifferentialGeometry.Geometry.Metric.SupportComparisonLists

public section

set_option autoImplicit false

noncomputable section

section MoveBoundarySelections

public section

set_option autoImplicit false

noncomputable section

open Set Metric MeasureTheory Bundle Manifold
open scoped ENNReal Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry DifferentialGeometry.Geometry.Comparison DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Comparison.Volume.Model
open DifferentialGeometry.Geometry.Metric.Approximation

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Metric

variable {X : Type*} [MetricSpace X]

variable [MeasurableSpace X] [BorelSpace X]

end Metric

section Proper

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [ConnectedSpace M] [ProperSpace M] [SigmaCompactSpace M]

theorem exists_simultaneous_support_cover_proper (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g) (hdim : Module.finrank ℝ E = 3)
    {K : Set M} (hK : IsCompact K) (S : Set M) (hSK : S ⊆ K) {r : M → ℝ} {Λ : NNReal}
    (hr : LipschitzWith Λ r) (hrpos : ∀ p, 0 < r p)
    (hsmall : (Λ : ℝ) * 2000000 ≤ 1 / 100)
    (hsec : ∀ p ∈ S, ∀ y ∈ ball p ((3 * 2000000 + 2 / 3) * r p),
      SectionalBoundedBelowAt g y (-((2000000 * r p) ^ 2)⁻¹)) :
    ∃ J : Set M, J ⊆ S ∧ J.Finite ∧ J.PairwiseDisjoint (fun p => ball p (r p / 3)) ∧
      (∀ p ∈ S, ∃ i ∈ J, ball p (r p) ⊆ ball i (2 * r i)) ∧
      ∀ x : M, ((J ∩ {i | x ∈ ball i (2000000 * r i)}).ncard : ℝ) ≤
        modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (3 * 2000000 + 2 / 3) /
          modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (1 / 3) := by
  have hRic : ∀ p ∈ S, BonnetMyers.ricciBoundedBelowOn g
      (ball p ((3 * 2000000 + 2 * (1 / 3)) * r p))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(((1 / 2000000) / r p) ^ 2))) := by
    intro p hp
    rw [hdim]
    norm_num only [Nat.reduceSub, Nat.cast_ofNat]
    apply Volume.ricciBoundedBelowOn_of_sectional_three g hdim
    intro y hy
    have h := hsec p hp y (by convert hy using 1; norm_num)
    have he : -((2000000 * r p) ^ 2)⁻¹ = -(((1 / 2000000) / r p) ^ 2) := by
      field_simp
    simpa only [hdim, Nat.reduceSub, Nat.cast_ofNat, he] using h
  have hselection : (Λ : ℝ) * 1 ≤ 1 / 100 := by
    have hn : (0 : ℝ) ≤ Λ := Λ.property
    nlinarith
  have hoverlap : (Λ : ℝ) * 2000000 ≤ 1 / 4 := by linarith
  obtain ⟨J, hJS, hfin, hdisj, hcover, hmulti⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_finite_scale_cover_of_ricci_bound_proper g hEnorm hK S hSK hr hrpos
      (Δ := 1) (C := 2000000) (q := 1 / 2000000)
      zero_lt_one (by norm_num) (by norm_num) hselection hoverlap hRic
  refine ⟨J, hJS, hfin, ?_, ?_, ?_⟩
  · simpa only [one_mul] using hdisj
  · simpa only [one_mul, mul_one] using hcover
  · convert hmulti using 1; norm_num [hdim]

theorem ncard_disjoint_family_balls_le_proper (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g) (hdim : Module.finrank ℝ E = 3)
    {ρ : M → ℝ} {Λ : NNReal} (hρ : LipschitzWith Λ ρ) (hρpos : ∀ x, 0 < ρ x) {Δ : ℝ}
    (hΔ : 0 < Δ) (hbudget : (Λ : ℝ) * (2000000 * Δ) ≤ 1 / 4) {Je : Set M} (hfin : Je.Finite)
    (hdisj : Je.PairwiseDisjoint fun j => ball j (Δ * ρ j / 3))
    (hsec : ∀ j ∈ Je, ∀ y ∈ ball j (4 * (1 + 2 * 2000000 + 1 / 3) * Δ * ρ j),
      SectionalBoundedBelowAt g y (-((4 * (1 + 2 * 2000000 + 1 / 3) * Δ * ρ j) ^ 2)⁻¹))
    (x : M) :
    ((Je ∩ {j | x ∈ ball j (2000000 * (Δ * ρ j))}).ncard : ℝ) ≤
      modelVolume (-((1 / (4 * (1 + 2 * 2000000 + 1 / 3)) : ℝ) ^ 2)) 3
          (4 * (1 + 2 * 2000000 + 1 / 3)) /
        modelVolume (-((1 / (4 * (1 + 2 * 2000000 + 1 / 3)) : ℝ) ^ 2)) 3 (1 / 3) := by
  have hdisj' : ((hfin.toFinset : Set M)).PairwiseDisjoint
      fun j => ball (id j) (1 / 3 * Δ * ρ (id j)) := by
    rw [Set.Finite.coe_toFinset]
    convert hdisj using 2 with j
    simp only [id]
    ring_nf
  have h := DifferentialGeometry.Geometry.Metric.ncard_supports_meeting_ball_le_of_scaled_ricci_bound_proper g hEnorm
    hfin.toFinset id
    (fun j => ball j (2000000 * (Δ * ρ j))) hρ hρpos (Δ := Δ) (R := 1) (C := 2000000)
    (a := 1 / 3) (q := 1 / (4 * (1 + 2 * 2000000 + 1 / 3))) hΔ zero_le_one (by norm_num)
    (by norm_num) (by positivity) (by
      rw [max_eq_right (by nlinarith)]
      linarith) (fun j _ y hy => by
      simp only [id, mem_closedBall, mem_ball] at hy ⊢
      linarith) hdisj' x (fun j hj _ => by
      have h2 : ((3 - 1 : ℕ) : ℝ) = 2 := by norm_num
      rw [hdim, h2]
      apply Volume.ricciBoundedBelowOn_of_sectional_three g hdim
      intro y hy
      have hj' : j ∈ Je := hfin.mem_toFinset.mp hj
      have h := hsec j hj' y (by simpa only [id] using hy)
      have hρj := hρpos j
      have he : -((4 * (1 + 2 * 2000000 + 1 / 3) * Δ * ρ j) ^ 2)⁻¹ =
          -((1 / (4 * (1 + 2 * 2000000 + 1 / 3)) / (Δ * ρ (id j))) ^ 2) := by
        simp only [id]
        field_simp
      rwa [he] at h)
  rw [hdim] at h
  refine le_trans ?_ h
  have hsub : Je ∩ {j | x ∈ ball j (2000000 * (Δ * ρ j))} ⊆
      {j | j ∈ hfin.toFinset ∧ ((fun j => ball j (2000000 * (Δ * ρ j))) j ∩
        ball x (1 * Δ * ρ x)).Nonempty} := by
    intro j hj
    exact ⟨hfin.mem_toFinset.mpr hj.1, x, hj.2, mem_ball_self (by
      have := hρpos x
      positivity)⟩
  exact_mod_cast Set.ncard_le_ncard hsub
    (hfin.toFinset.finite_toSet.subset fun j hj => hj.1)

end Proper

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

theorem exists_support_cover_completion (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier)
    (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))
    (hcomp : DifferentialGeometry.RiemannianMetricComplete (I := 𝓡 3) ĝ) :
    letI := inducedMetricSpace ĝ
    ∀ (S : Set (W.pieceInterior ⊤)), S ⊆ {x | ENNReal.ofReal 10 < distanceToBoundary W g x} →
    ∀ {r : W.pieceInterior ⊤ → ℝ} {Λ : NNReal}, LipschitzWith Λ r → (∀ p, 0 < r p) →
      (Λ : ℝ) * 2000000 ≤ 1 / 100 →
      (∀ p ∈ S, ∀ y ∈ ball p ((3 * 2000000 + 2 / 3) * r p),
        SectionalBoundedBelowAt ĝ y (-((2000000 * r p) ^ 2)⁻¹)) →
    ∃ J : Set (W.pieceInterior ⊤), J ⊆ S ∧ J.Finite ∧
      J.PairwiseDisjoint (fun p => ball p (r p / 3)) ∧
      (∀ p ∈ S, ∃ i ∈ J, ball p (r p) ⊆ ball i (2 * r i)) ∧
      ∀ x : W.pieceInterior ⊤, ((J ∩ {i | x ∈ ball i (2000000 * r i)}).ncard : ℝ) ≤
        modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (3 * 2000000 + 2 / 3) /
          modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (1 / 3) := by
  let instM_BDRY3 : MetricSpace (W.pieceInterior ⊤) := inducedMetricSpace ĝ
  intro S hS r Λ hr hrpos hsmall hsec
  have instNZ_BDRY3 : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; norm_num⟩
  let instRB_BDRY3 : RiemannianBundle
      (fun x : W.pieceInterior ⊤ ↦ TangentSpace (𝓡 3) x) := ⟨ĝ.toRiemannianMetric⟩
  obtain ⟨hRM, hEnorm, hcont⟩ := inducedMetricSpace_riemannian ĝ
  have instP_BDRY3 : ProperSpace (W.pieceInterior ⊤) :=
    inducedMetricSpace_properSpace_of_riemannianMetricComplete hcomp
  have hK := DifferentialGeometry.Geometry.Boundary.isCompact_le_distanceToBoundary W g (by norm_num : (0 : ℝ) < 10)
  exact exists_simultaneous_support_cover_proper ĝ hEnorm finrank_euclideanSpace_fin hK S
    (fun x hx => show ENNReal.ofReal 10 ≤ distanceToBoundary W g x from (hS hx).le) hr hrpos
    hsmall hsec

end DifferentialGeometry.Geometry.Collapse

end

end

end MoveBoundarySelections

section MoveBoundaryTransport

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Manifold Bundle Filter
open scoped ContDiff Manifold Topology ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Metric.Approximation DifferentialGeometry.Geometry.Comparison

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

section Transport

variable (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
  (g : SmoothRiemannianMetric W.model W.Carrier)
  (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))

theorem scaledSplittingRank_eq_of_eqOn_complement
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g x →
      ĝ.inner x = (Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x)
    (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) (β : ℕ → ℝ) {n : ℝ}
    (hbcp : ∀ p, 0 < distanceToBoundary W g p →
      n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
        (distanceToBoundary W g p).toReal / ρ p)
    (hn : 32 * (1 + |(β 0)⁻¹| + |(β 1)⁻¹| + |(β 2)⁻¹| + |(β 3)⁻¹|) ≤ n) :
    ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 5 < distanceToBoundary W g x →
      @SplittingRankStrata.scaledSplittingRank.{0, 0} (W.pieceInterior ⊤) (inducedMetricSpace ĝ)
          (fun y => ρ y) (fun y => hρ y) β x =
        @SplittingRankStrata.scaledSplittingRank.{0, 0} W.Carrier (inducedMetricSpace g) ρ hρ β x.val := by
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
      ĝ.inner x = (Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x)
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
      ĝ.inner x = (Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x)
    (hle : ∀ (x : W.pieceInterior ⊤) (v : TangentSpace (𝓡 3) x),
      (Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x v v ≤ ĝ.inner x v v)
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

end

end

end MoveBoundaryTransport

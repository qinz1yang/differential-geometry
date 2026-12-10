module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimChart
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.RankOneValueCoordinates
public import DifferentialGeometry.Analysis.Calculus.Cutoff.Enclosure
public import DifferentialGeometry.Geometry.Metric.Approximation.SlabCoordinateClauses
public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingEnclosure
public import DifferentialGeometry.Topology.Ehresmann.RealSlabTrivialization
public import DifferentialGeometry.Geometry.Comparison.Soul.SoulAngles

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Metric
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
open DifferentialGeometry.Geometry.Exponential

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Metric
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

namespace DifferentialGeometry.Geometry.Collapse

theorem exists_slim_profile {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ s, ψ s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s, |s| ≤ 8 * 10 ^ 5 * Δ → ψ s = 1) ∧ (∀ s, ψ s ≠ 0 → |s| < 89 * 10 ^ 4 * Δ) := by
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := 8 * 10 ^ 5 * Δ, rOut := 89 * 10 ^ 4 * Δ,
      rIn_pos := by positivity, rIn_lt_rOut := by nlinarith }
  refine ⟨b, b.contDiff, fun s => ⟨b.nonneg, b.le_one⟩, fun s hs => ?_, fun s hs => ?_⟩
  · apply b.one_of_mem_closedBall
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact hs
  · have h : s ∈ Function.support b := hs
    rw [b.support_eq, mem_ball, dist_zero_right, Real.norm_eq_abs] at h
    exact h

theorem slimChart_coordinate_constants {Δ σ β : ℝ} (hΔ : 1 ≤ Δ) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1 / 100) (hβ : 0 < β) (hβΔ : β * (10 ^ 8 * Δ) ≤ 1) :
    Real.sqrt ((905 * 10 ^ 3 * Δ + Δ / 100) ^ 2 + (10 ^ 3 * Δ) ^ 2) + β <
        91 / 100 * (10 ^ 6 * Δ) ∧
      91 / 100 * (10 ^ 6 * Δ) + 2 * (10 ^ 6 * Δ) + 2 * β < β⁻¹ ∧
      91 / 100 * (10 ^ 6 * Δ) + 2 * (10 ^ 6 * Δ) + 3 * β < 10 ^ 6 * Δ / σ ∧
      3 * β < 10 ^ 6 * Δ ∧
      3 / 4 ≤ (2 * (10 ^ 6 * Δ) - 2 * β) / (2 * (10 ^ 6 * Δ) + 3 * β) - σ ∧
      95 / 100 * (10 ^ 6 * Δ) + 3 * β < 10 ^ 6 * Δ ∧
      95 / 100 * (10 ^ 6 * Δ) + β < β⁻¹ ∧
      905 * 10 ^ 3 * Δ ≤ 95 / 100 * (10 ^ 6 * Δ) - 2 * β - Δ / 100 ∧
      (10 ^ 6 * Δ) ≤ β⁻¹ := by
  have hΔ0 : 0 < Δ := by linarith
  have hβ1 : β ≤ 1 / 10 ^ 8 := by
    have : β * 10 ^ 8 ≤ β * (10 ^ 8 * Δ) := by nlinarith
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hinv : 10 ^ 8 * Δ ≤ β⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hβ]
    rw [le_inv_comm₀ hβ (by positivity)] at *
    rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
    linarith
  refine ⟨?_, by nlinarith, ?_, by nlinarith, ?_, by nlinarith, by nlinarith, by nlinarith,
    by nlinarith⟩
  · have hpos : 0 < 91 / 100 * (10 ^ 6 * Δ) - β := by nlinarith
    have hlow : 909999 * Δ ≤ 91 / 100 * (10 ^ 6 * Δ) - β := by nlinarith
    have hsq : (909999 * Δ) ^ 2 ≤ (91 / 100 * (10 ^ 6 * Δ) - β) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlow 2
    have : Real.sqrt ((905 * 10 ^ 3 * Δ + Δ / 100) ^ 2 + (10 ^ 3 * Δ) ^ 2) <
        91 / 100 * (10 ^ 6 * Δ) - β := by
      rw [Real.sqrt_lt' hpos]
      nlinarith
    linarith
  · rw [lt_div_iff₀ hσ]
    nlinarith
  · rw [le_sub_iff_add_le, le_div_iff₀ (by nlinarith)]
    nlinarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem slimChart_properties_of_coordinate (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) {Δ σ β : ℝ} (hΔ : 1 ≤ Δ) (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 100)
    (hβΔ : β * (10 ^ 8 * Δ) ≤ 1) {Y : Type*} [MetricSpace Y] {p : M} {y₀ : Y}
    (α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β)
    (hD : ∀ y z : Y, dist y z ≤ 10 ^ 3 * Δ)
    {η : M → ℝ} {O : Set M} (hO : IsOpen O) (hLO : closedBall p (10 ^ 6 * Δ) ⊆ O)
    (hη : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η O) (hηl : LipschitzWith (Real.toNNReal (1 + σ)) η)
    (hval : ∀ x ∈ ball p (10 ^ 6 * Δ), |η x - (α.toFun x).fst| < Δ / 100)
    (h19 : ∀ x ∈ ball p (10 ^ 6 * Δ), ∀ x' ∈ ball p (10 ^ 6 * Δ / σ), 10 ^ 6 * Δ < dist x x' →
      ∀ w : TangentSpace I x, g.inner x w w = 1 →
      intrinsicGeodesic g hEnorm x w (dist x x') = x' →
      |mvfderiv (I := I) η x w - ((α.toFun x').fst - (α.toFun x).fst) / dist x x'| < σ) :
    (∀ x ∈ ball p (10 ^ 6 * Δ), |η x| ≤ 905 * 10 ^ 3 * Δ →
      dist x p < 91 / 100 * (10 ^ 6 * Δ)) ∧
    (∀ x ∈ ball p (91 / 100 * (10 ^ 6 * Δ)), ∃ w : TangentSpace I x, g.inner x w w = 1 ∧
      3 / 4 < mvfderiv (I := I) η x w) ∧
    Icc (-(905 * 10 ^ 3 * Δ)) (905 * 10 ^ 3 * Δ) ⊆ η '' ball p (10 ^ 6 * Δ) ∧
    (∃ hreg : ∀ x ∈ ball p (10 ^ 6 * Δ), |η x| < 905 * 10 ^ 3 * Δ →
        ∃ w : E, mfderiv I 𝓘(ℝ, ℝ) η x w ≠ 0,
      let f := realSlabMap (ball p (10 ^ 6 * Δ)) isOpen_ball η hηl.continuous.continuousOn
        (905 * 10 ^ 3 * Δ)
      IsProperMap f ∧
      ∀ R (hR : 0 < R) (hRr : R < 905 * 10 ^ 3 * Δ),
        let y₀ : DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallOpens (F := ℝ) (905 * 10 ^ 3 * Δ) :=
          ⟨0, DifferentialGeometry.Topology.FiberBundle.zero_mem_normedBallOpens (hR.trans hRr)⟩
        let _ := regularFiberChartedSpace f y₀
          (contMDiff_realSlabMap isOpen_ball (hη.mono (ball_subset_closedBall.trans hLO)) _)
          (fun x _ ↦ surjective_mfderiv_realSlabMap isOpen_ball
            (hη.mono (ball_subset_closedBall.trans hLO)) hreg x)
        let U : TopologicalSpace.Opens (realSlabOpens (ball p (10 ^ 6 * Δ)) isOpen_ball η
            hηl.continuous.continuousOn (905 * 10 ^ 3 * Δ)) :=
          ⟨f ⁻¹' DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallInner (F := ℝ) (905 * 10 ^ 3 * Δ) R,
            (DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallInner (F := ℝ) (905 * 10 ^ 3 * Δ) R).isOpen.preimage
              (continuous_realSlabMap isOpen_ball _ _)⟩
        ∃ (hy : y₀ ∈ DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallInner (F := ℝ) (905 * 10 ^ 3 * Δ) R) (Θ : Diffeomorph
            (𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ) → ℝ).prod 𝓘(ℝ, ℝ)) I
            ({x // f x = y₀} × DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallInner (F := ℝ) (905 * 10 ^ 3 * Δ) R) U ∞),
          (∀ q, f (Θ q).1 = q.2.1) ∧ (∀ x, (Θ (x, ⟨y₀, hy⟩)).1 = x.1)) ∧
    (∀ (ψ : ℝ → ℝ) (c : ℝ), ContDiff ℝ ∞ ψ → c ≤ 905 * 10 ^ 3 * Δ →
      (∀ s, c < |s| → ψ s = 0) →
      ContMDiff I 𝓘(ℝ, ℝ) ∞ ((ball p (10 ^ 6 * Δ)).indicator (ψ ∘ η)) ∧
        HasCompactSupport ((ball p (10 ^ 6 * Δ)).indicator (ψ ∘ η)) ∧
        tsupport ((ball p (10 ^ 6 * Δ)).indicator (ψ ∘ η)) ⊆
          {x | dist x p ≤ 91 / 100 * (10 ^ 6 * Δ) ∧ |η x| ≤ c}) := by
  have hβ := α.error_pos
  obtain ⟨hsq, hβR, hTR, hL3, hratio, hcL, hcβ, hca, hLβ⟩ :=
    slimChart_coordinate_constants hΔ hσ hσ1 hβ hβΔ
  set L : ℝ := 10 ^ 6 * Δ with hLdef
  set r : ℝ := 91 / 100 * L with hrdef
  set a' : ℝ := 905 * 10 ^ 3 * Δ with ha'def
  have hΔ0 : 0 < Δ := by linarith
  have hrL : r < L := by rw [hrdef, hLdef]; nlinarith
  have hηc : Continuous η := hηl.continuous
  have hD' : ∀ y : Y, dist y y₀ ≤ 10 ^ 3 * Δ := fun y => hD y y₀
  have hencl : ∀ x ∈ ball p L, |η x| ≤ a' → dist x p < r := by
    intro x hx hxa
    exact (dist_le_of_abs_coord_le α hD' hval hLβ hx hxa).trans_lt hsq
  have hder : ∀ x ∈ ball p r, ∃ w : TangentSpace I x, g.inner x w w = 1 ∧
      3 / 4 < mvfderiv (I := I) η x w := by
    intro x hx
    obtain ⟨w, hw, hlt⟩ := Geometry.exists_unit_lt_mvfderiv_of_rank_one g hEnorm α h19 hrL.le hL3 hTR hβR hx
    exact ⟨w, hw, hratio.trans_lt hlt⟩
  have hcpt : IsCompact (closedBall p r) := soul_isCompact_closedBall (I := I) g hEnorm p r
  have hηball : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η (ball p L) := hη.mono (ball_subset_closedBall.trans hLO)
  have hreg : ∀ x ∈ ball p L, |η x| < a' → ∃ w : E, mfderiv I 𝓘(ℝ, ℝ) η x w ≠ 0 := by
    intro x hx hxa
    obtain ⟨w, -, hlt⟩ := hder x (mem_ball.mpr (hencl x hx hxa.le))
    refine ⟨w, fun h0 => ?_⟩
    have : mvfderiv (I := I) η x w = 0 := by
      change (NormedSpace.fromTangentSpace (η x)).toContinuousLinearMap
        (mfderiv I 𝓘(ℝ, ℝ) η x w) = 0
      rw [h0, map_zero]
    linarith
  have hencl' : ∀ x ∈ ball p L, |η x| < a' → x ∈ closedBall p r :=
    fun x hx hxa => mem_closedBall.mpr (hencl x hx hxa.le).le
  have hKW : closedBall p r ⊆ ball p L := closedBall_subset_ball hrL
  obtain ⟨-, -, hprop, htriv⟩ :=
    exists_trivial_proper_slab_of_enclosure isOpen_ball hηball hreg hcpt hKW hencl'
  refine ⟨hencl, hder, ?_, ⟨hreg, hprop, htriv⟩, ?_⟩
  · have h := DifferentialGeometry.Geometry.Metric.Approximation.Icc_subset_image_ball_of_rankOne g hEnorm α hηc hval
      (c := 95 / 100 * L) (by positivity) hcL hcβ
    refine (Icc_subset_Icc ?_ ?_).trans h <;> linarith
  · intro ψ c hψ hca' hψc
    exact DifferentialGeometry.Analysis.contMDiff_indicator_comp_of_enclosure hO (ball_subset_closedBall.trans hLO) hη hηc hψ
      hψc hrL hcpt fun x hx hxc => (hencl x hx (hxc.trans hca')).le

end DifferentialGeometry.Geometry.Collapse

end

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Producer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

def SlimChart.ofCoordinate (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {Δ σ β : ℝ} (hΔ : 1 ≤ Δ) (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 100) (hβΔ : β * (10 ^ 8 * Δ) ≤ 1)
    {Y : Type*} [MetricSpace Y] {p : M} {y₀ : Y}
    (α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β)
    (hD : ∀ y z : Y, dist y z ≤ 10 ^ 3 * Δ)
    (η : M → ℝ) (O : Set M) (hO : IsOpen O) (hLO : closedBall p (10 ^ 6 * Δ) ⊆ O)
    (hη : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η O) (hηp : η p = 0)
    (hηl : LipschitzWith (Real.toNNReal (1 + σ)) η)
    (hval : ∀ x ∈ ball p (10 ^ 6 * Δ), |η x - (α.toFun x).fst| < Δ / 100)
    (h19 : ∀ x ∈ ball p (10 ^ 6 * Δ), ∀ x' ∈ ball p (10 ^ 6 * Δ / σ), 10 ^ 6 * Δ < dist x x' →
      ∀ w : TangentSpace I x, g.inner x w w = 1 →
      intrinsicGeodesic g hEnorm x w (dist x x') = x' →
      |mvfderiv (I := I) η x w - ((α.toFun x').fst - (α.toFun x).fst) / dist x x'| < σ) :
    SlimChart g hEnorm Δ σ α :=
  have hcl := slimChart_properties_of_coordinate g hEnorm hΔ hσ hσ1 hβΔ α hD hO hLO hη hηl hval h19
  have hψ := exists_slim_profile (by linarith : (0 : ℝ) < Δ)
  let ψ := Classical.choose hψ
  have hψs := Classical.choose_spec hψ
  have hcut := hcl.2.2.2.2 ψ (89 * 10 ^ 4 * Δ) hψs.1 (by nlinarith)
    (fun s hs => by
      by_contra hne
      exact (not_lt.mpr hs.le) (hψs.2.2.2 s hne))
  { coord := η
    domain := O
    isOpen_domain := hO
    closedBall_subset_domain := hLO
    contMDiffOn_coord := hη
    coord_center := hηp
    lipschitz := hηl
    value := hval
    test := h19
    enclosure := hcl.1
    derivative := hcl.2.1
    surjective := hcl.2.2.1
    regular := Classical.choose hcl.2.2.2.1
    isProperMap := (Classical.choose_spec hcl.2.2.2.1).1
    trivial := (Classical.choose_spec hcl.2.2.2.1).2
    cutoff := (ball p (10 ^ 6 * Δ)).indicator (ψ ∘ η)
    contMDiff_cutoff := hcut.1
    hasCompactSupport_cutoff := hcut.2.1
    cutoff_mem_Icc := fun x => by
      by_cases hx : x ∈ ball p (10 ^ 6 * Δ)
      · rw [Set.indicator_of_mem hx]
        exact hψs.2.1 (η x)
      · rw [Set.indicator_of_notMem hx]
        exact ⟨le_rfl, zero_le_one⟩
    cutoff_eq_one := fun x hx hxη => by
      rw [Set.indicator_of_mem hx]
      exact hψs.2.2.1 (η x) hxη
    cutoff_ne_zero := fun x hx => by
      by_cases hxL : x ∈ ball p (10 ^ 6 * Δ)
      · rw [Set.indicator_of_mem hxL] at hx
        exact ⟨hxL, hψs.2.2.2 (η x) hx⟩
      · exact absurd (Set.indicator_of_notMem hxL _) hx
    tsupport_cutoff := hcut.2.2 }

end Producer

universe uE uH u v

theorem exists_slimChart {Δ σ : ℝ} (hΔ : 1 ≤ Δ) (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 100) :
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ β : ℝ, 0 < β → β < β₀ →
      ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
        (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type u) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [SigmaCompactSpace M] [CompleteSpace M]
        [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
        [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
        (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
        (Y : Type v) [MetricSpace Y] (p : M) (y₀ : Y)
        (α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β),
        (∀ y z : Y, dist y z ≤ 10 ^ 3 * Δ) →
        (∀ y ∈ Metric.ball p β⁻¹, Comparison.SectionalBoundedBelowAt g y (-β ^ 2)) →
        Nonempty (SlimChart g hEnorm Δ σ α) := by
  have hΔ0 : 0 < Δ := by linarith
  obtain ⟨β₁, hβ₁, h19⟩ := Comparison.exists_rankOne_coordinate_value_tolerance
    (L := 10 ^ 6 * Δ) (T := 10 ^ 6 * Δ / σ) (e := Δ / 100) (σ := σ) (by positivity)
    (by rw [lt_div_iff₀ hσ]; nlinarith) (by positivity) hσ (by linarith)
  refine ⟨min β₁ (1 / (10 ^ 8 * Δ)), lt_min hβ₁ (by positivity), ?_⟩
  intro β hβ hβ₀ E _ _ _ _ H _ I _ M _ _ _ _ _ _ _ _ g hEnorm Y _ p y₀ α hD hsec
  have hβΔ : β * (10 ^ 8 * Δ) ≤ 1 := by
    have h := (hβ₀.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨η, O, hO, hLO, hη, hηp, hηl, hval, -, -, htest⟩ :=
    h19 β hβ (hβ₀.trans_le (min_le_left _ _)) E H I M g hEnorm Y p y₀ α hsec
  exact ⟨SlimChart.ofCoordinate g hEnorm hΔ hσ hσ1 hβΔ α hD η O hO hLO hη hηp hηl hval htest⟩

section Consumer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem SlimChart.isCompact_zeroLevel {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g}
    {Δ σ : ℝ} (hΔ : 0 < Δ) {Y : Type*} [MetricSpace Y] {p : M} {y₀ : Y} {β : ℝ}
    {α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β} (c : SlimChart g hEnorm Δ σ α) :
    IsCompact {x | x ∈ ball p (10 ^ 6 * Δ) ∧ c.coord x = 0} ∧
      {x | x ∈ ball p (10 ^ 6 * Δ) ∧ c.coord x = 0}.Nonempty ∧
      (∀ x ∈ ball p (10 ^ 6 * Δ), c.coord x = 0 → dist x p < 91 / 100 * (10 ^ 6 * Δ)) ∧
      ∀ x ∈ ball p (10 ^ 6 * Δ), c.coord x = 0 → c.cutoff x = 1 := by
  have ha : (0 : ℝ) < 905 * 10 ^ 3 * Δ := by positivity
  set f := realSlabMap (ball p (10 ^ 6 * Δ)) isOpen_ball c.coord
    c.lipschitz.continuous.continuousOn (905 * 10 ^ 3 * Δ)
  have h0 : IsCompact (f ⁻¹' {⟨0, DifferentialGeometry.Topology.FiberBundle.zero_mem_normedBallOpens ha⟩}) :=
    c.isProperMap.isCompact_preimage isCompact_singleton
  have heq : Subtype.val '' (f ⁻¹' {⟨0, DifferentialGeometry.Topology.FiberBundle.zero_mem_normedBallOpens ha⟩}) =
      {x | x ∈ ball p (10 ^ 6 * Δ) ∧ c.coord x = 0} := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(mem_realSlabOpens_iff.mp u.2).1, congrArg Subtype.val hu⟩
    · rintro ⟨hx, hx0⟩
      have hxS : x ∈ realSlabOpens (ball p (10 ^ 6 * Δ)) isOpen_ball c.coord
          c.lipschitz.continuous.continuousOn (905 * 10 ^ 3 * Δ) :=
        mem_realSlabOpens_iff.mpr ⟨hx, by rw [hx0, abs_zero]; exact ha⟩
      exact ⟨⟨x, hxS⟩, Subtype.ext hx0, rfl⟩
  refine ⟨heq ▸ h0.image continuous_subtype_val, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, hx0⟩ := c.surjective ⟨by linarith, ha.le⟩
    exact ⟨x, hx, hx0⟩
  · intro x hx hx0
    exact c.enclosure x hx (by rw [hx0, abs_zero]; exact ha.le)
  · intro x hx hx0
    exact c.cutoff_eq_one x hx (by rw [hx0, abs_zero]; positivity)

end Consumer

end DifferentialGeometry.Geometry.Collapse

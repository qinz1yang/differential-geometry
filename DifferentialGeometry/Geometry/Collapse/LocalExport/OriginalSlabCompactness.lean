module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.CircleChart
public import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimChart

open DifferentialGeometry.Topology.FiberBundle

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

section Circle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace CircleChart

theorem isCompact_closedSlab (c : CircleChart I M) {a : ℝ} (ha : a < 100) :
    IsCompact {x | x ∈ ball c.center 200 ∧ ‖c.coord x‖ ≤ a} := by
  set f := diskPreimageMap (ball c.center 200) isOpen_ball c.coord
    c.contMDiffOn_coord.continuousOn 100
  have hK : IsCompact {z : BallTrivialization.normedBallOpens (F := ℝ²) 100 | ‖(z : ℝ²)‖ ≤ a} := by
    rw [Subtype.isCompact_iff]
    have himg : Subtype.val '' {z : BallTrivialization.normedBallOpens (F := ℝ²) 100 | ‖(z : ℝ²)‖ ≤ a} = closedBall 0 a := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [mem_closedBall, dist_zero_right]
        exact hz
      · intro hw
        rw [mem_closedBall, dist_zero_right] at hw
        exact ⟨⟨w, mem_normedBallOpens_iff.mpr (hw.trans_lt ha)⟩, hw, rfl⟩
    rw [himg]
    exact isCompact_closedBall 0 a
  have heq : Subtype.val '' (f ⁻¹' {z : BallTrivialization.normedBallOpens (F := ℝ²) 100 | ‖(z : ℝ²)‖ ≤ a}) =
      {x | x ∈ ball c.center 200 ∧ ‖c.coord x‖ ≤ a} := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.2.1, hu⟩
    · rintro ⟨hx, hxa⟩
      have hxD : x ∈ diskPreimageOpens (ball c.center 200) isOpen_ball c.coord
          c.contMDiffOn_coord.continuousOn 100 := by
        refine ⟨hx, ?_⟩
        rw [mem_preimage, mem_ball, dist_zero_right]
        exact hxa.trans_lt ha
      exact ⟨⟨x, hxD⟩, hxa, rfl⟩
  rw [← heq]
  exact (c.isProperMap.isCompact_preimage hK).image continuous_subtype_val

theorem closedSlab_subset_ball (c : CircleChart I M) {a : ℝ} (ha : a < 100) :
    {x | x ∈ ball c.center 200 ∧ ‖c.coord x‖ ≤ a} ⊆ ball c.center 102 :=
  fun x hx => c.enclosure x hx.1 (hx.2.trans_lt ha)

theorem coord_image_closedSlab (c : CircleChart I M) {a : ℝ} (ha : a < 100) :
    c.coord '' {x | x ∈ ball c.center 200 ∧ ‖c.coord x‖ ≤ a} = closedBall 0 a := by
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    exact hx.2
  · intro hw
    rw [mem_closedBall, dist_zero_right] at hw
    obtain ⟨u, hu⟩ := c.surjective ⟨w, mem_normedBallOpens_iff.mpr (hw.trans_lt ha)⟩
    have hu' : c.coord u.1 = w := congrArg Subtype.val hu
    exact ⟨u.1, ⟨u.2.1, by rw [hu']; exact hw⟩, hu'⟩

theorem slab_buffer (c : CircleChart I M) :
    IsCompact {x | x ∈ ball c.center 200 ∧ ‖c.coord x‖ ≤ 401 / 100} ∧
      {x | x ∈ ball c.center 200 ∧ ‖c.coord x‖ ≤ 401 / 100} ⊆ ball c.center 102 ∧
      IsOpen {x | x ∈ ball c.center 200 ∧ ‖c.coord x‖ < 5} ∧
      ∃ δ, 0 < δ ∧ cthickening δ {x | x ∈ ball c.center 200 ∧ ‖c.coord x‖ ≤ 401 / 100} ⊆
        {x | x ∈ ball c.center 200 ∧ ‖c.coord x‖ < 5} := by
  have hQ := c.isCompact_closedSlab (a := 401 / 100) (by norm_num)
  have hY : IsOpen {x | x ∈ ball c.center 200 ∧ ‖c.coord x‖ < 5} :=
    (c.contMDiffOn_coord.continuousOn.norm).isOpen_inter_preimage isOpen_ball isOpen_Iio
  refine ⟨hQ, c.closedSlab_subset_ball (by norm_num), hY, ?_⟩
  exact hQ.exists_cthickening_subset_open hY fun x hx => ⟨hx.1, by linarith [hx.2]⟩

end CircleChart

end Circle

section Slim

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
  {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {Δ σ : ℝ}
  {Y : Type*} [MetricSpace Y] {p : M} {y₀ : Y} {β : ℝ}
  {α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β}

namespace SlimChart

theorem isCompact_closedSlab (c : SlimChart g hEnorm Δ σ α) {a : ℝ}
    (ha : a < 905 * 10 ^ 3 * Δ) :
    IsCompact {x | x ∈ ball p (10 ^ 6 * Δ) ∧ |c.coord x| ≤ a} := by
  set f := realSlabMap (ball p (10 ^ 6 * Δ)) isOpen_ball c.coord
    c.lipschitz.continuous.continuousOn (905 * 10 ^ 3 * Δ)
  have hK : IsCompact {z : BallTrivialization.normedBallOpens (F := ℝ) (905 * 10 ^ 3 * Δ) | |(z : ℝ)| ≤ a} := by
    rw [Subtype.isCompact_iff]
    have himg : Subtype.val ''
        {z : BallTrivialization.normedBallOpens (F := ℝ) (905 * 10 ^ 3 * Δ) | |(z : ℝ)| ≤ a} =
        Icc (-a) a := by
      ext t
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact abs_le.mp hz
      · intro ht
        have ht' : |t| ≤ a := abs_le.mpr ht
        exact ⟨⟨t, mem_normedBallOpens_iff.mpr (by rw [Real.norm_eq_abs]; exact ht'.trans_lt ha)⟩,
          ht', rfl⟩
    rw [himg]
    exact isCompact_Icc
  have heq : Subtype.val ''
      (f ⁻¹' {z : BallTrivialization.normedBallOpens (F := ℝ) (905 * 10 ^ 3 * Δ) | |(z : ℝ)| ≤ a}) =
      {x | x ∈ ball p (10 ^ 6 * Δ) ∧ |c.coord x| ≤ a} := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(mem_realSlabOpens_iff.mp u.2).1, hu⟩
    · rintro ⟨hx, hxa⟩
      have hxS : x ∈ realSlabOpens (ball p (10 ^ 6 * Δ)) isOpen_ball c.coord
          c.lipschitz.continuous.continuousOn (905 * 10 ^ 3 * Δ) :=
        mem_realSlabOpens_iff.mpr ⟨hx, hxa.trans_lt ha⟩
      exact ⟨⟨x, hxS⟩, hxa, rfl⟩
  rw [← heq]
  exact (c.isProperMap.isCompact_preimage hK).image continuous_subtype_val

theorem closedSlab_subset_ball (c : SlimChart g hEnorm Δ σ α) {a : ℝ}
    (ha : a ≤ 905 * 10 ^ 3 * Δ) :
    {x | x ∈ ball p (10 ^ 6 * Δ) ∧ |c.coord x| ≤ a} ⊆ ball p (91 / 100 * (10 ^ 6 * Δ)) :=
  fun x hx => c.enclosure x hx.1 (hx.2.trans ha)

theorem coord_image_closedSlab (c : SlimChart g hEnorm Δ σ α) {a : ℝ}
    (ha : a ≤ 905 * 10 ^ 3 * Δ) :
    c.coord '' {x | x ∈ ball p (10 ^ 6 * Δ) ∧ |c.coord x| ≤ a} = Icc (-a) a := by
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact abs_le.mp hx.2
  · intro ht
    obtain ⟨x, hx, hxt⟩ := c.surjective ⟨by linarith [ht.1], ht.2.trans ha⟩
    exact ⟨x, ⟨hx, by rw [hxt]; exact abs_le.mpr ht⟩, hxt⟩

theorem slab_buffer (c : SlimChart g hEnorm Δ σ α) (hΔ : 0 < Δ) :
    IsCompact {x | x ∈ ball p (10 ^ 6 * Δ) ∧ |c.coord x| ≤ 401 / 100 * (10 ^ 5 * Δ)} ∧
      {x | x ∈ ball p (10 ^ 6 * Δ) ∧ |c.coord x| ≤ 401 / 100 * (10 ^ 5 * Δ)} ⊆
        ball p (91 / 100 * (10 ^ 6 * Δ)) ∧
      IsOpen {x | x ∈ ball p (10 ^ 6 * Δ) ∧ |c.coord x| < 5 * (10 ^ 5 * Δ)} ∧
      ∃ δ, 0 < δ ∧
        cthickening δ {x | x ∈ ball p (10 ^ 6 * Δ) ∧ |c.coord x| ≤ 401 / 100 * (10 ^ 5 * Δ)} ⊆
          {x | x ∈ ball p (10 ^ 6 * Δ) ∧ |c.coord x| < 5 * (10 ^ 5 * Δ)} := by
  have hQ := c.isCompact_closedSlab (a := 401 / 100 * (10 ^ 5 * Δ)) (by nlinarith)
  have hY : IsOpen {x | x ∈ ball p (10 ^ 6 * Δ) ∧ |c.coord x| < 5 * (10 ^ 5 * Δ)} :=
    (c.lipschitz.continuous.abs.continuousOn).isOpen_inter_preimage isOpen_ball isOpen_Iio
  refine ⟨hQ, c.closedSlab_subset_ball (by nlinarith), hY, ?_⟩
  exact hQ.exists_cthickening_subset_open hY fun x hx => ⟨hx.1, by nlinarith [hx.2]⟩

end SlimChart

end Slim

end DifferentialGeometry.Geometry.Collapse

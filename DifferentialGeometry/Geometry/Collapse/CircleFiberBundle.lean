module

public import DifferentialGeometry.Geometry.Collapse.CircleFiberLocalModel
public import DifferentialGeometry.Topology.Manifold.Cutoff
public import DifferentialGeometry.Geometry.Metric.Approximation.Enclosure

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle
open scoped ContDiff Manifold Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.MetricGeometry

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem circleFiberBundle_enclosures {M Y : Type*} [MetricSpace M] [MetricSpace Y] {q : M} {a : Y}
    {β : ℝ} (F : KleinerLottApprox q (WithLp.toLp 2 ((0 : ℝ²), a)) β) (hβ : β ≤ 1 / 200)
    (hres : ∀ x ∈ ball q 200, dist (F.toFun x).snd a < 1) {η : M → ℝ²}
    (hclose : ∀ x ∈ ball q 200, ‖η x - (F.toFun x).fst‖ < 1 / 10) :
    (∀ x ∈ ball q 200, ‖η x‖ < 100 → x ∈ ball q 102) ∧
      (∀ x ∈ ball q 200, η x = 0 → x ∈ ball q 2) := by
  have hβpos := F.error_pos
  have hR : (200 : ℝ) ≤ β⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hβpos]
    linarith
  have h := DifferentialGeometry.MetricGeometry.dist_lt_of_kleinerLottApprox_enclosure
    (R := 200) (S := 1) (e := 1 / 10) F hβ hR hres hclose
  refine ⟨fun x hx h100 => ?_, fun x hx h0 => ?_⟩
  · exact mem_ball.mpr (by linarith [h.1 x hx 100 h100, hβpos, hβ])
  · exact mem_ball.mpr (by linarith [h.2 x hx h0, hβpos, hβ])

section Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem fiberBundle_of_rank_two_coordinates (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) {Y : Type*} [MetricSpace Y] {q : M} {a : Y} {β : ℝ}
    (F : KleinerLottApprox q (WithLp.toLp 2 ((0 : ℝ²), a)) β) (hβ : β ≤ 1 / 200)
    (hres : ∀ x ∈ ball q 200, dist (F.toFun x).snd a < 1) {η : M → ℝ²}
    (hη : ContMDiffOn I 𝓘(ℝ, ℝ²) ∞ η (ball q 200))
    (hrank : ∀ x ∈ ball q 200, Surjective (mfderiv I 𝓘(ℝ, ℝ²) η x))
    (hlip : LipschitzOnWith 2 η (ball q 200)) (hq : η q = 0)
    (hclose : ∀ x ∈ ball q 200, ‖η x - (F.toFun x).fst‖ < 1 / 10) :
    (∀ x ∈ ball q 200, ‖η x‖ < 100 → x ∈ ball q 102) ∧
      (∀ x ∈ ball q 200, η x = 0 → x ∈ ball q 2) ∧
      (let f := diskPreimageMap (ball q 200) isOpen_ball η hη.continuousOn 100
      ContMDiff I 𝓘(ℝ, ℝ²) ∞ f ∧ (∀ x, Surjective (mfderiv I 𝓘(ℝ, ℝ²) f x)) ∧ IsProperMap f ∧
        Surjective f ∧ (∀ z, IsCompact (f ⁻¹' {z}) ∧ IsConnected (f ⁻¹' {z})) ∧
        ∀ R (hR : 0 < R) (hRr : R < 100),
          let y₀ : normedBallOpens (F := ℝ²) 100 := ⟨0, zero_mem_normedBallOpens (hR.trans hRr)⟩
          let _ := regularFiberChartedSpace f y₀ (contMDiff_diskPreimageMap isOpen_ball hη 100)
            (fun x _ ↦ surjective_mfderiv_diskPreimageMap isOpen_ball hη hrank 100 x)
          let U : TopologicalSpace.Opens
              (diskPreimageOpens (ball q 200) isOpen_ball η hη.continuousOn 100) :=
            ⟨f ⁻¹' normedBallInner (F := ℝ²) 100 R,
              (normedBallInner (F := ℝ²) 100 R).isOpen.preimage (continuous_diskPreimageMap isOpen_ball _ 100)⟩
          ∃ (hy : y₀ ∈ normedBallInner (F := ℝ²) 100 R) (Θ : Diffeomorph
              (𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ²) → ℝ).prod 𝓘(ℝ, ℝ²)) I
              ({x // f x = y₀} × normedBallInner (F := ℝ²) 100 R) U ∞),
            (∀ q, f (Θ q).1 = q.2.1) ∧ (∀ x, (Θ (x, ⟨y₀, hy⟩)).1 = x.1)) ∧
      ∃ ζ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ζ ∧ HasCompactSupport ζ ∧ (∀ x, ζ x ∈ Icc 0 1) ∧
        (∀ x ∈ ball q 200, ‖η x‖ ≤ 8 → ζ x = 1) ∧
        (∀ x, ζ x ≠ 0 → x ∈ ball q 200 ∧ ‖η x‖ < 9) := by
  obtain ⟨h102, h2⟩ := circleFiberBundle_enclosures F hβ hres hclose
  exact ⟨h102, h2, circleFiber_local_model g hEnorm hη hrank hlip hq h102 h2,
    exists_contMDiff_cutoff_of_enclosure isOpen_ball hη (soul_isCompact_closedBall g hEnorm q 102)
      (closedBall_subset_ball (by norm_num))
      (fun x hx hx100 => ball_subset_closedBall (h102 x hx hx100)) (by norm_num) (by norm_num)
      (by norm_num : (9 : ℝ) ≤ 100)⟩

end Riemannian

end DifferentialGeometry.Geometry.Collapse

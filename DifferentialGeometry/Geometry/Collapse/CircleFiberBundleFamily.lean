module

public import DifferentialGeometry.Geometry.Comparison.CurvatureRescaling
public import DifferentialGeometry.Geometry.Collapse.SimultaneousAnnularProduction
public import DifferentialGeometry.Geometry.Collapse.SimultaneousCircleProduction
public import DifferentialGeometry.Geometry.Collapse.SimultaneousProductionApplications

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
open DifferentialGeometry.Geometry.Comparison.Volume.Model

namespace DifferentialGeometry.Geometry.Collapse

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

universe uE uH u v w

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem exists_circleFiberBundle_at_scale :
    ∃ a₂ : ℝ, 0 < a₂ ∧ ∀ (γ : ℝ), 0 < γ → γ < 1 / 10 →
      ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ ≤ a₂ ∧
      ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
        (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type u) [m : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [SigmaCompactSpace M] [hM : CompleteSpace M]
        (g : SmoothRiemannianMetric I M)
        (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (Y : Type w) [MetricSpace Y] (q : M) (a : Y) (r : ℝ) (hr : 0 < r),
      ∀ (C : Type v) [MetricSpace C] [CompleteSpace C] (c : C),
      (∀ x y : C, ∀ e : ℝ, 0 < e →
        ∃ ξ : unitInterval → C, Continuous ξ ∧ ξ 0 = x ∧ ξ 1 = y ∧
          eVariationOn ξ univ < ENNReal.ofReal (dist x y + e)) →
      dimH (univ : Set C) ≤ 2 → fourPointComparison 0 (univ : Set C) →
      ∀ {σ β : ℝ}, σ ≤ a₂ → β ≤ β₀ →
      @KleinerLottApprox M C (m.rescale r⁻¹ (inv_pos.mpr hr)) _ q c σ →
      ∀ F : @KleinerLottApprox M _ (m.rescale r⁻¹ (inv_pos.mpr hr)) _ q
        (WithLp.toLp 2 ((0 : ℝ²), a)) β,
      (∀ y ∈ ball q (β⁻¹ * r), SectionalBoundedBelowAt g y (-(β ^ 2 * r⁻¹ ^ 2))) →
      letI := m.rescale r⁻¹ (inv_pos.mpr hr)
      letI := (m.rescale_completeSpace_iff r⁻¹ (inv_pos.mpr hr)).mpr hM
      letI := radialScaledBundle g r⁻¹ (inv_pos.mpr hr)
      letI  : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) := Bundle.instIsContinuousRiemannianBundle ((scaleMetric (r⁻¹ ^ 2) (pow_pos (inv_pos.mpr hr) 2) g).toContinuousRiemannianMetric)
      letI := radialScaledManifold (m := m) g hmetric r⁻¹ (inv_pos.mpr hr)
      ∃ η : M → ℝ², ∃ hη : ContMDiffOn I 𝓘(ℝ, ℝ²) ∞ η (ball q 200),
      ∃ hrank : ∀ x ∈ ball q 200, Surjective (mfderiv I 𝓘(ℝ, ℝ²) η x),
        η q = 0 ∧ LipschitzOnWith 2 η (ball q 200) ∧
        (∀ x ∈ ball q 200, ‖η x - (F.toFun x).fst‖ < γ) ∧
        (∀ x ∈ ball q 200, ‖η x‖ < 100 → x ∈ ball q 102) ∧
        (∀ x ∈ ball q 200, η x = 0 → x ∈ ball q 2) ∧
        (∀ x ∈ ball q 2, ‖η x‖ ≤ 8) ∧
        (let f := diskPreimageMap (ball q 200) isOpen_ball η hη.continuousOn 100
        ContMDiff I 𝓘(ℝ, ℝ²) ∞ f ∧
          (∀ x, Surjective (mfderiv I 𝓘(ℝ, ℝ²) f x)) ∧ IsProperMap f ∧ Surjective f ∧
          (∀ z, IsCompact (f ⁻¹' {z}) ∧ IsConnected (f ⁻¹' {z})) ∧
          ∀ R (hR : 0 < R) (hRr : R < 100),
            let y₀ : DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallOpens (F := ℝ²) 100 := ⟨0, DifferentialGeometry.Topology.FiberBundle.zero_mem_normedBallOpens (hR.trans hRr)⟩
            letI := regularFiberChartedSpace f y₀ (contMDiff_diskPreimageMap isOpen_ball hη 100)
              (fun x _ => surjective_mfderiv_diskPreimageMap isOpen_ball hη hrank 100 x)
            let U : TopologicalSpace.Opens
                (diskPreimageOpens (ball q 200) isOpen_ball η hη.continuousOn 100) :=
              ⟨f ⁻¹' DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallInner (F := ℝ²) 100 R,
                (DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallInner (F := ℝ²) 100 R).isOpen.preimage
                  (continuous_diskPreimageMap isOpen_ball hη.continuousOn 100)⟩
            ∃ (hy : y₀ ∈ DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallInner (F := ℝ²) 100 R) (Θ : Diffeomorph
                (𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ²) → ℝ).prod 𝓘(ℝ, ℝ²)) I
                ({x // f x = y₀} × DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallInner (F := ℝ²) 100 R) U ∞),
              (∀ z, f (Θ z).1 = z.2.1) ∧ (∀ x, (Θ (x, ⟨y₀, hy⟩)).1 = x.1)) ∧
        (Module.finrank ℝ E = 3 → ∀ z : DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallOpens (F := ℝ²) 100,
          let f := diskPreimageMap (ball q 200) isOpen_ball η hη.continuousOn 100
          letI := regularFiberChartedSpace f z (contMDiff_diskPreimageMap isOpen_ball hη 100)
            (fun x _ => surjective_mfderiv_diskPreimageMap isOpen_ball hη hrank 100 x)
          Nonempty (Circle ≃ₘ⟮𝓡 1,
            𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ²) → ℝ)⟯ {x // f x = z})) ∧
        ∃ ζ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ζ ∧ HasCompactSupport ζ ∧
          (∀ x, ζ x ∈ Icc 0 1) ∧ (∀ x ∈ ball q 200, ‖η x‖ ≤ 8 → ζ x = 1) ∧
          ∀ x, ζ x ≠ 0 → x ∈ ball q 200 ∧ ‖η x‖ < 9 := by
  obtain ⟨a₂, ha₂, hX⟩ := exists_uniform_simultaneous_circle_parameters.{uE, uH, u, v, w}
  refine ⟨a₂, ha₂, fun γ hγ hγone => ?_⟩
  obtain ⟨β₀, hβ₀, hβ₀a, hprod⟩ := hX γ hγ hγone
  refine ⟨min β₀ (1 / 4), lt_min hβ₀ (by norm_num), (min_le_left _ _).trans hβ₀a, ?_⟩
  intro E _ _ _ _ H _ I _ M m _ _ _ hM g hmetric Y _ q a r hr C _ _ c hlen hdim hcomp σ β hσ hβ
    f F hsec
  have hrinv : 0 < r⁻¹ := inv_pos.mpr hr
  have hβq : β ≤ 1 / 4 := hβ.trans (min_le_right _ _)
  have hsec' : ∀ y ∈ @ball M (m.rescale r⁻¹ hrinv).toPseudoMetricSpace q β⁻¹,
      SectionalBoundedBelowAt (scaleMetric (r⁻¹ ^ 2) (pow_pos hrinv 2) g) y (-β ^ 2) := by
    intro y hy
    have hy' : r⁻¹ * dist y q < β⁻¹ := hy
    have hyr : y ∈ ball q (β⁻¹ * r) := by
      rw [mem_ball]
      simpa only [mul_comm] using (inv_mul_lt_iff₀ hr).mp hy'
    rw [SectionalBoundedBelowAt.scaleMetric_iff]
    simpa only [neg_mul] using hsec y hyr
  let mr : MetricSpace M := m.rescale r⁻¹ hrinv
  let : CompleteSpace M := (m.rescale_completeSpace_iff r⁻¹ hrinv).mpr hM
  let := radialScaledBundle g r⁻¹ hrinv
  let  : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) := Bundle.instIsContinuousRiemannianBundle ((scaleMetric (r⁻¹ ^ 2) (pow_pos hrinv 2) g).toContinuousRiemannianMetric)
  let := radialScaledManifold (m := m) g hmetric r⁻¹ hrinv
  have hβpos : 0 < β := F.error_pos
  have hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (scaleMetric (r⁻¹ ^ 2) (pow_pos hrinv 2) g) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.isMetricNorm_of_riemannianBundle _
  obtain ⟨η, hη, hrank, hq, hlip, hclose, h102, h2, hbundle, hcircle, ζ, hζ, hsupp, hζ01, hζ1,
      hζnz⟩ :=
    hprod E H I M (scaleMetric (r⁻¹ ^ 2) (pow_pos hrinv 2) g) hEnorm Y q a C c hlen hdim hcomp
      hσ ((hβ.trans (min_le_left _ _))) f F hsec'
  refine ⟨η, hη, hrank, hq, hlip, hclose, h102, h2, ?_, hbundle, hcircle, ζ, hζ, hsupp, hζ01,
    hζ1, hζnz⟩
  intro x hx
  have hx2 : dist x q < 2 := hx
  have hxβ : x ∈ ball q β⁻¹ := by
    rw [mem_ball]
    have hfour : (4 : ℝ) ≤ β⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hβpos]
      simpa only [one_div] using hβq
    exact hx2.trans_le ((by norm_num : (2 : ℝ) ≤ 4).trans hfour)
  have hdist := F.distortion x hxβ q (mem_ball_self (inv_pos.mpr hβpos))
  rw [F.basepoint] at hdist
  have hfst : ‖(F.toFun x).fst‖ ≤ dist (F.toFun x) (WithLp.toLp 2 ((0 : ℝ²), a)) := by
    have h := WithLp.dist_fst_le (F.toFun x) (WithLp.toLp 2 ((0 : ℝ²), a))
    simpa [dist_zero_right] using h
  have hxq : x ∈ ball q 200 := mem_ball.mpr (hx2.trans (by norm_num : (2 : ℝ) < 200))
  have hc := hclose x hxq
  have habs := (abs_le.mp hdist).2
  have htri : ‖η x‖ ≤ ‖(F.toFun x).fst‖ + ‖η x - (F.toFun x).fst‖ :=
    norm_le_insert' (η x) (F.toFun x).fst
  have hFd : dist (F.toFun x) (WithLp.toLp 2 ((0 : ℝ²), a)) ≤ dist x q + β := by
    simpa only [add_comm] using (sub_le_iff_le_add.mp habs)
  calc
    ‖η x‖ ≤ ‖(F.toFun x).fst‖ + ‖η x - (F.toFun x).fst‖ := htri
    _ ≤ (dist x q + β) + γ := add_le_add (hfst.trans hFd) hc.le
    _ ≤ (2 + 1 / 4) + 1 / 10 := add_le_add (add_le_add hx2.le hβq) hγone.le
    _ ≤ 8 := by norm_num

theorem exists_circleFiberBundle_family :
    ∃ a₂ : ℝ, 0 < a₂ ∧ ∀ (γ : ℝ), 0 < γ → γ < 1 / 10 →
      ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ ≤ a₂ ∧
      ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 3 →
      ∀ (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type u) [m : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
        [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
        [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
        [ConnectedSpace M] [CompactSpace M]
        (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
        (ρ : M → ℝ) {Λ : NNReal}, LipschitzWith Λ ρ → ∀ (hρpos : ∀ p, 0 < ρ p),
        (Λ : ℝ) * 2000000 ≤ 1 / 100 →
      ∀ (S : Set M) (Y : S → Type w) [∀ p, MetricSpace (Y p)] (a : ∀ p, Y p)
        (C : S → Type v) [∀ p, MetricSpace (C p)] [∀ p, CompleteSpace (C p)] (c : ∀ p, C p)
        (σ β : S → ℝ),
      (∀ p : S, @KleinerLottApprox M (C p)
          (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _ p (c p) (σ p)) →
      ∀ (F : ∀ p : S, @KleinerLottApprox M _ (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _ p
          (WithLp.toLp 2 ((0 : ℝ²), a p)) (β p)),
      (∀ p : S,
        (∀ x y : C p, ∀ e : ℝ, 0 < e →
          ∃ ξ : unitInterval → C p, Continuous ξ ∧ ξ 0 = x ∧ ξ 1 = y ∧
            eVariationOn ξ univ < ENNReal.ofReal (dist x y + e)) ∧
        dimH (univ : Set (C p)) ≤ 2 ∧ fourPointComparison 0 (univ : Set (C p)) ∧
        σ p ≤ a₂ ∧ β p ≤ β₀ ∧
        (∀ y ∈ ball (p : M) ((β p)⁻¹ * ρ p),
          SectionalBoundedBelowAt g y (-(β p ^ 2 * (ρ p)⁻¹ ^ 2))) ∧
        ∀ y ∈ ball (p : M) ((3 * 2000000 + 2 / 3) * ρ p),
          SectionalBoundedBelowAt g y (-((2000000 * ρ p) ^ 2)⁻¹)) →
      ∃ J : Set M, ∃ hJS : J ⊆ S, J.Finite ∧ J.PairwiseDisjoint (fun p => ball p (ρ p / 3)) ∧
        S ⊆ ⋃ i ∈ J, ball i (2 * ρ i) ∧
        (∀ x : M, ((J ∩ {i | x ∈ ball i (2000000 * ρ i)}).ncard : ℝ) ≤
          modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (3 * 2000000 + 2 / 3) /
            modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (1 / 3)) ∧
        ∀ i (hi : i ∈ J),
        let hmet := simultaneousMetricAlignment g hEnorm
        let hMc : CompleteSpace M := complete_of_compact
        letI := m.rescale (ρ i)⁻¹ (inv_pos.mpr (hρpos i))
        letI := (m.rescale_completeSpace_iff (ρ i)⁻¹ (inv_pos.mpr (hρpos i))).mpr hMc
        letI := radialScaledBundle g (ρ i)⁻¹ (inv_pos.mpr (hρpos i))
        letI  : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) := Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ i)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos i)) 2) g).toContinuousRiemannianMetric)
        letI := radialScaledManifold (m := m) g hmet (ρ i)⁻¹ (inv_pos.mpr (hρpos i))
        ∃ η : M → ℝ², ∃ hη : ContMDiffOn I 𝓘(ℝ, ℝ²) ∞ η (ball i 200),
        ∃ hrank : ∀ x ∈ ball i 200, Surjective (mfderiv I 𝓘(ℝ, ℝ²) η x),
          η i = 0 ∧ LipschitzOnWith 2 η (ball i 200) ∧
          (∀ x ∈ ball i 200, ‖η x - ((F ⟨i, hJS hi⟩).toFun x).fst‖ < γ) ∧
          (∀ x ∈ ball i 200, ‖η x‖ < 100 → x ∈ ball i 102) ∧
          (∀ x ∈ ball i 200, η x = 0 → x ∈ ball i 2) ∧
          (∀ x ∈ ball i 2, ‖η x‖ ≤ 8) ∧
          (let f := diskPreimageMap (ball i 200) isOpen_ball η hη.continuousOn 100
          ContMDiff I 𝓘(ℝ, ℝ²) ∞ f ∧
            (∀ x, Surjective (mfderiv I 𝓘(ℝ, ℝ²) f x)) ∧ IsProperMap f ∧ Surjective f ∧
            (∀ z, IsCompact (f ⁻¹' {z}) ∧ IsConnected (f ⁻¹' {z})) ∧
            ∀ R (hR : 0 < R) (hRr : R < 100),
              let y₀ : DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallOpens (F := ℝ²) 100 := ⟨0, DifferentialGeometry.Topology.FiberBundle.zero_mem_normedBallOpens (hR.trans hRr)⟩
              letI := regularFiberChartedSpace f y₀ (contMDiff_diskPreimageMap isOpen_ball hη 100)
                (fun x _ => surjective_mfderiv_diskPreimageMap isOpen_ball hη hrank 100 x)
              let U : TopologicalSpace.Opens
                  (diskPreimageOpens (ball i 200) isOpen_ball η hη.continuousOn 100) :=
                ⟨f ⁻¹' DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallInner (F := ℝ²) 100 R,
                  (DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallInner (F := ℝ²) 100 R).isOpen.preimage
                    (continuous_diskPreimageMap isOpen_ball hη.continuousOn 100)⟩
              ∃ (hy : y₀ ∈ DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallInner (F := ℝ²) 100 R) (Θ : Diffeomorph
                  (𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ²) → ℝ).prod 𝓘(ℝ, ℝ²)) I
                  ({x // f x = y₀} × DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallInner (F := ℝ²) 100 R) U ∞),
                (∀ z, f (Θ z).1 = z.2.1) ∧ (∀ x, (Θ (x, ⟨y₀, hy⟩)).1 = x.1)) ∧
          (Module.finrank ℝ E = 3 → ∀ z : DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallOpens (F := ℝ²) 100,
            let f := diskPreimageMap (ball i 200) isOpen_ball η hη.continuousOn 100
            letI := regularFiberChartedSpace f z (contMDiff_diskPreimageMap isOpen_ball hη 100)
              (fun x _ => surjective_mfderiv_diskPreimageMap isOpen_ball hη hrank 100 x)
            Nonempty (Circle ≃ₘ⟮𝓡 1,
              𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ²) → ℝ)⟯ {x // f x = z})) ∧
          ∃ ζ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ζ ∧ HasCompactSupport ζ ∧
            (∀ x, ζ x ∈ Icc 0 1) ∧ (∀ x ∈ ball i 200, ‖η x‖ ≤ 8 → ζ x = 1) ∧
            ∀ x, ζ x ≠ 0 → x ∈ ball i 200 ∧ ‖η x‖ < 9 := by
  obtain ⟨a₂, ha₂, hCF1⟩ := exists_circleFiberBundle_at_scale.{uE, uH, u, v, w}
  refine ⟨a₂, ha₂, fun γ hγ hγone => ?_⟩
  obtain ⟨β₀, hβ₀, hβ₀a, hpack⟩ := hCF1 γ hγ hγone
  refine ⟨β₀, hβ₀, hβ₀a, ?_⟩
  intro E _ _ _ _ hdim H _ I _ M m _ _ _ _ _ _ _ _ _ g hEnorm ρ Λ hρ hρpos hΛ S Y _ a C _ _ c
    σ β f F hdata
  obtain ⟨J, hJS, hfin, hdisj, hcov, hmult⟩ :=
    exists_simultaneous_support_cover g hEnorm hdim S hρ hρpos hΛ
      (fun p hp => (hdata ⟨p, hp⟩).2.2.2.2.2.2)
  refine ⟨J, hJS, hfin, hdisj, ?_, hmult, ?_⟩
  · intro p hp
    obtain ⟨i, hi, hsub⟩ := hcov p hp
    exact mem_iUnion₂.mpr ⟨i, hi, hsub (mem_ball_self (hρpos p))⟩
  · intro i hi
    obtain ⟨hlen, hdimC, hcomp, hσ, hβ, hsec, -⟩ := hdata ⟨i, hJS hi⟩
    exact hpack E H I M g (simultaneousMetricAlignment g hEnorm) (Y ⟨i, hJS hi⟩) i
      (a ⟨i, hJS hi⟩) (ρ i) (hρpos i) (C ⟨i, hJS hi⟩) (c ⟨i, hJS hi⟩) hlen hdimC hcomp hσ hβ
      (f ⟨i, hJS hi⟩) (F ⟨i, hJS hi⟩) hsec

theorem exists_circle_cutoff_cover :
    ∃ a₂ : ℝ, 0 < a₂ ∧ ∀ (γ : ℝ), 0 < γ → γ < 1 / 10 →
      ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ ≤ a₂ ∧
      ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 3 →
      ∀ (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type u) [m : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
        [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
        [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
        [ConnectedSpace M] [CompactSpace M]
        (g : SmoothRiemannianMetric I M), DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g →
      ∀ (ρ : M → ℝ) {Λ : NNReal}, LipschitzWith Λ ρ → ∀ (hρpos : ∀ p, 0 < ρ p),
        (Λ : ℝ) * 2000000 ≤ 1 / 100 →
      ∀ (S : Set M) (Y : S → Type w) [∀ p, MetricSpace (Y p)] (a : ∀ p, Y p)
        (C : S → Type v) [∀ p, MetricSpace (C p)] [∀ p, CompleteSpace (C p)] (c : ∀ p, C p)
        (σ β : S → ℝ),
      (∀ p : S, @KleinerLottApprox M (C p)
          (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _ p (c p) (σ p)) →
      (∀ p : S, @KleinerLottApprox M _ (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _ p
          (WithLp.toLp 2 ((0 : ℝ²), a p)) (β p)) →
      (∀ p : S,
        (∀ x y : C p, ∀ e : ℝ, 0 < e →
          ∃ ξ : unitInterval → C p, Continuous ξ ∧ ξ 0 = x ∧ ξ 1 = y ∧
            eVariationOn ξ univ < ENNReal.ofReal (dist x y + e)) ∧
        dimH (univ : Set (C p)) ≤ 2 ∧ fourPointComparison 0 (univ : Set (C p)) ∧
        σ p ≤ a₂ ∧ β p ≤ β₀ ∧
        (∀ y ∈ ball (p : M) ((β p)⁻¹ * ρ p),
          SectionalBoundedBelowAt g y (-(β p ^ 2 * (ρ p)⁻¹ ^ 2))) ∧
        ∀ y ∈ ball (p : M) ((3 * 2000000 + 2 / 3) * ρ p),
          SectionalBoundedBelowAt g y (-((2000000 * ρ p) ^ 2)⁻¹)) →
      ∃ J : Set M, J ⊆ S ∧ J.Finite ∧
        (∀ x : M, ((J ∩ {i | x ∈ ball i (2000000 * ρ i)}).ncard : ℝ) ≤
          modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (3 * 2000000 + 2 / 3) /
            modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (1 / 3)) ∧
        ∀ p ∈ S, ∃ i ∈ J, ∃ ζ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ζ ∧ HasCompactSupport ζ ∧
          (∀ x, ζ x ∈ Icc 0 1) ∧ ζ p = 1 ∧ ∀ x, ζ x ≠ 0 → dist x i < 200 * ρ i := by
  obtain ⟨a₂, ha₂, hCF2⟩ := exists_circleFiberBundle_family.{uE, uH, u, v, w}
  refine ⟨a₂, ha₂, fun γ hγ hγone => ?_⟩
  obtain ⟨β₀, hβ₀, hβ₀a, hfam⟩ := hCF2 γ hγ hγone
  refine ⟨β₀, hβ₀, hβ₀a, ?_⟩
  intro E _ _ _ _ hdim H _ I _ M m _ _ _ _ _ _ _ _ _ g hEnorm ρ Λ hρ hρpos hΛ S Y _ a C _ _ c
    σ β f F hdata
  obtain ⟨J, hJS, hfin, -, hcov, hmult, hpack⟩ :=
    hfam E hdim H I M g hEnorm ρ hρ hρpos hΛ S Y a C c σ β f F hdata
  refine ⟨J, hJS, hfin, hmult, fun p hp => ?_⟩
  obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.mp (hcov hp)
  obtain ⟨η, hη, hrank, -, -, -, -, -, h8, -, -, ζ, hζ, hsupp, hζ01, hζ1, hζnz⟩ := hpack i hi
  have hpi' : (ρ i)⁻¹ * dist p i < 2 :=
    (inv_mul_lt_iff₀ (hρpos i)).mpr
      (lt_of_lt_of_le (mem_ball.mp hpi) (le_of_eq (mul_comm (2 : ℝ) (ρ i))))
  refine ⟨i, hi, ζ, hζ, hsupp, hζ01,
    hζ1 p (lt_trans hpi' (by norm_num : (2 : ℝ) < 200)) (h8 p hpi'),
    fun x hx => lt_of_lt_of_le ((inv_mul_lt_iff₀ (hρpos i)).mp (hζnz x hx).1)
      (le_of_eq (mul_comm (ρ i) (200 : ℝ)))⟩

end DifferentialGeometry.Geometry.Collapse

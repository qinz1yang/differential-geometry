module

public import DifferentialGeometry.Geometry.Collapse.SimultaneousEdgeCollars
public import DifferentialGeometry.Geometry.Collapse.SimultaneousLocalCoverWithUniformScaleThresholds
public import DifferentialGeometry.Geometry.Collapse.SimultaneousEdgeCoordinates
public import DifferentialGeometry.Geometry.Collapse.SimultaneousProductionBindings
public import DifferentialGeometry.Geometry.Collapse.SimultaneousEdgeSlabs
public import DifferentialGeometry.Geometry.Collapse.SimultaneousSlimCover

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Comparison.Volume.Model
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Collapse

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

universe uE uH u v

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem eventually_simultaneous_local_cover_with_edge_collars_and_uniform_scale_thresholds
    (hdim : Module.finrank ℝ E = 3) :
    ∃ a₂ : ℝ, 0 < a₂ ∧ ∀ γ : ℝ, 0 < γ → γ < 1 / 10 → ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ ≤ a₂ ∧
      ∀ βc γc : ℝ, 0 < βc → βc < γc / 1000 → 0 < γc → γc < 1 / 100 →
      ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∃ Δ₀ : ℝ, 0 < Δ₀ ∧
      ∀ β₂ Δ : ℝ, 0 < β₂ → β₂ ≤ β₀ → β₂ < 1 / 100 → 100 / β₂ < Δ → Δ₀ ≤ Δ →
      ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ bc₀ : ℝ, 0 < bc₀ ∧
      ∀ σc ε μ τ : ℝ, 0 ≤ σc → σc ≤ σ₀ → 0 < ε → ε < 1 / 100 → 0 < μ → μ ≤ 1 / 1000000 →
        0 < τ → τ ≤ τ₀ → 140 * Real.sqrt τ < ε ^ 2 / 20 →
      ∀ s b' s' : ℝ, 0 < s → s < 1 / 100 → s < b' / 100000 → s < s' / 100000 →
        b' < 1 / (1000000 * Δ) → s' < 1 / (1000000 * Δ) →
        b' < τ * Δ / 1000000000 → s' < τ * Δ / 1000000000 → ∃ a₀ : ℝ, 0 < a₀ ∧
      ∀ σ : ℝ, 0 < σ → σ ≤ a₂ → σ ≤ threeSplittingExclusionThreshold.{u, 0} → σ ≤ a₀ →
      ∀ Λ : ℝ, 0 < Λ → Δ * Λ * 2000000 ≤ 1 / 100 → Λ < 1 / (1000000 * Δ) →
        100 * Δ * Λ ≤ 1 / 1000000 →
        2 * ε + 300 * Δ * Λ + Real.sqrt (504000 / Δ + 3780 * τ) < γc / 1000 →
        Λ < s' / (100000000 * Δ ^ 2) →
      ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w < w₀ → w < 4 * Real.pi / 3 →
      ∀ b : ℝ, 0 < b → b < s / 100000 → b < bc₀ → 100 * Δ < b⁻¹ → ∃ b₀ : ℝ, 0 < b₀ ∧
      ∀ β : ℕ → ℝ, β 2 = β₂ → 0 < β 1 → β 1 < b₀ → β 1 < 1 →
        β 3 ≤ threeSplittingExclusionThreshold.{u, 0} →
      ∀ ζ : ℝ, β 1 < ζ → ζ < 1 →
      ∃ εz δ' Λ' : ℝ, 0 < εz ∧ 0 < δ' ∧ 0 < Λ' ∧
      ∀ T V : ℝ, ∀ hT : 0 < T, 20 * Λ' ≤ T → T ≤ V →
      ∀ (X : ℕ → Type u) [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
        [∀ i, IsManifold I ∞ (X i)] [∀ i, CompactSpace (X i)]
        (g : ∀ i, SmoothRiemannianMetric I (X i))
        (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
        (α : ℕ → ℝ), Tendsto α atTop atTop →
        (∀ i (p : X i), ENNReal.ofReal (α i * Volume.firstVolumeScale (g i) p (α i)⁻¹) ≤
          Curvature.CurvatureRadius.curvatureRadius (g i) p) →
      ∀ᶠ i in atTop, ∃ ρ : X i → ℝ, ∃ hρpos : ∀ p, 0 < ρ p,
        ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧ LipschitzWith (Real.toNNReal Λ) ρ ∧
        (∀ p, Volume.firstVolumeScale (g i) p w / 2 < ρ p ∧
          ρ p < 2 * Volume.firstVolumeScale (g i) p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))) ∧
        (∀ L : ℝ, 0 < L → 2 * L < α i → ∀ (p : X i), ∀ y ∈ ball p (L * ρ p),
          SectionalBoundedBelowAt (g i) y (-((L * ρ p) ^ 2)⁻¹)) ∧
        (∀ s : ℝ, 0 < s → 800 * s < α i → ∀ (p : X i), ∀ y ∈ ball p (400 * (s * ρ p)),
          SectionalBoundedBelowAt (g i) y (-((1 / 60) ^ 2 * (s * ρ p)⁻¹ ^ 2))) ∧
        (∀ p : X i, ∃ (C : Type) (mC : MetricSpace C), letI := mC
          ∃ c : C, CompleteSpace C ∧ ProperSpace C ∧ dimH (univ : Set C) ≤ 2 ∧
            fourPointComparison 0 (univ : Set C) ∧
            (∀ a b : C, ∃ f : Icc (0 : ℝ) 1 → C, Continuous f ∧
              f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
              ∀ s t, dist (f s) (f t) = dist a b * dist s t) ∧
            Nonempty (@DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox (X i) C
              ((mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) mC p c σ)) ∧
        (∀ p : X i, scaledSplittingRank.{u, 0} ρ hρpos β p ≤ 2) ∧
        (∀ p : X i, p ∈ scaledSplittingStratum.{u, 0} ρ hρpos β 0 ∨
          p ∈ scaledSplittingStratum.{u, 0} ρ hρpos β 1 ∨
          p ∈ scaledSplittingStratum.{u, 0} ρ hρpos β 2) ∧
        (∀ p ∈ scaledSplittingStratum.{u, 0} ρ hρpos β 2,
          ∃ (C : Type) (mC : MetricSpace C) (c : C), letI := mC
          CompleteSpace C ∧ ProperSpace C ∧ dimH (univ : Set C) ≤ 2 ∧
          fourPointComparison 0 (univ : Set C) ∧
          Nonempty (@DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox (X i) C
            ((mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) mC p c σ) ∧
          ∃ (Y : Type) (mY : MetricSpace Y) (a : Y), letI := mY
            ∃ F : @DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox (X i) _ ((mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _
              p (WithLp.toLp 2 ((0 : ℝ²), a)) (β 2),
            let hmet := hmetric i
            let hMc : CompleteSpace (X i) := complete_of_compact
            letI := (mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
            letI := ((mX i).rescale_completeSpace_iff (ρ p)⁻¹ (inv_pos.mpr (hρpos p))).mpr hMc
            letI := radialScaledBundle (g i) (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
            letI  : IsContinuousRiemannianBundle E (fun x : (X i) => TangentSpace I x) := Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ p)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos p)) 2) (g i)).toContinuousRiemannianMetric)
            letI := radialScaledManifold (m := mX i) (g i) hmet (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
            ∃ η : X i → ℝ², ∃ hη : ContMDiffOn I 𝓘(ℝ, ℝ²) ∞ η (ball p 200),
            ∃ hrank : ∀ x ∈ ball p 200, Surjective (mfderiv I 𝓘(ℝ, ℝ²) η x),
              η p = 0 ∧ LipschitzOnWith 2 η (ball p 200) ∧
              (∀ x ∈ ball p 200, ‖η x - (F.toFun x).fst‖ < γ) ∧
              (∀ x ∈ ball p 200, ‖η x‖ < 100 → x ∈ ball p 102) ∧
              (∀ x ∈ ball p 200, η x = 0 → x ∈ ball p 2) ∧
              (∀ x ∈ ball p 2, ‖η x‖ ≤ 8) ∧
              (let f := diskPreimageMap (ball p 200) isOpen_ball η hη.continuousOn 100
              ContMDiff I 𝓘(ℝ, ℝ²) ∞ f ∧
                (∀ x, Surjective (mfderiv I 𝓘(ℝ, ℝ²) f x)) ∧ IsProperMap f ∧ Surjective f ∧
                (∀ z, IsCompact (f ⁻¹' {z}) ∧ IsConnected (f ⁻¹' {z})) ∧
                ∀ R (hR : 0 < R) (hRr : R < 100),
                  let y₀ : DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallOpens (F := ℝ²) 100 := ⟨0, DifferentialGeometry.Topology.FiberBundle.zero_mem_normedBallOpens (hR.trans hRr)⟩
                  letI := regularFiberChartedSpace f y₀
                    (contMDiff_diskPreimageMap isOpen_ball hη 100)
                    (fun x _ => surjective_mfderiv_diskPreimageMap isOpen_ball hη hrank 100 x)
                  let U : TopologicalSpace.Opens
                      (diskPreimageOpens (ball p 200) isOpen_ball η hη.continuousOn 100) :=
                    ⟨f ⁻¹' DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallInner (F := ℝ²) 100 R,
                      (DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallInner (F := ℝ²) 100 R).isOpen.preimage
                        (continuous_diskPreimageMap isOpen_ball hη.continuousOn 100)⟩
                  ∃ (hy : y₀ ∈ DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallInner (F := ℝ²) 100 R) (Θ : Diffeomorph
                      (𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ²) → ℝ).prod 𝓘(ℝ, ℝ²)) I
                      ({x // f x = y₀} × DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallInner (F := ℝ²) 100 R) U ∞),
                    (∀ z, f (Θ z).1 = z.2.1) ∧ (∀ x, (Θ (x, ⟨y₀, hy⟩)).1 = x.1)) ∧
              (Module.finrank ℝ E = 3 → ∀ z : DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallOpens (F := ℝ²) 100,
                let f := diskPreimageMap (ball p 200) isOpen_ball η hη.continuousOn 100
                letI := regularFiberChartedSpace f z (contMDiff_diskPreimageMap isOpen_ball hη 100)
                  (fun x _ => surjective_mfderiv_diskPreimageMap isOpen_ball hη hrank 100 x)
                Nonempty (Circle ≃ₘ⟮𝓡 1,
                  𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ²) → ℝ)⟯ {x // f x = z})) ∧
              ∃ ζ : X i → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ζ ∧ HasCompactSupport ζ ∧
                (∀ x, ζ x ∈ Icc 0 1) ∧ (∀ x ∈ ball p 200, ‖η x‖ ≤ 8 → ζ x = 1) ∧
                (∀ x, ζ x ≠ 0 → x ∈ ball p 200 ∧ ‖η x‖ < 9) ∧
                tsupport ζ ⊆ {x | x ∈ ball p 200 ∧ ‖η x‖ ≤ 9} ∧
                tsupport ζ ⊆
                  (diskPreimageOpens (ball p 200) isOpen_ball η hη.continuousOn 100 : Set (X i)) ∧
                @ball (X i) (mX i).toPseudoMetricSpace p (2 * ρ p) ⊆
                  (diskPreimageOpens (ball p 200) isOpen_ball η hη.continuousOn 100 : Set (X i)) ∩
                    {x | ζ x = 1} ∧
                tsupport ζ ⊆ @ball (X i) (mX i).toPseudoMetricSpace p (200 * ρ p)) ∧
        ∃ J : Set (X i), J.Finite ∧ J ⊆ scaledSplittingStratum.{u, 0} ρ hρpos β 2 ∧
          J.PairwiseDisjoint (fun p => ball p (ρ p / 3)) ∧
          (∀ p ∈ scaledSplittingStratum.{u, 0} ρ hρpos β 2, ∃ j ∈ J,
            ball p (ρ p) ⊆ ball j (2 * ρ j)) ∧
          (∀ x : X i, ((J ∩ {j | x ∈ ball j (2000000 * ρ j)}).ncard : ℝ) ≤
            modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (3 * 2000000 + 2 / 3) /
              modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (1 / 3)) ∧
          ∃ Js Je : Set (X i),
            Js.Finite ∧
            Js ⊆ {p | p ∈ scaledSplittingStratum.{u, 0} ρ hρpos β 1 ∧
              (∃ (A : Type) (mA : MetricSpace A) (a : A), letI := mA
                Bornology.IsBounded (univ : Set A) ∧ diam (univ : Set A) < 1000 * Δ ∧
                Nonempty (@DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox (X i) (WithLp 2 (ℝ × A))
                  ((mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _ p
                  (WithLp.toLp 2 ((0 : ℝ), a)) (β 1)))} ∧
            Js.PairwiseDisjoint (fun j => ball j (Δ * ρ j / 3)) ∧
            (∀ p ∈ scaledSplittingStratum.{u, 0} ρ hρpos β 1,
              (∃ (A : Type) (mA : MetricSpace A) (a : A), letI := mA
                Bornology.IsBounded (univ : Set A) ∧ diam (univ : Set A) < 1000 * Δ ∧
                Nonempty (@DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox (X i) (WithLp 2 (ℝ × A))
                  ((mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _ p
                  (WithLp.toLp 2 ((0 : ℝ), a)) (β 1))) →
              ∃ j ∈ Js, ball p (Δ * ρ p) ⊆ ball j (2 * (Δ * ρ j))) ∧
            (∀ x : X i, ((Js ∩ {j | x ∈ ball j (2000000 * (Δ * ρ j))}).ncard : ℝ) ≤
              modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (3 * 2000000 + 2 / 3) /
                modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (1 / 3)) ∧
            Je.Finite ∧
            (∀ j ∈ Je, @DifferentialGeometry.Geometry.Metric.Approximation.isEdgePoint.{u, 0} (X i)
              ((mX i).rescale (ρ j)⁻¹ (inv_pos.mpr (hρpos j))) j Δ b s) ∧
            Je.PairwiseDisjoint (fun j => ball j (Δ * ρ j / 3)) ∧
            (∀ a : X i, @DifferentialGeometry.Geometry.Metric.Approximation.isEdgePoint.{u, 0} (X i)
              ((mX i).rescale (ρ a)⁻¹ (inv_pos.mpr (hρpos a))) a Δ b s →
              ∃ j ∈ Je, dist a j < Δ * ρ j) ∧
            (∀ p ∈ scaledSplittingStratum.{u, 0} ρ hρpos β 1,
              ¬ (∃ (A : Type) (mA : MetricSpace A) (a : A), letI := mA
                  Bornology.IsBounded (univ : Set A) ∧ diam (univ : Set A) < 1000 * Δ ∧
                  Nonempty (@DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox (X i) (WithLp 2 (ℝ × A))
                    ((mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _ p
                    (WithLp.toLp 2 ((0 : ℝ), a)) (β 1))) →
              ∃ j ∈ Je, dist p j < 2 * Δ * ρ j) ∧
            (∀ x : X i, ((Je ∩ {j | x ∈ ball j (2000000 * (Δ * ρ j))}).ncard : ℝ) ≤
              modelVolume (-((1 / (4 * (1 + 2 * 2000000 + 1 / 3)) : ℝ) ^ 2)) 3
                  (4 * (1 + 2 * 2000000 + 1 / 3)) /
                modelVolume (-((1 / (4 * (1 + 2 * 2000000 + 1 / 3)) : ℝ) ^ 2)) 3 (1 / 3)) ∧
            (let A : Set (X i) := closure
              {x | @DifferentialGeometry.Geometry.Metric.Approximation.isEdgePoint.{u, 0} (X i) ((mX i).rescale (ρ x)⁻¹ (inv_pos.mpr (hρpos x)))
                x Δ b' s'}
            ∃ F : (X i) → ℝ, (∀ x, 0 ≤ F x) ∧ LipschitzWith (Real.toNNReal (1 + ε)) F ∧
              ∀ p ∈ Je, (∀ x, |F x - infDist x A| < μ * (Δ * ρ p)) ∧
              ∃ (Y : Type) (mY : MetricSpace Y), letI := mY
                ∃ (q : Y) (Fp : @DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox (X i) (WithLp 2 (ℝ × Y))
                    ((mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _ p
                    (WithLp.toLp 2 ((0 : ℝ), q)) b)
                  (Qn : (X i) → WithLp 2 (ℝ × ℝ)),
                (letI := (mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
                  ∀ z, (Qn z).fst = (Fp.toFun z).fst) ∧
                (let hMc : CompleteSpace (X i) := complete_of_compact
                letI := (mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
                letI := radialScaledBundle (g i) (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
                letI : IsContinuousRiemannianBundle E (fun x : (X i) => TangentSpace I x) :=
                  Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ p)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos p)) 2) (g i)).toContinuousRiemannianMetric)
                letI : IsRiemannianManifold I (X i) :=
                  radialScaledManifold (m := mX i) (g i) (hmetric i) (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
                letI : CompleteSpace (X i) :=
                  ((mX i).rescale_completeSpace_iff (ρ p)⁻¹ (inv_pos.mpr (hρpos p))).mpr hMc
                let gR : SmoothRiemannianMetric I (X i) :=
                  scaleMetric ((ρ p)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos p)) 2) (g i)
                have hnR : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := X i) gR :=
                  DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.isMetricNorm_of_riemannianBundle gR
                ∀ f : (X i) → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (ball p (100 * Δ)) →
                LipschitzWith (Real.toNNReal (1 + σc)) f →
                (∀ x ∈ ball p (100 * Δ), |f x - (Fp.toFun x).fst| ≤ μ * Δ) →
                (∀ x ∈ ball p (100 * Δ), ∀ x' ∈ ball p (1000 * Δ), 100 * Δ < dist x x' →
                  ∀ w : TangentSpace I x, gR.inner x w w = 1 →
                  intrinsicGeodesic gR hnR x w (dist x x') = x' →
                  |mvfderiv (I := I) f x w -
                    ((Fp.toFun x').fst - (Fp.toFun x).fst) / dist x x'| < σc) →
                (ball p (3 * Δ) ⊆ DifferentialGeometry.Geometry.Metric.Approximation.edgeDiskDomain p Δ (fun x => f x.val)
                    (fun x => F x / ρ p) (fun x => ρ x / ρ p) ∧
                  EqOn ((Subtype.val : ball p (100 * Δ) → (X i)).extend
                    (fun x => edgeCoordinateProfile (f x.val / Δ) *
                      edgeHeightProfile (F x.val / ρ p / (Δ * (ρ x.val / ρ p)))) 0) 1
                    (ball p (3 * Δ))) ∧
                ∀ x ∈ ball p (100 * Δ), |f x| ≤ 10 * Δ →
                  Δ / 10 ≤ F x / ρ p / (ρ x / ρ p) → F x / ρ p / (ρ x / ρ p) ≤ 10 * Δ →
                ∃ hq : 99 / 100 ≤ ρ x / ρ p ∧ ρ x / ρ p ≤ 101 / 100,
                  (letI := ((mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))).rescale (ρ x / ρ p)⁻¹
                    (inv_pos.mpr (lt_of_lt_of_le (by norm_num) hq.1));
                    ∃ Φ : DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox x (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) βc,
                      ∀ y, Φ.toFun y = @DifferentialGeometry.Geometry.Metric.Approximation.planeComparisonMap (X i)
                        ((mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) Qn p x Δ (ρ x / ρ p) y) ∧
                  let Jc := edgeReferenceCoordinates ![f, fun z => F z / ρ p / (ρ z / ρ p)]
                  ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ Jc (ball x (300 * (ρ x / ρ p))) ∧
                  (∀ y ∈ ball x (100 * (ρ x / ρ p)), Function.Surjective (mvfderiv (I := I) Jc y)) ∧
                  (∀ y ∈ ball x (100 * (ρ x / ρ p)), ∀ z ∈ ball x (100 * (ρ x / ρ p)),
                    ‖Jc y - Jc z‖ ≤ (1 + γc) * (dist y z / (ρ x / ρ p))) ∧
                  (∀ y ∈ ball x (100 * (ρ x / ρ p)), infDist (Jc y) (ball (Jc x) 100) < 100 * γc) ∧
                  (∀ v ∈ ball (Jc x) 100, ∃ y ∈ ball x (100 * (ρ x / ρ p)), ‖Jc y - v‖ < 100 * γc) ∧
                  ∀ y ∈ ball x (100 * (ρ x / ρ p)), ∀ z ∈ ball x (100 * (ρ x / ρ p) / γc),
                    ρ x / ρ p < dist y z →
                    ∀ W : TangentSpace I y, gR.inner y W W = 1 →
                    intrinsicGeodesic gR hnR y W (dist y z) = z →
                    ‖(ρ x / ρ p) • mvfderiv (I := I) Jc y W - (dist y z / (ρ x / ρ p))⁻¹ •
                      (planeReferenceIsometry (DifferentialGeometry.Geometry.Metric.Approximation.planeComparisonMap Qn p x Δ (ρ x / ρ p) z) -
                        planeReferenceIsometry
                          (DifferentialGeometry.Geometry.Metric.Approximation.planeComparisonMap Qn p x Δ (ρ x / ρ p) y))‖ < γc)) ∧
            (∀ x : X i, x ∈ scaledSplittingStratum.{u, 0} ρ hρpos β 0 ∨
              (∃ j ∈ J, x ∈ ball j (2 * ρ j)) ∨ (∃ j ∈ Js, x ∈ ball j (2 * (Δ * ρ j))) ∨
              ∃ j ∈ Je, dist x j < 2 * Δ * ρ j) ∧
            ∀ r : X i → ℝ, ∀ hlower : ∀ p, T * ρ p ≤ r p, (∀ p, r p ≤ V * ρ p) →
            ∀ (N C : X i → Type v) [mN : ∀ j, MetricSpace (N j)] [∀ j, ProperSpace (N j)]
              [mC : ∀ j, MetricSpace (C j)] [∀ j, ProperSpace (C j)]
              (n₀ : ∀ j, N j) (o : ∀ j, C j), (∀ j, DifferentialGeometry.Geometry.Metric.RadialConeData (o j)) →
            ∀ (δ : X i → ℝ) (η : X i → X i → ℝ) (O : X i → Set (X i)) {e : ℝ}, e < 1 / 40 →
            ∃ J₀ : Set (X i), J₀.Finite ∧ J₀.PairwiseDisjoint (fun j => ball j (r j)) ∧
              ((∀ j ∈ J₀,
              fourPointComparison 0 (univ : Set (N j)) ∧
              (∀ x y : N j, ∃ f : Icc (0 : ℝ) 1 → N j,
                Continuous f ∧ f ⟨0, by norm_num⟩ = x ∧ f ⟨1, by norm_num⟩ = y ∧
                ∀ s t, dist (f s) (f t) = dist x y * dist s t) ∧
              (∀ δ₁ : ℝ, 0 < δ₁ → δ₁ < 1 → ∃ R₀ : ℝ, ∀ R : ℝ,
                R₀ ≤ R → ∀ hR : 0 < R, Nonempty (@DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox (N j) (C j)
                  ((mN j).rescale R⁻¹ (inv_pos.mpr hR)) (mC j) (n₀ j) (o j) δ₁)) ∧
              δ j < δ' ∧
              Nonempty (@DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox (X i) (C j)
                ((mX i).rescale (r j)⁻¹ (inv_pos.mpr ((mul_pos hT (hρpos j)).trans_le (hlower j))))
                (mC j) j (o j) (δ j)) ∧
              ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (η j)
                {x | 3 / 40 ≤ (r j)⁻¹ * dist x j ∧ (r j)⁻¹ * dist x j ≤ 11} ∧
              (∀ x y, |(η j x - (r j)⁻¹ * dist j x) - (η j y - (r j)⁻¹ * dist j y)| ≤
                εz * ((r j)⁻¹ * dist x y)) ∧
              Continuous (η j) ∧ IsOpen (O j) ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (η j) (O j) ∧
              η j ⁻¹' Icc (1 / 5 : ℝ) (9 / 10) ⊆ O j ∧
              (∀ x, |η j x - (r j)⁻¹ * dist x j| < e) ∧
              ∀ q ∈ η j ⁻¹' Icc (1 / 5 : ℝ) (9 / 10),
                Real.sqrt ((scaleMetric ((r j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr
                  ((mul_pos hT (hρpos j)).trans_le (hlower j))) 2) (g i)).inner q
                  (gradFun (scaleMetric ((r j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr
                    ((mul_pos hT (hρpos j)).trans_le (hlower j))) 2) (g i)) (η j) q)
                  (gradFun (scaleMetric ((r j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr
                    ((mul_pos hT (hρpos j)).trans_le (hlower j))) 2) (g i)) (η j) q)) ≤ 1 + εz) →
                scaledSplittingStratum.{u, 0} ρ hρpos β 0 ⊆ ⋃ j ∈ J₀, ball j (r j / 10) ∧
                ∃ L : ℝ, 0 ≤ L ∧
              (∀ j ∈ J₀,
                let ζi : X i → ℝ := fun x => annularCutoff cutoffProfile (η j x)
                let gr := scaleMetric ((r j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr
                  ((mul_pos hT (hρpos j)).trans_le (hlower j))) 2) (g i)
                ContMDiff I 𝓘(ℝ, ℝ) ∞ ζi ∧ (∀ x, ζi x ∈ Icc (0 : ℝ) 1) ∧
                (∀ x, η j x ∈ Icc (3 / 10 : ℝ) (4 / 5) → ζi x = 1) ∧
                tsupport ζi ⊆
                  {x | (1 / 5 - e) * r j < dist x j ∧ dist x j < (9 / 10 + e) * r j} ∧
                tsupport ζi ⊆ ball j (r j) ∧ HasCompactSupport ζi ∧
                (∀ q, Real.sqrt (gr.inner q (gradFun gr ζi q) (gradFun gr ζi q)) ≤ L * (1 + εz)) ∧
                ball j (r j / 10) ⊆ {x | η j x < 1 / 5}) ∧
            J₀.PairwiseDisjoint fun j =>
              tsupport fun x => annularCutoff cutoffProfile (η j x)) := by
  obtain ⟨a₂, ha₂, hG3⟩ :=
    eventually_simultaneous_local_cover_with_uniform_scale_thresholds.{uE, uH, u, v} (E := E) (H := H) (I := I) hdim
  refine ⟨a₂, ha₂, fun γ hγ hγ1 => ?_⟩
  obtain ⟨β₀, hβ₀, hβ₀a, hG3⟩ := hG3 γ hγ hγ1
  refine ⟨β₀, hβ₀, hβ₀a, fun βc γc hβc hβγ hγc hγc1 => ?_⟩
  obtain ⟨σ₀, hσ₀, Δ₀, hΔ₀, hC⟩ :=
    exists_edge_collars_of_aligned_family.{uE, uH, u} (E := E) (H := H) (I := I) hβc hβγ hγc hγc1
  refine ⟨σ₀, hσ₀, Δ₀, hΔ₀, fun β₂ Δ hβ₂ hβ₂β₀ hβ₂small hΔ hΔ₀Δ => ?_⟩
  have hΔ1 : 1 ≤ Δ := by
    have h100 : 100 < 100 / β₂ :=
      (lt_div_iff₀ hβ₂).mpr (by linarith only [hβ₂small])
    linarith only [h100, hΔ]
  have hΔpos : 0 < Δ := zero_lt_one.trans_le hΔ1
  obtain ⟨τ₀, hτ₀, κ₀, hκ₀, bc₀, hbc₀, hC⟩ := hC Δ hΔ₀Δ hΔ1
  refine ⟨τ₀, hτ₀, bc₀, hbc₀, fun σc ε μ τ hσc hσcσ₀ hε hε1 hμ hμ1 hτ hττ₀ hθ s b' s' hs hssmall
    hsb' hss' hb'd hs'd hb'e hs'e => ?_⟩
  obtain ⟨a₀, ha₀, hG3⟩ := hG3 β₂ Δ hβ₂ hβ₂β₀ hβ₂small hΔ s hs hssmall
  refine ⟨a₀, ha₀, fun σ hσ hσa hση hσa₀ Λ hΛ hΛΔ hΛ44 hlam hbudget hend => ?_⟩
  obtain ⟨w₀, hw₀, hG3⟩ := hG3 σ hσ hσa hση hσa₀ Λ hΛ hΛΔ hΛ44
  refine ⟨w₀, hw₀, fun w hw hww hwc b hb hbs hbc hsource => ?_⟩
  have hbsmall : b < 1 / 100 := by
    have h1 : 100 < b⁻¹ := lt_of_le_of_lt (by linarith only [hΔ1]) hsource
    have h2 := (lt_inv_comm₀ (by norm_num) hb).mp h1
    simpa only [one_div] using h2
  obtain ⟨b₀, hb₀, hG3⟩ := hG3 w hw hww hwc b hb hbsmall
  refine ⟨b₀, hb₀, fun β hβ2 hβ1 hβ1b hβone hβ3 ζ hβζ hζone => ?_⟩
  obtain ⟨εz, δ', Λ', hεz, hδ', hΛ', hG3⟩ := hG3 β hβ2 hβ1 hβ1b hβone hβ3 ζ hβζ hζone
  refine ⟨εz, δ', Λ', hεz, hδ', hΛ', fun T V hT hTΛ hTV X mX _ _ _ g hmetric α hα hstand => ?_⟩
  filter_upwards [hG3 T V hT hTΛ hTV X g hmetric α hα hstand,
    hα.eventually_gt_atTop (2 * (10000 * Δ + κ₀⁻¹)), hα.eventually_gt_atTop (2 * b⁻¹)]
    with i hi hακ hαb
  obtain ⟨ρ, hρpos, hρdata⟩ := hi
  have hρsm := hρdata.1
  have hρlip := hρdata.2.1
  have hsecL := hρdata.2.2.2.1
  refine ⟨ρ, hρpos, ?_⟩
  refine And.imp_right (fun htail =>
    And.imp_right (fun htail =>
    And.imp_right (fun htail =>
    And.imp_right (fun htail =>
    And.imp_right (fun htail =>
    And.imp_right (fun htail =>
    And.imp_right (fun htail =>
    And.imp_right (fun htail =>
    And.imp_right (fun htail =>
    ?_) htail) htail) htail) htail) htail) htail) htail) htail) hρdata
  obtain ⟨J, hJdata⟩ := htail
  refine ⟨J, ?_⟩
  refine And.imp_right (fun htail =>
    And.imp_right (fun htail =>
    And.imp_right (fun htail =>
    And.imp_right (fun htail =>
    And.imp_right (fun htail =>
    ?_) htail) htail) htail) htail) hJdata
  obtain ⟨Js, Je, hJsedata⟩ := htail
  have hJefin := hJsedata.2.2.2.2.2.1
  have hJeE := hJsedata.2.2.2.2.2.2.1
  refine ⟨Js, Je, ?_⟩
  refine And.imp_right (fun htail =>
    And.imp_right (fun htail =>
    And.imp_right (fun htail =>
    And.imp_right (fun htail =>
    And.imp_right (fun htail =>
    And.imp_right (fun htail =>
    And.imp_right (fun htail =>
    And.imp_right (fun htail =>
    And.imp_right (fun htail =>
    And.imp_right (fun htail =>
    And.imp_right (fun htail =>
    ?_) htail) htail) htail) htail) htail) htail) htail) htail) htail) htail) hJsedata
  have hsecκ : ∀ p ∈ Je, ∀ z ∈ ball p (10000 * (Δ * ρ p)),
      SectionalBoundedBelowAt (g i) z (-(κ₀ / ρ p) ^ 2) := by
    intro p _ z hz
    have hρp := hρpos p
    have hL : 0 < 10000 * Δ + κ₀⁻¹ := by positivity
    have hz' : z ∈ ball p ((10000 * Δ + κ₀⁻¹) * ρ p) := by
      refine _root_.Metric.ball_subset_ball ?_ hz
      rw [add_mul, mul_assoc]
      linarith only [mul_pos (inv_pos.mpr hκ₀) hρp]
    refine (hsecL _ hL hακ p z hz').mono ?_
    rw [neg_le_neg_iff]
    have hκρ : (κ₀ / ρ p) ^ 2 = ((ρ p / κ₀) ^ 2)⁻¹ := by rw [← inv_pow, inv_div]
    rw [hκρ]
    apply inv_anti₀ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hΔpos, inv_pos.mpr hκ₀]) hρp.le
  have hsecb : ∀ p ∈ Je, ∀ z ∈ ball p (b⁻¹ * ρ p),
      SectionalBoundedBelowAt (g i) z (-(b / ρ p) ^ 2) := by
    intro p _ z hz
    have h := hsecL b⁻¹ (inv_pos.mpr hb) hαb p z hz
    have he : -((b⁻¹ * ρ p) ^ 2)⁻¹ = -(b / ρ p) ^ 2 := by
      rw [mul_pow, mul_inv, inv_pow, inv_inv, div_pow, div_eq_mul_inv, ← inv_pow]
    rwa [he] at h
  exact ⟨hC σc ε μ τ b s b' s' Λ hσc hσcσ₀ hε hε1 hμ hμ1 hτ hττ₀ hθ hb hbc hsource hΛ.le hlam
    hbudget hΛ44 hend hb'd hs'd hb'e hs'e hsb' hss' hbs (X i) (g i) (hmetric i) ρ hρpos Je hJefin
    hJeE hsecκ hsecb hρlip hρsm, htail⟩

end DifferentialGeometry.Geometry.Collapse

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Comparison.Volume.Model
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Collapse

universe uE uH u v

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem eventually_simultaneous_local_cover_with_edge_coordinates_and_uniform_scale_thresholds
    (hdim : Module.finrank ℝ E = 3) :
    ∃ a₂ : ℝ, 0 < a₂ ∧ ∀ γ : ℝ, 0 < γ → γ < 1 / 10 → ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ ≤ a₂ ∧
      ∀ βc γc : ℝ, 0 < βc → βc < γc / 1000 → 0 < γc → γc < 1 / 100 →
      ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∃ Δ₀ : ℝ, 0 < Δ₀ ∧
      ∀ β₂ Δ : ℝ, 0 < β₂ → β₂ ≤ β₀ → β₂ < 1 / 100 → 100 / β₂ < Δ → Δ₀ ≤ Δ →
      ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ bc₀ : ℝ, 0 < bc₀ ∧
      ∀ σc ε μ τ : ℝ, 0 < σc → σc ≤ σ₀ → σc < 1 → 0 < ε → ε < 1 / 100 → 0 < μ → μ ≤ 1 / 1000000 →
        0 < τ → τ ≤ τ₀ → 140 * Real.sqrt τ < ε ^ 2 / 20 →
      ∀ s b' s' : ℝ, 0 < s → s < 1 / 100 → s < b' / 100000 → s < s' / 100000 →
        b' < 1 / (1000000 * Δ) → s' < 1 / (1000000 * Δ) →
        b' < τ * Δ / 1000000000 → s' < τ * Δ / 1000000000 → ∃ a₀ b₁ : ℝ, 0 < a₀ ∧ 0 < b₁ ∧
      ∀ σ : ℝ, 0 < σ → σ ≤ a₂ → σ ≤ threeSplittingExclusionThreshold.{u, 0} → σ ≤ a₀ →
      ∀ Λ : ℝ, 0 < Λ → Δ * Λ * 2000000 ≤ 1 / 100 → Λ < 1 / (1000000 * Δ) →
        100 * Δ * Λ ≤ 1 / 1000000 →
        2 * ε + 300 * Δ * Λ + Real.sqrt (504000 / Δ + 3780 * τ) < γc / 1000 →
        Λ < s' / (100000000 * Δ ^ 2) →
      ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w < w₀ → w < 4 * Real.pi / 3 →
      ∀ b : ℝ, 0 < b → b < s / 100000 → b < bc₀ → b < b₁ → 100 * Δ < b⁻¹ → ∃ b₀ : ℝ, 0 < b₀ ∧
      ∀ β : ℕ → ℝ, β 2 = β₂ → 0 < β 1 → β 1 < b₀ → β 1 < 1 →
        β 3 ≤ threeSplittingExclusionThreshold.{u, 0} →
      ∀ ζ : ℝ, β 1 < ζ → ζ < 1 →
      ∃ εz δ' Λ' : ℝ, 0 < εz ∧ 0 < δ' ∧ 0 < Λ' ∧
      ∀ T V : ℝ, ∀ hT : 0 < T, 20 * Λ' ≤ T → T ≤ V →
      ∀ (X : ℕ → Type u) [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
        [∀ i, IsManifold I ∞ (X i)] [∀ i, CompactSpace (X i)]
        (g : ∀ i, SmoothRiemannianMetric I (X i))
        (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
        (α : ℕ → ℝ), Tendsto α atTop atTop →
        (∀ i (p : X i), ENNReal.ofReal (α i * Volume.firstVolumeScale (g i) p (α i)⁻¹) ≤
          Curvature.CurvatureRadius.curvatureRadius (g i) p) →
      ∀ᶠ i in atTop, ∃ ρ : X i → ℝ, ∃ hρpos : ∀ p, 0 < ρ p,
        ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧ LipschitzWith (Real.toNNReal Λ) ρ ∧
        (∀ p, Volume.firstVolumeScale (g i) p w / 2 < ρ p ∧
          ρ p < 2 * Volume.firstVolumeScale (g i) p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))) ∧
        (∀ L : ℝ, 0 < L → 2 * L < α i → ∀ (p : X i), ∀ y ∈ ball p (L * ρ p),
          SectionalBoundedBelowAt (g i) y (-((L * ρ p) ^ 2)⁻¹)) ∧
        (∀ s : ℝ, 0 < s → 800 * s < α i → ∀ (p : X i), ∀ y ∈ ball p (400 * (s * ρ p)),
          SectionalBoundedBelowAt (g i) y (-((1 / 60) ^ 2 * (s * ρ p)⁻¹ ^ 2))) ∧
        (∀ p : X i, ∃ (C : Type) (mC : MetricSpace C), letI := mC
          ∃ c : C, CompleteSpace C ∧ ProperSpace C ∧ dimH (univ : Set C) ≤ 2 ∧
            fourPointComparison 0 (univ : Set C) ∧
            (∀ a b : C, ∃ f : Icc (0 : ℝ) 1 → C, Continuous f ∧
              f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
              ∀ s t, dist (f s) (f t) = dist a b * dist s t) ∧
            Nonempty (@DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox (X i) C
              ((mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) mC p c σ)) ∧
        (∀ p : X i, scaledSplittingRank.{u, 0} ρ hρpos β p ≤ 2) ∧
        (∀ p : X i, p ∈ scaledSplittingStratum.{u, 0} ρ hρpos β 0 ∨
          p ∈ scaledSplittingStratum.{u, 0} ρ hρpos β 1 ∨
          p ∈ scaledSplittingStratum.{u, 0} ρ hρpos β 2) ∧
        (∀ p ∈ scaledSplittingStratum.{u, 0} ρ hρpos β 2,
          ∃ (C : Type) (mC : MetricSpace C) (c : C), letI := mC
          CompleteSpace C ∧ ProperSpace C ∧ dimH (univ : Set C) ≤ 2 ∧
          fourPointComparison 0 (univ : Set C) ∧
          Nonempty (@DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox (X i) C
            ((mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) mC p c σ) ∧
          ∃ (Y : Type) (mY : MetricSpace Y) (a : Y), letI := mY
            ∃ F : @DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox (X i) _ ((mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _
              p (WithLp.toLp 2 ((0 : ℝ²), a)) (β 2),
            let hmet := hmetric i
            let hMc : CompleteSpace (X i) := complete_of_compact
            letI := (mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
            letI := ((mX i).rescale_completeSpace_iff (ρ p)⁻¹ (inv_pos.mpr (hρpos p))).mpr hMc
            letI := radialScaledBundle (g i) (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
            letI  : IsContinuousRiemannianBundle E (fun x : (X i) => TangentSpace I x) := Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ p)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos p)) 2) (g i)).toContinuousRiemannianMetric)
            letI := radialScaledManifold (m := mX i) (g i) hmet (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
            ∃ η : X i → ℝ², ∃ hη : ContMDiffOn I 𝓘(ℝ, ℝ²) ∞ η (ball p 200),
            ∃ hrank : ∀ x ∈ ball p 200, Surjective (mfderiv I 𝓘(ℝ, ℝ²) η x),
              η p = 0 ∧ LipschitzOnWith 2 η (ball p 200) ∧
              (∀ x ∈ ball p 200, ‖η x - (F.toFun x).fst‖ < γ) ∧
              (∀ x ∈ ball p 200, ‖η x‖ < 100 → x ∈ ball p 102) ∧
              (∀ x ∈ ball p 200, η x = 0 → x ∈ ball p 2) ∧
              (∀ x ∈ ball p 2, ‖η x‖ ≤ 8) ∧
              (let f := diskPreimageMap (ball p 200) isOpen_ball η hη.continuousOn 100
              ContMDiff I 𝓘(ℝ, ℝ²) ∞ f ∧
                (∀ x, Surjective (mfderiv I 𝓘(ℝ, ℝ²) f x)) ∧ IsProperMap f ∧ Surjective f ∧
                (∀ z, IsCompact (f ⁻¹' {z}) ∧ IsConnected (f ⁻¹' {z})) ∧
                ∀ R (hR : 0 < R) (hRr : R < 100),
                  let y₀ : DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallOpens (F := ℝ²) 100 := ⟨0, DifferentialGeometry.Topology.FiberBundle.zero_mem_normedBallOpens (hR.trans hRr)⟩
                  letI := regularFiberChartedSpace f y₀
                    (contMDiff_diskPreimageMap isOpen_ball hη 100)
                    (fun x _ => surjective_mfderiv_diskPreimageMap isOpen_ball hη hrank 100 x)
                  let U : TopologicalSpace.Opens
                      (diskPreimageOpens (ball p 200) isOpen_ball η hη.continuousOn 100) :=
                    ⟨f ⁻¹' DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallInner (F := ℝ²) 100 R,
                      (DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallInner (F := ℝ²) 100 R).isOpen.preimage
                        (continuous_diskPreimageMap isOpen_ball hη.continuousOn 100)⟩
                  ∃ (hy : y₀ ∈ DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallInner (F := ℝ²) 100 R) (Θ : Diffeomorph
                      (𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ²) → ℝ).prod 𝓘(ℝ, ℝ²)) I
                      ({x // f x = y₀} × DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallInner (F := ℝ²) 100 R) U ∞),
                    (∀ z, f (Θ z).1 = z.2.1) ∧ (∀ x, (Θ (x, ⟨y₀, hy⟩)).1 = x.1)) ∧
              (Module.finrank ℝ E = 3 → ∀ z : DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallOpens (F := ℝ²) 100,
                let f := diskPreimageMap (ball p 200) isOpen_ball η hη.continuousOn 100
                letI := regularFiberChartedSpace f z (contMDiff_diskPreimageMap isOpen_ball hη 100)
                  (fun x _ => surjective_mfderiv_diskPreimageMap isOpen_ball hη hrank 100 x)
                Nonempty (Circle ≃ₘ⟮𝓡 1,
                  𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ²) → ℝ)⟯ {x // f x = z})) ∧
              ∃ ζ : X i → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ζ ∧ HasCompactSupport ζ ∧
                (∀ x, ζ x ∈ Icc 0 1) ∧ (∀ x ∈ ball p 200, ‖η x‖ ≤ 8 → ζ x = 1) ∧
                (∀ x, ζ x ≠ 0 → x ∈ ball p 200 ∧ ‖η x‖ < 9) ∧
                tsupport ζ ⊆ {x | x ∈ ball p 200 ∧ ‖η x‖ ≤ 9} ∧
                tsupport ζ ⊆
                  (diskPreimageOpens (ball p 200) isOpen_ball η hη.continuousOn 100 : Set (X i)) ∧
                @ball (X i) (mX i).toPseudoMetricSpace p (2 * ρ p) ⊆
                  (diskPreimageOpens (ball p 200) isOpen_ball η hη.continuousOn 100 : Set (X i)) ∩
                    {x | ζ x = 1} ∧
                tsupport ζ ⊆ @ball (X i) (mX i).toPseudoMetricSpace p (200 * ρ p)) ∧
        ∃ J : Set (X i), J.Finite ∧ J ⊆ scaledSplittingStratum.{u, 0} ρ hρpos β 2 ∧
          J.PairwiseDisjoint (fun p => ball p (ρ p / 3)) ∧
          (∀ p ∈ scaledSplittingStratum.{u, 0} ρ hρpos β 2, ∃ j ∈ J,
            ball p (ρ p) ⊆ ball j (2 * ρ j)) ∧
          (∀ x : X i, ((J ∩ {j | x ∈ ball j (2000000 * ρ j)}).ncard : ℝ) ≤
            modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (3 * 2000000 + 2 / 3) /
              modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (1 / 3)) ∧
          ∃ Js Je : Set (X i),
            Js.Finite ∧
            Js ⊆ {p | p ∈ scaledSplittingStratum.{u, 0} ρ hρpos β 1 ∧
              (∃ (A : Type) (mA : MetricSpace A) (a : A), letI := mA
                Bornology.IsBounded (univ : Set A) ∧ diam (univ : Set A) < 1000 * Δ ∧
                Nonempty (@DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox (X i) (WithLp 2 (ℝ × A))
                  ((mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _ p
                  (WithLp.toLp 2 ((0 : ℝ), a)) (β 1)))} ∧
            Js.PairwiseDisjoint (fun j => ball j (Δ * ρ j / 3)) ∧
            (∀ p ∈ scaledSplittingStratum.{u, 0} ρ hρpos β 1,
              (∃ (A : Type) (mA : MetricSpace A) (a : A), letI := mA
                Bornology.IsBounded (univ : Set A) ∧ diam (univ : Set A) < 1000 * Δ ∧
                Nonempty (@DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox (X i) (WithLp 2 (ℝ × A))
                  ((mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _ p
                  (WithLp.toLp 2 ((0 : ℝ), a)) (β 1))) →
              ∃ j ∈ Js, ball p (Δ * ρ p) ⊆ ball j (2 * (Δ * ρ j))) ∧
            (∀ x : X i, ((Js ∩ {j | x ∈ ball j (2000000 * (Δ * ρ j))}).ncard : ℝ) ≤
              modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (3 * 2000000 + 2 / 3) /
                modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (1 / 3)) ∧
            Je.Finite ∧
            (∀ j ∈ Je, @DifferentialGeometry.Geometry.Metric.Approximation.isEdgePoint.{u, 0} (X i)
              ((mX i).rescale (ρ j)⁻¹ (inv_pos.mpr (hρpos j))) j Δ b s) ∧
            Je.PairwiseDisjoint (fun j => ball j (Δ * ρ j / 3)) ∧
            (∀ a : X i, @DifferentialGeometry.Geometry.Metric.Approximation.isEdgePoint.{u, 0} (X i)
              ((mX i).rescale (ρ a)⁻¹ (inv_pos.mpr (hρpos a))) a Δ b s →
              ∃ j ∈ Je, dist a j < Δ * ρ j) ∧
            (∀ p ∈ scaledSplittingStratum.{u, 0} ρ hρpos β 1,
              ¬ (∃ (A : Type) (mA : MetricSpace A) (a : A), letI := mA
                  Bornology.IsBounded (univ : Set A) ∧ diam (univ : Set A) < 1000 * Δ ∧
                  Nonempty (@DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox (X i) (WithLp 2 (ℝ × A))
                    ((mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _ p
                    (WithLp.toLp 2 ((0 : ℝ), a)) (β 1))) →
              ∃ j ∈ Je, dist p j < 2 * Δ * ρ j) ∧
            (∀ x : X i, ((Je ∩ {j | x ∈ ball j (2000000 * (Δ * ρ j))}).ncard : ℝ) ≤
              modelVolume (-((1 / (4 * (1 + 2 * 2000000 + 1 / 3)) : ℝ) ^ 2)) 3
                  (4 * (1 + 2 * 2000000 + 1 / 3)) /
                modelVolume (-((1 / (4 * (1 + 2 * 2000000 + 1 / 3)) : ℝ) ^ 2)) 3 (1 / 3)) ∧
            (let A : Set (X i) := closure
              {x | @DifferentialGeometry.Geometry.Metric.Approximation.isEdgePoint.{u, 0} (X i) ((mX i).rescale (ρ x)⁻¹ (inv_pos.mpr (hρpos x)))
                x Δ b' s'}
            ∃ F : (X i) → ℝ, (∀ x, 0 ≤ F x) ∧ LipschitzWith (Real.toNNReal (1 + ε)) F ∧
              ∀ p ∈ Je, (∀ x, |F x - infDist x A| < μ * (Δ * ρ p)) ∧
              ∃ (Y : Type) (mY : MetricSpace Y), letI := mY
                ∃ (q : Y) (Fp : @DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox (X i) (WithLp 2 (ℝ × Y))
                    ((mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _ p
                    (WithLp.toLp 2 ((0 : ℝ), q)) b)
                  (Qn : (X i) → WithLp 2 (ℝ × ℝ)),
                (letI := (mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
                  ∀ z, (Qn z).fst = (Fp.toFun z).fst) ∧
                (let hMc : CompleteSpace (X i) := complete_of_compact
                letI := (mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
                letI := radialScaledBundle (g i) (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
                letI : IsContinuousRiemannianBundle E (fun x : (X i) => TangentSpace I x) :=
                  Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ p)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos p)) 2) (g i)).toContinuousRiemannianMetric)
                letI : IsRiemannianManifold I (X i) :=
                  radialScaledManifold (m := mX i) (g i) (hmetric i) (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
                letI : CompleteSpace (X i) :=
                  ((mX i).rescale_completeSpace_iff (ρ p)⁻¹ (inv_pos.mpr (hρpos p))).mpr hMc
                let gR : SmoothRiemannianMetric I (X i) :=
                  scaleMetric ((ρ p)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos p)) 2) (g i)
                have hnR : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := X i) gR :=
                  DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.isMetricNorm_of_riemannianBundle gR
                (∃ f : X i → ℝ, ∃ O : Set (X i), IsOpen O ∧ closedBall p (100 * Δ) ⊆ O ∧
                  ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f O ∧ f p = 0 ∧
                  LipschitzWith (Real.toNNReal (1 + σc)) f ∧
                  (∀ x ∈ ball p (100 * Δ), |f x - (Fp.toFun x).fst| < μ * Δ) ∧
                  ∀ x ∈ ball p (100 * Δ), ∀ x' ∈ ball p (1000 * Δ), 100 * Δ < dist x x' →
                    ∀ w : TangentSpace I x, gR.inner x w w = 1 →
                    intrinsicGeodesic gR hnR x w (dist x x') = x' →
                    |mvfderiv (I := I) f x w -
                      ((Fp.toFun x').fst - (Fp.toFun x).fst) / dist x x'| < σc) ∧
                ∀ f : (X i) → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (ball p (100 * Δ)) →
                LipschitzWith (Real.toNNReal (1 + σc)) f →
                (∀ x ∈ ball p (100 * Δ), |f x - (Fp.toFun x).fst| ≤ μ * Δ) →
                (∀ x ∈ ball p (100 * Δ), ∀ x' ∈ ball p (1000 * Δ), 100 * Δ < dist x x' →
                  ∀ w : TangentSpace I x, gR.inner x w w = 1 →
                  intrinsicGeodesic gR hnR x w (dist x x') = x' →
                  |mvfderiv (I := I) f x w -
                    ((Fp.toFun x').fst - (Fp.toFun x).fst) / dist x x'| < σc) →
                (ball p (3 * Δ) ⊆ DifferentialGeometry.Geometry.Metric.Approximation.edgeDiskDomain p Δ (fun x => f x.val)
                    (fun x => F x / ρ p) (fun x => ρ x / ρ p) ∧
                  EqOn ((Subtype.val : ball p (100 * Δ) → (X i)).extend
                    (fun x => edgeCoordinateProfile (f x.val / Δ) *
                      edgeHeightProfile (F x.val / ρ p / (Δ * (ρ x.val / ρ p)))) 0) 1
                    (ball p (3 * Δ))) ∧
                ∀ x ∈ ball p (100 * Δ), |f x| ≤ 10 * Δ →
                  Δ / 10 ≤ F x / ρ p / (ρ x / ρ p) → F x / ρ p / (ρ x / ρ p) ≤ 10 * Δ →
                ∃ hq : 99 / 100 ≤ ρ x / ρ p ∧ ρ x / ρ p ≤ 101 / 100,
                  (letI := ((mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))).rescale (ρ x / ρ p)⁻¹
                    (inv_pos.mpr (lt_of_lt_of_le (by norm_num) hq.1));
                    ∃ Φ : DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox x (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) βc,
                      ∀ y, Φ.toFun y = @DifferentialGeometry.Geometry.Metric.Approximation.planeComparisonMap (X i)
                        ((mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) Qn p x Δ (ρ x / ρ p) y) ∧
                  let Jc := edgeReferenceCoordinates ![f, fun z => F z / ρ p / (ρ z / ρ p)]
                  ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ Jc (ball x (300 * (ρ x / ρ p))) ∧
                  (∀ y ∈ ball x (100 * (ρ x / ρ p)), Function.Surjective (mvfderiv (I := I) Jc y)) ∧
                  (∀ y ∈ ball x (100 * (ρ x / ρ p)), ∀ z ∈ ball x (100 * (ρ x / ρ p)),
                    ‖Jc y - Jc z‖ ≤ (1 + γc) * (dist y z / (ρ x / ρ p))) ∧
                  (∀ y ∈ ball x (100 * (ρ x / ρ p)), infDist (Jc y) (ball (Jc x) 100) < 100 * γc) ∧
                  (∀ v ∈ ball (Jc x) 100, ∃ y ∈ ball x (100 * (ρ x / ρ p)), ‖Jc y - v‖ < 100 * γc) ∧
                  ∀ y ∈ ball x (100 * (ρ x / ρ p)), ∀ z ∈ ball x (100 * (ρ x / ρ p) / γc),
                    ρ x / ρ p < dist y z →
                    ∀ W : TangentSpace I y, gR.inner y W W = 1 →
                    intrinsicGeodesic gR hnR y W (dist y z) = z →
                    ‖(ρ x / ρ p) • mvfderiv (I := I) Jc y W - (dist y z / (ρ x / ρ p))⁻¹ •
                      (planeReferenceIsometry (DifferentialGeometry.Geometry.Metric.Approximation.planeComparisonMap Qn p x Δ (ρ x / ρ p) z) -
                        planeReferenceIsometry
                          (DifferentialGeometry.Geometry.Metric.Approximation.planeComparisonMap Qn p x Δ (ρ x / ρ p) y))‖ < γc)) ∧
            (∀ x : X i, x ∈ scaledSplittingStratum.{u, 0} ρ hρpos β 0 ∨
              (∃ j ∈ J, x ∈ ball j (2 * ρ j)) ∨ (∃ j ∈ Js, x ∈ ball j (2 * (Δ * ρ j))) ∨
              ∃ j ∈ Je, dist x j < 2 * Δ * ρ j) ∧
            ∀ r : X i → ℝ, ∀ hlower : ∀ p, T * ρ p ≤ r p, (∀ p, r p ≤ V * ρ p) →
            ∀ (N C : X i → Type v) [mN : ∀ j, MetricSpace (N j)] [∀ j, ProperSpace (N j)]
              [mC : ∀ j, MetricSpace (C j)] [∀ j, ProperSpace (C j)]
              (n₀ : ∀ j, N j) (o : ∀ j, C j), (∀ j, DifferentialGeometry.Geometry.Metric.RadialConeData (o j)) →
            ∀ (δ : X i → ℝ) (η : X i → X i → ℝ) (O : X i → Set (X i)) {e : ℝ}, e < 1 / 40 →
            ∃ J₀ : Set (X i), J₀.Finite ∧ J₀.PairwiseDisjoint (fun j => ball j (r j)) ∧
              ((∀ j ∈ J₀,
              fourPointComparison 0 (univ : Set (N j)) ∧
              (∀ x y : N j, ∃ f : Icc (0 : ℝ) 1 → N j,
                Continuous f ∧ f ⟨0, by norm_num⟩ = x ∧ f ⟨1, by norm_num⟩ = y ∧
                ∀ s t, dist (f s) (f t) = dist x y * dist s t) ∧
              (∀ δ₁ : ℝ, 0 < δ₁ → δ₁ < 1 → ∃ R₀ : ℝ, ∀ R : ℝ,
                R₀ ≤ R → ∀ hR : 0 < R, Nonempty (@DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox (N j) (C j)
                  ((mN j).rescale R⁻¹ (inv_pos.mpr hR)) (mC j) (n₀ j) (o j) δ₁)) ∧
              δ j < δ' ∧
              Nonempty (@DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox (X i) (C j)
                ((mX i).rescale (r j)⁻¹ (inv_pos.mpr ((mul_pos hT (hρpos j)).trans_le (hlower j))))
                (mC j) j (o j) (δ j)) ∧
              ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (η j)
                {x | 3 / 40 ≤ (r j)⁻¹ * dist x j ∧ (r j)⁻¹ * dist x j ≤ 11} ∧
              (∀ x y, |(η j x - (r j)⁻¹ * dist j x) - (η j y - (r j)⁻¹ * dist j y)| ≤
                εz * ((r j)⁻¹ * dist x y)) ∧
              Continuous (η j) ∧ IsOpen (O j) ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (η j) (O j) ∧
              η j ⁻¹' Icc (1 / 5 : ℝ) (9 / 10) ⊆ O j ∧
              (∀ x, |η j x - (r j)⁻¹ * dist x j| < e) ∧
              ∀ q ∈ η j ⁻¹' Icc (1 / 5 : ℝ) (9 / 10),
                Real.sqrt ((scaleMetric ((r j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr
                  ((mul_pos hT (hρpos j)).trans_le (hlower j))) 2) (g i)).inner q
                  (gradFun (scaleMetric ((r j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr
                    ((mul_pos hT (hρpos j)).trans_le (hlower j))) 2) (g i)) (η j) q)
                  (gradFun (scaleMetric ((r j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr
                    ((mul_pos hT (hρpos j)).trans_le (hlower j))) 2) (g i)) (η j) q)) ≤ 1 + εz) →
                scaledSplittingStratum.{u, 0} ρ hρpos β 0 ⊆ ⋃ j ∈ J₀, ball j (r j / 10) ∧
                ∃ L : ℝ, 0 ≤ L ∧
              (∀ j ∈ J₀,
                let ζi : X i → ℝ := fun x => annularCutoff cutoffProfile (η j x)
                let gr := scaleMetric ((r j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr
                  ((mul_pos hT (hρpos j)).trans_le (hlower j))) 2) (g i)
                ContMDiff I 𝓘(ℝ, ℝ) ∞ ζi ∧ (∀ x, ζi x ∈ Icc (0 : ℝ) 1) ∧
                (∀ x, η j x ∈ Icc (3 / 10 : ℝ) (4 / 5) → ζi x = 1) ∧
                tsupport ζi ⊆
                  {x | (1 / 5 - e) * r j < dist x j ∧ dist x j < (9 / 10 + e) * r j} ∧
                tsupport ζi ⊆ ball j (r j) ∧ HasCompactSupport ζi ∧
                (∀ q, Real.sqrt (gr.inner q (gradFun gr ζi q) (gradFun gr ζi q)) ≤ L * (1 + εz)) ∧
                ball j (r j / 10) ⊆ {x | η j x < 1 / 5}) ∧
            J₀.PairwiseDisjoint fun j =>
              tsupport fun x => annularCutoff cutoffProfile (η j x)) := by
  obtain ⟨a₂, ha₂, hG4⟩ :=
    eventually_simultaneous_local_cover_with_edge_collars_and_uniform_scale_thresholds.{uE, uH, u, v}
    (E := E) (H := H) (I := I) hdim
  refine ⟨a₂, ha₂, fun γ hγ hγ1 => ?_⟩
  obtain ⟨β₀, hβ₀, hβ₀a, hG4⟩ := hG4 γ hγ hγ1
  refine ⟨β₀, hβ₀, hβ₀a, fun βc γc hβc hβγ hγc hγc1 => ?_⟩
  obtain ⟨σ₀, hσ₀, Δ₀, hΔ₀, hG4⟩ := hG4 βc γc hβc hβγ hγc hγc1
  refine ⟨σ₀, hσ₀, Δ₀, hΔ₀, fun β₂ Δ hβ₂ hβ₂β₀ hβ₂small hΔ hΔ₀Δ => ?_⟩
  have hΔ1 : 1 ≤ Δ := by
    have h100 : 100 < 100 / β₂ := (lt_div_iff₀ hβ₂).mpr (by linarith)
    linarith
  obtain ⟨τ₀, hτ₀, bc₀, hbc₀, hG4⟩ := hG4 β₂ Δ hβ₂ hβ₂β₀ hβ₂small hΔ hΔ₀Δ
  refine ⟨τ₀, hτ₀, bc₀, hbc₀, fun σc ε μ τ hσc hσcσ₀ hσc1 hε hε1 hμ hμ1 hτ hττ₀ hθ s b' s' hs
    hssmall hsb' hss' hb'd hs'd hb'e hs'e => ?_⟩
  obtain ⟨a₀, ha₀, hG4⟩ := hG4 σc ε μ τ hσc.le hσcσ₀ hε hε1 hμ hμ1 hτ hττ₀ hθ s b' s' hs hssmall
    hsb' hss' hb'd hs'd hb'e hs'e
  obtain ⟨b₁, hb₁, hcoord⟩ :=
    exists_edge_coordinate_at_centre.{uE, uH, u, 0} (E := E) (H := H) (I := I) hΔ1 hμ hσc hσc1
  refine ⟨a₀, b₁, ha₀, hb₁, fun σ hσ hσa hση hσa₀ Λ hΛ hΛΔ hΛ44 hlam hbudget hend => ?_⟩
  obtain ⟨w₀, hw₀, hG4⟩ := hG4 σ hσ hσa hση hσa₀ Λ hΛ hΛΔ hΛ44 hlam hbudget hend
  refine ⟨w₀, hw₀, fun w hw hww hwc b hb hbs hbc hbb₁ hsource => ?_⟩
  obtain ⟨b₀, hb₀, hG4⟩ := hG4 w hw hww hwc b hb hbs hbc hsource
  refine ⟨b₀, hb₀, fun β hβ2 hβ1 hβ1b hβone hβ3 ζ hβζ hζone => ?_⟩
  obtain ⟨εz, δ', Λ', hεz, hδ', hΛ', hG4⟩ := hG4 β hβ2 hβ1 hβ1b hβone hβ3 ζ hβζ hζone
  refine ⟨εz, δ', Λ', hεz, hδ', hΛ', fun T V hT hTΛ hTV X mX _ _ _ g hmetric α hα hstand => ?_⟩
  filter_upwards [hG4 T V hT hTΛ hTV X g hmetric α hα hstand,
    hα.eventually_gt_atTop (2 * b⁻¹)] with i hi hαb
  obtain ⟨ρ, hρpos, hi⟩ := hi
  have hsecL := hi.2.2.2.1
  have hsecb : ∀ p : X i, ∀ z ∈ ball p (b⁻¹ * ρ p),
      SectionalBoundedBelowAt (g i) z (-(b / ρ p) ^ 2) := by
    intro p z hz
    have h := hsecL b⁻¹ (inv_pos.mpr hb) hαb p z hz
    have he : -((b⁻¹ * ρ p) ^ 2)⁻¹ = -(b / ρ p) ^ 2 := by
      rw [mul_pow, mul_inv, inv_pow, inv_inv, div_pow, div_eq_mul_inv, ← inv_pow]
    rwa [he] at h
  refine ⟨ρ, hρpos, hi.1, hi.2.1, hi.2.2.1, hsecL,
    hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1,
    hi.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.1, ?_⟩
  obtain ⟨J, hi⟩ := hi.2.2.2.2.2.2.2.2.2
  refine ⟨J, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, ?_⟩
  obtain ⟨Js, Je, hi⟩ := hi.2.2.2.2.2
  refine ⟨Js, Je, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1,
    hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1,
    hi.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.1,
    hi.2.2.2.2.2.2.2.2.2.2.1, ?_, hi.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hi.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  obtain ⟨F, hF0, hFL, hF⟩ := hi.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨F, hF0, hFL, fun p hp => ?_⟩
  obtain ⟨hval, Y, mY, q, Fp, Qn, hQn, hall⟩ := hF p hp
  exact ⟨hval, Y, mY, q, Fp, Qn, hQn,
    ⟨hcoord b hb hbb₁ (X i) (g i) (hmetric i) (ρ p) (hρpos p) p Y q Fp (hsecb p), hall⟩⟩

end DifferentialGeometry.Geometry.Collapse

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Comparison.Volume.Model
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Collapse

universe uE uH u v

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem eventually_edge_coordinates_with_analytic_data_and_curvature_modulus (hdim : Module.finrank ℝ E = 3)
    (K : ℕ) (A : ℝ → ℝ → ℝ)
    (hA : ∀ C v, 0 < C → 0 < v → v < 4 * Real.pi / 3 → 0 < A C v) :
    ∃ a₂ : ℝ, 0 < a₂ ∧ ∀ γ : ℝ, 0 < γ → γ < 1 / 10 → ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ ≤ a₂ ∧
      ∀ βc γc : ℝ, 0 < βc → βc < γc / 1000 → 0 < γc → γc < 1 / 100 →
      ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∃ Δ₀ : ℝ, 0 < Δ₀ ∧
      ∀ β₂ Δ : ℝ, 0 < β₂ → β₂ ≤ β₀ → β₂ < 1 / 100 → 100 / β₂ < Δ → Δ₀ ≤ Δ →
      ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ bc₀ : ℝ, 0 < bc₀ ∧
      ∀ σc ε μ τ : ℝ, 0 < σc → σc ≤ σ₀ → σc < 1 → 0 < ε → ε < 1 / 100 → 0 < μ → μ ≤ 1 / 1000000 →
        0 < τ → τ ≤ τ₀ → 140 * Real.sqrt τ < ε ^ 2 / 20 →
      ∀ s b' s' : ℝ, 0 < s → s < 1 / 100 → s < b' / 100000 → s < s' / 100000 →
        b' < 1 / (1000000 * Δ) → s' < 1 / (1000000 * Δ) →
        b' < τ * Δ / 1000000000 → s' < τ * Δ / 1000000000 → ∃ a₀ b₁ : ℝ, 0 < a₀ ∧ 0 < b₁ ∧
      ∀ σ : ℝ, 0 < σ → σ ≤ a₂ → σ ≤ threeSplittingExclusionThreshold.{u, 0} → σ ≤ a₀ →
      ∀ Λ : ℝ, 0 < Λ → Δ * Λ * 2000000 ≤ 1 / 100 → Λ < 1 / (1000000 * Δ) →
        100 * Δ * Λ ≤ 1 / 1000000 →
        2 * ε + 300 * Δ * Λ + Real.sqrt (504000 / Δ + 3780 * τ) < γc / 1000 →
        Λ < s' / (100000000 * Δ ^ 2) →
      ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w < w₀ → w < 4 * Real.pi / 3 →
      ∀ b : ℝ, 0 < b → b < s / 100000 → b < bc₀ → b < b₁ → 100 * Δ < b⁻¹ → ∃ b₀ : ℝ, 0 < b₀ ∧
      ∀ β : ℕ → ℝ, β 2 = β₂ → 0 < β 1 → β 1 < b₀ → β 1 < 1 →
        β 3 ≤ threeSplittingExclusionThreshold.{u, 0} →
      ∀ ζ : ℝ, β 1 < ζ → ζ < 1 →
      ∃ εz δ' Λ' : ℝ, 0 < εz ∧ 0 < δ' ∧ 0 < Λ' ∧
      ∀ T V : ℝ, 0 < T → 20 * Λ' ≤ T → T ≤ V →
      ∀ (X : ℕ → Type u) [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
        [∀ i, IsManifold I ∞ (X i)] [∀ i, CompactSpace (X i)]
        (g : ∀ i, SmoothRiemannianMetric I (X i)),
        (∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b)) →
        ∀ (α : ℕ → ℝ), Tendsto α atTop atTop →
        (∀ i (p : X i), ENNReal.ofReal (α i * Volume.firstVolumeScale (g i) p (α i)⁻¹) ≤
          CurvatureRadius.curvatureRadius (g i) p) →
        (∀ i (p : X i) v, 0 < v → v < 4 * Real.pi / 3 → (α i)⁻¹ ≤ v →
          ∀ C, 0 < C → C < α i → ∀ k ≤ K,
          ∀ y ∈ riemannianBallOf (g i) p (C * Volume.firstVolumeScale (g i) p v),
            curvatureDerivativeNorm (g i) k y ≤
              A C v * (Volume.firstVolumeScale (g i) p v ^ (k + 2))⁻¹) →
      ∀ᶠ i in atTop, ∃ ρ : X i → ℝ, ∃ hρpos : ∀ p, 0 < ρ p,
        ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧ LipschitzWith (Real.toNNReal Λ) ρ ∧
        (∀ p, Volume.firstVolumeScale (g i) p w / 2 < ρ p ∧
          ρ p < 2 * Volume.firstVolumeScale (g i) p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))) ∧
        (∀ p : X i,
          0 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ∧
          w / (2 * (1 + 2 * Λ⁻¹) ^ 3) / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ≤
            (DifferentialGeometry.Geometry.Measure.ballVolume (normalizedCenterMetric (g i) (ρ p) (hρpos p)) p 1).toReal ∧
          (∀ y ∈ riemannianBallOf (normalizedCenterMetric (g i) (ρ p) (hρpos p)) p (α i / 4),
            SectionalBoundedBelowAt (normalizedCenterMetric (g i) (ρ p) (hρpos p)) y
              (-((α i / 4) ^ 2)⁻¹)) ∧
          ∀ R, 0 < R → 2 * R + 2 < α i → ∀ k ≤ K,
            ∀ y ∈ riemannianBallOf (normalizedCenterMetric (g i) (ρ p) (hρpos p)) p R,
              curvatureDerivativeNorm (normalizedCenterMetric (g i) (ρ p) (hρpos p)) k y ≤
                (2 : ℝ) ^ (K + 2) * A (2 * R + 2) (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))) ∧
        ∃ Je : Set (X i), Je.Finite ∧
        (∀ j ∈ Je, @DifferentialGeometry.Geometry.Metric.Approximation.isEdgePoint.{u, 0} (X i)
          ((mX i).rescale (ρ j)⁻¹ (inv_pos.mpr (hρpos j))) j Δ b s) ∧
        (∀ a : X i, @DifferentialGeometry.Geometry.Metric.Approximation.isEdgePoint.{u, 0} (X i)
          ((mX i).rescale (ρ a)⁻¹ (inv_pos.mpr (hρpos a))) a Δ b s →
          ∃ j ∈ Je, dist a j < Δ * ρ j) ∧
        ∃ F : X i → ℝ, (∀ x, 0 ≤ F x) ∧ LipschitzWith (Real.toNNReal (1 + ε)) F ∧
          ∀ p ∈ Je, ∃ f : X i → ℝ, f p = 0 ∧
            (letI := (mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
            ball p (3 * Δ) ⊆ DifferentialGeometry.Geometry.Metric.Approximation.edgeDiskDomain p Δ (fun x => f x.val)
                (fun x => F x / ρ p) (fun x => ρ x / ρ p) ∧
              EqOn ((Subtype.val : ball p (100 * Δ) → X i).extend
                (fun x => edgeCoordinateProfile (f x.val / Δ) *
                  edgeHeightProfile (F x.val / ρ p / (Δ * (ρ x.val / ρ p)))) 0) 1
                (ball p (3 * Δ))) := by
  rcases eventually_simultaneous_local_cover_with_edge_coordinates_and_uniform_scale_thresholds.{uE, uH, u, 0}
    (E := E) (H := H) (I := I) hdim with ⟨a₂, ha₂, h⟩
  refine ⟨a₂, ha₂, ?_⟩
  intro γ hγ hγ1
  specialize h γ hγ hγ1
  rcases h with ⟨β₀, hβ₀, hβ₀a, h⟩
  refine ⟨β₀, hβ₀, hβ₀a, ?_⟩
  intro βc γc hβc hβγ hγc hγc1
  specialize h βc γc hβc hβγ hγc hγc1
  rcases h with ⟨σ₀, hσ₀, Δ₀, hΔ₀, h⟩
  refine ⟨σ₀, hσ₀, Δ₀, hΔ₀, ?_⟩
  intro β₂ Δ hβ₂ hβ₂β₀ hβ₂small hΔ hΔ₀Δ
  specialize h β₂ Δ hβ₂ hβ₂β₀ hβ₂small hΔ hΔ₀Δ
  rcases h with ⟨τ₀, hτ₀, bc₀, hbc₀, h⟩
  refine ⟨τ₀, hτ₀, bc₀, hbc₀, ?_⟩
  intro σc ε μ τ hσc hσcσ₀ hσc1 hε hε1 hμ hμ1 hτ hττ₀ hθ s b' s' hs
    hssmall hsb' hss' hb'd hs'd hb'e hs'e
  specialize h σc ε μ τ hσc hσcσ₀ hσc1 hε hε1 hμ hμ1 hτ hττ₀ hθ s b' s' hs
    hssmall hsb' hss' hb'd hs'd hb'e hs'e
  rcases h with ⟨a₀, b₁, ha₀, hb₁, h⟩
  refine ⟨a₀, b₁, ha₀, hb₁, ?_⟩
  intro σ hσ hσa hση hσa₀ Λ hΛ hΛΔ hΛ44 hlam hbudget hend
  specialize h σ hσ hσa hση hσa₀ Λ hΛ hΛΔ hΛ44 hlam hbudget hend
  rcases h with ⟨w₀, hw₀, h⟩
  refine ⟨w₀, hw₀, ?_⟩
  intro w hw hww hwc b hb hbs hbc hbb₁ hsource
  specialize h w hw hww hwc b hb hbs hbc hbb₁ hsource
  rcases h with ⟨b₀, hb₀, h⟩
  refine ⟨b₀, hb₀, ?_⟩
  intro β hβ2 hβ1 hβ1b hβone hβ3 ζ hβζ hζone
  specialize h β hβ2 hβ1 hβ1b hβone hβ3 ζ hβζ hζone
  rcases h with ⟨εz, δ', Λ', hεz, hδ', hΛ', h⟩
  refine ⟨εz, δ', Λ', hεz, hδ', hΛ', ?_⟩
  intro T V hT hTΛ hTV X mX cX manX compX g hmetric α hα hstand hder
  specialize h T V hT hTΛ hTV X g hmetric α hα hstand
  filter_upwards [h,
    eventually_simultaneous_analytic_data hdim g hmetric hα hstand K A hA hder hΛ hw hwc] with i hi
    han
  clear h
  rcases hi with ⟨ρ, hρpos, hρsm, hρlip, hρb, hrest⟩
  replace hrest := hrest.2.2.2.2.2.2
  rcases hrest with ⟨J, hJ⟩
  replace hJ := hJ.2.2.2.2.2
  rcases hJ with ⟨Js, Je, hJe⟩
  replace hJe := hJe.2.2.2.2.2
  have hJefin := hJe.1
  have hJeE := hJe.2.1
  have hJecovE := hJe.2.2.2.1
  have hcollar := hJe.2.2.2.2.2.2.1
  clear hJe
  rcases han with ⟨_, _, _, hdata⟩
  rcases hcollar with ⟨F, hF0, hFL, hF⟩
  refine ⟨ρ, hρpos, hρsm, hρlip, hρb, fun p => hdata p (ρ p) (hρpos p) (hρb p).2.le, Je, hJefin,
    hJeE, hJecovE, F, hF0, hFL, fun p hp => ?_⟩
  rcases hF p hp with ⟨-, Y, mY, q, Fp, Qn, -, hall⟩
  rcases hall with ⟨⟨f, O, -, hCO, hfs, hfp, hfL, hfv, hft⟩, hallf⟩
  let mR : MetricSpace (X i) := (mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
  exact ⟨f, hfp, (hallf f (hfs.mono (ball_subset_closedBall.trans hCO)) hfL
    (fun x hx => (hfv x hx).le) hft).1⟩

end DifferentialGeometry.Geometry.Collapse

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Comparison.Volume.Model
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Collapse

universe uE uH u v

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem edge_quality_lt_one_and_inv_bound {Δ b b' s : ℝ} (hΔ1 : 1 ≤ Δ) (hb : 0 < b)
    (hbs : b < s / 100000) (hsb' : s < b' / 100000) (hb'd : b' < 1 / (1000000 * Δ)) :
    b < 1 ∧ 300 * Δ + 2 < b⁻¹ := by
  have hb'pos : 0 < b' := by linarith only [hb, hbs, hsb']
  have hb'Δ : b' * (1000000 * Δ) < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hb'd
    exact hb'd
  have hbb' : b < b' / 10000000000 := by linarith only [hbs, hsb']
  have hkey : b * (300 * Δ + 2) < 1 := by
    nlinarith only [hΔ1, hb, hb'pos, hb'Δ,
      mul_lt_mul_of_pos_right hbb' (show 0 < 302 * Δ by positivity)]
  have hb1 : b < 1 := by nlinarith only [hkey, hΔ1, hb]
  refine ⟨hb1, ?_⟩
  rw [lt_inv_comm₀ (by positivity) hb, inv_eq_one_div, lt_div_iff₀ (by positivity)]
  linarith only [hkey]

theorem eventually_simultaneous_local_cover_with_regular_edge_slabs_and_curvature_modulus
    (hdim : Module.finrank ℝ E = 3) {σs : ℝ} (hσs : 0 < σs) (hσs1 : σs ≤ 1 / 100)
    (K : ℕ) (A : ℝ → ℝ → ℝ)
    (hA : ∀ C v, 0 < C → 0 < v → v < 4 * Real.pi / 3 → 0 < A C v) :
    ∃ a₂ : ℝ, 0 < a₂ ∧ ∀ γ : ℝ, 0 < γ → γ < 1 / 10 → ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ ≤ a₂ ∧
      ∀ βc γc : ℝ, 0 < βc → βc < γc / 1000 → 0 < γc → γc < 1 / 100 →
      ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∃ Δ₀ : ℝ, 0 < Δ₀ ∧
      ∀ β₂ Δ : ℝ, 0 < β₂ → β₂ ≤ β₀ → β₂ < 1 / 100 → 100 / β₂ < Δ → Δ₀ ≤ Δ →
      ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ bc₀ : ℝ, 0 < bc₀ ∧
      ∀ σc ε μ τ : ℝ, 0 < σc → σc ≤ σ₀ → σc < 1 → 0 < ε → ε < 1 / 100 → 0 < μ → μ ≤ 1 / 1000000 →
        0 < τ → τ ≤ τ₀ → 140 * Real.sqrt τ < ε ^ 2 / 20 →
      ∀ s b' s' : ℝ, 0 < s → s < 1 / 100 → s < b' / 100000 → s < s' / 100000 →
        b' < 1 / (1000000 * Δ) → s' < 1 / (1000000 * Δ) →
        b' < τ * Δ / 1000000000 → s' < τ * Δ / 1000000000 → ∃ a₀ b₁ : ℝ, 0 < a₀ ∧ 0 < b₁ ∧
      ∀ σ : ℝ, 0 < σ → σ ≤ a₂ → σ ≤ threeSplittingExclusionThreshold.{u, 0} → σ ≤ a₀ →
      ∀ Λ : ℝ, 0 < Λ → Δ * Λ * 2000000 ≤ 1 / 100 → Λ < 1 / (1000000 * Δ) →
        100 * Δ * Λ ≤ 1 / 1000000 →
        2 * ε + 300 * Δ * Λ + Real.sqrt (504000 / Δ + 3780 * τ) < γc / 1000 →
        Λ < s' / (100000000 * Δ ^ 2) →
      ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w < w₀ → w < 4 * Real.pi / 3 →
      ∀ b : ℝ, 0 < b → b < s / 100000 → b < bc₀ → b < b₁ → 100 * Δ < b⁻¹ → ∃ b₀ : ℝ, 0 < b₀ ∧
      ∀ β : ℕ → ℝ, β 2 = β₂ → 0 < β 1 → β 1 < b₀ → β 1 < 1 →
        β 3 ≤ threeSplittingExclusionThreshold.{u, 0} →
      ∀ ζ : ℝ, β 1 < ζ → ζ < 1 →
      ∃ εz δ' Λ' : ℝ, 0 < εz ∧ 0 < δ' ∧ 0 < Λ' ∧
      ∀ T V : ℝ, 0 < T → 20 * Λ' ≤ T → T ≤ V →
      ∀ (X : ℕ → Type u) [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
        [∀ i, IsManifold I ∞ (X i)] [∀ i, CompactSpace (X i)]
        (g : ∀ i, SmoothRiemannianMetric I (X i))
        (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
        (α : ℕ → ℝ), Tendsto α atTop atTop →
        (∀ i (p : X i), ENNReal.ofReal (α i * Volume.firstVolumeScale (g i) p (α i)⁻¹) ≤
          CurvatureRadius.curvatureRadius (g i) p) →
        (∀ i (p : X i) v, 0 < v → v < 4 * Real.pi / 3 → (α i)⁻¹ ≤ v →
          ∀ C, 0 < C → C < α i → ∀ k ≤ K,
          ∀ y ∈ riemannianBallOf (g i) p (C * Volume.firstVolumeScale (g i) p v),
            curvatureDerivativeNorm (g i) k y ≤
              A C v * (Volume.firstVolumeScale (g i) p v ^ (k + 2))⁻¹) →
      ∀ᶠ i in atTop, ∃ ρ : X i → ℝ, ∃ hρpos : ∀ p, 0 < ρ p,
        ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧ LipschitzWith (Real.toNNReal Λ) ρ ∧
        (∀ p, Volume.firstVolumeScale (g i) p w / 2 < ρ p ∧
          ρ p < 2 * Volume.firstVolumeScale (g i) p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))) ∧
        (∀ p : X i,
          0 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ∧
          w / (2 * (1 + 2 * Λ⁻¹) ^ 3) / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ≤
            (DifferentialGeometry.Geometry.Measure.ballVolume (normalizedCenterMetric (g i) (ρ p) (hρpos p)) p 1).toReal ∧
          (∀ y ∈ riemannianBallOf (normalizedCenterMetric (g i) (ρ p) (hρpos p)) p (α i / 4),
            SectionalBoundedBelowAt (normalizedCenterMetric (g i) (ρ p) (hρpos p)) y
              (-((α i / 4) ^ 2)⁻¹)) ∧
          ∀ R, 0 < R → 2 * R + 2 < α i → ∀ k ≤ K,
            ∀ y ∈ riemannianBallOf (normalizedCenterMetric (g i) (ρ p) (hρpos p)) p R,
              curvatureDerivativeNorm (normalizedCenterMetric (g i) (ρ p) (hρpos p)) k y ≤
                (2 : ℝ) ^ (K + 2) * A (2 * R + 2) (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))) ∧
        ∃ Js : Set (X i), Js.Finite ∧
          Js ⊆ {p | p ∈ scaledSplittingStratum.{u, 0} ρ hρpos β 1 ∧
              (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
                Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
                Nonempty (@DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox (X i) (WithLp 2 (ℝ × Z))
                  ((mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _ p
                  (WithLp.toLp 2 ((0 : ℝ), z)) (β 1)))} ∧
          Js.PairwiseDisjoint (fun j => ball j (Δ * ρ j / 3)) ∧
          (∀ p ∈ scaledSplittingStratum.{u, 0} ρ hρpos β 1,
              (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
                Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
                Nonempty (@DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox (X i) (WithLp 2 (ℝ × Z))
                  ((mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _ p
                  (WithLp.toLp 2 ((0 : ℝ), z)) (β 1))) →
            ∃ j ∈ Js, ball p (Δ * ρ p) ⊆ ball j (2 * (Δ * ρ j))) ∧
          (∀ x : X i, ((Js ∩ {j | x ∈ ball j (2000000 * (Δ * ρ j))}).ncard : ℝ) ≤
            modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (3 * 2000000 + 2 / 3) /
              modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (1 / 3)) ∧
          (∀ j ∈ Js, ∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
            (∀ y y' : Z, dist y y' ≤ 10 ^ 3 * Δ) ∧
            ∃ αs : @DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox (X i) (WithLp 2 (ℝ × Z))
                ((mX i).rescale (ρ j)⁻¹ (inv_pos.mpr (hρpos j))) _ j
                (WithLp.toLp 2 ((0 : ℝ), z)) (β 1),
            let hMc : CompleteSpace (X i) := complete_of_compact
            letI := (mX i).rescale (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
            letI := radialScaledBundle (g i) (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
            letI : IsContinuousRiemannianBundle E (fun x : X i => TangentSpace I x) :=
              Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos j)) 2) (g i)).toContinuousRiemannianMetric)
            letI : IsRiemannianManifold I (X i) :=
              radialScaledManifold (m := mX i) (g i) (hmetric i) (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
            letI : CompleteSpace (X i) :=
              ((mX i).rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρpos j))).mpr hMc
            let gR : SmoothRiemannianMetric I (X i) :=
              scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos j)) 2) (g i)
            have hnR : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := X i) gR := DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.isMetricNorm_of_riemannianBundle gR
            ∃ c : SlimChart gR hnR Δ σs αs,
              @ball (X i) (mX i).toPseudoMetricSpace j (2 * (Δ * ρ j)) ⊆
                (realSlabOpens (ball j (10 ^ 6 * Δ)) isOpen_ball c.coord
                  c.lipschitz.continuous.continuousOn (905 * 10 ^ 3 * Δ) : Set (X i)) ∩
                  {x | c.cutoff x = 1} ∧
              (∀ x ∈ @ball (X i) (mX i).toPseudoMetricSpace j (2 * (Δ * ρ j)),
                |c.coord x| < 3 * Δ) ∧
              tsupport c.cutoff ⊆ (realSlabOpens (ball j (10 ^ 6 * Δ)) isOpen_ball c.coord
                  c.lipschitz.continuous.continuousOn (905 * 10 ^ 3 * Δ) : Set (X i)) ∧
              tsupport c.cutoff ⊆
                @ball (X i) (mX i).toPseudoMetricSpace j (2000000 * (Δ * ρ j))) ∧
        ∃ Je : Set (X i), Je.Finite ∧
        (∀ j ∈ Je, @DifferentialGeometry.Geometry.Metric.Approximation.isEdgePoint.{u, 0} (X i)
          ((mX i).rescale (ρ j)⁻¹ (inv_pos.mpr (hρpos j))) j Δ b s) ∧
        (∀ a : X i, @DifferentialGeometry.Geometry.Metric.Approximation.isEdgePoint.{u, 0} (X i)
          ((mX i).rescale (ρ a)⁻¹ (inv_pos.mpr (hρpos a))) a Δ b s →
          ∃ j ∈ Je, dist a j < Δ * ρ j) ∧
        ∃ F : X i → ℝ, (∀ x, 0 ≤ F x) ∧ LipschitzWith (Real.toNNReal (1 + ε)) F ∧
          ∀ p ∈ Je, ∃ f : X i → ℝ, f p = 0 ∧
            (let hMc : CompleteSpace (X i) := complete_of_compact
            letI := (mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
            letI := radialScaledBundle (g i) (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
            letI : IsContinuousRiemannianBundle E (fun x : X i => TangentSpace I x) :=
              Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ p)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos p)) 2) (g i)).toContinuousRiemannianMetric)
            letI : IsRiemannianManifold I (X i) :=
              radialScaledManifold (m := mX i) (g i) (hmetric i) (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
            letI : CompleteSpace (X i) :=
              ((mX i).rescale_completeSpace_iff (ρ p)⁻¹ (inv_pos.mpr (hρpos p))).mpr hMc
            let gR : SmoothRiemannianMetric I (X i) :=
              scaleMetric ((ρ p)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos p)) 2) (g i)
            ∃ O : Set (X i), IsOpen O ∧ closedBall p (100 * Δ) ⊆ O ∧
              ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f O ∧
              ball p (3 * Δ) ⊆ DifferentialGeometry.Geometry.Metric.Approximation.edgeDiskDomain p Δ (fun x => f x.val)
                (fun x => F x / ρ p) (fun x => ρ x / ρ p) ∧
              EqOn ((Subtype.val : ball p (100 * Δ) → X i).extend
                (fun x => edgeCoordinateProfile (f x.val / Δ) *
                  edgeHeightProfile (F x.val / ρ p / (Δ * (ρ x.val / ρ p)))) 0) 1
                (ball p (3 * Δ)) ∧
              (∀ x ∈ ball p (100 * Δ), ∃ w : TangentSpace I x, gR.inner x w w = 1 ∧
                1 - b - σc < mvfderiv (I := I) f x w) ∧
              ∀ x ∈ ball p (100 * Δ), |f x| ≤ 10 * Δ → Δ / 10 ≤ F x / ρ p / (ρ x / ρ p) →
                F x / ρ p / (ρ x / ρ p) ≤ 10 * Δ →
                ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
                  (edgeReferenceCoordinates ![f, fun z => F z / ρ p / (ρ z / ρ p)])
                  (ball x (300 * (ρ x / ρ p))) ∧
                ∀ y ∈ ball x (100 * (ρ x / ρ p)), Function.Surjective (mvfderiv (I := I)
                  (edgeReferenceCoordinates ![f, fun z => F z / ρ p / (ρ z / ρ p)]) y)) := by
  obtain ⟨a₂, ha₂, h⟩ :=
    eventually_simultaneous_local_cover_with_edge_coordinates_and_uniform_scale_thresholds.{uE, uH, u, 0}
    (E := E) (H := H) (I := I) hdim
  refine ⟨a₂, ha₂, fun γ hγ hγ1 => ?_⟩
  obtain ⟨β₀, hβ₀, hβ₀a, h⟩ := h γ hγ hγ1
  refine ⟨β₀, hβ₀, hβ₀a, fun βc γc hβc hβγ hγc hγc1 => ?_⟩
  obtain ⟨σ₀, hσ₀, Δ₀, hΔ₀, h⟩ := h βc γc hβc hβγ hγc hγc1
  refine ⟨σ₀, hσ₀, Δ₀, hΔ₀, fun β₂ Δ hβ₂ hβ₂β₀ hβ₂small hΔ hΔ₀Δ => ?_⟩
  have hΔ1 : 1 ≤ Δ := by
    have h100 : 100 < 100 / β₂ :=
      (lt_div_iff₀ hβ₂).mpr (by linarith only [hβ₂small])
    linarith only [h100, hΔ]
  obtain ⟨βs₀, hβs₀, hslimc⟩ :=
    exists_slimChart_at_centre.{uE, uH, u, 0} (E := E) (H := H) (I := I) hΔ1 hσs hσs1
  obtain ⟨τ₀, hτ₀, bc₀, hbc₀, h⟩ := h β₂ Δ hβ₂ hβ₂β₀ hβ₂small hΔ hΔ₀Δ
  refine ⟨τ₀, hτ₀, bc₀, hbc₀, fun σc ε μ τ hσc hσcσ₀ hσc1 hε hε1 hμ hμ1 hτ hττ₀ hθ s b' s' hs
    hssmall hsb' hss' hb'd hs'd hb'e hs'e => ?_⟩
  obtain ⟨a₀, b₁, ha₀, hb₁, h⟩ := h σc ε μ τ hσc hσcσ₀ hσc1 hε hε1 hμ hμ1 hτ hττ₀ hθ s b' s' hs
    hssmall hsb' hss' hb'd hs'd hb'e hs'e
  refine ⟨a₀, b₁, ha₀, hb₁, fun σ hσ hσa hση hσa₀ Λ hΛ hΛΔ hΛ44 hlam hbudget hend => ?_⟩
  obtain ⟨w₀, hw₀, h⟩ := h σ hσ hσa hση hσa₀ Λ hΛ hΛΔ hΛ44 hlam hbudget hend
  refine ⟨w₀, hw₀, fun w hw hww hwc b hb hbs hbc hbb₁ hsource => ?_⟩
  obtain ⟨hb1, hbinv⟩ := edge_quality_lt_one_and_inv_bound hΔ1 hb hbs hsb' hb'd
  obtain ⟨b₀, hb₀, h⟩ := h w hw hww hwc b hb hbs hbc hbb₁ hsource
  refine ⟨min b₀ βs₀, lt_min hb₀ hβs₀, fun β hβ2 hβ1 hβ1b hβone hβ3 ζ hβζ hζone => ?_⟩
  have hβ1s : β 1 < βs₀ := hβ1b.trans_le (min_le_right _ _)
  obtain ⟨εz, δ', Λ', hεz, hδ', hΛ', h⟩ :=
    h β hβ2 hβ1 (hβ1b.trans_le (min_le_left _ _)) hβone hβ3 ζ hβζ hζone
  refine ⟨εz, δ', Λ', hεz, hδ', hΛ', fun T V hT hTΛ hTV X mX _ _ _ g hmetric α hα hstand hder =>
    ?_⟩
  filter_upwards [h T V hT hTΛ hTV X g hmetric α hα hstand,
    eventually_simultaneous_analytic_data hdim g hmetric hα hstand K A hA hder hΛ hw hwc,
    hα.eventually_gt_atTop (2 * (β 1)⁻¹)] with i hi han hαβ
  obtain ⟨ρ, hρpos, hi⟩ := hi
  have hρsm := hi.1
  have hρlip := hi.2.1
  have hρb := hi.2.2.1
  have hsecL := hi.2.2.2.1
  obtain ⟨J, hJ⟩ := hi.2.2.2.2.2.2.2.2.2
  obtain ⟨Js, Je, hSJ⟩ := hJ.2.2.2.2.2
  have hJsS := hSJ.2.1
  obtain ⟨-, -, -, hdata⟩ := han
  obtain ⟨F, hFdata⟩ := hSJ.2.2.2.2.2.2.2.2.2.2.2.1
  have hF := hFdata.2.2
  refine ⟨ρ, hρpos, hρsm, hρlip, hρb, fun p => hdata p (ρ p) (hρpos p) (hρb p).2.le, Js, hSJ.1,
    hJsS, hSJ.2.2.1, hSJ.2.2.2.1, hSJ.2.2.2.2.1, fun j hj => ?_, Je,
    hSJ.2.2.2.2.2.1, hSJ.2.2.2.2.2.2.1, hSJ.2.2.2.2.2.2.2.2.1, F, hFdata.1, hFdata.2.1,
    fun p hp => ?_⟩
  · obtain ⟨-, Z, mZ, z, hbdd, hdiam, ⟨αs⟩⟩ := hJsS hj
    have hD : ∀ y y' : Z, dist y y' ≤ 10 ^ 3 * Δ := fun y y' =>
      (dist_le_diam_of_mem hbdd (mem_univ y) (mem_univ y')).trans
        (by linarith only [hdiam])
    have hsecj : ∀ x ∈ ball j ((β 1)⁻¹ * ρ j),
        SectionalBoundedBelowAt (g i) x (-(β 1 / ρ j) ^ 2) := by
      intro x hx
      have hs := hsecL (β 1)⁻¹ (inv_pos.mpr hβ1) hαβ j x hx
      have he : -(((β 1)⁻¹ * ρ j) ^ 2)⁻¹ = -(β 1 / ρ j) ^ 2 := by
        rw [mul_pow, mul_inv, inv_pow, inv_inv, div_pow, div_eq_mul_inv, ← inv_pow]
      rwa [he] at hs
    exact ⟨Z, mZ, z, hD, αs,
      hslimc (β 1) hβ1 hβ1s (X i) (g i) (hmetric i) (ρ j) (hρpos j) j Z z hD αs hsecj⟩
  obtain ⟨Y, mY, q, Fp, Qn, hFp⟩ := (hF p hp).2
  have hall := hFp.2
  obtain ⟨f, O, hf⟩ := hall.1
  have hOo := hf.1
  have hCO := hf.2.1
  have hfs := hf.2.2.1
  have hfp := hf.2.2.2.1
  have hfL := hf.2.2.2.2.1
  have hfv := hf.2.2.2.2.2.1
  have hft := hf.2.2.2.2.2.2
  let mR : MetricSpace (X i) := (mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
  have htest := hall.2 f (hfs.mono (ball_subset_closedBall.trans hCO)) hfL
    (fun x hx => (hfv x hx).le) hft
  refine ⟨f, hfp, O, hOo, hCO, hfs, htest.1.1, htest.1.2,
    exists_unit_mvfderiv_gt_of_edge_test.{uE, uH, u, 0} (m := mX i) hΔ1 hb1 hbinv (X i) (g i)
      (hmetric i) (ρ p) (hρpos p) p Y q Fp f hft,
    fun x hx hfx hl hu => ?_⟩
  obtain ⟨hq, hband⟩ := htest.2 x hx hfx hl hu
  exact ⟨hband.2.1, hband.2.2.1⟩

end DifferentialGeometry.Geometry.Collapse

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Comparison.Volume.Model
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Collapse

universe uE uH u v

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem eventually_simultaneous_slim_cover_with_edge_coordinates_of_fixed_derivative_bounds
    (hdim : Module.finrank ℝ E = 3) {σs : ℝ} (hσs : 0 < σs) (hσs1 : σs ≤ 1 / 100)
    (K : ℕ) (A : ℝ → ℝ → ℝ)
    (hA : ∀ C v, 0 < C → 0 < v → v < 4 * Real.pi / 3 → 0 < A C v) :
    ∃ a₂ : ℝ, 0 < a₂ ∧ ∀ γ : ℝ, 0 < γ → γ < 1 / 10 → ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ ≤ a₂ ∧
      ∀ βc γc : ℝ, 0 < βc → βc < γc / 1000 → 0 < γc → γc < 1 / 100 →
      ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∃ Δ₀ : ℝ, 0 < Δ₀ ∧
      ∀ β₂ Δ : ℝ, 0 < β₂ → β₂ ≤ β₀ → β₂ < 1 / 100 → 100 / β₂ < Δ → Δ₀ ≤ Δ →
      ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ bc₀ : ℝ, 0 < bc₀ ∧
      ∀ σc ε μ τ : ℝ, 0 < σc → σc ≤ σ₀ → σc < 1 → 0 < ε → ε < 1 / 100 → 0 < μ → μ ≤ 1 / 1000000 →
        0 < τ → τ ≤ τ₀ → 140 * Real.sqrt τ < ε ^ 2 / 20 →
      ∀ s b' s' : ℝ, 0 < s → s < 1 / 100 → s < b' / 100000 → s < s' / 100000 →
        b' < 1 / (1000000 * Δ) → s' < 1 / (1000000 * Δ) →
        b' < τ * Δ / 1000000000 → s' < τ * Δ / 1000000000 → ∃ a₀ b₁ : ℝ, 0 < a₀ ∧ 0 < b₁ ∧
      ∀ σ : ℝ, 0 < σ → σ ≤ a₂ → σ ≤ threeSplittingExclusionThreshold.{u, 0} → σ ≤ a₀ →
      ∀ Λ : ℝ, 0 < Λ → Δ * Λ * 2000000 ≤ 1 / 100 → Λ < 1 / (1000000 * Δ) →
        100 * Δ * Λ ≤ 1 / 1000000 →
        2 * ε + 300 * Δ * Λ + Real.sqrt (504000 / Δ + 3780 * τ) < γc / 1000 →
        Λ < s' / (100000000 * Δ ^ 2) →
      ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w < w₀ → w < 4 * Real.pi / 3 →
      ∀ b : ℝ, 0 < b → b < s / 100000 → b < bc₀ → b < b₁ → 100 * Δ < b⁻¹ → ∃ b₀ : ℝ, 0 < b₀ ∧
      ∀ β : ℕ → ℝ, β 2 = β₂ → 0 < β 1 → β 1 < b₀ → β 1 < 1 →
        β 3 ≤ threeSplittingExclusionThreshold.{u, 0} →
      ∀ ζ : ℝ, β 1 < ζ → ζ < 1 →
      ∃ εz δ' Λ' : ℝ, 0 < εz ∧ 0 < δ' ∧ 0 < Λ' ∧
      ∀ T V : ℝ, 0 < T → 20 * Λ' ≤ T → T ≤ V →
      ∀ (X : ℕ → Type u) [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
        [∀ i, IsManifold I ∞ (X i)] [∀ i, CompactSpace (X i)]
        (g : ∀ i, SmoothRiemannianMetric I (X i))
        (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
        (α : ℕ → ℝ), Tendsto α atTop atTop →
        (∀ i (p : X i), ENNReal.ofReal (α i * Volume.firstVolumeScale (g i) p (α i)⁻¹) ≤
          CurvatureRadius.curvatureRadius (g i) p) →
        (∀ i (p : X i) v, 0 < v → v < 4 * Real.pi / 3 → (α i)⁻¹ ≤ v →
          ∀ C, 0 < C → C < α i → ∀ k ≤ K,
          ∀ y ∈ riemannianBallOf (g i) p (C * Volume.firstVolumeScale (g i) p v),
            curvatureDerivativeNorm (g i) k y ≤
              A C v * (Volume.firstVolumeScale (g i) p v ^ (k + 2))⁻¹) →
      ∀ᶠ i in atTop, ∃ ρ : X i → ℝ, ∃ hρpos : ∀ p, 0 < ρ p,
        ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧ LipschitzWith (Real.toNNReal Λ) ρ ∧
        (∀ p, Volume.firstVolumeScale (g i) p w / 2 < ρ p ∧
          ρ p < 2 * Volume.firstVolumeScale (g i) p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))) ∧
        (∀ p : X i,
          0 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ∧
          w / (2 * (1 + 2 * Λ⁻¹) ^ 3) / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ≤
            (DifferentialGeometry.Geometry.Measure.ballVolume (normalizedCenterMetric (g i) (ρ p) (hρpos p)) p 1).toReal ∧
          (∀ y ∈ riemannianBallOf (normalizedCenterMetric (g i) (ρ p) (hρpos p)) p (α i / 4),
            SectionalBoundedBelowAt (normalizedCenterMetric (g i) (ρ p) (hρpos p)) y
              (-((α i / 4) ^ 2)⁻¹)) ∧
          ∀ R, 0 < R → 2 * R + 2 < α i → ∀ k ≤ K,
            ∀ y ∈ riemannianBallOf (normalizedCenterMetric (g i) (ρ p) (hρpos p)) p R,
              curvatureDerivativeNorm (normalizedCenterMetric (g i) (ρ p) (hρpos p)) k y ≤
                (2 : ℝ) ^ (K + 2) * A (2 * R + 2) (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))) ∧
        ∃ Js : Set (X i), Js.Finite ∧
          Js ⊆ {p | p ∈ scaledSplittingStratum.{u, 0} ρ hρpos β 1 ∧
              (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
                Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
                Nonempty (@DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox (X i) (WithLp 2 (ℝ × Z))
                  ((mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _ p
                  (WithLp.toLp 2 ((0 : ℝ), z)) (β 1)))} ∧
          Js.PairwiseDisjoint (fun j => ball j (Δ * ρ j / 3)) ∧
          (∀ p ∈ scaledSplittingStratum.{u, 0} ρ hρpos β 1,
              (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
                Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
                Nonempty (@DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox (X i) (WithLp 2 (ℝ × Z))
                  ((mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _ p
                  (WithLp.toLp 2 ((0 : ℝ), z)) (β 1))) →
            ∃ j ∈ Js, ball p (Δ * ρ p) ⊆ ball j (2 * (Δ * ρ j))) ∧
          (∀ x : X i, ((Js ∩ {j | x ∈ ball j (2000000 * (Δ * ρ j))}).ncard : ℝ) ≤
            modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (3 * 2000000 + 2 / 3) /
              modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (1 / 3)) ∧
          (∀ j ∈ Js, ∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
            (∀ y y' : Z, dist y y' ≤ 10 ^ 3 * Δ) ∧
            ∃ αs : @DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox (X i) (WithLp 2 (ℝ × Z))
                ((mX i).rescale (ρ j)⁻¹ (inv_pos.mpr (hρpos j))) _ j
                (WithLp.toLp 2 ((0 : ℝ), z)) (β 1),
            let hMc : CompleteSpace (X i) := complete_of_compact
            letI := (mX i).rescale (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
            letI := radialScaledBundle (g i) (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
            letI : IsContinuousRiemannianBundle E (fun x : X i => TangentSpace I x) :=
              Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos j)) 2) (g i)).toContinuousRiemannianMetric)
            letI : IsRiemannianManifold I (X i) :=
              radialScaledManifold (m := mX i) (g i) (hmetric i) (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
            letI : CompleteSpace (X i) :=
              ((mX i).rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρpos j))).mpr hMc
            let gR : SmoothRiemannianMetric I (X i) :=
              scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos j)) 2) (g i)
            have hnR : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := X i) gR := DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.isMetricNorm_of_riemannianBundle gR
            ∃ c : SlimChart gR hnR Δ σs αs,
              @ball (X i) (mX i).toPseudoMetricSpace j (2 * (Δ * ρ j)) ⊆
                (realSlabOpens (ball j (10 ^ 6 * Δ)) isOpen_ball c.coord
                  c.lipschitz.continuous.continuousOn (905 * 10 ^ 3 * Δ) : Set (X i)) ∩
                  {x | c.cutoff x = 1} ∧
              (∀ x ∈ @ball (X i) (mX i).toPseudoMetricSpace j (2 * (Δ * ρ j)),
                |c.coord x| < 3 * Δ) ∧
              tsupport c.cutoff ⊆ (realSlabOpens (ball j (10 ^ 6 * Δ)) isOpen_ball c.coord
                  c.lipschitz.continuous.continuousOn (905 * 10 ^ 3 * Δ) : Set (X i)) ∧
              tsupport c.cutoff ⊆
                @ball (X i) (mX i).toPseudoMetricSpace j (2000000 * (Δ * ρ j))) ∧
        ∃ Je : Set (X i), Je.Finite ∧
        (∀ j ∈ Je, @DifferentialGeometry.Geometry.Metric.Approximation.isEdgePoint.{u, 0} (X i)
          ((mX i).rescale (ρ j)⁻¹ (inv_pos.mpr (hρpos j))) j Δ b s) ∧
        (∀ a : X i, @DifferentialGeometry.Geometry.Metric.Approximation.isEdgePoint.{u, 0} (X i)
          ((mX i).rescale (ρ a)⁻¹ (inv_pos.mpr (hρpos a))) a Δ b s →
          ∃ j ∈ Je, dist a j < Δ * ρ j) ∧
        ∃ F : X i → ℝ, (∀ x, 0 ≤ F x) ∧ LipschitzWith (Real.toNNReal (1 + ε)) F ∧
          ∀ p ∈ Je, ∃ f : X i → ℝ, f p = 0 ∧
            (letI := (mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
            ball p (3 * Δ) ⊆ DifferentialGeometry.Geometry.Metric.Approximation.edgeDiskDomain p Δ (fun x => f x.val)
                (fun x => F x / ρ p) (fun x => ρ x / ρ p) ∧
              EqOn ((Subtype.val : ball p (100 * Δ) → X i).extend
                (fun x => edgeCoordinateProfile (f x.val / Δ) *
                  edgeHeightProfile (F x.val / ρ p / (Δ * (ρ x.val / ρ p)))) 0) 1
                (ball p (3 * Δ))) := by
  obtain ⟨a₂, ha₂, h⟩ :=
    eventually_simultaneous_local_cover_with_edge_coordinates_and_uniform_scale_thresholds.{uE, uH, u, 0}
    (E := E) (H := H) (I := I) hdim
  refine ⟨a₂, ha₂, fun γ hγ hγ1 => ?_⟩
  obtain ⟨β₀, hβ₀, hβ₀a, h⟩ := h γ hγ hγ1
  refine ⟨β₀, hβ₀, hβ₀a, fun βc γc hβc hβγ hγc hγc1 => ?_⟩
  obtain ⟨σ₀, hσ₀, Δ₀, hΔ₀, h⟩ := h βc γc hβc hβγ hγc hγc1
  refine ⟨σ₀, hσ₀, Δ₀, hΔ₀, fun β₂ Δ hβ₂ hβ₂β₀ hβ₂small hΔ hΔ₀Δ => ?_⟩
  have hΔ1 : 1 ≤ Δ := by
    have hβ₂100 : β₂ ≤ 100 := hβ₂small.le.trans (by norm_num)
    exact ((le_div_iff₀ hβ₂).mpr (by simpa only [one_mul] using hβ₂100)).trans hΔ.le
  obtain ⟨βs₀, hβs₀, hslimc⟩ :=
    exists_slimChart_at_centre.{uE, uH, u, 0} (E := E) (H := H) (I := I) hΔ1 hσs hσs1
  obtain ⟨τ₀, hτ₀, bc₀, hbc₀, h⟩ := h β₂ Δ hβ₂ hβ₂β₀ hβ₂small hΔ hΔ₀Δ
  refine ⟨τ₀, hτ₀, bc₀, hbc₀, fun σc ε μ τ hσc hσcσ₀ hσc1 hε hε1 hμ hμ1 hτ hττ₀ hθ s b' s' hs
    hssmall hsb' hss' hb'd hs'd hb'e hs'e => ?_⟩
  obtain ⟨a₀, b₁, ha₀, hb₁, h⟩ := h σc ε μ τ hσc hσcσ₀ hσc1 hε hε1 hμ hμ1 hτ hττ₀ hθ s b' s' hs
    hssmall hsb' hss' hb'd hs'd hb'e hs'e
  refine ⟨a₀, b₁, ha₀, hb₁, fun σ hσ hσa hση hσa₀ Λ hΛ hΛΔ hΛ44 hlam hbudget hend => ?_⟩
  obtain ⟨w₀, hw₀, h⟩ := h σ hσ hσa hση hσa₀ Λ hΛ hΛΔ hΛ44 hlam hbudget hend
  refine ⟨w₀, hw₀, fun w hw hww hwc b hb hbs hbc hbb₁ hsource => ?_⟩
  obtain ⟨b₀, hb₀, h⟩ := h w hw hww hwc b hb hbs hbc hbb₁ hsource
  refine ⟨min b₀ βs₀, lt_min hb₀ hβs₀, fun β hβ2 hβ1 hβ1b hβone hβ3 ζ hβζ hζone => ?_⟩
  have hβ1s : β 1 < βs₀ := hβ1b.trans_le (min_le_right _ _)
  obtain ⟨εz, δ', Λ', hεz, hδ', hΛ', h⟩ :=
    h β hβ2 hβ1 (hβ1b.trans_le (min_le_left _ _)) hβone hβ3 ζ hβζ hζone
  refine ⟨εz, δ', Λ', hεz, hδ', hΛ', fun T V hT hTΛ hTV X mX _ _ _ g hmetric α hα hstand hder =>
    ?_⟩
  filter_upwards [h T V hT hTΛ hTV X g hmetric α hα hstand,
    eventually_simultaneous_analytic_data hdim g hmetric hα hstand K A hA hder hΛ hw hwc,
    hα.eventually_gt_atTop (2 * (β 1)⁻¹)] with i hi han hαβ
  obtain ⟨ρ, hρpos, hρ⟩ := hi
  have hρb := hρ.2.2.1
  have hsecL := hρ.2.2.2.1
  obtain ⟨_, hJ⟩ := hρ.2.2.2.2.2.2.2.2.2
  obtain ⟨Js, Je, hJs⟩ := hJ.2.2.2.2.2
  have hJsS := hJs.2.1
  have hJe := hJs.2.2.2.2.2
  have hdata := han.2.2.2
  obtain ⟨F, hF0, hFL, hF⟩ := hJe.2.2.2.2.2.2.1
  refine ⟨ρ, hρpos, hρ.1, hρ.2.1, hρb,
    fun p => hdata p (ρ p) (hρpos p) (hρb p).2.le, Js, hJs.1,
    hJsS, hJs.2.2.1, hJs.2.2.2.1, hJs.2.2.2.2.1, fun j hj => ?_,
    Je, hJe.1, hJe.2.1, hJe.2.2.2.1, F, hF0, hFL,
    fun p hp => ?_⟩
  · obtain ⟨Z, mZ, z, hbdd, hdiam, ⟨αs⟩⟩ := (hJsS hj).2
    have hD : ∀ y y' : Z, dist y y' ≤ 10 ^ 3 * Δ := by
      norm_num only
      exact fun y y' => (dist_le_diam_of_mem hbdd (mem_univ y) (mem_univ y')).trans hdiam.le
    have hsecj : ∀ x ∈ ball j ((β 1)⁻¹ * ρ j),
        SectionalBoundedBelowAt (g i) x (-(β 1 / ρ j) ^ 2) := by
      intro x hx
      have hs := hsecL (β 1)⁻¹ (inv_pos.mpr hβ1) hαβ j x hx
      have he : -(((β 1)⁻¹ * ρ j) ^ 2)⁻¹ = -(β 1 / ρ j) ^ 2 := by
        rw [mul_pow, mul_inv, inv_pow, inv_inv, div_pow, div_eq_mul_inv, ← inv_pow]
      rwa [he] at hs
    exact ⟨Z, mZ, z, hD, αs,
      hslimc (β 1) hβ1 hβ1s (X i) (g i) (hmetric i) (ρ j) (hρpos j) j Z z hD αs hsecj⟩
  obtain ⟨Y, mY, q, Fp, Qn, -, hall⟩ := (hF p hp).2
  obtain ⟨⟨f, O, -, hCO, hfs, hfp, hfL, hfv, hft⟩, hallf⟩ := hall
  let mR : MetricSpace (X i) := (mX i).rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
  exact ⟨f, hfp, (hallf f (hfs.mono (ball_subset_closedBall.trans hCO)) hfL
    (fun x hx => (hfv x hx).le) hft).1⟩

end DifferentialGeometry.Geometry.Collapse

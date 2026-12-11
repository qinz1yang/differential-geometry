module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLocalChartFamiliesOn
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPairData
public import DifferentialGeometry.Geometry.Metric.Covering.SupportPacking
public import DifferentialGeometry.Geometry.Metric.SupportComparisonLists
public import DifferentialGeometry.Geometry.Collapse.InducedVolumeComparison
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySupportTransport
public import DifferentialGeometry.Geometry.Metric.Approximation.StrongEdgeSelection
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.EdgeDiskCollarFamilySection
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRegionalEdgeDisk
public import DifferentialGeometry.Geometry.Collapse.StrongEdgeRiemannian

public section


set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Metric.Approximation DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem exists_regional_edgeDiskFamily {βc γc : ℝ} (hβc : 0 < βc) (hβγ : βc < γc / 1000)
    (hγc : 0 < γc) (hγc1 : γc < 1 / 100) (K : ℕ) (hK : 5 ≤ K) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∃ Δ₀ : ℝ, 0 < Δ₀ ∧
      ∀ β₂ Δ : ℝ, 0 < β₂ → β₂ < 1 / 100 → 100 / β₂ < Δ → Δ₀ ≤ Δ →
      ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ bc₀ : ℝ, 0 < bc₀ ∧
      ∀ σc ε μ τ : ℝ, 0 < σc → σc ≤ σ₀ → 0 < ε → ε < 1 / 100 → 0 < μ → μ ≤ 1 / 1000000 →
        0 < τ → τ ≤ τ₀ → 140 * Real.sqrt τ < ε ^ 2 / 20 → ε ≤ 1 / 10 ^ 8 → μ ≤ 1 / 10 ^ 8 →
      ∀ s b' s' : ℝ, 0 < s → s < 1 / 100 → s < b' / 100000 → s < s' / 100000 →
        b' < 1 / (1000000 * Δ) → s' < 1 / (1000000 * Δ) →
        b' < τ * Δ / 1000000000 → s' < τ * Δ / 1000000000 → ∃ a₀ b₁ : ℝ, 0 < a₀ ∧ 0 < b₁ ∧
      ∀ Λ : ℝ, 0 < Λ → Δ * Λ * 2000000 ≤ 1 / 100 → Λ < 1 / (1000000 * Δ) →
        100 * Δ * Λ ≤ 1 / 1000000 →
        2 * ε + 300 * Δ * Λ + Real.sqrt (504000 / Δ + 3780 * τ) < γc / 1000 →
        Λ < s' / (100000000 * Δ ^ 2) → 100 * Δ * Λ ≤ 1 / 10 ^ 8 →
      ∀ v : ℝ, 0 < v → ∀ Aprof : ℝ → ℝ, ∃ bd₀ : ℝ, 0 < bd₀ ∧
      ∀ b : ℝ, 0 < b → b < s / 100000 → b < bc₀ → b < b₁ → 100 * Δ < b⁻¹ → b < bd₀ →
      ∃ b₀ : ℝ, 0 < b₀ ∧
      ∀ (X : Type) [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompleteSpace X] [SigmaCompactSpace X] [ProperSpace X] [ConnectedSpace X]
        (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)),
        ManifoldOrientation (𝓡 3) X 3 →
        ∀ (ρ : X → ℝ) (hρpos : ∀ p, 0 < ρ p), ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ ρ →
        LipschitzWith (Real.toNNReal Λ) ρ →
      ∀ (β : ℕ → ℝ), β 2 = β₂ → β 1 < b₀ → ∀ {σ : ℝ}, σ ≤ a₀ →
      ∀ (U₁ U₂ Kc : Set X), IsCompact Kc → U₁ ⊆ Kc → U₂ ⊆ U₁ →
      (∀ p ∈ U₂, ∀ a, dist a p < Δ * ρ a → a ∈ U₁) →
      (∀ p ∈ U₂, ∃ (C : Type) (mC : MetricSpace C) (c : C), letI := mC
        CompleteSpace C ∧ ProperSpace C ∧ dimH (univ : Set C) ≤ 2 ∧
        Comparison.fourPointComparison 0 (univ : Set C) ∧
        (∀ a b : C, ∃ f : Icc (0 : ℝ) 1 → C, Continuous f ∧
          f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
          ∀ s t, dist (f s) (f t) = dist a b * dist s t) ∧
        Nonempty (@KleinerLottApproximation.KleinerLottApprox X C (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) mC p c σ)) →
      (∀ p ∈ U₁, ∀ z ∈ ball p (10000 * (Δ * ρ p)),
        Comparison.SectionalBoundedBelowAt g z (-(κ₀ / ρ p) ^ 2)) →
      (∀ p ∈ U₁, ∀ z ∈ ball p (b⁻¹ * ρ p), Comparison.SectionalBoundedBelowAt g z (-(b / ρ p) ^ 2)) →
      (∀ p ∈ U₁, ∀ y ∈ ball p (4 * (1 + 2 * 2000000 + 1 / 3) * Δ * ρ p),
        Comparison.SectionalBoundedBelowAt g y (-((4 * (1 + 2 * 2000000 + 1 / 3) * Δ * ρ p) ^ 2)⁻¹)) →
      (∀ p ∈ U₁, v ≤ (DifferentialGeometry.Geometry.Measure.ballVolume
        (Collapse.normalizedCenterMetric g (ρ p) (hρpos p)) p 1).toReal) →
      (∀ p ∈ U₁, ∀ R, 0 < R → R < b⁻¹ → ∀ k ≤ K,
        ∀ y ∈ riemannianBallOf (Collapse.normalizedCenterMetric g (ρ p) (hρpos p)) p R,
          curvatureDerivativeNorm (Collapse.normalizedCenterMetric g (ρ p) (hρpos p)) k y ≤ Aprof R) →
      ∃ F : Collapse.EdgeFamilyOn X g hmetric ρ hρpos β Δ σc μ b s b' s' ε γc βc U₁ U₂,
        (∀ j (hj : j ∈ F.centres),
          let c := F.chart j hj
          let A : Set X := closure
            {y | @isEdgePoint.{0, 0} X (mX.rescale (ρ y)⁻¹ (inv_pos.mpr (hρpos y))) y Δ b' s'}
          let hMc : CompleteSpace X := ‹CompleteSpace X›
          letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
          letI := Collapse.radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
          letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
            Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos j)) 2) g).toContinuousRiemannianMetric)
          letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
            Collapse.radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
          letI : CompleteSpace X :=
            (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρpos j))).mpr hMc
          (c.Qn j = 0 ∧
            (∀ x ∈ ball j (200 * Δ), ∀ y ∈ ball j (200 * Δ),
              (|dist (c.Qn x) (c.Qn y) - dist x y| ≤ τ * Δ)) ∧
            (∀ x ∈ ball j (200 * Δ), 0 ≤ (c.Qn x).snd) ∧
            (∀ z : WithLp 2 (ℝ × ℝ), (|z.fst| ≤ 100 * Δ) → z.snd ∈ Icc 0 (100 * Δ) →
              ∃ x ∈ ball j (200 * Δ), dist (c.Qn x) z ≤ τ * Δ) ∧
            (∀ a ∈ A ∩ ball j (190 * Δ), (c.Qn a).snd ≤ τ * Δ) ∧
            (∀ t : ℝ, (|t| ≤ 100 * Δ) → ∃ a ∈ A ∩ ball j (190 * Δ),
              dist (c.Qn a) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * Δ))) ∧
        (∀ j (hj : j ∈ F.centres),
          let c := F.chart j hj
          let Fs := F.smoothing
          let A : Set X := closure
            {y | @isEdgePoint.{0, 0} X (mX.rescale (ρ y)⁻¹ (inv_pos.mpr (hρpos y))) y Δ b' s'}
          let hMc : CompleteSpace X := ‹CompleteSpace X›
          letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
          letI := Collapse.radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
          letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
            Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos j)) 2) g).toContinuousRiemannianMetric)
          letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
            Collapse.radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
          letI : CompleteSpace X :=
            (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρpos j))).mpr hMc
          let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
            scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos j)) 2) g
          have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR
          ∃ P : Collapse.EdgeDiskCollarModel gR hnR Δ σc μ b γc βc A (fun x => ρ x / ρ j)
            (fun x => Fs x / ρ j), P.toEdgeChart = c) ∧
        ∀ j (hj : j ∈ F.centres),
          let c := F.chart j hj
          let Fs := F.smoothing
          let hMc : CompleteSpace X := ‹CompleteSpace X›
          letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
          letI := Collapse.radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
          letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
            Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos j)) 2) g).toContinuousRiemannianMetric)
          letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
            Collapse.radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
          letI : CompleteSpace X :=
            (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρpos j))).mpr hMc
          ∃ sec : Ioo (-(17 / 2 * Δ)) (17 / 2 * Δ) → X, Continuous sec ∧
            ∀ a : Ioo (-(17 / 2 * Δ)) (17 / 2 * Δ), c.coord (sec a) = a ∧
              Fs (sec a) / ρ j / (ρ (sec a) / ρ j) < Δ / 100 ∧ dist (sec a) j < 10 * Δ := by
  classical
  obtain ⟨σ₀, hσ₀, Δ₀, hΔ₀, hE⟩ :=
    exists_edgeDiskCollar_section_of_strong_edge_family hβc hβγ hγc hγc1
  refine ⟨min σ₀ (1 / 10 ^ 10), lt_min hσ₀ (by norm_num), Δ₀, hΔ₀,
    fun β₂ Δ hβ₂ hβ₂small hΔ hΔ₀Δ => ?_⟩
  have hΔ1 : 1 ≤ Δ := by
    have h100 : 100 < 100 / β₂ := (lt_div_iff₀ hβ₂).mpr (by linarith only [hβ₂small])
    linarith only [h100, hΔ]
  have hΔpos : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ1
  obtain ⟨τ₀, hτ₀, κ₀, hκ₀, bc₀, hbc₀, hE⟩ := hE Δ hΔ₀Δ hΔ1
  refine ⟨min τ₀ (1 / 10 ^ 30), lt_min hτ₀ (by norm_num), κ₀, hκ₀, bc₀, hbc₀,
    fun σc ε μ τ hσc hσcσ₀ hε hε1 hμ hμ1 hτ hττ₀ hθ hε8 hμ8 s b' s' hs hssmall hsb' hss' hb'd
      hs'd hb'e hs'e => ?_⟩
  obtain ⟨b₁, hb₁, hE⟩ := hE σc ε μ τ κ₀ s b' s' hσc (hσcσ₀.trans (min_le_left _ _))
    (hσcσ₀.trans (min_le_right _ _)) hε hε1 hε8 hμ hμ1 hμ8 hτ (hττ₀.trans (min_le_left _ _))
    (hττ₀.trans (min_le_right _ _)) hθ hκ₀.le le_rfl hb'd hs'd hb'e hs'e hsb' hss'
  obtain ⟨a₀, ha₀, hdens⟩ := Collapse.exists_strong_edge_density_riemannian.{0, 0, 0, 0}
    (I := 𝓘(ℝ, E3)) hβ₂ hβ₂small hΔ hs hssmall
  refine ⟨a₀, b₁, ha₀, hb₁, fun Λ hΛ hΛΔ hΛ44 hlam hbudget hend hΛ8 v hv Aprof => ?_⟩
  have hΛc : ((Real.toNNReal Λ : NNReal) : ℝ) = Λ := Real.coe_toNNReal _ hΛ.le
  obtain ⟨bd₀, hbd₀, hE⟩ := hE (Real.toNNReal Λ) (by rw [hΛc]; exact hlam)
    (by rw [hΛc]; exact hbudget) (by rw [hΛc]; exact hΛ44) (by rw [hΛc]; exact hend)
    (by rw [hΛc]; exact hΛ8) K hK 1 v one_pos hv Aprof
  refine ⟨bd₀, hbd₀, fun b hb hbs hbc hbb₁ hsource hbd => ?_⟩
  have hb100 : b < 1 / 100 := by
    have h1 : 100 < b⁻¹ := lt_of_le_of_lt (by linarith only [hΔ1]) hsource
    have h2 := (lt_inv_comm₀ (by norm_num) hb).mp h1
    linarith only [h2]
  have hE := hE b hb hbc hbb₁ hbd hb100 hsource hbs
  obtain ⟨b₀, hb₀, hdens⟩ := hdens b hb hb100
  refine ⟨b₀, hb₀, fun X mX _ _ _ _ _ _ g hmetric o ρ hρpos hρsm hρlip β hβ2 hβ1 σ hσa₀ U₁ U₂ Kc
    hKc hU₁ hU₂ hmargin hmodel hsecκ hsecb hsecM hvol0 hder0 => ?_⟩
  let instRB : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E3) x) := ⟨g.toRiemannianMetric⟩
  have instCRB : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle (g.toContinuousRiemannianMetric)
  have instRM : IsRiemannianManifold 𝓘(ℝ, E3) X := by
    constructor
    intro a b
    change edist a b = riemannianEDistOf g a b
    rw [edist_dist, hmetric]
  have hEnorm : IsMetricNorm (I := 𝓘(ℝ, E3)) g := isMetricNorm_of_riemannianBundle g
  have instM1 : IsManifold 𝓘(ℝ, E3) 1 X := IsManifold.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  have instT2 : T2Space (TangentBundle 𝓘(ℝ, E3) X) := inferInstance
  have hsmall : ((Real.toNNReal Λ : NNReal) : ℝ) * Δ ≤ 1 / 100 := by
    rw [hΛc]
    linarith only [hΛΔ]
  let Es : Set X := {a | a ∈ U₁ ∧
    @isEdgePoint.{0, 0} X (mX.rescale (ρ a)⁻¹ (inv_pos.mpr (hρpos a))) a Δ b s}
  let N : Set X := {p | p ∈ U₂ ∧ p ∈ SplittingRankStrata.scaledSplittingStratum.{0, 0} ρ hρpos β 1 ∧
    ¬ (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
      Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
      Nonempty (@KleinerLottApproximation.KleinerLottApprox X (WithLp 2 (ℝ × Z))
        (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _ p (WithLp.toLp 2 ((0 : ℝ), z)) (β 1)))}
  have hN : ∀ p ∈ N, ∃ q ∈ Es, dist p q < Δ * ρ q := by
    rintro p ⟨hpU, hpS, hns⟩
    obtain ⟨C, mC, c, hCc, -, hCdim, hCcomp, hCseg, hf⟩ := hmodel p hpU
    have hnonslim : letI := mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
        ∀ (A : Type) [MetricSpace A] (a : A), Bornology.IsBounded (univ : Set A) →
          diam (univ : Set A) < 1000 * Δ →
          ¬ Nonempty (KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), a)) (β 1)) := by
      intro A mA a hbdd hdiam hne
      exact hns ⟨A, mA, a, hbdd, hdiam, hne⟩
    obtain ⟨a, ha, hd⟩ := (hdens X g hmetric (Real.toNNReal Λ) ρ hρpos hρlip
      (by rw [hΛc]; exact hΛ44) β hβ2 hβ1 p hpS hnonslim C c σ hCseg hCdim hCcomp hσa₀ hf).1
    exact ⟨a, ⟨hmargin p hpU a hd, ha⟩, by rwa [dist_comm]⟩
  obtain ⟨Je, hJeE, hJefin, hJedisj, hcov, hcovE⟩ :=
    exists_finite_strong_edge_selection_of_compact_envelope hKc (E := Es) (N := N) (W := ∅)
      (fun a ha => hU₁ ha.1) hρlip hρpos hΔ1 hsmall hN (fun p hp => absurd hp (notMem_empty p))
  have hJeU : ∀ j ∈ Je, j ∈ U₁ := fun j hj => (hJeE hj).1
  have hJeS : ∀ j ∈ Je,
      @isEdgePoint.{0, 0} X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρpos j))) j Δ b s :=
    fun j hj => (hJeE hj).2
  have hbudgetM : ((Real.toNNReal Λ : NNReal) : ℝ) * (2000000 * Δ) ≤ 1 / 4 := by
    rw [hΛc]
    linarith only [hΛΔ]
  rcases Je.eq_empty_or_nonempty with hJe | hJne
  · subst Je
    exact ⟨{ centres := ∅
             finite_centres := hJefin
             centres_subset := hJeU
             strong := hJeS
             disjoint_centres := hJedisj
             covers_strong := fun a ha hE => hcovE a ⟨ha, hE⟩
             covers_nonslim := fun p hp hns => hcov p (Or.inl ⟨hp.1, hp.2, hns⟩)
             multiplicity := fun x => Collapse.ncard_disjoint_family_balls_le_proper g hEnorm
               finrank_euclideanSpace_fin hρlip hρpos hΔpos hbudgetM hJefin hJedisj
               (fun j hj => hsecM j (hJeU j hj)) x
             smoothing := fun _ => 0
             smoothing_nonneg := fun _ => le_rfl
             lipschitz_smoothing := (LipschitzWith.const (0 : ℝ)).weaken bot_le
             smoothing_value := fun p hp => (notMem_empty p hp).elim
             chart := fun j hj => (notMem_empty j hj).elim
             chart_center := fun j hj => (notMem_empty j hj).elim },
      fun j hj => (notMem_empty j hj).elim,
      fun j hj => (notMem_empty j hj).elim,
      fun j hj => (notMem_empty j hj).elim⟩
  have hcentre := fun p (hp : p ∈ hJefin.toFinset) =>
    Collapse.normalized_volume_and_derivatives g hEnorm (p := p) (b := b) (hρpos p) (K := K) Aprof
      (hvol0 p (hJeU p (hJefin.mem_toFinset.mp hp)))
      (hder0 p (hJeU p (hJefin.mem_toFinset.mp hp)))
  obtain ⟨F, hF0, hFL, hFc⟩ := hE X g hEnorm o ρ hρpos hJefin.toFinset
    (by rw [Set.Finite.toFinset_nonempty]; exact hJne)
    (fun p hp => hJeS p (hJefin.mem_toFinset.mp hp))
    (fun p hp => hsecκ p (hJeU p (hJefin.mem_toFinset.mp hp)))
    (fun p hp => hsecb p (hJeU p (hJefin.mem_toFinset.mp hp))) hρlip hρsm hcentre
  have hF := fun p (hp : p ∈ Je) => hFc p (hJefin.mem_toFinset.mpr hp)
  have hecent := fun j (hj : j ∈ Je) => (hF j hj).2
  let ec := fun j (hj : j ∈ Je) => Classical.choose (hecent j hj)
  have hec := fun j (hj : j ∈ Je) => Classical.choose_spec (hecent j hj)
  refine ⟨{ centres := Je
            finite_centres := hJefin
            centres_subset := hJeU
            strong := hJeS
            disjoint_centres := hJedisj
            covers_strong := fun a ha hE => hcovE a ⟨ha, hE⟩
            covers_nonslim := fun p hp hns => hcov p (Or.inl ⟨hp.1, hp.2, hns⟩)
            multiplicity := fun x => Collapse.ncard_disjoint_family_balls_le_proper g hEnorm
              finrank_euclideanSpace_fin hρlip hρpos hΔpos hbudgetM hJefin hJedisj
              (fun j hj => hsecM j (hJeU j hj)) x
            smoothing := F
            smoothing_nonneg := hF0
            lipschitz_smoothing := hFL
            smoothing_value := fun p hp => (hF p hp).1
            chart := ec
            chart_center := fun j hj => (hec j hj).1 },
    fun j hj => (hec j hj).2.1, fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨P, hP, -⟩ := (hec j hj).2.2
    exact ⟨P, hP⟩
  · obtain ⟨-, -, sec, hsc, hsec⟩ := (hec j hj).2.2
    exact ⟨sec, hsc, hsec⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport

module

public import DifferentialGeometry.Analysis.Order.ENNRealMargin
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCollapseFourFamilyCover
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport.BoundaryLocalChartFamilySuccessor
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCollar
public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeightSupport
public import DifferentialGeometry.Geometry.Collapse.BoundaryCloud.CollarSupportGeometry
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCollapseEstimates

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

theorem boundary_support_lists_successor
    {σs : ℝ} (hσs : 0 < σs) (hσs1 : σs ≤ 1 / 100) (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) :
    ∃ δStar : ℝ, 0 < δStar ∧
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
      ∀ σ : ℝ, 0 < σ → σ ≤ a₂ → σ ≤ Collapse.threeSplittingExclusionThreshold.{0, 0} → σ ≤ a₀ →
      ∀ Λ : ℝ, 0 < Λ → Δ * Λ * 2000000 ≤ 1 / 100 → Λ < 1 / (1000000 * Δ) →
        100 * Δ * Λ ≤ 1 / 1000000 →
        2 * ε + 300 * Δ * Λ + Real.sqrt (504000 / Δ + 3780 * τ) < γc / 1000 →
        Λ < s' / (100000000 * Δ ^ 2) →
      ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w < w₀ → w < 4 * Real.pi / 3 →
      ∀ b : ℝ, 0 < b → b < s / 100000 → b < bc₀ → b < b₁ → 100 * Δ < b⁻¹ → ∃ b₀ : ℝ, 0 < b₀ ∧
      ∀ β : ℕ → ℝ, β 2 = β₂ → 0 < β 1 → β 1 < b₀ → β 1 < 1 →
        β 3 ≤ Collapse.threeSplittingExclusionThreshold.{0, 0} → β 1 ^ 3 * (1000000 * Δ) < 1 →
      ∀ ζ : ℝ, β 1 < ζ → ζ < 1 →
      ∀ εB : ℝ, 0 < εB → εB ≤ 1 / 1000 → εB ≤ β 1 ^ 2 / 1000 →
      ∃ εr δ' Λ' : ℝ, 0 < εr ∧ εr < 1 / 4 ∧ 0 < δ' ∧ 0 < Λ' ∧
      ∀ T : ℝ, 0 < T → 20 * Λ' ≤ T → ∀ e : ℝ, 0 < e → e < 1 / 40 →
      ∀ Lmax : ℝ, 0 < Lmax →
      ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δStar →
      ∀ (W : ℕ → CompactCarrier.{0}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, Collapse.NearlyCuspidalBoundary (W n) (g n) K (Collapse.boundaryCounterexampleRatio δ₀ (n + 1))),
        (∀ n, Collapse.boundaryVolumeCollapsed (W n) (g n) (Collapse.boundaryCounterexampleRatio δ₀ (n + 1))) →
        (∀ n, curvatureDerivativesControlled (g n) K A (Collapse.boundaryCounterexampleRatio δ₀ (n + 1))) →
      ∃ V : ℝ, T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < δ' ∧ ∀ᶠ n in atTop,
        ∃ P : Collapse.BoundaryCollarWithProductOrSeparation (W n) (g n) K A (Collapse.boundaryCounterexampleRatio δ₀ (n + 1)) εB,
        P.cusp = B n ∧
        ∃ ρ : (W n).Carrier → ℝ, ∃ hρpos : ∀ p, 0 < ρ p,
          ContMDiff (W n).model 𝓘(ℝ, ℝ) ∞ ρ ∧
          (∀ x y, ENNReal.ofReal |ρ x - ρ y| ≤ ENNReal.ofReal Λ * riemannianEDistOf (g n) x y) ∧
          (∀ p, Comparison.Volume.firstVolumeScale (g n) p w / 2 < ρ p ∧
            ρ p < 2 * Comparison.Volume.firstVolumeScale (g n) p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))) ∧
          (∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
            ρ ((P.cusp.collar i).toFun q) ≤ β 1 ^ 3 / 2000) ∧
          letI := DifferentialGeometry.Geometry.Boundary.interiorCharted (W n)
          haveI := DifferentialGeometry.Geometry.Boundary.interiorManifold (W n)
          ∃ _ : ConnectedSpace ((W n).pieceInterior ⊤),
          ∃ ĝ : SmoothRiemannianMetric 𝓘(ℝ, E3) ((W n).pieceInterior ⊤),
          ∃ O : Set ((W n).pieceInterior ⊤), IsOpen O ∧
            {x : (W n).pieceInterior ⊤ | ENNReal.ofReal 4 ≤ Collapse.distanceToBoundary (W n) (g n) x} ⊆ O ∧
            (∀ x ∈ O, ĝ.inner x = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric (W n) (g n) ⊤).inner x) ∧
            (∀ (x : (W n).pieceInterior ⊤) (v : TangentSpace 𝓘(ℝ, E3) x),
              (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric (W n) (g n) ⊤).inner x v v ≤ ĝ.inner x v v) ∧
            letI := inducedMetricSpace ĝ
            ∃ _ : CompleteSpace ((W n).pieceInterior ⊤),
            ∃ F : Collapse.LocalChartFamilyWithZeroModelsOn ((W n).pieceInterior ⊤) ĝ (inducedMetricSpace_hmetric ĝ)
                (fun x => ρ x) (fun x => hρpos x) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
                T V {x | ENNReal.ofReal 10 < Collapse.distanceToBoundary (W n) (g n) x}
                {x | ENNReal.ofReal 20 ≤ Collapse.distanceToBoundary (W n) (g n) x},
              (∀ x : (W n).pieceInterior ⊤,
                ENNReal.ofReal 5 < Collapse.distanceToBoundary (W n) (g n) x →
                scaledSplittingRank.{0, 0} (fun y : (W n).pieceInterior ⊤ => ρ y)
                    (fun y => hρpos y) β x =
                  @scaledSplittingRank.{0, 0} (W n).Carrier (inducedMetricSpace (g n)) ρ hρpos β
                    x) ∧
              (∀ j : (W n).pieceInterior ⊤,
                ENNReal.ofReal 10 < Collapse.distanceToBoundary (W n) (g n) j →
                Subtype.val '' Metric.ball j
                    (4 * (2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * ρ j) =
                  riemannianBallOf (g n) j.val
                    (4 * (2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * ρ j) ∧
                ∀ y ∈ Metric.ball j ((2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * ρ j),
                  ∀ z ∈ Metric.ball j ((2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * ρ j),
                    riemannianEDistOf (g n) y.val z.val = edist y z) ∧
              (letI := F.instMetricN
              letI := F.instChartedN
              letI := F.instMetricC
              (∀ z (hz : z ∈ F.zero.centres),
                Subtype.val '' Metric.ball z (F.zero.zero z hz).radius =
                  riemannianBallOf (g n) z.val (F.zero.zero z hz).radius) ∧
              (∀ j ∈ F.edge.centres, ∀ x ∈ Metric.ball j (200 * Δ * ρ j),
                Metric.infDist x (closure {y : (W n).pieceInterior ⊤ |
                    @DifferentialGeometry.Geometry.Metric.Approximation.isEdgePoint.{0, 0} _ ((inducedMetricSpace ĝ).rescale (ρ y)⁻¹
                      (inv_pos.mpr (hρpos y))) y Δ b' s'}) =
                  @Metric.infDist (W n).Carrier (inducedMetricSpace (g n)).toPseudoMetricSpace
                    x.val (@closure (W n).Carrier _ {y : (W n).Carrier |
                      @DifferentialGeometry.Geometry.Metric.Approximation.isEdgePoint.{0, 0} _ ((inducedMetricSpace (g n)).rescale (ρ y)⁻¹
                        (inv_pos.mpr (hρpos y))) y Δ b' s'})) ∧
              (∀ x : (W n).pieceInterior ⊤,
                ENNReal.ofReal 35 ≤ Collapse.distanceToBoundary (W n) (g n) x →
                (∃ z, ∃ hz : z ∈ F.zero.centres,
                  x ∈ Metric.ball z ((F.zero.zero z hz).radius / 10)) ∨
                (∃ j ∈ F.circle.centres, x ∈ Metric.ball j (2 * ρ j)) ∨
                (∃ j ∈ F.slim.centres, x ∈ Metric.ball j (2 * (Δ * ρ j))) ∨
                ∃ j ∈ F.edge.centres, dist x j < 2 * Δ * ρ j) ∧
              ((∃ (i j : Fin P.cusp.count), i ≠ j ∧
                ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) (W n).model (Topology.Torus × Icc (0 : ℝ) 1)
                  (W n).Carrier ∞,
                  (∀ p, D p ∈ P.cusp.component i ↔ p.2.1 = 0) ∧
                    ∀ p, D p ∈ P.cusp.component j ↔ p.2.1 = 1) ∨
              ((∀ i j : Fin P.cusp.count, i ≠ j →
                Disjoint ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
                  ((P.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}) ∧
                Disjoint {x | P.level i x ≤ 90} {y | P.level j y ≤ 90} ∧
                ∀ x y, P.level i x ≤ 90 → P.level j y ≤ 90 →
                  ENNReal.ofReal 1 ≤ riemannianEDistOf (g n) x y) ∧
              (∀ z (hz : z ∈ F.zero.centres) (i : Fin P.cusp.count),
                Disjoint (riemannianBallOf (g n) z.val (F.zero.zero z hz).radius)
                  ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})) ∧
              Disjoint (⋃ z, ⋃ hz : z ∈ F.zero.centres,
                  riemannianBallOf (g n) z.val (F.zero.zero z hz).radius)
                (⋃ i, tsupport (P.toBoundaryCollar.block i)) ∧
              ∀ (p : (W n).Carrier) (C : ℝ), C ≤ 95 / 100 * (1000000 * Δ) →
                ∀ bb : Fin P.cusp.count,
                (∃ x ∈ tsupport (P.toBoundaryCollar.block bb),
                  riemannianEDistOf (g n) p x < ENNReal.ofReal (C * ρ p)) →
                ρ p < β 1 ^ 3 / 500 ∧
                (∀ y ∈ riemannianBallOf (g n) p (C * ρ p), ∃ q ∈ cuspDomain,
                  (P.cusp.collar bb).toFun q = y ∧ 19 < q.2.val 0 ∧ q.2.val 0 < 91 ∧
                  19 < P.height bb y ∧ P.height bb y < 91) ∧
                (∀ bb' : Fin P.cusp.count, (∃ x ∈ tsupport (P.toBoundaryCollar.block bb'),
                  riemannianEDistOf (g n) p x < ENNReal.ofReal (C * ρ p)) → bb' = bb) ∧
                ∀ z (hz : z ∈ F.zero.centres),
                  Disjoint (riemannianBallOf (g n) p (C * ρ p))
                    (riemannianBallOf (g n) z.val (F.zero.zero z hz).radius)))) := by
  obtain ⟨δ2, hδ2, a₂, ha₂, hT2⟩ :=
    eventually_nonempty_boundaryLocalChartFamily_successor hσs hσs1 K hK A hA
  obtain ⟨δP, hδP, hpair⟩ := Collapse.volume_and_curvature_data_at_scale.{0}
  obtain ⟨δC, hδC, hcurv⟩ := Collapse.standing_inequality_and_derivative_bounds.{0}
  refine ⟨min δ2 (min δP δC), lt_min hδ2 (lt_min hδP hδC), a₂, ha₂, fun γ hγ hγ1 => ?_⟩
  specialize hT2 γ hγ hγ1
  rcases hT2 with ⟨β₀, hβ₀, hβ₀a, hT2⟩
  refine ⟨β₀, hβ₀, hβ₀a, fun βc γc hβc hβγ hγc hγc1 => ?_⟩
  specialize hT2 βc γc hβc hβγ hγc hγc1
  rcases hT2 with ⟨σ₀, hσ₀, Δ₀, hΔ₀, hT2⟩
  refine ⟨σ₀, hσ₀, Δ₀, hΔ₀, fun β₂ Δ hβ₂ hβ₂β₀ hβ₂small hΔ hΔ₀Δ => ?_⟩
  have hΔpos : 0 < Δ := lt_trans (div_pos (by norm_num) hβ₂) hΔ
  specialize hT2 β₂ Δ hβ₂ hβ₂β₀ hβ₂small hΔ hΔ₀Δ
  rcases hT2 with ⟨τ₀, hτ₀, bc₀, hbc₀, hT2⟩
  refine ⟨τ₀, hτ₀, bc₀, hbc₀, fun σc ε μ τ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 s b' s' i1 i2 i3 i4 i5
    i6 i7 i8 => ?_⟩
  specialize hT2 σc ε μ τ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 s b' s' i1 i2 i3
    i4 i5 i6 i7 i8
  rcases hT2 with ⟨a₀, b₁, ha₀, hb₁, hT2⟩
  refine ⟨a₀, b₁, ha₀, hb₁, fun σ j1 j2 j3 j4 Λ hΛ k1 k2 k3 k4 k5 => ?_⟩
  specialize hT2 σ j1 j2 j3 j4 Λ hΛ k1 k2 k3 k4 k5
  rcases hT2 with ⟨w₀, hw₀, hT2⟩
  refine ⟨w₀, hw₀, fun w hw hww hwc b hb l1 l2 l3 l4 => ?_⟩
  specialize hT2 w hw hww hwc b hb l1 l2 l3 l4
  rcases hT2 with ⟨b₀, hb₀, hT2⟩
  refine ⟨b₀, hb₀, fun β hβ2 hβ1 hβ1b hβ11 hβ3 hreq ζ hζ1 hζ2 εB hεB hεB1 hεBβ => ?_⟩
  specialize hT2 β hβ2 hβ1 hβ1b hβ11 hβ3 ζ hζ1 hζ2
  rcases hT2 with ⟨εr, δ', Λ', hεr, hεr1, hδ', hΛ', hT2⟩
  refine ⟨εr, δ', Λ', hεr, hεr1, hδ', hΛ', fun T hT hTΛ e he he1 Lmax hLmax δ₀ hδ₀ hδ₀S W _ g B
    hcoll hder => ?_⟩
  specialize hT2 T hT hTΛ e he he1 Lmax hLmax δ₀ hδ₀
    (hδ₀S.trans (min_le_left _ _)) W g B hcoll hder
  rcases hT2 with ⟨V, hTV, δ, hδ, hδδ', hev⟩
  refine ⟨V, hTV, δ, hδ, hδδ', ?_⟩
  have hV0 : 0 ≤ V := hT.le.trans hTV
  obtain ⟨hw', hw'c⟩ := Collapse.volume_bounds hΛ hw hwc
  have hβsq : 0 < β 1 ^ 2 / 1000 := div_pos (pow_pos hβ1 2) (by norm_num)
  have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have htail : ∀ᶠ n : ℕ in atTop,
      (3 : ℝ) ≤ (n : ℝ) ∧
      ((w / (2 * (1 + 2 * Λ⁻¹) ^ 3))⁻¹ : ℝ) ≤ (n : ℝ) ∧
      (300 * V + 1 : ℝ) ≤ (n : ℝ) ∧
      (1 / (16 * (β 1 ^ 2 / 1000)) : ℝ) ≤ (n : ℝ) ∧
      (6408 / 16 : ℝ) ≤ (n : ℝ) := by
    exact (hnR.eventually_ge_atTop (3 : ℝ)).and
      ((hnR.eventually_ge_atTop ((w / (2 * (1 + 2 * Λ⁻¹) ^ 3))⁻¹ : ℝ)).and
        ((hnR.eventually_ge_atTop (300 * V + 1 : ℝ)).and
          ((hnR.eventually_ge_atTop (1 / (16 * (β 1 ^ 2 / 1000)) : ℝ)).and
            (hnR.eventually_ge_atTop (6408 / 16 : ℝ)))))
  refine (hev.and htail).mono ?_
  intro n hnall
  rcases hnall with ⟨hn, hn3, hnw, hn300, hnβ, hn6408⟩
  have hn1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith only [hn3])
  have hn0 : (0 : ℝ) < n := by linarith only [hn3]
  have hK2 : 2 ≤ K := le_trans (by norm_num) hK
  have hδβ : Collapse.boundaryCounterexampleRatio δ₀ (n + 1) ≤ β 1 ^ 2 / 1000 :=
    (Collapse.boundaryCounterexampleRatio_succ_le δ₀ hn1).trans
      (Collapse.boundaryCounterexampleRatio_le_of δ₀ hβsq hn1 (Collapse.one_le_sixteen_mul_of_ge hβsq
          hnβ))
  have hδ6408 : Collapse.boundaryCounterexampleRatio δ₀ (n + 1) ≤ 1 / 6408 :=
    (Collapse.boundaryCounterexampleRatio_succ_le δ₀ hn1).trans
      (Collapse.boundaryCounterexampleRatio_le_of δ₀ (by norm_num) hn1 (by linarith only [hn6408]))
  have h300 : 300 * V < n := by linarith only [hn300]
  have hratio0 : 0 ≤ Collapse.boundaryCounterexampleRatio δ₀ (n + 1) :=
    (Collapse.boundaryCounterexampleRatio_pos hδ₀ (Nat.le_add_left 1 n)).le
  have hnw' : (n : ℝ)⁻¹ ≤ w / (2 * (1 + 2 * Λ⁻¹) ^ 3) := (inv_le_comm₀ hn0 hw').mpr hnw
  obtain ⟨ρ, hρpos, hsm, hlip, hlc, hcol, hconn, ĝ, O, hO, hKO, heqO, hle, hcN, F, hrank, hdom,
    hzball, hweak⟩ := hn
  obtain ⟨P, hP⟩ := Collapse.exists_adaptedBoundaryCollar_of_nearlyCuspidalBoundary (B n) (hcoll n) (hder n)
    hK2 hδ6408 hεB hεB1 (A := A)
  have hbcp : ∀ p : (W n).Carrier, 0 < Collapse.distanceToBoundary (W n) (g n) p →
      (n : ℝ) * (Collapse.distanceToBoundary (W n) (g n) p).toReal /
          ((Collapse.distanceToBoundary (W n) (g n) p).toReal + 3) <
        (Collapse.distanceToBoundary (W n) (g n) p).toReal / ρ p := fun p hp =>
    (hpair (W n) (g n) K _ hK2 hratio0
      ((Collapse.boundaryCounterexampleRatio_le δ₀ (n + 1)).trans
        (hδ₀S.trans ((min_le_right _ _).trans (min_le_left _ _)))) (B n)
      (hcoll n) (hder n) hA hn3 (Collapse.boundaryCounterexampleRatio_succ_mul_le δ₀ n) hnw' hw'c p
          (hρpos p)
      (hlc p).2.le).2.2.2 hp
  have hscale : ∀ p : (W n).Carrier,
      ENNReal.ofReal ((n : ℝ) * ρ p) < CurvatureRadius.curvatureRadius (g n) p := by
    intro p
    have hst := (hcurv (W n) (g n) K _ hK2 hratio0
      ((Collapse.boundaryCounterexampleRatio_le δ₀ (n + 1)).trans
        (hδ₀S.trans ((min_le_right _ _).trans (min_le_right _ _)))) (B n) (hcoll n) (hder n)
      hn3 (Collapse.boundaryCounterexampleRatio_succ_mul_le δ₀ n) p).1
    exact DifferentialGeometry.Analysis.Order.ofReal_mul_lt_of_scale hst
      (Comparison.Volume.firstVolumeScale_anti_of_le (g n) p (inv_pos.mpr hn0) hnw') (hlc p).2 hn0
  have hcolP : ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
      ρ ((P.cusp.collar i).toFun q) ≤ β 1 ^ 3 / 2000 := by
    exact hP.symm ▸ hcol
  have hsmall : ∀ (i : Fin P.cusp.count), ∀ q ∈ cuspDomain, q.2.val 0 ≤ 96 →
      ρ ((P.cusp.collar i).toFun q) ≤ β 1 ^ 3 / (2000 * (1 + 0)) := by
    intro i q _ hq
    have h := hcolP i q hq
    rwa [add_zero, mul_one]
  let instM_BCG1 : MetricSpace ((W n).pieceInterior ⊤) := inducedMetricSpace ĝ
  let _ := F.instMetricN
  let _ := F.instChartedN
  let _ := F.instMetricC
  have hsep : ∀ z (hz : z ∈ F.zero.centres) (i : Fin P.cusp.count),
      Disjoint (riemannianBallOf (g n) z.val (F.zero.zero z hz).radius)
        ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}) := by
    intro z hz i
    have hz10 : ENNReal.ofReal 10 < Collapse.distanceToBoundary (W n) (g n) z := F.zero.centres_subset hz
    have hR : (F.zero.zero z hz).radius ≤ V * ρ z := (F.zero.radius_mem z hz).2
    have hRpos : 0 < (F.zero.zero z hz).radius := (F.zero.zero z hz).radius_pos
    have hR5 := Collapse.ofReal_radius_add_five_le (W n) (g n) ρ hρpos hbcp h300 z.val hz10 hR
    obtain ⟨y, hyball, hy0⟩ := F.zero.meets_stratum z hz
    have hyg : y.val ∈ riemannianBallOf (g n) z.val (F.zero.zero z hz).radius := by
      rw [← hzball z hz]
      exact ⟨y, hyball, rfl⟩
    have hy5 : ENNReal.ofReal 5 < Collapse.distanceToBoundary (W n) (g n) y :=
      Collapse.ofReal_five_lt_distanceToBoundary (W n) (g n) hRpos.le hR5 hyg
    have hyW : @scaledSplittingRank.{0, 0} (W n).Carrier (inducedMetricSpace (g n)) ρ hρpos β
        y.val = 0 := by
      exact (hrank y hy5).symm.trans hy0
    exact P.zeroBall_disjoint_enlargedCollar_of_small_scale i ρ hρpos β ζ 0 hβ1 hζ1 hζ2 le_rfl hδβ hεBβ
      (hsmall i) z.val _ V n hV0 h300 hR (hscale z.val) hz10 ⟨y.val, hyg, hyW⟩
  have hcover : ∀ x : (W n).pieceInterior ⊤,
      ENNReal.ofReal 35 ≤ Collapse.distanceToBoundary (W n) (g n) x →
      (∃ z, ∃ hz : z ∈ F.zero.centres, x ∈ Metric.ball z ((F.zero.zero z hz).radius / 10)) ∨
      (∃ j ∈ F.circle.centres, x ∈ Metric.ball j (2 * ρ j)) ∨
      (∃ j ∈ F.slim.centres, x ∈ Metric.ball j (2 * (Δ * ρ j))) ∨
      ∃ j ∈ F.edge.centres, dist x j < 2 * Δ * ρ j := by
    intro x hx
    have hx₁ : ENNReal.ofReal 10 < Collapse.distanceToBoundary (W n) (g n) x :=
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 35)).mpr
        (by norm_num : (10 : ℝ) < 35)) hx
    have hx₂ : ENNReal.ofReal 20 ≤ Collapse.distanceToBoundary (W n) (g n) x :=
      le_trans (ENNReal.ofReal_le_ofReal (by norm_num : (20 : ℝ) ≤ 35)) hx
    exact F.four_family_cover hx₁ hx₂
  refine ⟨P, hP, ρ, hρpos, hsm, hlip, hlc, hcolP, hconn, ĝ, O, hO, hKO, heqO, hle, hcN, F, hrank,
    hdom, hzball, hweak, hcover, ?_⟩
  rcases P.alternative with hprod | hdisj
  · exact Or.inl hprod
  · refine Or.inr ⟨hdisj, hsep, ?_, ?_⟩
    · apply Set.disjoint_left.mpr
      intro x hx hb
      obtain ⟨z, hx⟩ := mem_iUnion.mp hx
      obtain ⟨hz, hx⟩ := mem_iUnion.mp hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hb
      obtain ⟨q, hq, hqx⟩ := P.toBoundaryCollar.tsupport_block_subset i hi
      have hq92 : q.2.val 0 < 92 := by
        have hh : q.2.val 0 ≤ 90 + εB := hq.2
        linarith only [hh, hεB1]
      exact Set.disjoint_left.mp (hsep z hz i) hx ⟨q, hq92, hqx⟩
    · intro p C hC bb hmeet
      obtain ⟨hL, hΛC, hr, -⟩ := Collapse.parameters_of_cusp_scale hΛ hΔpos hβ1 k3 hC hreq (le_refl _)
      have hεB4 : εB ≤ 1 / 4 := by linarith only [hεB1]
      have hsmallr : ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
          ρ ((P.cusp.collar i).toFun q) < β 1 ^ 3 / 1000 := fun i q hq =>
        (Collapse.parameters_of_cusp_scale hΛ hΔpos hβ1 k3 hC hreq (hcolP i q hq)).2.2.2
      obtain ⟨hρp, hband, hzero⟩ := P.toBoundaryCollar.zero_exclusion hεB4 hρpos
        hΛ.le hlip hsmallr hL hC hΛC hr hmeet
        (fun z : {z // z ∈ F.zero.centres} => z.1.val)
        (fun z => (F.zero.zero z.1 z.2).radius) (fun z => hsep z.1 z.2 bb)
      refine ⟨by linarith only [hρp], hband, fun bb' hbb' => ?_, fun z hz => hzero ⟨z, hz⟩⟩
      exact P.toBoundaryCollar.subsingleton_supports_meeting_reference_domain hεB4
        (fun i j hij => (hdisj i j hij).1) hρpos hΛ.le hlip hsmallr hL hC hΛC hr p hbb' hmeet

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport

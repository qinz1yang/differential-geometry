import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPacketsBFRProducerT3

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted_BDRY1 interiorManifold_BDRY1
  connectedSpace_interior_BDRY2

def BoundaryPacketsOutBFR_BQ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier) (K : ℕ) (A : ℝ → ℝ) (δn : ℝ)
    (B : NearlyCuspidalBoundary W g K δn) (idx : ℝ) (Λ w : ℝ) (β : ℕ → ℝ)
    (Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λ' βd εN : ℝ) : Prop :=
  ∃ P : BoundaryExportPacket W g K A δn
    (cuspTolerance_BCUSP1 (β 1) βd εN),
  P.cusp = B ∧ δn ≤ βd ^ 2 / 1000 ∧
  ∃ ρ : W.Carrier → ℝ, ∃ hρpos : ∀ p, 0 < ρ p,
    ContMDiff W.model 𝓘(ℝ, ℝ) ∞ ρ ∧
    (∀ x y, ENNReal.ofReal |ρ x - ρ y| ≤ ENNReal.ofReal Λ * riemannianEDistOf g x y) ∧
    (∀ p, firstVolumeScale g p w / 2 < ρ p ∧
      ρ p < 2 * firstVolumeScale g p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))) ∧
    (∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
      ρ ((P.cusp.collar i).toFun q) ≤ β 1 ^ 3 / 2000) ∧
    (∀ r : ℝ, 0 < r →
      1000 * δn ^ 2 <
        w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        ρ ((P.cusp.collar i).toFun q) < r) ∧
    (∀ L γd : ℝ, 0 ≤ L → βd < γd → γd < 1 →
      1000 * δn ^ 2 <
        w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (βd ^ 3 / (2000 * (1 + L)) / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q₀ : CuspHalfSpace), 2 ≤ q₀.2.val 0 → q₀.2.val 0 ≤ 98 →
        5 ≤ P.height i ((P.cusp.collar i).toFun q₀) →
        P.height i ((P.cusp.collar i).toFun q₀) ≤ 95 →
        letI := (inducedMetricSpace g).rescale (ρ ((P.cusp.collar i).toFun q₀))⁻¹
          (inv_pos.mpr (hρpos _));
        letI := (inducedMetricSpace (P.cusp.collar i).cusp.torusMetric).rescale
          ((ρ ((P.cusp.collar i).toFun q₀))⁻¹ * Real.exp (-(q₀.2.val 0) / 2))
          (mul_pos (inv_pos.mpr (hρpos _)) (Real.exp_pos _));
        ∃ t₀ : Topology.Torus, t₀ = q₀.1 ∧ ∃ f : KleinerLottApprox ((P.cusp.collar i).toFun q₀)
            (WithLp.toLp 2 ((0 : ℝ), t₀)) βd,
          (∀ x, (f.toFun x).fst = (P.height i x - P.height i ((P.cusp.collar i).toFun q₀)) /
            ρ ((P.cusp.collar i).toFun q₀)) ∧
          ∀ x, (ρ ((P.cusp.collar i).toFun q₀))⁻¹ *
              (riemannianEDistOf g x ((P.cusp.collar i).toFun q₀)).toReal ≤ βd⁻¹ + βd →
            (f.toFun x).snd = (invFunOn (P.cusp.collar i).toFun cuspDomain x).1) ∧
    (∀ (i : Fin P.cusp.count) (p : CuspHalfSpace), p ∈ cuspDomain → 2 ≤ p.2.val 0 →
      p.2.val 0 ≤ 98 →
      (∀ u : TangentSpace W.model ((P.cusp.collar i).toFun p),
        |mvfderiv W.model (P.height i) ((P.cusp.collar i).toFun p) u| ≤
          (1 + 2 * (εN + βd ^ 2 / 1000)) *
            Real.sqrt (g.inner ((P.cusp.collar i).toFun p) u u)) ∧
      ∀ (R : ℝ), 0 < R → ∀ u w : TangentSpace W.model ((P.cusp.collar i).toFun p),
        R⁻¹ * |(CovariantDerivative.trivial W.model W.Carrier ℝ).hessian
            (LeviCivita g) (P.height i) ((P.cusp.collar i).toFun p) u w| ≤
          2 * R * (R⁻¹ * Real.sqrt (g.inner ((P.cusp.collar i).toFun p) u u)) *
            (R⁻¹ * Real.sqrt (g.inner ((P.cusp.collar i).toFun p) w w))) ∧
    (∀ H : ℝ, 0 < H →
      1000 * δn ^ 2 <
        w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (H⁻¹ / 4) ^ 2 →
    ∀ (i : Fin P.cusp.count) (pa p : CuspHalfSpace), pa.2.val 0 ≤ 96 → 19 ≤ p.2.val 0 →
      p.2.val 0 ≤ 91 →
    ∀ (a : ℝ) (c : ℝ → W.Carrier) (x₀ ℓ : ℝ), 0 < ℓ → ℓ ≤ H →
      (∀ t ∈ Icc x₀ (x₀ + ℓ), ContMDiffAt 𝓘(ℝ, ℝ) W.model 2 c t) →
      (∀ t ∈ Icc x₀ (x₀ + ℓ), HasGeodesicEquationAt g c t) →
      (∀ t ∈ Icc x₀ (x₀ + ℓ), g.inner (c t)
        (mfderiv 𝓘(ℝ, ℝ) W.model c t ((NormedSpace.fromTangentSpace t).symm 1))
        (mfderiv 𝓘(ℝ, ℝ) W.model c t ((NormedSpace.fromTangentSpace t).symm 1)) ≤
          ρ ((P.cusp.collar i).toFun pa) ^ 2) →
      (P.cusp.collar i).toFun p = c x₀ →
      (∀ t ∈ Icc x₀ (x₀ + ℓ), ∃ q ∈ cuspDomain, (P.cusp.collar i).toFun q = c t ∧
        2 ≤ q.2.val 0 ∧ q.2.val 0 ≤ 98) ∧
      |deriv (fun t => (P.height i (c t) - a) / ρ ((P.cusp.collar i).toFun pa)) x₀ -
        ((P.height i (c (x₀ + ℓ)) - a) / ρ ((P.cusp.collar i).toFun pa) -
          (P.height i (c x₀) - a) / ρ ((P.cusp.collar i).toFun pa)) / ℓ| ≤
        ρ ((P.cusp.collar i).toFun pa) * ℓ) ∧
    (∀ L H ϑ c₃ : ℝ, 0 < L → 0 < H → 0 < ϑ → 0 ≤ c₃ →
      1000 * δn ^ 2 <
        w / (2 * (1 + 2 * Λ⁻¹) ^ 3) *
          min (1 / 2) (cuspPhysicalScale_BCUSP1 βd L H ϑ c₃ / 4) ^ 2 →
      (∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        ρ ((P.cusp.collar i).toFun q) < cuspPhysicalScale_BCUSP1 βd L H ϑ c₃ ∧
        ρ ((P.cusp.collar i).toFun q) ≤ βd ^ 3 / (2000 * (1 + H)) ∧
        ρ ((P.cusp.collar i).toFun q) * H < 1 / 100 ∧
        2 * ρ ((P.cusp.collar i).toFun q) * (12 * L + 1000) < ϑ ^ 2 / 10 ^ 8 ∧
        20 * c₃ * ρ ((P.cusp.collar i).toFun q) < 1 / 1000000) ∧
      ∀ (C : ℝ) (p : W.Carrier) (b : Fin P.cusp.count), C ≤ 95 / 100 * L →
        Λ * C ≤ 1 / 2 →
        (∃ x ∈ tsupport (P.toBoundaryCollarPacket.block b),
          riemannianEDistOf g p x < ENNReal.ofReal (C * ρ p)) →
        ρ p < 2 * cuspPhysicalScale_BCUSP1 βd L H ϑ c₃ ∧
        ∀ y, riemannianEDistOf g p y < ENNReal.ofReal (C * ρ p) →
          ∃ q ∈ cuspDomain, (P.cusp.collar b).toFun q = y ∧ 19 < q.2.val 0 ∧
            q.2.val 0 < 91 ∧ 19 < P.height b y ∧ P.height b y < 91) ∧
    (∀ p, 0 < distanceToBoundary W g p →
      idx * (distanceToBoundary W g p).toReal /
          ((distanceToBoundary W g p).toReal + 3) <
        (distanceToBoundary W g p).toReal / ρ p) ∧
    letI := interiorChartedT_BDRY1 W
    haveI := interiorManifoldT_BDRY1 W
    ∃ _ : ConnectedSpace (W.pieceInterior ⊤),
    ∃ ĝ : SmoothRiemannianMetric 𝓘(ℝ, E3) (W.pieceInterior ⊤),
    ∃ O : Set (W.pieceInterior ⊤), IsOpen O ∧
      {x : W.pieceInterior ⊤ | ENNReal.ofReal 4 ≤ distanceToBoundary W g x} ⊆ O ∧
      (∀ x ∈ O, ĝ.inner x = (pieceInteriorMetric W g ⊤).inner x) ∧
      (∀ (x : W.pieceInterior ⊤) (v : TangentSpace 𝓘(ℝ, E3) x),
        (pieceInteriorMetric W g ⊤).inner x v v ≤ ĝ.inner x v v) ∧
      letI := inducedMetricSpace ĝ
      ∃ _ : CompleteSpace (W.pieceInterior ⊤),
      ∃ F : LocalPacketsOnBFR (W.pieceInterior ⊤) ĝ (inducedMetricSpace_hmetric ĝ)
          (fun x => ρ x) (fun x => hρpos x) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
          T V vs ζ Λ' {x | ENNReal.ofReal 10 < distanceToBoundary W g x}
          {x | ENNReal.ofReal 20 ≤ distanceToBoundary W g x}
          {x | ENNReal.ofReal 20 < distanceToBoundary W g x}
          {x | ENNReal.ofReal 35 ≤ distanceToBoundary W g x},
        (∀ x : W.pieceInterior ⊤,
          ENNReal.ofReal 5 < distanceToBoundary W g x →
          scaledSplittingRank.{0, 0} (fun y : W.pieceInterior ⊤ => ρ y)
              (fun y => hρpos y) β x =
            @scaledSplittingRank.{0, 0} W.Carrier (inducedMetricSpace g) ρ hρpos β
              x) ∧
        (∀ j : W.pieceInterior ⊤,
          ENNReal.ofReal 10 < distanceToBoundary W g j →
          Subtype.val '' Metric.ball j
              (4 * (2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * ρ j) =
            riemannianBallOf g j.val
              (4 * (2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * ρ j) ∧
          ∀ y ∈ Metric.ball j ((2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * ρ j),
            ∀ z ∈ Metric.ball j ((2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * ρ j),
              riemannianEDistOf g y.val z.val = edist y z) ∧
        (letI := F.instMetricN
        letI := F.instChartedN
        letI := F.instMetricC
        ∀ z (hz : z ∈ F.zero.centres),
          Subtype.val '' Metric.ball z (F.zero.zero z hz).radius =
            riemannianBallOf g z.val (F.zero.zero z hz).radius) ∧
        (∀ j ∈ F.edge.centres, ∀ x ∈ Metric.ball j (200 * Δ * ρ j),
          Metric.infDist x (closure {y : W.pieceInterior ⊤ |
              @isEdgePoint.{0, 0} _ ((inducedMetricSpace ĝ).rescale (ρ y)⁻¹
                (inv_pos.mpr (hρpos y))) y Δ b' s'}) =
            @Metric.infDist W.Carrier (inducedMetricSpace g).toPseudoMetricSpace
              x.val (@closure W.Carrier _ {y : W.Carrier |
                @isEdgePoint.{0, 0} _ ((inducedMetricSpace g).rescale (ρ y)⁻¹
                  (inv_pos.mpr (hρpos y))) y Δ b' s'})) ∧
        (∀ j ∈ F.edgeB.centres, ∀ x ∈ Metric.ball j (200 * Δ * ρ j),
          Metric.infDist x (closure {y : W.pieceInterior ⊤ |
              @isEdgePoint.{0, 0} _ ((inducedMetricSpace ĝ).rescale (ρ y)⁻¹
                (inv_pos.mpr (hρpos y))) y Δ b' s'}) =
            @Metric.infDist W.Carrier (inducedMetricSpace g).toPseudoMetricSpace
              x.val (@closure W.Carrier _ {y : W.Carrier |
                @isEdgePoint.{0, 0} _ ((inducedMetricSpace g).rescale (ρ y)⁻¹
                  (inv_pos.mpr (hρpos y))) y Δ b' s'})) ∧
        (letI := F.instMetricN
        letI := F.instChartedN
        letI := F.instMetricC
        (∀ c (hc : c ∈ F.zero.centres),
          ∀ y ∈ riemannianBallOf g c.val (400 * (F.zero.zero c hc).radius),
          SectionalBoundedBelowAt g y
            (-((1 / 60) ^ 2 * ((F.zero.zero c hc).radius)⁻¹ ^ 2))) ∧
        (∀ c (hc : c ∈ F.zero.centres),
          Subtype.val '' Metric.ball c (400 * (F.zero.zero c hc).radius) =
            riemannianBallOf g c.val (400 * (F.zero.zero c hc).radius) ∧
          ∀ y ∈ Metric.ball c (400 * (F.zero.zero c hc).radius),
            ∀ z ∈ Metric.ball c (400 * (F.zero.zero c hc).radius),
              riemannianEDistOf g y.val z.val = edist y z) ∧
        (∀ c (hc : c ∈ F.zero.centres), ∀ q, (F.zero.zero c hc).radius / 10 ≤ dist c q →
          dist c q ≤ 10 * (F.zero.zero c hc).radius →
          (∀ x ∈ @Metric.ball _ ((inducedMetricSpace ĝ).rescale (ρ q)⁻¹
              (inv_pos.mpr (hρpos q))).toPseudoMetricSpace q (β 1)⁻¹,
            x ∈ Metric.ball c (11 * (F.zero.zero c hc).radius)) ∧
          ∀ (lam : ℝ) (hlam : 0 < lam), Λ' ≤ lam →
            ∀ x ∈ @Metric.ball _ (((inducedMetricSpace ĝ).rescale
                ((F.zero.zero c hc).radius)⁻¹
                (inv_pos.mpr (F.zero.zero c hc).radius_pos)).rescale lam
                hlam).toPseudoMetricSpace q ζ⁻¹,
              x ∈ Metric.ball c (11 * (F.zero.zero c hc).radius)) ∧
        ∀ c (hc : c ∈ F.zero.centres), ∀ q : W.Carrier,
          riemannianEDistOf g c.val q ≤
            ENNReal.ofReal (10 * (F.zero.zero c hc).radius) →
          T / 20 ≤ (F.zero.zero c hc).radius / ρ q) ∧
        (letI := F.instMetricN
        letI := F.instChartedN
        letI := F.instMetricC
        (∃ (i j : Fin P.cusp.count), i ≠ j ∧
          ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc (0 : ℝ) 1)
            W.Carrier ∞,
            (∀ p, D p ∈ P.cusp.component i ↔ p.2.1 = 0) ∧
              ∀ p, D p ∈ P.cusp.component j ↔ p.2.1 = 1) ∨
        ((∀ i j : Fin P.cusp.count, i ≠ j →
          Disjoint ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
            ((P.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}) ∧
          Disjoint {x | P.level i x ≤ 90} {y | P.level j y ≤ 90} ∧
          ∀ x y, P.level i x ≤ 90 → P.level j y ≤ 90 →
            ENNReal.ofReal 1 ≤ riemannianEDistOf g x y) ∧
        (∀ z (hz : z ∈ F.zero.centres) (i : Fin P.cusp.count),
          Disjoint (riemannianBallOf g z.val (F.zero.zero z hz).radius)
            ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})) ∧
        Disjoint (⋃ z, ⋃ hz : z ∈ F.zero.centres,
            riemannianBallOf g z.val (F.zero.zero z hz).radius)
          (⋃ i, tsupport (P.toBoundaryCollarPacket.block i))))

theorem lc88_boundary_packets_BFR_out_BQ
    (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) :
    ∃ δStar : ℝ, 0 < δStar ∧
    ∃ a₂ : ℝ, 0 < a₂ ∧ ∀ γ : ℝ, 0 < γ → γ < 1 / 10 → ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ ≤ a₂ ∧
      ∀ βc γc : ℝ, 0 < βc → βc < γc / 1000 → 0 < γc → γc < 1 / 100 →
      ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∃ Δ₀ : ℝ, 0 < Δ₀ ∧
      ∀ β₂ Δ : ℝ, 0 < β₂ → β₂ ≤ β₀ → β₂ < 1 / 100 → 100 / β₂ < Δ → Δ₀ ≤ Δ →
      ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ bc₀ : ℝ, 0 < bc₀ ∧
      ∀ σc ε μ τ : ℝ, 0 < σc → σc ≤ σ₀ → σc < 1 → 0 < ε → ε < 1 / 100 → 0 < μ → μ ≤ 1 / 1000000 →
        0 < τ → τ ≤ τ₀ → 140 * Real.sqrt τ < ε ^ 2 / 20 → ε ≤ 1 / 10 ^ 8 → μ ≤ 1 / 10 ^ 8 →
      ∀ s b' s' : ℝ, 0 < s → s < 1 / 100 → s < b' / 100000 → s < s' / 100000 →
        b' < 1 / (1000000 * Δ) → s' < 1 / (1000000 * Δ) →
        b' < τ * Δ / 1000000000 → s' < τ * Δ / 1000000000 → ∃ a₀ b₁ : ℝ, 0 < a₀ ∧ 0 < b₁ ∧
      ∀ σ : ℝ, 0 < σ → σ ≤ a₂ → σ ≤ threeSplittingExclusionThreshold.{0, 0} → σ ≤ a₀ →
      ∀ Λ : ℝ, 0 < Λ → Δ * Λ * 2000000 ≤ 1 / 100 → Λ < 1 / (1000000 * Δ) →
        100 * Δ * Λ ≤ 1 / 1000000 →
        2 * ε + 300 * Δ * Λ + Real.sqrt (504000 / Δ + 3780 * τ) < γc / 1000 →
        Λ < s' / (100000000 * Δ ^ 2) → 100 * Δ * Λ ≤ 1 / 10 ^ 8 →
      ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w < w₀ → w < 4 * Real.pi / 3 → ∃ bd₀ : ℝ, 0 < bd₀ ∧
      ∀ b : ℝ, 0 < b → b < s / 100000 → b < bc₀ → b < b₁ → 100 * Δ < b⁻¹ → b < bd₀ →
      ∀ σs vs : ℝ, 0 < σs → σs ≤ 1 / 100 → 0 < vs → ∃ b₀ : ℝ, 0 < b₀ ∧
      ∀ β : ℕ → ℝ, β 2 = β₂ → 0 < β 1 → β 1 < b₀ → β 1 < 1 →
        β 3 ≤ threeSplittingExclusionThreshold.{0, 0} →
      ∀ ζ cap : ℝ, β 1 < ζ → ζ < 1 → 0 < cap →
      ∀ βd εN : ℝ, 0 < βd → 0 < εN →
      ∃ εr δ' Λ' : ℝ, 0 < εr ∧ εr < 1 / 4 ∧ εr < cap ∧ 0 < δ' ∧ 0 < Λ' ∧
      ∀ T : ℝ, 0 < T → 20 * Λ' ≤ T → ∀ e : ℝ, 0 < e → e < 1 / 40 →
      ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δStar →
      ∀ (W : ℕ → CompactCarrier.{0}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ n)),
        (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δ₀ n)) →
        (∀ n, curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δ₀ n)) →
      ∃ V : ℝ, T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < δ' ∧ ∀ Lmax : ℝ, 0 < Lmax → ∀ᶠ n in atTop,
        BoundaryPacketsOutBFR_BQ (W n) (g n) K A (boundaryCounterexampleRatio δ₀ n) (B n) (n : ℝ)
          Λ w β Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λ' βd εN := by
  delta BoundaryPacketsOutBFR_BQ
  exact lc88_boundary_packets_BFR_BCG5 K hK A hA

end DifferentialGeometry.Geometry.Collapse

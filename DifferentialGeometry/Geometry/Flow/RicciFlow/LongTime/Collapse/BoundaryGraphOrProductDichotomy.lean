import DifferentialGeometry.Geometry.Collapse.BoundaryRestrictedCollar
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierDiffeomorphTransport
import DifferentialGeometry.Geometry.Collapse.BoundaryTorusProductGraphPresentation
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryCollapseZeroSublevelThresholds
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryCollarProductOrSeparation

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
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

attribute [local instance] BoundaryStandingSequence.conn

theorem graph_presentation_or_separated_export {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w}
    (E : BoundaryEarlyChoices K hK A hA)
    (S : BoundaryStandingSequence K A (bdryThresholds K hK A hA).δStar) :
    ∃ V : ℝ, ∃ R : BoundaryRegisterOver E V, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
    (∃ G : RawGraphPresentation (S.W n), ∃ e : Fin (S.B n).count ≃ Fin G.externalCount,
      ∀ i, Set.range (G.external.torusMap (e i)) = (S.B n).component i) ∨
    ∃ P : BoundaryCollarWithProductOrSeparation (S.W n) (S.g n) K A (boundaryCounterexampleRatio S.δ₀ (n + 1))
      (cuspTolerance (E.β 1) R.βd R.εN),
    P.cusp = S.B n ∧
    ∃ ρ : (S.W n).Carrier → ℝ, ∃ hρpos : ∀ p, 0 < ρ p,
      (∀ p, 0 < distanceToBoundary (S.W n) (S.g n) p →
        ((n + 1 : ℕ) : ℝ) * (distanceToBoundary (S.W n) (S.g n) p).toReal /
            ((distanceToBoundary (S.W n) (S.g n) p).toReal + 3) <
          (distanceToBoundary (S.W n) (S.g n) p).toReal / ρ p) ∧
      letI := interiorChartedT (S.W n)
      haveI := interiorManifoldT (S.W n)
      ∃ _ : ConnectedSpace ((S.W n).pieceInterior ⊤),
      ∃ ĝ : SmoothRiemannianMetric 𝓘(ℝ, E3) ((S.W n).pieceInterior ⊤),
      ∃ O : Set ((S.W n).pieceInterior ⊤), IsOpen O ∧
        {x : (S.W n).pieceInterior ⊤ |
          ENNReal.ofReal 4 ≤ distanceToBoundary (S.W n) (S.g n) x} ⊆ O ∧
        (∀ x ∈ O, ĝ.inner x = (pieceInteriorMetric (S.W n) (S.g n) ⊤).inner x) ∧
        (∀ (x : (S.W n).pieceInterior ⊤) (v : TangentSpace 𝓘(ℝ, E3) x),
          (pieceInteriorMetric (S.W n) (S.g n) ⊤).inner x v v ≤ ĝ.inner x v v) ∧
        letI := inducedMetricSpace ĝ
        ∃ _ : CompleteSpace ((S.W n).pieceInterior ⊤),
        ∀ oM : ManifoldOrientation 𝓘(ℝ, E3) ((S.W n).pieceInterior ⊤) 3,
        ∃ F : BoundaryLocalChartFamilyWithZeroSublevelTypes ((S.W n).pieceInterior ⊤) ĝ (inducedMetricSpace_hmetric ĝ)
            (fun x => ρ x) (fun x => hρpos x) E.Λ E.β E.Δ E.σs K E.σc E.μ E.b E.s E.b' E.s' E.ε
            E.γc E.βc R.Lmax E.τ E.γ R.δlocal E.εr E.e E.T V E.vs E.ζ E.Λz
            {x | ENNReal.ofReal 10 < distanceToBoundary (S.W n) (S.g n) x}
            {x | ENNReal.ofReal 20 ≤ distanceToBoundary (S.W n) (S.g n) x}
            {x | ENNReal.ofReal 20 < distanceToBoundary (S.W n) (S.g n) x}
            {x | ENNReal.ofReal 35 ≤ distanceToBoundary (S.W n) (S.g n) x} oM,
          (∀ x : (S.W n).pieceInterior ⊤,
            ENNReal.ofReal 5 < distanceToBoundary (S.W n) (S.g n) x →
            scaledSplittingRank.{0, 0} (fun y : (S.W n).pieceInterior ⊤ => ρ y)
                (fun y => hρpos y) E.β x =
              @scaledSplittingRank.{0, 0} (S.W n).Carrier (inducedMetricSpace (S.g n)) ρ hρpos
                E.β x) ∧
          (∀ j : (S.W n).pieceInterior ⊤,
            ENNReal.ofReal 10 < distanceToBoundary (S.W n) (S.g n) j →
            Subtype.val '' Metric.ball j
                (4 * (2010000 + 2000000 * E.Δ + 400 * V + (E.β 1)⁻¹ + E.b⁻¹) * ρ j) =
              riemannianBallOf (S.g n) j.val
                (4 * (2010000 + 2000000 * E.Δ + 400 * V + (E.β 1)⁻¹ + E.b⁻¹) * ρ j) ∧
            ∀ y ∈ Metric.ball j ((2010000 + 2000000 * E.Δ + 400 * V + (E.β 1)⁻¹ + E.b⁻¹) * ρ j),
              ∀ z ∈ Metric.ball j
                  ((2010000 + 2000000 * E.Δ + 400 * V + (E.β 1)⁻¹ + E.b⁻¹) * ρ j),
                riemannianEDistOf (S.g n) y.val z.val = edist y z) ∧
          (letI := F.instMetricN
          letI := F.instChartedN
          letI := F.instMetricC
          (∀ z (hz : z ∈ F.zero.centres),
            Subtype.val '' Metric.ball z (F.zero.zero z hz).radius =
              riemannianBallOf (S.g n) z.val (F.zero.zero z hz).radius) ∧
          (∀ i j : Fin P.cusp.count, i ≠ j →
            Disjoint ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
              ((P.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})) ∧
          (∀ z (hz : z ∈ F.zero.centres) z' (hz' : z' ∈ F.zero.centres), z ≠ z' →
            Disjoint (riemannianBallOf (S.g n) z.val (F.zero.zero z hz).radius)
              (riemannianBallOf (S.g n) z'.val (F.zero.zero z' hz').radius)) ∧
          ∀ z (hz : z ∈ F.zero.centres) (i : Fin P.cusp.count),
            Disjoint (riemannianBallOf (S.g n) z.val (F.zero.zero z hz).radius)
              ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})) := by
  obtain ⟨V, R, n₀, hR⟩ := exists_boundary_collar_with_product_or_separation E S
  refine ⟨V, R, n₀, fun n hn => ?_⟩
  by_cases hprod : Nonempty (Diffeomorph (torusModel.prod (𝓡∂ 1)) (S.W n).model
      (Topology.Torus × Icc (0 : ℝ) 1) (S.W n).Carrier ∞)
  · obtain ⟨D⟩ := hprod
    exact Or.inl (exists_labelled_raw_graph_presentation_of_torus_product (S.B n) D)
  · right
    obtain ⟨P, hPB, ρ, hρpos, ha, hconn, ĝ, O, hO, hOsub, hOeq, hle, hcomp, hF⟩ := hR n hn
    refine ⟨P, hPB, ρ, hρpos, ha, hconn, ĝ, O, hO, hOsub, hOeq, hle, hcomp, fun oM => ?_⟩
    obtain ⟨F, hrank, hdom, hzb, hsep⟩ := hF oM
    refine ⟨F, hrank, hdom, hzb, ?_⟩
    rcases hsep with ⟨i, j, -, D, -, -⟩ | hsep
    · exact (hprod ⟨D⟩).elim
    · exact hsep

theorem graph_threshold_or_counterexample_separated (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) :
    (∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier) (B : NearlyCuspidalBoundary W g K w₀),
        boundaryVolumeCollapsed W g w₀ → curvatureDerivativesControlled g K A w₀ →
          ∃ G : RawGraphPresentation W, ∃ e : Fin B.count ≃ Fin G.externalCount,
            ∀ i, Set.range (G.external.torusMap (e i)) = B.component i) ∨
    ∃ S : BoundaryStandingSequence K A (bdryThresholds K hK A hA).δStar,
      S.δ₀ = (bdryThresholds K hK A hA).δStar ∧
      (∀ n, ¬ ∃ G : RawGraphPresentation (S.W n), ∃ e : Fin (S.B n).count ≃ Fin G.externalCount,
        ∀ i, Set.range (G.external.torusMap (e i)) = (S.B n).component i) ∧
      ∀ E : BoundaryEarlyChoices K hK A hA,
      ∃ V : ℝ, ∃ R : BoundaryRegisterOver E V, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      IsEmpty (Diffeomorph (torusModel.prod (𝓡∂ 1)) (S.W n).model (Topology.Torus × Icc (0 : ℝ) 1)
        (S.W n).Carrier ∞) ∧
      ∃ P : BoundaryCollarWithProductOrSeparation (S.W n) (S.g n) K A (boundaryCounterexampleRatio S.δ₀ (n + 1))
        (cuspTolerance (E.β 1) R.βd R.εN),
      P.cusp = S.B n ∧
      ∃ ρ : (S.W n).Carrier → ℝ, ∃ hρpos : ∀ p, 0 < ρ p,
        (∀ p, 0 < distanceToBoundary (S.W n) (S.g n) p →
          ((n + 1 : ℕ) : ℝ) * (distanceToBoundary (S.W n) (S.g n) p).toReal /
              ((distanceToBoundary (S.W n) (S.g n) p).toReal + 3) <
            (distanceToBoundary (S.W n) (S.g n) p).toReal / ρ p) ∧
        letI := interiorChartedT (S.W n)
        haveI := interiorManifoldT (S.W n)
        ∃ _ : ConnectedSpace ((S.W n).pieceInterior ⊤),
        ∃ ĝ : SmoothRiemannianMetric 𝓘(ℝ, E3) ((S.W n).pieceInterior ⊤),
        ∃ O : Set ((S.W n).pieceInterior ⊤), IsOpen O ∧
          {x : (S.W n).pieceInterior ⊤ |
            ENNReal.ofReal 4 ≤ distanceToBoundary (S.W n) (S.g n) x} ⊆ O ∧
          (∀ x ∈ O, ĝ.inner x = (pieceInteriorMetric (S.W n) (S.g n) ⊤).inner x) ∧
          (∀ (x : (S.W n).pieceInterior ⊤) (v : TangentSpace 𝓘(ℝ, E3) x),
            (pieceInteriorMetric (S.W n) (S.g n) ⊤).inner x v v ≤ ĝ.inner x v v) ∧
          letI := inducedMetricSpace ĝ
          ∃ _ : CompleteSpace ((S.W n).pieceInterior ⊤),
          ∀ oM : ManifoldOrientation 𝓘(ℝ, E3) ((S.W n).pieceInterior ⊤) 3,
          ∃ F : BoundaryLocalChartFamilyWithZeroSublevelTypes ((S.W n).pieceInterior ⊤) ĝ (inducedMetricSpace_hmetric ĝ)
              (fun x => ρ x) (fun x => hρpos x) E.Λ E.β E.Δ E.σs K E.σc E.μ E.b E.s E.b' E.s'
              E.ε E.γc E.βc R.Lmax E.τ E.γ R.δlocal E.εr E.e E.T V E.vs E.ζ E.Λz
              {x | ENNReal.ofReal 10 < distanceToBoundary (S.W n) (S.g n) x}
              {x | ENNReal.ofReal 20 ≤ distanceToBoundary (S.W n) (S.g n) x}
              {x | ENNReal.ofReal 20 < distanceToBoundary (S.W n) (S.g n) x}
              {x | ENNReal.ofReal 35 ≤ distanceToBoundary (S.W n) (S.g n) x} oM,
            (∀ x : (S.W n).pieceInterior ⊤,
              ENNReal.ofReal 5 < distanceToBoundary (S.W n) (S.g n) x →
              scaledSplittingRank.{0, 0} (fun y : (S.W n).pieceInterior ⊤ => ρ y)
                  (fun y => hρpos y) E.β x =
                @scaledSplittingRank.{0, 0} (S.W n).Carrier (inducedMetricSpace (S.g n)) ρ hρpos
                  E.β x) ∧
            (∀ j : (S.W n).pieceInterior ⊤,
              ENNReal.ofReal 10 < distanceToBoundary (S.W n) (S.g n) j →
              Subtype.val '' Metric.ball j
                  (4 * (2010000 + 2000000 * E.Δ + 400 * V + (E.β 1)⁻¹ + E.b⁻¹) * ρ j) =
                riemannianBallOf (S.g n) j.val
                  (4 * (2010000 + 2000000 * E.Δ + 400 * V + (E.β 1)⁻¹ + E.b⁻¹) * ρ j) ∧
              ∀ y ∈ Metric.ball j
                  ((2010000 + 2000000 * E.Δ + 400 * V + (E.β 1)⁻¹ + E.b⁻¹) * ρ j),
                ∀ z ∈ Metric.ball j
                    ((2010000 + 2000000 * E.Δ + 400 * V + (E.β 1)⁻¹ + E.b⁻¹) * ρ j),
                  riemannianEDistOf (S.g n) y.val z.val = edist y z) ∧
            (letI := F.instMetricN
            letI := F.instChartedN
            letI := F.instMetricC
            (∀ z (hz : z ∈ F.zero.centres),
              Subtype.val '' Metric.ball z (F.zero.zero z hz).radius =
                riemannianBallOf (S.g n) z.val (F.zero.zero z hz).radius) ∧
            (∀ i j : Fin P.cusp.count, i ≠ j →
              Disjoint ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
                ((P.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})) ∧
            (∀ z (hz : z ∈ F.zero.centres) z' (hz' : z' ∈ F.zero.centres), z ≠ z' →
              Disjoint (riemannianBallOf (S.g n) z.val (F.zero.zero z hz).radius)
                (riemannianBallOf (S.g n) z'.val (F.zero.zero z' hz').radius)) ∧
            ∀ z (hz : z ∈ F.zero.centres) (i : Fin P.cusp.count),
              Disjoint (riemannianBallOf (S.g n) z.val (F.zero.zero z hz).radius)
                ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})) := by
  by_cases hthr : ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier) (B : NearlyCuspidalBoundary W g K w₀),
        boundaryVolumeCollapsed W g w₀ → curvatureDerivativesControlled g K A w₀ →
          ∃ G : RawGraphPresentation W, ∃ e : Fin B.count ≃ Fin G.externalCount,
            ∀ i, Set.range (G.external.torusMap (e i)) = B.component i
  · exact Or.inl hthr
  · right
    have hδ : 0 < (bdryThresholds K hK A hA).δStar :=
      (bdryThresholds K hK A hA).δStar_pos
    obtain ⟨W, hW, g, B, hseq⟩ := exists_boundary_counterexample_sequence_of_no_threshold.{0} K A
      hδ (fun W _ _ B => ∃ G : RawGraphPresentation W, ∃ e : Fin B.count ≃ Fin G.externalCount,
        ∀ i, Set.range (G.external.torusMap (e i)) = B.component i) hthr
    have hS :
        ∃ S : BoundaryStandingSequence K A (bdryThresholds K hK A hA).δStar,
          S.δ₀ = (bdryThresholds K hK A hA).δStar ∧
          ∀ n, ¬ ∃ G : RawGraphPresentation (S.W n),
            ∃ e : Fin (S.B n).count ≃ Fin G.externalCount,
              ∀ i, Set.range (G.external.torusMap (e i)) = (S.B n).component i := by
      let S : BoundaryStandingSequence K A (bdryThresholds K hK A hA).δStar :=
        ⟨_, hδ, le_rfl, W, hW, g, B, fun n => (hseq n).1, fun n => (hseq n).2.1⟩
      exact ⟨S, rfl, fun n => (hseq n).2.2⟩
    obtain ⟨S, hSδ, hSng⟩ := hS
    refine ⟨S, hSδ, hSng, fun E => ?_⟩
    obtain ⟨V, R, n₀, hR⟩ :=
      graph_presentation_or_separated_export (K := K) (hK := hK) (A := A) (hA := hA) E S
    refine ⟨V, R, n₀, fun n hn => ?_⟩
    have hng : ¬ ∃ G : RawGraphPresentation (S.W n),
        ∃ e : Fin (S.B n).count ≃ Fin G.externalCount,
          ∀ i, Set.range (G.external.torusMap (e i)) = (S.B n).component i :=
      hSng n
    have hempty : IsEmpty (Diffeomorph (torusModel.prod (𝓡∂ 1)) (S.W n).model
        (Topology.Torus × Icc (0 : ℝ) 1) (S.W n).Carrier ∞) :=
      ⟨fun D => hng (exists_labelled_raw_graph_presentation_of_torus_product (S.B n) D)⟩
    exact ⟨hempty, Or.resolve_left (hR n hn) hng⟩

end DifferentialGeometry.Geometry.Collapse

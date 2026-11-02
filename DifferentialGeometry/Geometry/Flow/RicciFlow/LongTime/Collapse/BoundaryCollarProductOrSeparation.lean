import DifferentialGeometry.Geometry.Collapse.BoundarySequenceAssignment
import DifferentialGeometry.Geometry.Collapse.BoundaryRestrictedCollar
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryCollapseZeroSublevelThresholds
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundarySequenceAssignment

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

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

attribute [local instance] BoundaryStandingSequence.conn

private theorem disjoint_image_eq_BBS {α β : Type*} (f : α → β)
    (hf : Function.Injective f) {s t : Set α} {s' t' : Set β}
    (hs : f '' s = s') (ht : f '' t = t') (h : Disjoint s t) : Disjoint s' t' := by
  rw [← hs, ← ht]
  exact Set.disjoint_image_of_injective hf h

theorem exists_boundary_collar_with_product_or_separation {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w}
    (E : BoundaryEarlyChoices K hK A hA)
    (S : BoundaryStandingSequence K A (bdryThresholds K hK A hA).δStar) :
    ∃ V : ℝ, ∃ R : BoundaryRegisterOver E V, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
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
          ((∃ (i j : Fin P.cusp.count), i ≠ j ∧
            ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) (S.W n).model (Topology.Torus × Icc (0 : ℝ) 1)
              (S.W n).Carrier ∞,
              (∀ p, D p ∈ P.cusp.component i ↔ p.2.1 = 0) ∧
                ∀ p, D p ∈ P.cusp.component j ↔ p.2.1 = 1) ∨
          ((∀ i j : Fin P.cusp.count, i ≠ j →
            Disjoint ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
              ((P.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})) ∧
          (∀ z (hz : z ∈ F.zero.centres) z' (hz' : z' ∈ F.zero.centres), z ≠ z' →
            Disjoint (riemannianBallOf (S.g n) z.val (F.zero.zero z hz).radius)
              (riemannianBallOf (S.g n) z'.val (F.zero.zero z' hz').radius)) ∧
          ∀ z (hz : z ∈ F.zero.centres) (i : Fin P.cusp.count),
            Disjoint (riemannianBallOf (S.g n) z.val (F.zero.zero z hz).radius)
              ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})))) := by
  obtain ⟨V, R, n₀, hR⟩ := exists_boundarySequenceAssignment E S
  refine ⟨V, R, n₀, fun n hn => ?_⟩
  obtain ⟨⟨P, hPB, -, ρ, hρpos, rest1⟩, -⟩ := hR n hn
  obtain ⟨-, -, -, -, -, -, -, -, -, ha, hconn, ĝ, O, hO, hOsub, hOeq, hle, hcomp, hF⟩ := rest1
  refine ⟨P, hPB, ρ, hρpos, ha, hconn, ĝ, O, hO, hOsub, hOeq, hle, hcomp, fun oM => ?_⟩
  obtain ⟨F, hFout⟩ := hF oM
  have hzb := hFout.2.2.1
  refine ⟨F, hFout.1, hFout.2.1, hzb, ?_⟩
  rcases hFout.2.2.2.2.2.2 with hprod | hdisj
  · exact Or.inl hprod
  · refine Or.inr ⟨fun i j hij => (hdisj.1 i j hij).1,
      fun z hz z' hz' hne => ?_, hdisj.2.1⟩
    let instM : MetricSpace ((S.W n).pieceInterior ⊤) := inducedMetricSpace ĝ
    let instN := F.instMetricN
    let instCh := F.instChartedN
    let instC := F.instMetricC
    exact disjoint_image_eq_BBS Subtype.val Subtype.val_injective
      (hzb z hz) (hzb z' hz') (F.zero.disjoint z hz z' hz' hne)

end DifferentialGeometry.Geometry.Collapse

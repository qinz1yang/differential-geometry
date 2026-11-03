module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeightCircleBinding
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeightEdgeBinding
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeightSlimDifferential
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLocalChartFamilyWithZeroCurvatureConsequences

@[expose] public section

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

theorem exists_joint_affineHeightApproximationConstants {θ ν : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hν : 0 < ν)
    (hν1 : ν < 1 / 1000000) :
    ∃ σC : ℝ, 0 < σC ∧ ∃ ηC : ℝ, 0 < ηC ∧
    ∀ Δ νS : ℝ, 1 ≤ Δ → 0 < νS → νS < 1 →
    ∃ σE : ℝ, 0 < σE ∧ ∃ ηE : ℝ, 0 < ηE ∧ ∃ σS : ℝ, 0 < σS ∧ ∃ ηS : ℝ, 0 < ηS ∧
    ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
      (g : SmoothRiemannianMetric W.model W.Carrier) {K : ℕ} {A : ℝ → ℝ} {w₀ εB : ℝ}
      (P : BoundaryCollar W g K A w₀ εB) (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p)
      {Λ : ℝ} {β : ℕ → ℝ} {σs : ℝ} {Kf : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz n : ℝ}
      (ĝ : SmoothRiemannianMetric 𝓘(ℝ, E3) (W.pieceInterior ⊤)),
      1 ≤ K → 0 ≤ Λ →
      (∀ x y, ENNReal.ofReal |ρ x - ρ y| ≤ ENNReal.ofReal Λ * riemannianEDistOf g x y) →
      (∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        ρ ((P.cusp.collar i).toFun q) ≤ β 1 ^ 3 / 2000) →
      (∀ x : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g x →
        ĝ.inner x = (pieceInteriorMetric W g ⊤).inner x) →
      (∀ p, 0 < distanceToBoundary W g p →
        n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
          (distanceToBoundary W g p).toReal / ρ p) →
      (∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        2 * ρ ((P.cusp.collar i).toFun q) * (12 * (1000000 * Δ) + 1000) < θ ^ 2 / 10 ^ 8) →
      32 * ηC⁻¹ ≤ n → 32 * ηE⁻¹ ≤ n → 32 * ηS⁻¹ ≤ n → 32 * (1000000 * Δ) ≤ n →
      w₀ ≤ β 1 ^ 2 / 1000 → εB ≤ β 1 ^ 2 / 1000 → εB ≤ θ ^ 2 / 40000000 →
      w₀ ≤ θ ^ 2 / 40000000 →
      950000 * Δ * Λ ≤ 1 / 2 → 0 < β 1 → 2 * β 1 ≤ ηC → 2 * β 1 ≤ ηE → 2 * β 1 ≤ ηS →
      1000000 * Δ * β 1 ^ 3 < 1 → 3 * β 1 ≤ σS → β 1 * (2 * (1950002 * Δ + 1)) ≤ 1 →
      β 1 ≤ θ ^ 2 / 10000000 → 3 * β 2 ≤ σC → β 2 ≤ θ ^ 2 / 10000000 → 3 * νS ≤ β 2 →
      3 * ν ≤ β 3 → β 3 < 1 → σC⁻¹ ≤ Lmax → σE⁻¹ ≤ Lmax → σS⁻¹ ≤ Lmax →
      γ ≤ θ ^ 2 / 10000000 → 3 * b ≤ σE → b * (2 * (421 * Δ + 1)) ≤ 1 →
      b ≤ θ ^ 2 / 10000000 → s < 1 / 1000000 → μ * Δ ≤ θ / 4 → 0 ≤ σc →
      σc ≤ θ ^ 2 / 10000000 → 0 < σs → σs ≤ θ ^ 2 / 10000000 → vs ≤ θ / 4 →
      letI := inducedMetricSpace ĝ
      ∀ (_ : CompleteSpace (W.pieceInterior ⊤)) (U₁ U₂ Ue₁ Ue₂ : Set (W.pieceInterior ⊤)),
      (∀ x ∈ U₁, ENNReal.ofReal 5 < distanceToBoundary W g x) →
      ∀ F : LocalChartFamilyWithRankBoundOn (W.pieceInterior ⊤) ĝ (inducedMetricSpace_hmetric ĝ)
          (fun x => ρ x) (fun x => hρ x) Λ β Δ σs Kf σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
          vs ζ Λz U₁ U₂ Ue₁ Ue₂,
      (∀ (j : W.pieceInterior ⊤) (hj : j ∈ F.circle.centres) (bb : Fin P.cusp.count),
        (∃ x ∈ tsupport (P.block bb),
          riemannianEDistOf g j.val x < ENNReal.ofReal (10 * ρ j)) →
        ∃ Ab : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1),
          Ab.comp (ContinuousLinearMap.adjoint Ab) = ContinuousLinearMap.id ℝ _ ∧
          (∀ y : W.pieceInterior ⊤, dist y j < 10 * ρ j →
            ‖EuclideanSpace.single 0 ((P.height bb y - P.height bb j) / ρ j) -
              Ab ((let c := F.circle.chart j hj;
                  letI := (inducedMetricSpace ĝ).rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j));
                  c.coord y) -
                (let c := F.circle.chart j hj;
                  letI := (inducedMetricSpace ĝ).rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j));
                  c.coord j))‖ < θ) ∧
          ∀ x : W.pieceInterior ⊤, dist x j < 10 * ρ j → ∃ θ' < θ,
            ∀ u : TangentSpace 𝓘(ℝ, E3) x,
            |mvfderiv 𝓘(ℝ, E3)
                (fun y : W.pieceInterior ⊤ =>
                  (P.height bb y - P.height bb j) / ρ j) x u -
              Ab (mvfderiv 𝓘(ℝ, E3) (let c := F.circle.chart j hj;
                  letI := (inducedMetricSpace ĝ).rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j));
                  c.coord) x u) 0| ≤
              θ' * Real.sqrt ((scaleMetric ((ρ j)⁻¹ ^ 2)
                (pow_pos (inv_pos.mpr (hρ j)) 2) ĝ).inner x u u)) ∧
      (∀ (j : W.pieceInterior ⊤) (hj : j ∈ F.edgeB.centres) (bb : Fin P.cusp.count),
        (∃ x ∈ tsupport (P.block bb),
          riemannianEDistOf g j.val x < ENNReal.ofReal (20 * Δ * ρ j)) →
        ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
          (∀ y : W.pieceInterior ⊤, dist y j < 20 * Δ * ρ j →
            |(P.height bb y - P.height bb j) / ρ j -
              a * (F.edgeB.coordOfMem j hj y - F.edgeB.coordOfMem j hj j)| < θ) ∧
          ∀ x : W.pieceInterior ⊤, dist x j < 20 * Δ * ρ j → ∃ θ' < θ,
            ∀ u : TangentSpace 𝓘(ℝ, E3) x,
            |mvfderiv 𝓘(ℝ, E3)
                (fun y : W.pieceInterior ⊤ =>
                  (P.height bb y - P.height bb j) / ρ j) x u -
              a * mvfderiv 𝓘(ℝ, E3) (F.edgeB.coordOfMem j hj) x u| ≤
              θ' * Real.sqrt ((scaleMetric ((ρ j)⁻¹ ^ 2)
                (pow_pos (inv_pos.mpr (hρ j)) 2) ĝ).inner x u u)) ∧
      ∀ (j : W.pieceInterior ⊤) (hj : j ∈ F.slim.centres) (bb : Fin P.cusp.count),
        (∃ x ∈ tsupport (P.block bb),
          riemannianEDistOf g j.val x < ENNReal.ofReal (950000 * Δ * ρ j)) →
        ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
          (∀ y : W.pieceInterior ⊤, dist y j < 950000 * Δ * ρ j →
            |(P.height bb y - P.height bb j) / ρ j -
              a * ((F.slim.centre j hj).coord y -
                (F.slim.centre j hj).coord j)| < θ) ∧
          ∀ x : W.pieceInterior ⊤, dist x j < 950000 * Δ * ρ j → ∃ θ' < θ,
            ∀ u : TangentSpace 𝓘(ℝ, E3) x,
            |mvfderiv 𝓘(ℝ, E3)
                (fun y : W.pieceInterior ⊤ =>
                  (P.height bb y - P.height bb j) / ρ j) x u -
              a * mvfderiv 𝓘(ℝ, E3) (F.slim.centre j hj).coord x u| ≤
              θ' * Real.sqrt ((scaleMetric ((ρ j)⁻¹ ^ 2)
                (pow_pos (inv_pos.mpr (hρ j)) 2) ĝ).inner x u u) := by
  refine (circle_differential hθ hθ1 hν (by linarith only [hν1])).elim fun σC c1 => ?_
  refine c1.2.2.elim fun ηC c2 => ?_
  refine ⟨σC, c1.1, ηC, c2.1, fun Δ νS hΔ1 hνS hνS1 => ?_⟩
  refine (boundary_height_differential_eq_edge_coord hθ hθ1 hν hν1 hΔ1).elim fun σE e1 => ?_
  refine e1.2.2.elim fun ηE e2 => ?_
  refine (slim_differential hθ hθ1 hνS hνS1 hΔ1).elim fun σS s1 => ?_
  refine s1.2.2.elim fun ηS s2 => ?_
  refine ⟨σE, e1.1, ηE, e2.1, σS, s1.1, ηS, s2.1, ?_⟩
  intro W _ g K A w₀ εB P ρ hρ Λ β σs Kf σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz n ĝ
    hK hΛ hlip hcol heq hbcp hB5 hnC hnE hnS hnL hwβ hεβ hεθ hwθ hΛC hβ1 hβηC hβηE hβηS hβL h3βS
    hβH hβθ hβ2σ hβ2θ hν2 hν3 hβ31 hσCL hσEL hσSL hγθ h3b hbH hbθ hs6 hμθ hσc0 hσcθ hσs0 hσsθ hvs
    hcN U₁ U₂ Ue₁ Ue₂ hU₁ F
  let instM_BIND : MetricSpace (W.pieceInterior ⊤) := inducedMetricSpace ĝ
  have hΔ0 : 0 < Δ := by linarith only [hΔ1]
  have hΛΔ : Λ ≤ Δ * Λ := le_mul_of_one_le_left hΛ hΔ1
  have hΔΛ0 : 0 ≤ Δ * Λ := mul_nonneg (le_of_lt hΔ0) hΛ
  have hΛ10 : 10 * Λ ≤ 1 / 2 := by linarith only [hΛΔ, hΔΛ0, hΛC]
  have hΛ20 : 20 * Δ * Λ ≤ 1 / 2 := by linarith only [hΔΛ0, hΛC]
  have hβΔ : 22 * Δ * β 1 ^ 3 < 1 := by
    have hβΔ0 : 0 ≤ Δ * β 1 ^ 3 :=
      mul_nonneg (le_of_lt hΔ0) (le_of_lt (pow_pos hβ1 3))
    linarith only [hβΔ0, hβL]
  have hθ2 : θ ^ 2 < 1 := by nlinarith only [hθ, hθ1]
  have hβ2' : β 2 < 1 := by linarith only [hβ2θ, hθ2]
  have hb6 : b < 1 / 1000000 := by linarith only [hbθ, hθ2]
  have hn130 : 32 * 130 ≤ n := by linarith only [hnL, hΔ1]
  have hn106 : 32 * (106 * Δ) ≤ n := by linarith only [hnL, hΔ1]
  have hLb0 : (0 : ℝ) ≤ 1000000 * Δ := mul_nonneg (by norm_num) (le_of_lt hΔ0)
  refine ⟨fun j hj bb hmeet => ?_, fun j hj bb hmeet => ?_, fun j hj bb hmeet => ?_⟩
  · exact c2.2.2 W g P ρ hρ ĝ hK hΛ hlip hcol heq hbcp hnC hβ1 hβηC hwβ hεβ hΛ10 hν3 hβ31 hβ2σ
      hσCL hγθ hβ2θ hεθ hwθ hLb0 hB5 hn130 hcN U₁ U₂ hU₁ F.toLocalChartFamilyWithZeroModelsOn j hj bb hmeet
  · exact e2.2.2 W g P ρ hρ ĝ hK hΛ hlip hcol heq hbcp hnE hβ1 hβηE hwβ hεβ hΛ20 hβΔ hσEL h3b
      hbH hb6 hs6 hμθ hσc0 hσcθ hbθ hεθ hwθ le_rfl hB5 hn106 hcN U₁ U₂ Ue₁ Ue₂ hU₁
      F.toLocalChartFamilyWithZeroModelsOn F.edgeB (F.edgeB_centres_subset hΔ0) j hj bb hmeet
  · exact s2.2.2 W g P ρ hρ ĝ hK hΛ hlip hcol heq hbcp hnS hβ1 hβηS hwβ hεβ hΛC hβL hν2 hβ2'
      hσSL h3βS hβH hvs hσs0 hσsθ hβθ hεθ hwθ le_rfl hB5 hnL hcN U₁ U₂ Ue₁ Ue₂ hU₁
      F.toLocalChartFamilyWithEdgeFamilyOn j hj bb hmeet

end DifferentialGeometry.Geometry.Collapse

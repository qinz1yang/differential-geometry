module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryOriginalDerivative
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeCollarExits
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceAugmented
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLocalChartFamilyWithZeroCurvatureConsequences

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

theorem hundred_delta_lambda_le (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) :
    100 * Δ * Λ ≤ 1 / 1000000 := by
  linarith

theorem reference_domain (hsep : S.SeparatedCollarZero) (hΛ : 0 < Λ) (hΔ : 1 ≤ Δ)
    (hβ1 : 0 < β 1) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hreq : β 1 ^ 3 * (1000000 * Δ) < 1)
    (p : W.Carrier) {C : ℝ} (hC : C ≤ 95 / 100 * (1000000 * Δ)) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    (S.boundaryCollar.toBoundaryCollar.boundarySupportList p (C * S.rho p)).Subsingleton ∧
      ∀ i ∈ S.boundaryCollar.toBoundaryCollar.boundarySupportList p (C * S.rho p),
        S.rho p < β 1 ^ 3 / 500 ∧
        (∀ y ∈ riemannianBallOf g p (C * S.rho p), ∃ q ∈ cuspDomain,
          (S.boundaryCollar.toBoundaryCollar.cusp.collar i).toFun q = y ∧ 19 < q.2.val 0 ∧
            q.2.val 0 < 91 ∧ 19 < S.boundaryCollar.toBoundaryCollar.height i y ∧
            S.boundaryCollar.toBoundaryCollar.height i y < 91) ∧
        ∀ z (hz : z ∈ S.family.zero.centres),
          Disjoint (riemannianBallOf g p (C * S.rho p))
            (riemannianBallOf g z.val (S.family.zero.zero z hz).radius) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  have hε : cuspTolerance (β 1) βd εN ≤ 1 / 4 :=
    (cuspTolerance_le_thousandth _ _ _).trans (by norm_num)
  have hΔ0 : 0 < Δ := by linarith
  have hΛΔ' := hundred_delta_lambda_le (Δ := Δ) (Λ := Λ) hΛΔ
  have hdisj : ∀ i j : Fin S.boundaryCollar.toBoundaryCollar.cusp.count, i ≠ j →
      Disjoint ((S.boundaryCollar.toBoundaryCollar.cusp.collar i).toFun ''
          {q : CuspHalfSpace | q.2.val 0 < 92})
        ((S.boundaryCollar.toBoundaryCollar.cusp.collar j).toFun ''
          {q : CuspHalfSpace | q.2.val 0 < 92}) := fun i j hij => (hsep.1 i j hij).1
  refine ⟨S.boundaryCollar.toBoundaryCollar.boundarySupportList_subsingleton hε hdisj
      S.rho_pos hΛ hΔ0 hβ1 S.scale_spec.2.1 S.scale_spec.2.2.2.1 hΛΔ' hreq hC p,
    fun i hi => ?_⟩
  have h := S.boundaryCollar.toBoundaryCollar.mem_boundarySupportList hε S.rho_pos hΛ
    hΔ0 hβ1 S.scale_spec.2.1 S.scale_spec.2.2.2.1 hΛΔ' hreq hC
    (fun z : {z // z ∈ S.family.zero.centres} => z.1.val)
    (fun z => (S.family.zero.zero z.1 z.2).radius) (fun z i => hsep.2.1 z.1 z.2 i) hi
  exact ⟨h.1, h.2.1, fun z hz => h.2.2 ⟨z, hz⟩⟩

theorem stage_lists (hsep : S.SeparatedCollarZero) (hΛ : 0 < Λ) (hΔ : 1 ≤ Δ)
    (hβ1 : 0 < β 1) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hreq : β 1 ^ 3 * (1000000 * Δ) < 1)
    (st : Fin 3) (a : W.Carrier) :
    (S.boundaryCollar.toBoundaryCollar.boundarySupportList a
        (boundaryStageDomain Δ st * S.rho a)).Subsingleton ∧
      ∀ i ∈ S.boundaryCollar.toBoundaryCollar.boundarySupportList a
        (boundaryStageDomain Δ st * S.rho a), S.rho a < β 1 ^ 3 / 500 := by
  have hC : boundaryStageDomain Δ st ≤ 95 / 100 * (1000000 * Δ) := by
    fin_cases st <;> simp [boundaryStageDomain] <;> nlinarith
  obtain ⟨h1, h2⟩ := S.reference_domain hsep hΛ hΔ hβ1 hΛΔ hreq a hC
  exact ⟨h1, fun i hi => (h2 i hi).1⟩

theorem boundary_support_and_cover_rows (hsep : S.SeparatedCollarZero) (hΛ : 0 < Λ) (hΔ : 1 ≤ Δ)
    (hβ1 : 0 < β 1) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hreq : β 1 ^ 3 * (1000000 * Δ) < 1) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    (∀ (p : W.Carrier) (C : ℝ), C ≤ 95 / 100 * (1000000 * Δ) →
      (S.boundaryCollar.toBoundaryCollar.boundarySupportList p (C * S.rho p)).Subsingleton ∧
      ∀ i ∈ S.boundaryCollar.toBoundaryCollar.boundarySupportList p (C * S.rho p),
        S.rho p < β 1 ^ 3 / 500 ∧
        (∀ y ∈ riemannianBallOf g p (C * S.rho p), ∃ q ∈ cuspDomain,
          (S.boundaryCollar.toBoundaryCollar.cusp.collar i).toFun q = y ∧ 19 < q.2.val 0 ∧
            q.2.val 0 < 91 ∧ 19 < S.boundaryCollar.toBoundaryCollar.height i y ∧
            S.boundaryCollar.toBoundaryCollar.height i y < 91) ∧
        ∀ z (hz : z ∈ S.family.zero.centres),
          Disjoint (riemannianBallOf g p (C * S.rho p))
            (riemannianBallOf g z.val (S.family.zero.zero z hz).radius)) ∧
    (∀ i, ContMDiff W.model 𝓘(ℝ, ℝ × ℝ) ∞ (S.boundaryCollar.toBoundaryCollar.block i)) ∧
    (∀ x : W.pieceInterior ⊤, ENNReal.ofReal 35 ≤ distanceToBoundary W g x →
      (∃ c, ∃ hc : c ∈ S.family.zero.centres,
          x ∈ ball c ((S.family.zero.zero c hc).radius / 10)) ∨
        (∃ j ∈ S.family.circle.centres, x ∈ ball j (2 * S.rho j)) ∨
        (∃ j ∈ S.family.slim.centres, x ∈ ball j (2 * (Δ * S.rho j))) ∨
        ∃ j ∈ S.family.edgeB.centres, dist x j < 2 * Δ * S.rho j) ∧
    ∀ j ∈ S.family.edgeB.centres,
      j ∈ {x : W.pieceInterior ⊤ | ENNReal.ofReal 20 < distanceToBoundary W g x} ∧
      ∀ x, dist x j < 100 * Δ * S.rho j →
        x ∈ {x : W.pieceInterior ⊤ | ENNReal.ofReal 10 < distanceToBoundary W g x} ∧
        ¬ @HasEuclideanSplitting.{0, 0} (W.pieceInterior ⊤)
          ((inducedMetricSpace S.completion.metric).rescale (S.rho x)⁻¹
            (inv_pos.mpr (S.rho_pos x))) x 3 (β 3) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  refine ⟨fun p C hC => S.reference_domain hsep hΛ hΔ hβ1 hΛΔ hreq p hC,
    fun i => S.boundaryCollar.toBoundaryCollar.contMDiff_block i, fun x hx => ?_,
    fun j hj => S.family.edgeB_collar_centres_no_euclideanSplitting hj⟩
  have hU : {x : W.pieceInterior ⊤ | ENNReal.ofReal 35 ≤ distanceToBoundary W g x} ⊆
      {x : W.pieceInterior ⊤ | ENNReal.ofReal 10 < distanceToBoundary W g x} := fun y hy =>
    lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)) hy
  exact S.family.toLocalChartFamilyWithRankBoundOn.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.fourFamilyCover hU x hx

end BoundarySupplyCore

end DifferentialGeometry.Geometry.Collapse
end

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

theorem boundary_support_and_cover_rows_with_derivative (hsep : S.SeparatedCollarZero) (hΛ : 0 < Λ) (hΔ : 1 ≤ Δ)
    (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b)
    (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hreq : β 1 ^ 3 * (1000000 * Δ) < 1)
    (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax) (he40 : e < 1 / 40)
    (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : σs ∈ Icc (0 : ℝ) 1) (hσc : σc ∈ Icc (0 : ℝ) 1)
    (hγc : γc ∈ Icc (0 : ℝ) 1) (hεr : εr ∈ Icc (0 : ℝ) 1) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    ((∀ (p : W.Carrier) (C : ℝ), C ≤ 95 / 100 * (1000000 * Δ) →
      (S.boundaryCollar.toBoundaryCollar.boundarySupportList p (C * S.rho p)).Subsingleton ∧
      ∀ i ∈ S.boundaryCollar.toBoundaryCollar.boundarySupportList p (C * S.rho p),
        S.rho p < β 1 ^ 3 / 500 ∧
        (∀ y ∈ riemannianBallOf g p (C * S.rho p), ∃ q ∈ cuspDomain,
          (S.boundaryCollar.toBoundaryCollar.cusp.collar i).toFun q = y ∧ 19 < q.2.val 0 ∧
            q.2.val 0 < 91 ∧ 19 < S.boundaryCollar.toBoundaryCollar.height i y ∧
            S.boundaryCollar.toBoundaryCollar.height i y < 91) ∧
        ∀ z (hz : z ∈ S.family.zero.centres),
          Disjoint (riemannianBallOf g p (C * S.rho p))
            (riemannianBallOf g z.val (S.family.zero.zero z hz).radius)) ∧
    (∀ i, ContMDiff W.model 𝓘(ℝ, ℝ × ℝ) ∞ (S.boundaryCollar.toBoundaryCollar.block i)) ∧
    (∀ x : W.pieceInterior ⊤, ENNReal.ofReal 35 ≤ distanceToBoundary W g x →
      (∃ c, ∃ hc : c ∈ S.family.zero.centres,
          x ∈ ball c ((S.family.zero.zero c hc).radius / 10)) ∨
        (∃ j ∈ S.family.circle.centres, x ∈ ball j (2 * S.rho j)) ∨
        (∃ j ∈ S.family.slim.centres, x ∈ ball j (2 * (Δ * S.rho j))) ∨
        ∃ j ∈ S.family.edgeB.centres, dist x j < 2 * Δ * S.rho j) ∧
    ∀ j ∈ S.family.edgeB.centres,
      j ∈ {x : W.pieceInterior ⊤ | ENNReal.ofReal 20 < distanceToBoundary W g x} ∧
      ∀ x, dist x j < 100 * Δ * S.rho j →
        x ∈ {x : W.pieceInterior ⊤ | ENNReal.ofReal 10 < distanceToBoundary W g x} ∧
        ¬ @HasEuclideanSplitting.{0, 0} (W.pieceInterior ⊤)
          ((inducedMetricSpace S.completion.metric).rescale (S.rho x)⁻¹
            (inv_pos.mpr (S.rho_pos x))) x 3 (β 3)) ∧
    ∀ (p : W.Carrier) (v : TangentSpace W.model p),
      ‖mvfderiv W.model S.boundaryOriginalMap p v‖ ≤
        boundaryDerivBound * Real.sqrt (g.inner p v v) := by
  have hΔΛ : 100 * Δ * Λ ≤ 1 / 100 := by nlinarith
  refine ⟨S.boundary_support_and_cover_rows hsep hΛ hΔ hβ1 hΛΔ hreq, fun p v => ?_⟩
  exact S.norm_mvfderiv_boundaryOriginalMap_le hΛ.le (by linarith) hμ hτ hΔΛ hV hβ1 hb
    (by linarith) hΔ hΛΔ hLmax he40 hT hσs hσc hγc hεr hsep p v

end BoundarySupplyCore

theorem BoundarySupply.whole_row
    (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ
      W g δn n B oM)
    (hsep : ¬ S.toBoundarySupplyCore.LabelledWholeProduct) (hΛ : 0 < Λ) (hΔ : 1 ≤ Δ)
    (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b)
    (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hreq : β 1 ^ 3 * (1000000 * Δ) < 1)
    (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax) (he40 : e < 1 / 40)
    (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : σs ∈ Icc (0 : ℝ) 1) (hσc : σc ∈ Icc (0 : ℝ) 1)
    (hγc : γc ∈ Icc (0 : ℝ) 1) (hεr : εr ∈ Icc (0 : ℝ) 1) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    ((∀ (p : W.Carrier) (C : ℝ), C ≤ 95 / 100 * (1000000 * Δ) →
      (S.boundaryCollar.toBoundaryCollar.boundarySupportList p (C * S.rho p)).Subsingleton ∧
      ∀ i ∈ S.boundaryCollar.toBoundaryCollar.boundarySupportList p (C * S.rho p),
        S.rho p < β 1 ^ 3 / 500 ∧
        (∀ y ∈ riemannianBallOf g p (C * S.rho p), ∃ q ∈ cuspDomain,
          (S.boundaryCollar.toBoundaryCollar.cusp.collar i).toFun q = y ∧ 19 < q.2.val 0 ∧
            q.2.val 0 < 91 ∧ 19 < S.boundaryCollar.toBoundaryCollar.height i y ∧
            S.boundaryCollar.toBoundaryCollar.height i y < 91) ∧
        ∀ z (hz : z ∈ S.family.zero.centres),
          Disjoint (riemannianBallOf g p (C * S.rho p))
            (riemannianBallOf g z.val (S.family.zero.zero z hz).radius)) ∧
    (∀ i, ContMDiff W.model 𝓘(ℝ, ℝ × ℝ) ∞ (S.boundaryCollar.toBoundaryCollar.block i)) ∧
    (∀ x : W.pieceInterior ⊤, ENNReal.ofReal 35 ≤ distanceToBoundary W g x →
      (∃ c, ∃ hc : c ∈ S.family.zero.centres,
          x ∈ ball c ((S.family.zero.zero c hc).radius / 10)) ∨
        (∃ j ∈ S.family.circle.centres, x ∈ ball j (2 * S.rho j)) ∨
        (∃ j ∈ S.family.slim.centres, x ∈ ball j (2 * (Δ * S.rho j))) ∨
        ∃ j ∈ S.family.edgeB.centres, dist x j < 2 * Δ * S.rho j) ∧
    ∀ j ∈ S.family.edgeB.centres,
      j ∈ {x : W.pieceInterior ⊤ | ENNReal.ofReal 20 < distanceToBoundary W g x} ∧
      ∀ x, dist x j < 100 * Δ * S.rho j →
        x ∈ {x : W.pieceInterior ⊤ | ENNReal.ofReal 10 < distanceToBoundary W g x} ∧
        ¬ @HasEuclideanSplitting.{0, 0} (W.pieceInterior ⊤)
          ((inducedMetricSpace S.completion.metric).rescale (S.rho x)⁻¹
            (inv_pos.mpr (S.rho_pos x))) x 3 (β 3)) ∧
    ∀ (p : W.Carrier) (v : TangentSpace W.model p),
      ‖mvfderiv W.model S.boundaryOriginalMap p v‖ ≤
        boundaryDerivBound * Real.sqrt (g.inner p v v) := by
  have hs := S.toBoundarySupplyCore.labelledWholeProduct_or_separatedCollarZero.resolve_left hsep
  exact S.toBoundarySupplyCore.boundary_support_and_cover_rows_with_derivative hs hΛ hΔ hμ hτ hV hβ1 hb hΛΔ hreq hLmax he40 hT
    hσs hσc hγc hεr

end DifferentialGeometry.Geometry.Collapse

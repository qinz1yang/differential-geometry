module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreSpec
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySupply

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

namespace BoundaryCollar

variable {W : CompactCarrier.{0}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ}
  {A : ℝ → ℝ} {w₀ ε : ℝ}

theorem cuspCore_disjoint_of_subset_zeroBall {P : BoundaryCollar W g K A w₀ ε}
    {u v : Fin P.cusp.count → W.Carrier → ℝ} {ζ : Type*} {Zb : ζ → Set W.Carrier}
    (h : P.BoundaryCuspCoreSpec u v Zb) {Z : Set W.Carrier} {j : ζ} (hZ : Z ⊆ Zb j)
    (b : Fin P.cusp.count) : Disjoint (P.cuspCore b u v) Z :=
  (h.disjoint_original_zero_balls b j).mono_right hZ

end BoundaryCollar

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

def zeroIndex : Type :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  letI := S.family.instMetricN
  letI := S.family.instChartedN
  letI := S.family.instMetricC
  {z : W.pieceInterior ⊤ // z ∈ S.family.zero.centres}

def zeroBall (z : S.zeroIndex) : Set W.Carrier :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  letI := S.family.instMetricN
  letI := S.family.instChartedN
  letI := S.family.instMetricC
  riemannianBallOf g z.1.val (S.family.zero.zero z.1 z.2).radius

theorem geometric_alternative :
    (∃ (i j : Fin S.boundaryCollar.cusp.count), i ≠ j ∧
        ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc (0 : ℝ) 1) W.Carrier ∞,
          (∀ p, D p ∈ S.boundaryCollar.cusp.component i ↔ (p.2 : ℝ) = 0) ∧
            ∀ p, D p ∈ S.boundaryCollar.cusp.component j ↔ (p.2 : ℝ) = 1) ∨
      ((∀ i j : Fin S.boundaryCollar.cusp.count, i ≠ j →
        Disjoint ((S.boundaryCollar.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
          ((S.boundaryCollar.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})) ∧
        ∀ (z : S.zeroIndex) (i : Fin S.boundaryCollar.cusp.count),
          Disjoint (S.zeroBall z)
            ((S.boundaryCollar.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})) := by
  rcases S.geometric_cases with hprod | ⟨hsep, hZ, -⟩
  · exact Or.inl hprod
  · exact Or.inr ⟨fun i j hij => (hsep i j hij).1, fun z i => hZ z.1 z.2 i⟩

theorem boundaryGeometricOutput_supply
    {u v : Fin S.boundaryCollar.cusp.count → W.Carrier → ℝ}
    (hu : ∀ i, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (u i))
    {εd c₃ : ℝ} (hεd : εd < 1 / 1000000) (hc₃0 : 0 ≤ c₃) (hc₃ : c₃ < 1 / 100000)
    (hBI : ∀ i x, |u i x - (S.boundaryCollar.block i x).1| < εd ∧ |v i x - (S.boundaryCollar.block i x).2| < εd)
    (hBFM : ∀ i, ∀ x ∈ S.boundaryCollar.safeBand i, v i x = 1)
    (hBD : ∀ i, ∀ x ∈ S.boundaryCollar.collarBand i, 38 ≤ S.boundaryCollar.height i x →
      S.boundaryCollar.height i x ≤ 42 →
      ∀ y : TangentSpace W.model x, |mvfderiv W.model (fun z => u i z - S.boundaryCollar.height i z) x y| ≤
        c₃ * Real.sqrt (g.inner x y y)) :
    BoundaryCollar.BoundaryGeometricOutput S.boundaryCollar.toBoundaryCollar u v
      S.zeroBall :=
  S.boundaryCollar.toBoundaryCollar.boundaryGeometricOutput
    (cuspTolerance_le_thousandth _ _ _) hu
    hεd hc₃0 hc₃ hBI hBFM hBD S.zeroBall S.geometric_alternative

theorem cuspCore_disjoint_of_subset_supplyZeroBall
    {u v : Fin S.boundaryCollar.cusp.count → W.Carrier → ℝ}
    (h : S.boundaryCollar.toBoundaryCollar.BoundaryCuspCoreSpec u v S.zeroBall)
    {κ : Type*} (Z : κ → Set W.Carrier) (c : κ → W.pieceInterior ⊤)
    (hZ : ∀ k,
      letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      letI := S.family.instMetricN
      letI := S.family.instChartedN
      letI := S.family.instMetricC
      ∃ hk : c k ∈ S.family.zero.centres,
        Z k ⊆ riemannianBallOf g (c k).val (S.family.zero.zero (c k) hk).radius)
    (i : Fin S.boundaryCollar.cusp.count) (k : κ) :
    Disjoint (S.boundaryCollar.cuspCore i u v) (Z k) := by
  obtain ⟨hk, hsub⟩ := hZ k
  exact BoundaryCollar.cuspCore_disjoint_of_subset_zeroBall h
    (j := (⟨c k, hk⟩ : S.zeroIndex)) hsub i

end BoundarySupplyCore

end DifferentialGeometry.Geometry.Collapse

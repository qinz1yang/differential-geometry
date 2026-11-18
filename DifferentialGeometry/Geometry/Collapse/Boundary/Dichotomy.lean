module

public import DifferentialGeometry.Geometry.Collapse.Boundary.Charts
public import DifferentialGeometry.Geometry.Collapse.BoundaryZeroSublevelForget
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCollarAlternative
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspRequest

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

attribute [local instance] DifferentialGeometry.Geometry.Collapse.connectedSpace_pieceInterior_top

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {Bscale : BoundaryScale W g w Λ}

def LabelledWholeProduct {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {A : ℝ → ℝ} {δn ε : ℝ}
    (P : BoundaryCollarWithProductOrSeparation W g K A δn ε) : Prop :=
  ∃ (i j : Fin P.cusp.count), i ≠ j ∧
    ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc (0 : ℝ) 1)
      W.Carrier ∞,
      (∀ p, D p ∈ P.cusp.component i ↔ p.2.1 = 0) ∧
        ∀ p, D p ∈ P.cusp.component j ↔ p.2.1 = 1

def boundaryCuspDichotomy (_β : ℕ → ℝ) (_βd _εN : ℝ)
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (_β 1) _βd _εN)) : Prop :=
  ((  ∃ (i j : Fin P.cusp.count), i ≠ j ∧
    ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc (0 : ℝ) 1)
      W.Carrier ∞,
      (∀ p, D p ∈ P.cusp.component i ↔ p.2.1 = 0) ∧
        ∀ p, D p ∈ P.cusp.component j ↔ p.2.1 = 1) ∨
  (  (∀ i j : Fin P.cusp.count, i ≠ j →
    Disjoint ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
      ((P.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}) ∧
    Disjoint {x | P.level i x ≤ 90} {y | P.level j y ≤ 90} ∧
    ∀ x y, P.level i x ≤ 90 → P.level j y ≤ 90 →
      ENNReal.ofReal 1 ≤ riemannianEDistOf g x y)))

def boundaryZeroBallDisjointCusp (_β : ℕ → ℝ) (_βd _εN : ℝ)
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (_β 1) _βd _εN))
    (M : BoundaryCompletion W g)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM) :
    Prop :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  letI := F.instMetricN
  letI := F.instChartedN
  letI := F.instMetricC
  ((  ∃ (i j : Fin P.cusp.count), i ≠ j ∧
    ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc (0 : ℝ) 1)
      W.Carrier ∞,
      (∀ p, D p ∈ P.cusp.component i ↔ p.2.1 = 0) ∧
        ∀ p, D p ∈ P.cusp.component j ↔ p.2.1 = 1) ∨
  (  ∀ z (hz : z ∈ F.zero.centres) (i : Fin P.cusp.count),
    Disjoint (riemannianBallOf g z.val (F.zero.zero z hz).radius)
      ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})))

def boundaryZeroBallDisjointBlocks (_β : ℕ → ℝ) (_βd _εN : ℝ)
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (_β 1) _βd _εN))
    (M : BoundaryCompletion W g)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM) :
    Prop :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  letI := F.instMetricN
  letI := F.instChartedN
  letI := F.instMetricC
  ((  ∃ (i j : Fin P.cusp.count), i ≠ j ∧
    ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc (0 : ℝ) 1)
      W.Carrier ∞,
      (∀ p, D p ∈ P.cusp.component i ↔ p.2.1 = 0) ∧
        ∀ p, D p ∈ P.cusp.component j ↔ p.2.1 = 1) ∨
  (  Disjoint (⋃ z, ⋃ hz : z ∈ F.zero.centres,
      riemannianBallOf g z.val (F.zero.zero z hz).radius)
    (⋃ i, tsupport (P.toBoundaryCollar.block i))))

end DifferentialGeometry.Geometry.Collapse

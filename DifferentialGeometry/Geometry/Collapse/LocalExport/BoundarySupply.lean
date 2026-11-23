module

public import DifferentialGeometry.Geometry.Collapse.Boundary.Cusp
public import DifferentialGeometry.Geometry.Collapse.Boundary.Charts
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCollarAlternative
public import DifferentialGeometry.Geometry.Collapse.Boundary.BoundaryDataGeometry
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeightEdge
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspPhysical
public import DifferentialGeometry.Geometry.Collapse.BoundaryZeroSublevelForget
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspRequest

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

attribute [local instance] interiorCharted interiorManifold

structure BoundaryCompletionData (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier) where
  metric : SmoothRiemannianMetric 𝓘(ℝ, E3) (W.pieceInterior ⊤)
  agree : Set (W.pieceInterior ⊤)
  isOpen_agree : IsOpen agree
  far_subset_agree :
    {x : W.pieceInterior ⊤ | ENNReal.ofReal 4 ≤ distanceToBoundary W g x} ⊆ agree
  inner_eq_on_agree : ∀ x ∈ agree, metric.inner x = (pieceInteriorMetric W g ⊤).inner x
  inner_le : ∀ (x : W.pieceInterior ⊤) (v : TangentSpace 𝓘(ℝ, E3) x),
    (pieceInteriorMetric W g ⊤).inner x v v ≤ metric.inner x v v
  complete : @CompleteSpace (W.pieceInterior ⊤) (inducedMetricSpace metric).toUniformSpace

structure BoundarySupplyCore (K : ℕ) (A : ℝ → ℝ) (β : ℕ → ℝ)
    (βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
    (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier) (δn : ℝ) (n : ℕ)
    (B : NearlyCuspidalBoundary W g K δn)
    (oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3) where
  boundaryCollar : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN)
  rho : W.Carrier → ℝ
  rho_pos : ∀ p, 0 < rho p
  completion : BoundaryCompletionData W g
  family :
    letI := inducedMetricSpace completion.metric
    letI := completion.complete
    BoundaryLocalChartFamilyWithZeroSublevelTypes (W.pieceInterior ⊤) completion.metric
      (inducedMetricSpace_hmetric completion.metric) (fun x => rho x) (fun x => rho_pos x) Λ β Δ
      σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
      {x | ENNReal.ofReal 10 < distanceToBoundary W g x}
      {x | ENNReal.ofReal 20 ≤ distanceToBoundary W g x}
      {x | ENNReal.ofReal 20 < distanceToBoundary W g x}
      {x | ENNReal.ofReal 35 ≤ distanceToBoundary W g x} oM
  cusp_eq : boundaryCollar.cusp = B
  scale_spec :
    ContMDiff W.model 𝓘(ℝ, ℝ) ∞ rho ∧
    (∀ x y, ENNReal.ofReal |rho x - rho y| ≤ ENNReal.ofReal Λ * riemannianEDistOf g x y) ∧
    (∀ p, firstVolumeScale g p w / 2 < rho p ∧
      rho p < 2 * firstVolumeScale g p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))) ∧
    (∀ (i : Fin boundaryCollar.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
      rho ((boundaryCollar.cusp.collar i).toFun q) ≤ β 1 ^ 3 / 2000) ∧
    (∀ p, 0 < distanceToBoundary W g p →
      (n : ℝ) * (distanceToBoundary W g p).toReal /
          ((distanceToBoundary W g p).toReal + 3) <
        (distanceToBoundary W g p).toReal / rho p)
  cusp_spec : boundaryCuspSmallRadius δn w Λ boundaryCollar.toBoundaryCollar rho
  transport_spec :
    letI := inducedMetricSpace completion.metric
    letI := completion.complete
    (∀ j : W.pieceInterior ⊤,
      ENNReal.ofReal 10 < distanceToBoundary W g j →
      Subtype.val '' Metric.ball j
          (4 * (2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * rho j) =
        riemannianBallOf g j.val
          (4 * (2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * rho j) ∧
      ∀ y ∈ Metric.ball j ((2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * rho j),
        ∀ z ∈ Metric.ball j ((2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * rho j),
          riemannianEDistOf g y.val z.val = edist y z) ∧
    (letI := family.instMetricN
    letI := family.instChartedN
    letI := family.instMetricC
    ∀ c (hc : c ∈ family.zero.centres),
      Subtype.val '' Metric.ball c (400 * (family.zero.zero c hc).radius) =
        riemannianBallOf g c.val (400 * (family.zero.zero c hc).radius) ∧
      ∀ y ∈ Metric.ball c (400 * (family.zero.zero c hc).radius),
        ∀ z ∈ Metric.ball c (400 * (family.zero.zero c hc).radius),
          riemannianEDistOf g y.val z.val = edist y z)
  geometric_cases :
    letI := inducedMetricSpace completion.metric
    letI := completion.complete
    letI := family.instMetricN
    letI := family.instChartedN
    letI := family.instMetricC
    (∃ (i j : Fin boundaryCollar.cusp.count), i ≠ j ∧
      ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc (0 : ℝ) 1)
        W.Carrier ∞,
        (∀ p, D p ∈ boundaryCollar.cusp.component i ↔ p.2.1 = 0) ∧
          ∀ p, D p ∈ boundaryCollar.cusp.component j ↔ p.2.1 = 1) ∨
    ((∀ i j : Fin boundaryCollar.cusp.count, i ≠ j →
      Disjoint ((boundaryCollar.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
        ((boundaryCollar.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}) ∧
      Disjoint {x | boundaryCollar.level i x ≤ 90} {y | boundaryCollar.level j y ≤ 90} ∧
      ∀ x y, boundaryCollar.level i x ≤ 90 → boundaryCollar.level j y ≤ 90 →
        ENNReal.ofReal 1 ≤ riemannianEDistOf g x y) ∧
    (∀ z (hz : z ∈ family.zero.centres) (i : Fin boundaryCollar.cusp.count),
      Disjoint (riemannianBallOf g z.val (family.zero.zero z hz).radius)
        ((boundaryCollar.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})) ∧
    Disjoint (⋃ z, ⋃ hz : z ∈ family.zero.centres,
        riemannianBallOf g z.val (family.zero.zero z hz).radius)
      (⋃ i, tsupport (boundaryCollar.toBoundaryCollar.block i)))

structure BoundarySupply (K : ℕ) (A : ℝ → ℝ) (β : ℕ → ℝ)
    (βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ)
    (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier) (δn : ℝ) (n : ℕ)
    (B : NearlyCuspidalBoundary W g K δn)
    (oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3)
    extends BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      ζ Λz W g δn n B oM where
  ba_spec :
    letI := inducedMetricSpace completion.metric
    letI := completion.complete
    (∀ (j : W.pieceInterior ⊤) (hj : j ∈ family.forgetZeroSublevelTypes.circle.centres)
      (bb : Fin boundaryCollar.cusp.count),
      (∃ x ∈ tsupport (boundaryCollar.toBoundaryCollar.block bb),
        riemannianEDistOf g j.val x < ENNReal.ofReal (10 * rho j)) →
      ∃ Ab : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1),
        Ab.comp (ContinuousLinearMap.adjoint Ab) = ContinuousLinearMap.id ℝ _ ∧
        (∀ y : W.pieceInterior ⊤, dist y j < 10 * rho j →
          ‖EuclideanSpace.single 0 ((boundaryCollar.height bb y - boundaryCollar.height bb j) / rho j) -
            Ab ((let c := family.forgetZeroSublevelTypes.circle.chart j hj;
                letI := (inducedMetricSpace completion.metric).rescale (rho j)⁻¹
                    (inv_pos.mpr (rho_pos j));
                c.coord y) -
              (let c := family.forgetZeroSublevelTypes.circle.chart j hj;
                letI := (inducedMetricSpace completion.metric).rescale (rho j)⁻¹
                    (inv_pos.mpr (rho_pos j));
                c.coord j))‖ < θ) ∧
        ∀ x : W.pieceInterior ⊤, dist x j < 10 * rho j → ∃ θ' < θ,
          ∀ u : TangentSpace 𝓘(ℝ, E3) x,
          |mvfderiv 𝓘(ℝ, E3)
              (fun y : W.pieceInterior ⊤ =>
                (boundaryCollar.height bb y - boundaryCollar.height bb j) / rho j) x u -
            Ab (mvfderiv 𝓘(ℝ, E3) (let c := family.forgetZeroSublevelTypes.circle.chart j hj;
                letI := (inducedMetricSpace completion.metric).rescale (rho j)⁻¹
                    (inv_pos.mpr (rho_pos j));
                c.coord) x u) 0| ≤
            θ' * Real.sqrt ((scaleMetric ((rho j)⁻¹ ^ 2)
              (pow_pos (inv_pos.mpr (rho_pos j)) 2) completion.metric).inner x u u)) ∧
    (∀ (j : W.pieceInterior ⊤) (hj : j ∈ family.forgetZeroSublevelTypes.edgeB.centres)
      (bb : Fin boundaryCollar.cusp.count),
      (∃ x ∈ tsupport (boundaryCollar.toBoundaryCollar.block bb),
        riemannianEDistOf g j.val x < ENNReal.ofReal (20 * Δ * rho j)) →
      ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
        (∀ y : W.pieceInterior ⊤, dist y j < 20 * Δ * rho j →
          |(boundaryCollar.height bb y - boundaryCollar.height bb j) / rho j -
            a * (family.forgetZeroSublevelTypes.edgeB.coordOfMem j hj y -
              family.forgetZeroSublevelTypes.edgeB.coordOfMem j hj j)| < θ) ∧
        ∀ x : W.pieceInterior ⊤, dist x j < 20 * Δ * rho j → ∃ θ' < θ,
          ∀ u : TangentSpace 𝓘(ℝ, E3) x,
          |mvfderiv 𝓘(ℝ, E3)
              (fun y : W.pieceInterior ⊤ =>
                (boundaryCollar.height bb y - boundaryCollar.height bb j) / rho j) x u -
            a * mvfderiv 𝓘(ℝ, E3) (family.forgetZeroSublevelTypes.edgeB.coordOfMem j hj) x u| ≤
            θ' * Real.sqrt ((scaleMetric ((rho j)⁻¹ ^ 2)
              (pow_pos (inv_pos.mpr (rho_pos j)) 2) completion.metric).inner x u u)) ∧
    ∀ (j : W.pieceInterior ⊤) (hj : j ∈ family.forgetZeroSublevelTypes.slim.centres)
      (bb : Fin boundaryCollar.cusp.count),
      (∃ x ∈ tsupport (boundaryCollar.toBoundaryCollar.block bb),
        riemannianEDistOf g j.val x < ENNReal.ofReal (950000 * Δ * rho j)) →
      ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
        (∀ y : W.pieceInterior ⊤, dist y j < 950000 * Δ * rho j →
          |(boundaryCollar.height bb y - boundaryCollar.height bb j) / rho j -
            a * ((family.forgetZeroSublevelTypes.slim.centre j hj).coord y -
              (family.forgetZeroSublevelTypes.slim.centre j hj).coord j)| < θ) ∧
        ∀ x : W.pieceInterior ⊤, dist x j < 950000 * Δ * rho j → ∃ θ' < θ,
          ∀ u : TangentSpace 𝓘(ℝ, E3) x,
          |mvfderiv 𝓘(ℝ, E3)
              (fun y : W.pieceInterior ⊤ =>
                (boundaryCollar.height bb y - boundaryCollar.height bb j) / rho j) x u -
            a * mvfderiv 𝓘(ℝ, E3) (family.forgetZeroSublevelTypes.slim.centre j hj).coord
              x u| ≤
            θ' * Real.sqrt ((scaleMetric ((rho j)⁻¹ ^ 2)
              (pow_pos (inv_pos.mpr (rho_pos j)) 2) completion.metric).inner x u u)

namespace BoundarySupplyCore

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    W g δn n B oM)

abbrev collar :
    BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN) :=
  S.boundaryCollar

abbrev scale : BoundaryScale W g w Λ where
  rho := S.rho
  rho_pos := S.rho_pos
  smooth := S.scale_spec.1
  lipschitz := S.scale_spec.2.1
  volume_sandwich := S.scale_spec.2.2.1

abbrev boundaryCompletion : BoundaryCompletion W g where
  metric := S.completion.metric
  agree := S.completion.agree
  isOpen_agree := S.completion.isOpen_agree
  far_subset_agree := S.completion.far_subset_agree
  inner_eq_on_agree := S.completion.inner_eq_on_agree
  inner_le := S.completion.inner_le
  complete := S.completion.complete

abbrev charts :
    BoundaryCharts W g S.boundaryCompletion w Λ S.scale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ
      δ εr e T V vs ζ Λz oM :=
  S.family

theorem cuspEq : S.collar.cusp = B :=
  S.cusp_eq

theorem scaleCuspBound : boundaryScaleCuspBound β S.collar.toBoundaryCollar S.scale.rho :=
  S.scale_spec.2.2.2.1

theorem scaleIndexLower : boundaryScaleIndexLower g S.scale.rho n :=
  S.scale_spec.2.2.2.2

theorem cuspSmall : boundaryCuspSmallRadius δn w Λ S.collar.toBoundaryCollar S.scale.rho :=
  S.cusp_spec

theorem transportBall : boundaryTransportBall S.boundaryCompletion S.scale β Δ V b :=
  S.transport_spec.1

theorem transportZeroBallMetrics :
    boundaryTransportZeroBallMetrics S.boundaryCompletion S.charts :=
  S.transport_spec.2

theorem geometricCases :
    letI := inducedMetricSpace S.boundaryCompletion.metric
    letI := S.boundaryCompletion.complete
    letI := S.charts.instMetricN
    letI := S.charts.instChartedN
    letI := S.charts.instMetricC
    LabelledWholeProduct S.collar ∨
      ((∀ i j : Fin S.collar.cusp.count, i ≠ j →
        Disjoint ((S.collar.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
          ((S.collar.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}) ∧
        Disjoint {x | S.collar.level i x ≤ 90} {y | S.collar.level j y ≤ 90} ∧
        ∀ x y, S.collar.level i x ≤ 90 → S.collar.level j y ≤ 90 →
          ENNReal.ofReal 1 ≤ riemannianEDistOf g x y) ∧
      (∀ z (hz : z ∈ S.charts.zero.centres) (i : Fin S.collar.cusp.count),
        Disjoint (riemannianBallOf g z.val (S.charts.zero.zero z hz).radius)
          ((S.collar.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})) ∧
      Disjoint (⋃ z, ⋃ hz : z ∈ S.charts.zero.centres,
          riemannianBallOf g z.val (S.charts.zero.zero z hz).radius)
        (⋃ i, tsupport (S.collar.toBoundaryCollar.block i))) :=
  S.geometric_cases

def localCoveringFamily :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    LocalChartFamilyWithRankBoundOn (W.pieceInterior ⊤) S.completion.metric
      (inducedMetricSpace_hmetric S.completion.metric) (fun x => S.rho x) (fun x => S.rho_pos x)
      Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
      {x | ENNReal.ofReal 10 < distanceToBoundary W g x}
      {x | ENNReal.ofReal 20 ≤ distanceToBoundary W g x}
      {x | ENNReal.ofReal 20 < distanceToBoundary W g x}
      {x | ENNReal.ofReal 35 ≤ distanceToBoundary W g x} :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  S.family.forgetZeroSublevelTypes

def activeEdge :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    EdgeFamilyOn (W.pieceInterior ⊤) S.completion.metric
      (inducedMetricSpace_hmetric S.completion.metric) (fun x => S.rho x) (fun x => S.rho_pos x)
      β Δ σc μ b s b' s' ε γc βc
      {x | ENNReal.ofReal 20 < distanceToBoundary W g x}
      {x | ENNReal.ofReal 35 ≤ distanceToBoundary W g x} :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  S.family.edgeB

def activeCircle :
    letI := inducedMetricSpace S.completion.metric
    CircleFamilyOn 𝓘(ℝ, E3) (W.pieceInterior ⊤) (fun x => S.rho x) (fun x => S.rho_pos x) β
      {x | ENNReal.ofReal 10 < distanceToBoundary W g x}
      {x | ENNReal.ofReal 20 ≤ distanceToBoundary W g x} :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  S.family.circle

def activeSlim :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    SlimFamilyOn (W.pieceInterior ⊤) S.completion.metric
      (inducedMetricSpace_hmetric S.completion.metric) (fun x => S.rho x) (fun x => S.rho_pos x)
      β Δ σs K {x | ENNReal.ofReal 10 < distanceToBoundary W g x}
      {x | ENNReal.ofReal 20 ≤ distanceToBoundary W g x} :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  S.family.slim

def edgeHeightRaw (x : W.pieceInterior ⊤) : ℝ :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  S.activeEdge.smoothing x / S.rho x

theorem localCoveringFamily_edgeB_eq_activeEdge :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    S.localCoveringFamily.edgeB = S.activeEdge :=
  Eq.refl S.activeEdge

theorem activeEdge_eq :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    S.activeEdge = S.family.edgeB :=
  Eq.refl S.activeEdge

theorem edgeHeightRaw_apply (x : W.pieceInterior ⊤) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    S.edgeHeightRaw x = S.family.edgeB.smoothing x / S.rho x :=
  by
    rfl

end BoundarySupplyCore

namespace BoundarySupply

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM)

theorem circleHeightAlignment :
    boundaryCircleHeightAlignment θ S.collar.toBoundaryCollar S.boundaryCompletion S.scale
      S.charts :=
  S.ba_spec.1

theorem edgeHeightAlignment :
    boundaryEdgeHeightAlignment θ S.collar.toBoundaryCollar S.boundaryCompletion S.scale
      S.charts :=
  S.ba_spec.2.1

theorem slimHeightAlignment :
    boundarySlimHeightAlignment θ S.collar.toBoundaryCollar S.boundaryCompletion S.scale
      S.charts :=
  S.ba_spec.2.2

end BoundarySupply

end DifferentialGeometry.Geometry.Collapse

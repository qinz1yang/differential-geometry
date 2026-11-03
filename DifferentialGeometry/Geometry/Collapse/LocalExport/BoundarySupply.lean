module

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

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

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
  cusp_spec :
    δn ≤ βd ^ 2 / 1000 ∧
    (∀ r : ℝ, 0 < r →
      1000 * δn ^ 2 <
        w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin boundaryCollar.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        rho ((boundaryCollar.cusp.collar i).toFun q) < r) ∧
    (∀ L γd : ℝ, 0 ≤ L → βd < γd → γd < 1 →
      1000 * δn ^ 2 <
        w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (βd ^ 3 / (2000 * (1 + L)) / 4) ^ 2 →
      ∀ (i : Fin boundaryCollar.cusp.count) (q₀ : CuspHalfSpace), 2 ≤ q₀.2.val 0 → q₀.2.val 0 ≤ 98 →
        5 ≤ boundaryCollar.height i ((boundaryCollar.cusp.collar i).toFun q₀) →
        boundaryCollar.height i ((boundaryCollar.cusp.collar i).toFun q₀) ≤ 95 →
        letI := (inducedMetricSpace g).rescale (rho ((boundaryCollar.cusp.collar i).toFun q₀))⁻¹
          (inv_pos.mpr (rho_pos _));
        letI := (inducedMetricSpace (boundaryCollar.cusp.collar i).cusp.torusMetric).rescale
          ((rho ((boundaryCollar.cusp.collar i).toFun q₀))⁻¹ * Real.exp (-(q₀.2.val 0) / 2))
          (mul_pos (inv_pos.mpr (rho_pos _)) (Real.exp_pos _));
        ∃ t₀ : Topology.Torus, t₀ = q₀.1 ∧ ∃ f : KleinerLottApprox ((boundaryCollar.cusp.collar i).toFun q₀)
            (WithLp.toLp 2 ((0 : ℝ), t₀)) βd,
          (∀ x, (f.toFun x).fst =
            (boundaryCollar.height i x - boundaryCollar.height i ((boundaryCollar.cusp.collar i).toFun q₀)) /
              rho ((boundaryCollar.cusp.collar i).toFun q₀)) ∧
          ∀ x, (rho ((boundaryCollar.cusp.collar i).toFun q₀))⁻¹ *
              (riemannianEDistOf g x ((boundaryCollar.cusp.collar i).toFun q₀)).toReal ≤ βd⁻¹ + βd →
            (f.toFun x).snd = (invFunOn (boundaryCollar.cusp.collar i).toFun cuspDomain x).1) ∧
    (∀ (i : Fin boundaryCollar.cusp.count) (p : CuspHalfSpace), p ∈ cuspDomain → 2 ≤ p.2.val 0 →
      p.2.val 0 ≤ 98 →
      (∀ u : TangentSpace W.model ((boundaryCollar.cusp.collar i).toFun p),
        |mvfderiv W.model (boundaryCollar.height i) ((boundaryCollar.cusp.collar i).toFun p) u| ≤
          (1 + 2 * (εN + βd ^ 2 / 1000)) *
            Real.sqrt (g.inner ((boundaryCollar.cusp.collar i).toFun p) u u)) ∧
      ∀ (R : ℝ), 0 < R → ∀ u w : TangentSpace W.model ((boundaryCollar.cusp.collar i).toFun p),
        R⁻¹ * |(CovariantDerivative.trivial W.model W.Carrier ℝ).hessian
            (LeviCivita g) (boundaryCollar.height i) ((boundaryCollar.cusp.collar i).toFun p) u w| ≤
          2 * R * (R⁻¹ * Real.sqrt (g.inner ((boundaryCollar.cusp.collar i).toFun p) u u)) *
            (R⁻¹ * Real.sqrt (g.inner ((boundaryCollar.cusp.collar i).toFun p) w w))) ∧
    (∀ H : ℝ, 0 < H →
      1000 * δn ^ 2 <
        w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (H⁻¹ / 4) ^ 2 →
    ∀ (i : Fin boundaryCollar.cusp.count) (pa p : CuspHalfSpace), pa.2.val 0 ≤ 96 → 19 ≤ p.2.val 0 →
      p.2.val 0 ≤ 91 →
    ∀ (a : ℝ) (c : ℝ → W.Carrier) (x₀ ℓ : ℝ), 0 < ℓ → ℓ ≤ H →
      (∀ t ∈ Icc x₀ (x₀ + ℓ), ContMDiffAt 𝓘(ℝ, ℝ) W.model 2 c t) →
      (∀ t ∈ Icc x₀ (x₀ + ℓ), HasGeodesicEquationAt g c t) →
      (∀ t ∈ Icc x₀ (x₀ + ℓ), g.inner (c t)
        (mfderiv 𝓘(ℝ, ℝ) W.model c t ((NormedSpace.fromTangentSpace t).symm 1))
        (mfderiv 𝓘(ℝ, ℝ) W.model c t ((NormedSpace.fromTangentSpace t).symm 1)) ≤
          rho ((boundaryCollar.cusp.collar i).toFun pa) ^ 2) →
      (boundaryCollar.cusp.collar i).toFun p = c x₀ →
      (∀ t ∈ Icc x₀ (x₀ + ℓ), ∃ q ∈ cuspDomain, (boundaryCollar.cusp.collar i).toFun q = c t ∧
        2 ≤ q.2.val 0 ∧ q.2.val 0 ≤ 98) ∧
      |deriv (fun t => (boundaryCollar.height i (c t) - a) / rho ((boundaryCollar.cusp.collar i).toFun pa)) x₀ -
        ((boundaryCollar.height i (c (x₀ + ℓ)) - a) / rho ((boundaryCollar.cusp.collar i).toFun pa) -
          (boundaryCollar.height i (c x₀) - a) / rho ((boundaryCollar.cusp.collar i).toFun pa)) / ℓ| ≤
        rho ((boundaryCollar.cusp.collar i).toFun pa) * ℓ) ∧
    (∀ L H ϑ c₃ : ℝ, 0 < L → 0 < H → 0 < ϑ → 0 ≤ c₃ →
      1000 * δn ^ 2 <
        w / (2 * (1 + 2 * Λ⁻¹) ^ 3) *
          min (1 / 2) (cuspPhysicalScale βd L H ϑ c₃ / 4) ^ 2 →
      (∀ (i : Fin boundaryCollar.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        rho ((boundaryCollar.cusp.collar i).toFun q) < cuspPhysicalScale βd L H ϑ c₃ ∧
        rho ((boundaryCollar.cusp.collar i).toFun q) ≤ βd ^ 3 / (2000 * (1 + H)) ∧
        rho ((boundaryCollar.cusp.collar i).toFun q) * H < 1 / 100 ∧
        2 * rho ((boundaryCollar.cusp.collar i).toFun q) * (12 * L + 1000) < ϑ ^ 2 / 10 ^ 8 ∧
        20 * c₃ * rho ((boundaryCollar.cusp.collar i).toFun q) < 1 / 1000000) ∧
      ∀ (C : ℝ) (p : W.Carrier) (b : Fin boundaryCollar.cusp.count), C ≤ 95 / 100 * L →
        Λ * C ≤ 1 / 2 →
        (∃ x ∈ tsupport (boundaryCollar.toBoundaryCollar.block b),
          riemannianEDistOf g p x < ENNReal.ofReal (C * rho p)) →
        rho p < 2 * cuspPhysicalScale βd L H ϑ c₃ ∧
        ∀ y, riemannianEDistOf g p y < ENNReal.ofReal (C * rho p) →
          ∃ q ∈ cuspDomain, (boundaryCollar.cusp.collar b).toFun q = y ∧ 19 < q.2.val 0 ∧
            q.2.val 0 < 91 ∧ 19 < boundaryCollar.height b y ∧ boundaryCollar.height b y < 91)
  transport_spec :
    letI := inducedMetricSpace completion.metric
    letI := completion.complete
    (∀ x : W.pieceInterior ⊤,
      ENNReal.ofReal 5 < distanceToBoundary W g x →
      scaledSplittingRank.{0, 0} (fun y : W.pieceInterior ⊤ => rho y)
          (fun y => rho_pos y) β x =
        @scaledSplittingRank.{0, 0} W.Carrier (inducedMetricSpace g) rho rho_pos β
          x) ∧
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
    ∀ z (hz : z ∈ family.zero.centres),
      Subtype.val '' Metric.ball z (family.zero.zero z hz).radius =
        riemannianBallOf g z.val (family.zero.zero z hz).radius) ∧
    (∀ j ∈ family.edgeB.centres, ∀ x ∈ Metric.ball j (200 * Δ * rho j),
      Metric.infDist x (closure {y : W.pieceInterior ⊤ |
          @isEdgePoint.{0, 0} _ ((inducedMetricSpace completion.metric).rescale (rho y)⁻¹
            (inv_pos.mpr (rho_pos y))) y Δ b' s'}) =
        @Metric.infDist W.Carrier (inducedMetricSpace g).toPseudoMetricSpace
          x.val (@closure W.Carrier _ {y : W.Carrier |
            @isEdgePoint.{0, 0} _ ((inducedMetricSpace g).rescale (rho y)⁻¹
              (inv_pos.mpr (rho_pos y))) y Δ b' s'})) ∧
    (letI := family.instMetricN
    letI := family.instChartedN
    letI := family.instMetricC
    (∀ c (hc : c ∈ family.zero.centres),
      ∀ y ∈ riemannianBallOf g c.val (400 * (family.zero.zero c hc).radius),
      SectionalBoundedBelowAt g y
        (-((1 / 60) ^ 2 * ((family.zero.zero c hc).radius)⁻¹ ^ 2))) ∧
    (∀ c (hc : c ∈ family.zero.centres),
      Subtype.val '' Metric.ball c (400 * (family.zero.zero c hc).radius) =
        riemannianBallOf g c.val (400 * (family.zero.zero c hc).radius) ∧
      ∀ y ∈ Metric.ball c (400 * (family.zero.zero c hc).radius),
        ∀ z ∈ Metric.ball c (400 * (family.zero.zero c hc).radius),
          riemannianEDistOf g y.val z.val = edist y z) ∧
    (∀ c (hc : c ∈ family.zero.centres), ∀ q, (family.zero.zero c hc).radius / 10 ≤ dist c q →
      dist c q ≤ 10 * (family.zero.zero c hc).radius →
      (∀ x ∈ @Metric.ball _ ((inducedMetricSpace completion.metric).rescale (rho q)⁻¹
          (inv_pos.mpr (rho_pos q))).toPseudoMetricSpace q (β 1)⁻¹,
        x ∈ Metric.ball c (11 * (family.zero.zero c hc).radius)) ∧
      ∀ (lam : ℝ) (hlam : 0 < lam), Λz ≤ lam →
        ∀ x ∈ @Metric.ball _ (((inducedMetricSpace completion.metric).rescale
            ((family.zero.zero c hc).radius)⁻¹
            (inv_pos.mpr (family.zero.zero c hc).radius_pos)).rescale lam
            hlam).toPseudoMetricSpace q ζ⁻¹,
          x ∈ Metric.ball c (11 * (family.zero.zero c hc).radius)) ∧
    ∀ c (hc : c ∈ family.zero.centres), ∀ q : W.Carrier,
      riemannianEDistOf g c.val q ≤
        ENNReal.ofReal (10 * (family.zero.zero c hc).radius) →
      T / 20 ≤ (family.zero.zero c hc).radius / rho q)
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

end DifferentialGeometry.Geometry.Collapse

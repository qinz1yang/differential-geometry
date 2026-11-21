module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ReservedCanonical
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialRoundFiniteDegree
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction

@[expose] public section

section DegreeBoundCanonicalMerge
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Surgery.Topology
universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem spatialRound_volume_lower_of_degree_bound
    {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M} {ε : ℝ} {x : M} {U : Set M}
    (D : Geometry.Neck.SpatialRoundComponent g ε x U) (y₀ : U) (N : ℕ)
    (hN : Nat.card (FundamentalGroup U y₀) ≤ N) :
    ENNReal.ofReal ((4 * Real.sqrt 3 * Real.pi / (N : ℝ)) /
      (metricScalarAt g x * Real.sqrt (metricScalarAt g x))) ≤
      riemannianVolumeMeasure Topology.Manifold.ThreeSpaceModel M g U := by
  obtain ⟨_hf,hpos,hvolume⟩ := spatialRound_volume_lower_div_fundamental_degree D y₀
  apply le_trans (ENNReal.ofReal_le_ofReal ?_) hvolume
  apply div_le_div_of_nonneg_right _ (mul_nonneg D.Q_pos.le (Real.sqrt_nonneg _))
  exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hpos)
    (by exact_mod_cast hN)

def ReservedCanonicalWitness.ofDegreeBound
    {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M} {ε C1 C2 : ℝ} {x : M}
    (W : Geometry.Neck.SpatialCanonicalWitness g ε C1 C2 x) (hc : W.capTubeHasNeckChart ε) (N : ℕ)
    (hN : ¬ W.alternative.requiresVolume →
      Nat.card (FundamentalGroup W.domain.carrier ⟨x, interior_subset W.center_inside⟩) ≤ N) :
    ReservedCanonicalWitness g ε C1 C2 (4 * Real.sqrt 3 * Real.pi / (N : ℝ)) x where
  witness := W
  cap_neck := hc
  reserve := by
    intro hn
    have hcard := hN hn
    cases hA : W.alternative with
    | round whole D =>
      rw [← whole]
      exact spatialRound_volume_lower_of_degree_bound D _ N hcard
    | neck data => exact (hn (by rw [hA]; trivial)).elim
    | cap data deep => exact (hn (by rw [hA]; trivial)).elim
    | positive whole data sec => exact (hn (by rw [hA]; trivial)).elim

theorem exists_uniform_ball_volume_lower_of_canonicalWitness_degreeBound (ε C1 C2 : ℝ) (N : ℕ) (hN : 0 < N) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {P : OrientedThreeStage.{u}} {g : P.Metric} {x : P.Carrier}
      (W : Geometry.Neck.SpatialCanonicalWitness g ε C1 C2 x), W.capTubeHasNeckChart ε →
      (¬ W.alternative.requiresVolume →
        Nat.card (FundamentalGroup W.domain.carrier ⟨x, interior_subset W.center_inside⟩) ≤ N) →
      ∀ r : ℝ, 0 < r → r^4 * normSq0S g x 4 (metricRm04At g x) ≤ 1 →
      ENNReal.ofReal (κ*r^3) ≤ riemannianVolumeMeasure Topology.Manifold.ThreeSpaceModel P.Carrier g
        (riemannianBallOf g x r) := by
  obtain ⟨κ,hκ,hball⟩ := exists_ball_volume_of_reservedCanonicalWitness.{u} ε C1 C2
    (4 * Real.sqrt 3 * Real.pi / (N : ℝ)) (by positivity)
  refine ⟨κ,hκ,?_⟩
  intro P g x W hc hcard r hr hcurv
  exact hball (ReservedCanonicalWitness.ofDegreeBound W hc N hcard) r hr hcurv

end DifferentialGeometry.RicciFlow.Surgery
end
end DegreeBoundCanonicalMerge

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
universe u

def StageFiniteDegreeBound (P : OrientedThreeStage.{u}) (N : ℕ) : Prop :=
  ∀ (U : Set P.Carrier) (x : P.Carrier), U = connectedComponent x →
    ∀ y : U, Finite (FundamentalGroup U y) → Nat.card (FundamentalGroup U y) ≤ N

def UniformHistoryDegreeBound (P : OrientedThreeStage.{u}) (g : P.Metric) (N : ℕ) : Prop :=
  ∀ (H : RetainedCoreHistory.{u}) {B : ℝ} {p : CutoffParameters} {δ ρ : ℝ},
    H.InCutoffClass g B p δ ρ →
      ∀ j : Fin (H.eventCount + 1), StageFiniteDegreeBound (H.stage j) N

theorem exists_uniform_ball_volume_lower_of_canonicalWitness_stageDegreeBound (ε C1 C2 : ℝ) (N : ℕ) (hN : 0 < N) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {P : OrientedThreeStage.{u}} {g : P.Metric} {x : P.Carrier}
      (W : Geometry.Neck.SpatialCanonicalWitness g ε C1 C2 x), W.capTubeHasNeckChart ε →
      StageFiniteDegreeBound P N → ∀ r : ℝ, 0 < r →
      r^4 * normSq0S g x 4 (metricRm04At g x) ≤ 1 →
      ENNReal.ofReal (κ*r^3) ≤ riemannianVolumeMeasure Topology.Manifold.ThreeSpaceModel P.Carrier g
        (riemannianBallOf g x r) := by
  obtain ⟨κ,hκ,hball⟩ := exists_uniform_ball_volume_lower_of_canonicalWitness_degreeBound.{u} ε C1 C2 N hN
  refine ⟨κ,hκ,?_⟩
  intro P g x W hc hdegree r hr hcurv
  apply hball W hc ?_ r hr hcurv
  intro hn
  cases hA : W.alternative with
  | round whole D =>
    have hf := (spatialRound_volume_lower_div_fundamental_degree D
      ⟨x, interior_subset W.center_inside⟩).1
    exact hdegree W.domain.carrier x whole _ hf
  | neck data => exact (hn (by rw [hA]; trivial)).elim
  | cap data deep => exact (hn (by rw [hA]; trivial)).elim
  | positive whole data sec => exact (hn (by rw [hA]; trivial)).elim

end DifferentialGeometry.RicciFlow.Surgery

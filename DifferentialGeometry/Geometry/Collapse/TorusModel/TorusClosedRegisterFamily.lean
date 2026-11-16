module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusRegularWindow
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusClosedModel

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.FlatTorus.torusMetricSpace

section Register

variable {D : ClosedEarlyData} {T : ClosedStaticThresholds D} (R : ClosedStaticRegister D T)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC D))
  (hlc : T.threeSplittingExclusionBound ≤ threeSplittingExclusionThreshold.{0, 0})

abbrev torRegModelF : Boundary.ClosedModel (torCarrier (torRegPeriodsR R))
    (DifferentialGeometry.FlatTorus.torMetric (torRegPeriodsR R)) :=
  torClosedModel (torRegPeriodsR R)

theorem torRegModelF_rhoBounds :
    ∀ p : (torRegModelF R).X,
      firstVolumeScale (torRegModelF R).gX p R.later.scale.w / 2 < (1 : ℝ) ∧
        (1 : ℝ) < 2 * firstVolumeScale (torRegModelF R).gX p (closedWPrime R.later.scale) :=
  ClosedStaticChoices.torWindowF R.later

def torusRegularWindowChartFamilyWithZeroSublevelTypes (Kf : ℕ) (δ εr Λz : ℝ)
    (oM : ManifoldOrientation 𝓘(ℝ, E3) (torRegTorusF R) 3) :
    LocalChartFamilyWithZeroSublevelTypes (torRegTorusF R) (DifferentialGeometry.FlatTorus.torMetric (torRegPeriodsR R))
      (DifferentialGeometry.FlatTorus.torusMetricSpace_riemannianEDist_eq_dist (torRegPeriodsR R)) (fun _ => (1 : ℝ)) (fun _ => one_pos)
      R.later.scale.Λ R.β R.later.excl.Δ R.later.err.co.qs Kf R.later.err.co.qe R.later.err.bd.μ
      R.later.split.b R.later.err.s R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε
      R.later.circle.γc R.later.circle.βc R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr
      R.later.err.co.e₀ R.later.split.T₀ R.later.split.V R.later.err.co.ve R.later.err.co.ζ
      Λz oM where
  toLocalChartFamilyWithZeroCurvatureAndEdgeSections := torusRegularWindowChartFamily R hT hlc Kf δ εr Λz
  weak_edge_density := fun p hp => absurd hp
    (torNotMemStratum (torRegPeriodsR R) one_pos
      (R.torus_numbers hT hlc).1 (R.torus_numbers hT hlc).2.1
      (by rw [R.β_two]; exact torus_window_periods_third_axis_le_beta_two R.later.β₂_pos R.later.w_pos)
      (by rw [R.β_two]; exact torRegPeriodsF_plane R.later.β₂_pos R.later.w_pos)
      (R.torus_numbers hT hlc).2.2.1 (by decide) p)
  zero_sublevel_types := fun c hc => absurd hc (notMem_empty c)

def torRegClosedFamilyF (Kf : ℕ) (δ εr Λz : ℝ) :
    LocalChartFamilyWithZeroSublevelTypes (torRegModelF R).X (torRegModelF R).gX
      (torRegModelF R).hmetric (fun _ => (1 : ℝ)) (fun _ => one_pos) R.later.scale.Λ R.β
      R.later.excl.Δ R.later.err.co.qs Kf R.later.err.co.qe R.later.err.bd.μ R.later.split.b
      R.later.err.s R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc
      R.later.circle.βc R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr R.later.err.co.e₀
      R.later.split.T₀ R.later.split.V R.later.err.co.ve R.later.err.co.ζ Λz
      (torRegModelF R).orientation :=
  torusRegularWindowChartFamilyWithZeroSublevelTypes R hT hlc Kf δ εr Λz (torRegModelF R).orientation

theorem torRegClosedFamilyF_selected (Kf : ℕ) (δ εr Λz : ℝ) :
    ∀ c (hc : c ∈ (torRegClosedFamilyF R hT hlc Kf δ εr Λz).zero.centres),
      ∃ s ∈ Icc R.later.split.T₀ R.later.split.V, ∃ hs : 0 < s,
        ((torRegClosedFamilyF R hT hlc Kf δ εr Λz).zero.zero c hc).radius = s * (1 : ℝ) ∧
          radialConeWitnessAt (torRegModelF R).gX Kf εr R.later.err.co.e₀ δ c (1 : ℝ) s one_pos
            hs :=
  fun c hc => absurd hc (notMem_empty c)

def torRegClosedFamilyInstanceF (Kf : ℕ) (δ εr Λz : ℝ)
    (hwit : radialConeWitness (torRegModelF R).gX Kf R.later.scale.Λ R.later.scale.w εr
      R.later.err.co.e₀ R.later.split.T₀ R.later.split.V δ) :
    ClosedFamilyInstanceOriented Kf R (torRegModelF R) δ εr Λz :=
  ⟨fun _ => 1, fun _ => one_pos, torRegModelF_rhoBounds R,
    torRegClosedFamilyF R hT hlc Kf δ εr Λz, hwit,
    torRegClosedFamilyF_selected R hT hlc Kf δ εr Λz⟩

end Register

end DifferentialGeometry.Geometry.Collapse

module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusOrientation
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusRegularChartFamily
public import DifferentialGeometry.Geometry.Collapse.ClosedFamilyOrientation
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.FlatTorus.torusMetricSpace

abbrev torManifold (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) : ConnectedClosedOrientedManifold.{0} 3 where
  Carrier := DifferentialGeometry.FlatTorus.Tor Λ
  orientation := torOrientation Λ
  connected := inferInstance

abbrev torCarrier (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) : CompactCarrier.{0} :=
  NoCuts.carrier (torManifold Λ)

def torClosedModel (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) :
    Boundary.ClosedModel (torCarrier Λ) (DifferentialGeometry.FlatTorus.torMetric Λ) where
  X := DifferentialGeometry.FlatTorus.Tor Λ
  mX := DifferentialGeometry.FlatTorus.torusMetricSpace Λ
  ψ := Diffeomorph.refl 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.Tor Λ) ∞
  gX := DifferentialGeometry.FlatTorus.torMetric Λ
  metric_eq := (Diffeomorph.pullbackMetricCross_refl _).symm
  hmetric := DifferentialGeometry.FlatTorus.torusMetricSpace_riemannianEDist_eq_dist Λ

theorem torCarrier_facts (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) : Boundary.ClosedMemberFacts (torCarrier Λ) :=
  ⟨closedCarrier_boundary_eq_empty (torManifold Λ), inferInstance⟩

theorem torClosedModel_X (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) :
    (torClosedModel Λ).X = DifferentialGeometry.FlatTorus.Tor Λ :=
  rfl

theorem torClosedModel_gX (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) :
    (torClosedModel Λ).gX = DifferentialGeometry.FlatTorus.torMetric Λ :=
  rfl

theorem torClosedModel_psi (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) (x : DifferentialGeometry.FlatTorus.Tor Λ) :
    (torClosedModel Λ).ψ x = x :=
  rfl

theorem torClosedModel_orientation (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) :
    (torClosedModel Λ).orientation = torOrientation Λ := by
  refine ManifoldOrientation.ext fun (x : DifferentialGeometry.FlatTorus.Tor Λ) => ?_
  have h := (torClosedModel Λ).orientation_map_eq x
  have hrefl : (DifferentialGeometry.Topology.Manifold.differentialEquivOfBijective (𝓡 3)
      (𝓡 3) (Diffeomorph.refl 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.Tor Λ) ∞)
      (fun x => ((Diffeomorph.refl 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.Tor Λ) ∞).mfderivToContinuousLinearEquiv
        (by simp) x).bijective)
      x).toLinearEquiv = LinearEquiv.refl ℝ E3 := by
    refine LinearEquiv.ext fun v => ?_
    change mfderiv (𝓡 3) (𝓡 3) (id : DifferentialGeometry.FlatTorus.Tor Λ → DifferentialGeometry.FlatTorus.Tor Λ) x v = v
    rw [mfderiv_id]
    rfl
  erw [hrefl, Orientation.map_refl] at h
  exact h

section Register

variable {D : ClosedEarlyData} {T : ClosedStaticThresholds D} (R : ClosedStaticRegister D T)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC D))
  (hlc : T.threeSplittingExclusionBound ≤ threeSplittingExclusionThreshold.{0, 0})

abbrev torRegModel : Boundary.ClosedModel
    (torCarrier (torusRegularPeriods R.later.excl.β₂ R.later.β₂_pos))
    (DifferentialGeometry.FlatTorus.torMetric (torusRegularPeriods R.later.excl.β₂ R.later.β₂_pos)) :=
  torClosedModel (torusRegularPeriods R.later.excl.β₂ R.later.β₂_pos)

def torRegClosedFamily (Kf : ℕ) (δ εr Λz : ℝ) :
    LocalChartFamilyWithZeroSublevelTypes (torRegModel R).X (torRegModel R).gX
      (torRegModel R).hmetric (fun _ => (1 : ℝ)) (fun _ => one_pos) R.later.scale.Λ R.β
      R.later.excl.Δ R.later.err.co.qs Kf R.later.err.co.qe R.later.err.bd.μ R.later.split.b
      R.later.err.s R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc
      R.later.circle.βc R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr R.later.err.co.e₀
      R.later.split.T₀ R.later.split.V R.later.err.co.ve R.later.err.co.ζ Λz
      (torRegModel R).orientation :=
  torusRegularChartFamilyWithZeroSublevelTypes R hT hlc Kf δ εr Λz (torRegModel R).orientation

theorem torRegClosedFamily_selected (Kf : ℕ) (δ εr Λz : ℝ) :
    ∀ c (hc : c ∈ (torRegClosedFamily R hT hlc Kf δ εr Λz).zero.centres),
      ∃ s ∈ Icc R.later.split.T₀ R.later.split.V, ∃ hs : 0 < s,
        ((torRegClosedFamily R hT hlc Kf δ εr Λz).zero.zero c hc).radius = s * (1 : ℝ) ∧
          radialConeWitnessAt (torRegModel R).gX Kf εr R.later.err.co.e₀ δ c (1 : ℝ) s one_pos
            hs :=
  fun c hc => absurd hc (notMem_empty c)

def torRegClosedFamilyInstance (Kf : ℕ) (δ εr Λz : ℝ)
    (hwin : ∀ p : (torRegModel R).X,
      firstVolumeScale (torRegModel R).gX p R.later.scale.w / 2 < (1 : ℝ) ∧
        (1 : ℝ) < 2 * firstVolumeScale (torRegModel R).gX p (closedWPrime R.later.scale))
    (hwit : radialConeWitness (torRegModel R).gX Kf R.later.scale.Λ R.later.scale.w εr
      R.later.err.co.e₀ R.later.split.T₀ R.later.split.V δ) :
    ClosedFamilyInstanceOriented Kf R (torRegModel R) δ εr Λz :=
  ⟨fun _ => 1, fun _ => one_pos, hwin, torRegClosedFamily R hT hlc Kf δ εr Λz, hwit,
    torRegClosedFamily_selected R hT hlc Kf δ εr Λz⟩

end Register

end DifferentialGeometry.Geometry.Collapse

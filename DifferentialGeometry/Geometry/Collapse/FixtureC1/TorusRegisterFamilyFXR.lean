import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusOrientation
import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusRegisterPacket
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4RealizationC14Z
import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusWindowRHB
import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusClosedModelFXR

set_option autoImplicit false

noncomputable section

open Set Function Manifold DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] torMS_FXC1

section Register

variable {D : ClosedEarlyData} {T : ClosedThresholdsV4 D} (R : ClosedRegisterV4 D T)
  (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C D))
  (hlc : T.lc18 ≤ threeSplittingExclusionThreshold.{0, 0})

abbrev torRegModelF_FXR : ClosedModel (torCarrier_FXR (torRegPeriodsR_RHB R))
    (torMetric_FXC1 (torRegPeriodsR_RHB R)) :=
  torClosedModel_FXR (torRegPeriodsR_RHB R)

theorem torRegModelF_rhoBounds_FXR :
    ∀ p : (torRegModelF_FXR R).X,
      firstVolumeScale (torRegModelF_FXR R).gX p R.later.scale.w / 2 < (1 : ℝ) ∧
        (1 : ℝ) < 2 * firstVolumeScale (torRegModelF_FXR R).gX p (closedWPrime R.later.scale) :=
  ClosedLaterV4.torWindowF_RHB R.later

def torRegPacketsZF_FXR (Kf : ℕ) (δ εr Λz : ℝ)
    (oM : ManifoldOrientation 𝓘(ℝ, E3) (torRegTorusF_RHB R) 3) :
    LocalChartPacketsC14Z (torRegTorusF_RHB R) (torMetric_FXC1 (torRegPeriodsR_RHB R))
      (torMS_hmetric_FXC1 (torRegPeriodsR_RHB R)) (fun _ => (1 : ℝ)) (fun _ => one_pos)
      R.later.scale.Λ R.β R.later.excl.Δ R.later.err.co.qs Kf R.later.err.co.qe R.later.err.bd.μ
      R.later.split.b R.later.err.s R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε
      R.later.circle.γc R.later.circle.βc R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr
      R.later.err.co.e₀ R.later.split.T₀ R.later.split.V R.later.err.co.ve R.later.err.co.ζ
      Λz oM where
  toLocalChartPacketsC14 := torRegPacketsF_RHB R hT hlc Kf δ εr Λz
  weak_edge_density := fun p hp => absurd hp
    (torNotMemStratum_FXC1 (torRegPeriodsR_RHB R) one_pos
      (R.torus_numbers_OFC hT hlc).1 (R.torus_numbers_OFC hT hlc).2.1
      (by rw [R.β_two_VAL6]; exact torRegPeriodsF_L2_RHB R.later.β₂_pos R.later.w_pos)
      (by rw [R.β_two_VAL6]; exact torRegPeriodsF_plane_RHB R.later.β₂_pos R.later.w_pos)
      (R.torus_numbers_OFC hT hlc).2.2.1 (by decide) p)
  zero_sublevel_types := fun c hc => absurd hc (notMem_empty c)

def torRegClosedFamilyF_FXR (Kf : ℕ) (δ εr Λz : ℝ) :
    LocalChartPacketsC14Z (torRegModelF_FXR R).X (torRegModelF_FXR R).gX
      (torRegModelF_FXR R).hmetric (fun _ => (1 : ℝ)) (fun _ => one_pos) R.later.scale.Λ R.β
      R.later.excl.Δ R.later.err.co.qs Kf R.later.err.co.qe R.later.err.bd.μ R.later.split.b
      R.later.err.s R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc
      R.later.circle.βc R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr R.later.err.co.e₀
      R.later.split.T₀ R.later.split.V R.later.err.co.ve R.later.err.co.ζ Λz
      (torRegModelF_FXR R).orientation_RGC :=
  torRegPacketsZF_FXR R hT hlc Kf δ εr Λz (torRegModelF_FXR R).orientation_RGC

theorem torRegClosedFamilyF_selected_FXR (Kf : ℕ) (δ εr Λz : ℝ) :
    ∀ c (hc : c ∈ (torRegClosedFamilyF_FXR R hT hlc Kf δ εr Λz).zero.centres),
      ∃ s ∈ Icc R.later.split.T₀ R.later.split.V, ∃ hs : 0 < s,
        ((torRegClosedFamilyF_FXR R hT hlc Kf δ εr Λz).zero.zero c hc).radius = s * (1 : ℝ) ∧
          Lpa02WitnessAtV2 (torRegModelF_FXR R).gX Kf εr R.later.err.co.e₀ δ c (1 : ℝ) s one_pos
            hs :=
  fun c hc => absurd hc (notMem_empty c)

def torRegClosedFamilyInstanceF_FXR (Kf : ℕ) (δ εr Λz : ℝ)
    (hwit : Lpa02WitnessV2 (torRegModelF_FXR R).gX Kf R.later.scale.Λ R.later.scale.w εr
      R.later.err.co.e₀ R.later.split.T₀ R.later.split.V δ) :
    ClosedFamilyInstanceC14ZV4 Kf R (torRegModelF_FXR R) δ εr Λz :=
  ⟨fun _ => 1, fun _ => one_pos, torRegModelF_rhoBounds_FXR R,
    torRegClosedFamilyF_FXR R hT hlc Kf δ εr Λz, hwit,
    torRegClosedFamilyF_selected_FXR R hT hlc Kf δ εr Λz⟩

end Register

end DifferentialGeometry.Geometry.Collapse

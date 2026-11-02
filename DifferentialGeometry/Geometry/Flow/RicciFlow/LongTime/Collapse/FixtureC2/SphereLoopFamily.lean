import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopCentres
import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopRank
import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopSlimCentre
import DifferentialGeometry.Geometry.Collapse.LocalExport.ZeroModelBall
import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopFamily
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.FixtureC2.SphereLoopSlimCentre

set_option autoImplicit false
noncomputable section
open Set Function Metric Bundle DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped Manifold ContDiff Topology ENNReal

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
attribute [local instance] sphereDimension cylinderDimension sphereCompact sphereConnected
  intrinsicMetric intrinsicUniform intrinsicEMetric intrinsicPseudoMetric intrinsicBundle
  cylinderRiemannian cylinderContinuous cylinderComplete
attribute [local instance] loop
attribute [local instance] nezero_finrank_euclideanThree_LC87

namespace DifferentialGeometry.Geometry.Collapse

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "E3" => EuclideanSpace ℝ (Fin 3)

section Families

variable (ℓ : LoopLen) {R : ℝ} (hR : 0 < R) {β : ℕ → ℝ} {D0 : ℝ}
  (hD0 : ∀ s s' : S2, sphereDist s s' ≤ D0) (hβ1 : 0 < β 1) (hβ1' : β 1 < 1)
  (hβ2 : β 2 ≤ 3 / 20) (hβ3 : β 3 ≤ 3 / 20) (hthin : β 1 / 2 + D0 / R ≤ 1 / 100)
  (hℓ : 8 * R / β 1 ≤ ℓ.1)

variable {Δ σc μ b s b' s' ε γc βc : ℝ}

variable {δ εr e T V : ℝ}

section SlimFam

variable {Δ σs vs : ℝ} {K : ℕ} (hΔ : 1 ≤ Δ) (hσs : 0 < σs) (hσs1 : σs ≤ 1 / 100) (hvs : 0 < vs)
  (hK : 5 ≤ K) (hR1 : 1 ≤ R) (hD00 : 0 ≤ D0) (z₀ : S2) {N : ℕ} (hN : ℓ.1 = N * (Δ * R))
  (hΔR : 2 * D0 ≤ Δ * R) (hβ0 : β 1 < slimBeta0 hR z₀ hΔ hσs hσs1 hvs hK)

include hR1 hD00 hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ hN hΔR hβ0 hσs hσs1 hvs hK in
def loopSlim :
    SlimFamily (LoopC ℓ) (loopMetric3 ℓ) (loopMetric3_riemannianEDist_eq_dist ℓ) (fun _ => R)
      (fun _ => hR) β Δ σs K where
  centres := loopCentres ℓ z₀ (Δ * R) N
  finite_centres := loopCentres_finite ℓ z₀ (Δ * R) N
  centres_subset := by
    rintro j ⟨k, rfl⟩
    refine ⟨?_, loopSlimFactor ℓ hR hD0 hβ1 hβ1' hthin hℓ hΔ _⟩
    rw [loopStratum_one_eq_univ ℓ hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ]
    exact mem_univ _
  disjoint_centres := by
    intro j hj j' hj' hne
    obtain ⟨k, rfl⟩ := hj
    obtain ⟨k', rfl⟩ := hj'
    have hkk : k ≠ k' := fun h => hne (by rw [h])
    have hfar := loopCentres_far ℓ z₀ (loop_sp_pos hR hΔ) hN k k' hkk
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    have hx1 : dist x (loopCentre ℓ z₀ (Δ * R) k) < Δ * R / 3 := mem_ball.mp hx
    have hx2 : dist x (loopCentre ℓ z₀ (Δ * R) k') < Δ * R / 3 := mem_ball.mp hx'
    have h1 := dist_triangle (loopCentre ℓ z₀ (Δ * R) k) x
      (loopCentre ℓ z₀ (Δ * R) k')
    rw [dist_comm (loopCentre ℓ z₀ (Δ * R) k) x] at h1
    have := loop_sp_pos hR hΔ
    linarith
  covers := fun p _ _ => by
    obtain ⟨k, hk⟩ := loopCentres_cover ℓ z₀ (loop_sp_pos hR hΔ) hN hD00 hD0 p
    refine ⟨loopCentre ℓ z₀ (Δ * R) k, ⟨k, rfl⟩, fun x hx => ?_⟩
    have hx1 : dist x p < Δ * R := mem_ball.mp hx
    rw [mem_ball]
    have h1 := dist_triangle x p (loopCentre ℓ z₀ (Δ * R) k)
    change dist x (loopCentre ℓ z₀ (Δ * R) k) < 2 * (Δ * R)
    have := loop_sp_pos hR hΔ
    linarith
  centre := fun j hj => Classical.choose (exists_slimCentre_loop hΔ hσs hσs1 hvs hK hR hR1
    z₀ ℓ (loop_two_R_le ℓ hR hβ1 hβ1' hℓ) j (loopSlimA ℓ z₀ j hj)
    (loopSlimHja ℓ z₀ j hj) hβ1 hβ0
    (loopSlimFactor ℓ hR hD0 hβ1 hβ1' hthin hℓ hΔ j))
  multiplicity := fun x =>
    (loopCentres_ncard_le ℓ z₀ (loop_sp_pos hR hΔ) hN x).trans
      slim_multiplicity_const_ge

end SlimFam

end Families

end DifferentialGeometry.Geometry.Collapse

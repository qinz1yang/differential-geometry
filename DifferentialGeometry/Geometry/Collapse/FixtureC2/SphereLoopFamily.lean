import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopCentres
import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopRank
import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopSlimCentre
import DifferentialGeometry.Geometry.Collapse.LocalExport.ZeroModelBall
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.FixtureC2.SphereLoopSlimCentre
import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopCover
import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopRechart
import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopShift
import DifferentialGeometry.Geometry.Collapse.Inhabitants.SlimSphere
import DifferentialGeometry.Geometry.Collapse.LocalExport.CircleFamily
import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamily
import DifferentialGeometry.Geometry.Collapse.RankStrata
import DifferentialGeometry.Geometry.Comparison.Volume.Model
import DifferentialGeometry.Geometry.TensorField.Defs
import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusEmptyFamilies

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

include hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ in
theorem loopNotMemStratum {k : Fin 4} (hk : k ≠ 1) (p : LoopC ℓ) :
    p ∉ scaledSplittingStratum.{0, 0} (fun _ : LoopC ℓ => R) (fun _ => hR) β k := by
  rw [loopStratum_ne_one_empty ℓ hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ hk]
  exact notMem_empty p

include hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ in
def loopCircle :
    CircleFamily 𝓘(ℝ, E3) (LoopC ℓ) (fun _ => R) (fun _ => hR) β where
  centres := ∅
  finite_centres := finite_empty
  centres_subset := empty_subset _
  disjoint_centres := pairwiseDisjoint_empty
  covers := fun p hp => absurd hp
    (loopNotMemStratum ℓ hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ (by decide) p)
  chart := fun j hj => absurd hj (notMem_empty j)
  chart_center := fun j hj => absurd hj (notMem_empty j)
  cutoff := fun _ _ => 0
  contMDiff_cutoff := fun j hj => absurd hj (notMem_empty j)
  cutoff_mem_Icc := fun j hj => absurd hj (notMem_empty j)
  cutoff_eq_one := fun j hj => absurd hj (notMem_empty j)
  coord_lt_of_cutoff_ne_zero := fun j hj => absurd hj (notMem_empty j)
  tsupport_subset_domain := fun j hj => absurd hj (notMem_empty j)
  plateau := fun j hj => absurd hj (notMem_empty j)
  tsupport_subset_ball := fun j hj => absurd hj (notMem_empty j)
  multiplicity := fun x => by
    rw [empty_inter, ncard_empty, Nat.cast_zero]
    exact multiplicity_ratio_nonneg _ _ _ (by norm_num) (by norm_num) (by norm_num)

variable {Δ σc μ b s b' s' ε γc βc : ℝ}

include hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ in
def loopEdge (hΔ : 1 ≤ Δ) (hbs : b + s ≤ 1 / 100) :
    EdgeFamily (LoopC ℓ) (loopMetric3 ℓ) (loopMetric3_riemannianEDist_eq_dist ℓ) (fun _ => R)
      (fun _ => hR) β Δ σc μ b s b' s' ε γc βc where
  centres := ∅
  finite_centres := finite_empty
  strong := fun j hj => absurd hj (notMem_empty j)
  disjoint_centres := pairwiseDisjoint_empty
  covers_strong := fun a ha => absurd ha
    (loopNotEdge ℓ hR hD0 hβ1 hβ1' hthin hℓ hΔ hbs a)
  covers_nonslim := fun p _ hns => absurd (loopSlimFactor ℓ hR hD0 hβ1 hβ1' hthin hℓ hΔ p) hns
  multiplicity := fun x => by
    rw [empty_inter, ncard_empty, Nat.cast_zero]
    exact multiplicity_ratio_nonneg _ _ _ (by norm_num) (by norm_num) (by norm_num)
  smoothing := fun _ => 0
  smoothing_nonneg := fun _ => le_rfl
  lipschitz_smoothing := (LipschitzWith.const (0 : ℝ)).weaken zero_le
  smoothing_value := fun p hp => absurd hp (notMem_empty p)
  chart := fun j hj => absurd hj (notMem_empty j)
  chart_center := fun j hj => absurd hj (notMem_empty j)

variable {δ εr e T V : ℝ}

include hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ in
def loopZero :
    ZeroModelFamily 𝓘(ℝ, E3) (LoopC ℓ) (loopMetric3 ℓ) (fun _ => R) (fun _ => hR) β
      (fun _ : LoopC ℓ => LoopC ℓ) (fun _ : LoopC ℓ => PUnit.{1})
      (fun _ => PUnit.unit) δ εr e T V where
  centres := ∅
  finite_centres := finite_empty
  zero := fun i hi => absurd hi (notMem_empty i)
  zero_center := fun i hi => absurd hi (notMem_empty i)
  radius_mem := fun i hi => absurd hi (notMem_empty i)
  disjoint := fun i hi => absurd hi (notMem_empty i)
  meets_stratum := fun i hi => absurd hi (notMem_empty i)
  covers_stratum := fun p hp => absurd hp
    (loopNotMemStratum ℓ hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ (by decide) p)
  one_end := fun i hi => absurd hi (notMem_empty i)

section SlimFam

variable {Δ σs vs : ℝ} {K : ℕ} (hΔ : 1 ≤ Δ) (hσs : 0 < σs) (hσs1 : σs ≤ 1 / 100) (hvs : 0 < vs)
  (hK : 5 ≤ K) (hR1 : 1 ≤ R) (hD00 : 0 ≤ D0) (z₀ : S2) {N : ℕ} (hN : ℓ.1 = N * (Δ * R))
  (hΔR : 2 * D0 ≤ Δ * R) (hβ0 : β 1 < slimBeta0 hR z₀ hΔ hσs hσs1 hvs hK)

include hβ1 hβ1' hℓ hR in
theorem loop_two_R_le : 2 * R ≤ ℓ.1 := by
  have h1 : 8 * R ≤ 8 * R / β 1 := by
    rw [le_div_iff₀ hβ1]
    nlinarith
  linarith

include hΔ hR in
theorem loop_sp_pos : 0 < Δ * R := mul_pos (by linarith) hR

def loopSlimA (j : LoopC ℓ) (hj : j ∈ loopCentres ℓ z₀ (Δ * R) N) : ℝ :=
  ((Classical.choose (Set.mem_range.mp hj) : Fin N) : ℕ) * (Δ * R)

theorem loopSlimHja (j : LoopC ℓ) (hj : j ∈ loopCentres ℓ z₀ (Δ * R) N) :
    j = loopDiffeo ℓ (loopCoverS ℓ.1 (loopSlimA ℓ z₀ j hj) (z₀, 0)) := by
  refine (Classical.choose_spec (Set.mem_range.mp hj)).symm.trans ?_
  unfold loopCentre loopSlimA
  rw [loopCoverS_base]
  rfl

end SlimFam

end Families

end DifferentialGeometry.Geometry.Collapse

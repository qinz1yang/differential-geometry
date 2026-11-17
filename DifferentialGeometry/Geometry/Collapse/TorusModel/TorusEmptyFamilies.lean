module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric
public import DifferentialGeometry.Geometry.Metric.FlatTorus.Curvature
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusCircleFamily
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamilyEdge
public import DifferentialGeometry.Geometry.Collapse.LocalExport.ZeroModelBall

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function _root_.Metric Bundle DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.FlatTorus.torusMetricSpace

theorem multiplicity_ratio_nonneg (K r₁ r₂ : ℝ) (hK : K < 0) (h₁ : 0 < r₁)
    (h₂ : 0 < r₂) : 0 ≤ modelVolume K 3 r₁ / modelVolume K 3 r₂ :=
  div_nonneg (modelVolume_pos (by norm_num) h₁ ⟨h₁.le, fun h => absurd h (not_lt.mpr hK.le)⟩).le
    (modelVolume_pos (by norm_num) h₂ ⟨h₂.le, fun h => absurd h (not_lt.mpr hK.le)⟩).le

section Families

variable (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) {R : ℝ} (hR : 0 < R) {β : ℕ → ℝ} (hβ2 : 0 < β 2)
  (hβ2s : β 2 ≤ 1 / 10 ^ 7) (hL2 : Λ.L 2 ≤ R * β 2) (hLp : 8 * R / β 2 ≤ FlatTorus.planePeriod Λ)
  (hβ3 : β 3 ≤ 3 / 20)

include hR hβ2 hβ2s hL2 hLp hβ3 in
theorem torNotMemStratum {k : Fin 4} (hk : k ≠ 2) (p : DifferentialGeometry.FlatTorus.Tor Λ) :
    p ∉ scaledSplittingStratum.{0, 0} (fun _ : DifferentialGeometry.FlatTorus.Tor Λ => R) (fun _ => hR) β k := by
  rw [torStratum_ne_two_empty Λ hR hβ2 (hβ2s.trans (by norm_num)) hβ3 hL2 hLp hk]
  exact notMem_empty p

variable {Δ σs : ℝ} {K : ℕ} {σc μ b s b' s' ε γc βc : ℝ}

include hR hβ2 hβ2s hL2 hLp hβ3 in
def torSlim :
    SlimFamily (DifferentialGeometry.FlatTorus.Tor Λ) (DifferentialGeometry.FlatTorus.torMetric Λ) (DifferentialGeometry.FlatTorus.torusMetricSpace_riemannianEDist_eq_dist Λ) (fun _ => R)
      (fun _ => hR) β Δ σs K where
  centres := ∅
  finite_centres := finite_empty
  centres_subset := empty_subset _
  disjoint_centres := pairwiseDisjoint_empty
  covers := fun p hp => absurd hp (torNotMemStratum Λ hR hβ2 hβ2s hL2 hLp hβ3
    (by decide) p)
  centre := fun j hj => absurd hj (notMem_empty j)
  multiplicity := fun x => by
    rw [empty_inter, ncard_empty, Nat.cast_zero]
    exact DifferentialGeometry.Geometry.Collapse.multiplicity_ratio_nonneg _ _ _ (by norm_num) (by norm_num) (by norm_num)

include hR hβ2 hβ2s hL2 hLp hβ3 in
def torEdge (hb : b ≤ 1 / 6) (hs : s ≤ 1 / 7) (hbs : b + s ≤ 1 / 100) :
    EdgeFamily (DifferentialGeometry.FlatTorus.Tor Λ) (DifferentialGeometry.FlatTorus.torMetric Λ) (DifferentialGeometry.FlatTorus.torusMetricSpace_riemannianEDist_eq_dist Λ) (fun _ => R)
      (fun _ => hR) β Δ σc μ b s b' s' ε γc βc where
  centres := ∅
  finite_centres := finite_empty
  strong := fun j hj => absurd hj (notMem_empty j)
  disjoint_centres := pairwiseDisjoint_empty
  covers_strong := fun a ha => absurd ha (torNotEdge Λ hR hβ2
    (hβ2s.trans (by norm_num)) hβ3 hL2 hLp hb hs hbs a)
  covers_nonslim := fun p hp => absurd hp (torNotMemStratum Λ hR hβ2 hβ2s hL2 hLp hβ3
    (by decide) p)
  multiplicity := fun x => by
    rw [empty_inter, ncard_empty, Nat.cast_zero]
    exact DifferentialGeometry.Geometry.Collapse.multiplicity_ratio_nonneg _ _ _ (by norm_num) (by norm_num) (by norm_num)
  smoothing := fun _ => 0
  smoothing_nonneg := fun _ => le_rfl
  lipschitz_smoothing := (LipschitzWith.const (0 : ℝ)).weaken zero_le
  smoothing_value := fun p hp => absurd hp (notMem_empty p)
  chart := fun j hj => absurd hj (notMem_empty j)
  chart_center := fun j hj => absurd hj (notMem_empty j)

variable {δ εr e T V : ℝ}

include hR hβ2 hβ2s hL2 hLp hβ3 in
def torZeroFamily :
    ZeroModelFamily 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.Tor Λ) (DifferentialGeometry.FlatTorus.torMetric Λ) (fun _ => R) (fun _ => hR) β
      (fun _ : DifferentialGeometry.FlatTorus.Tor Λ => DifferentialGeometry.FlatTorus.Tor Λ) (fun _ : DifferentialGeometry.FlatTorus.Tor Λ => PUnit.{1})
      (fun _ => PUnit.unit) δ εr e T V where
  centres := ∅
  finite_centres := finite_empty
  zero := fun i hi => absurd hi (notMem_empty i)
  zero_center := fun i hi => absurd hi (notMem_empty i)
  radius_mem := fun i hi => absurd hi (notMem_empty i)
  disjoint := fun i hi => absurd hi (notMem_empty i)
  meets_stratum := fun i hi => absurd hi (notMem_empty i)
  covers_stratum := fun p hp => absurd hp (torNotMemStratum Λ hR hβ2 hβ2s hL2 hLp hβ3
    (by decide) p)
  one_end := fun i hi => absurd hi (notMem_empty i)

variable (N : ℕ) (hL0 : Λ.L 0 = N * R) (hL1 : Λ.L 1 = N * R)
  {Lam : ℝ} {Lmax τ : ℝ}

include hR hβ2 hβ2s hL2 hLp hβ3 hL0 hL1 in
def torFamilyE (hb : b ≤ 1 / 6) (hs : s ≤ 1 / 7) (hbs : b + s ≤ 1 / 100) :
    LocalChartFamilyE (DifferentialGeometry.FlatTorus.Tor Λ) (DifferentialGeometry.FlatTorus.torMetric Λ) (DifferentialGeometry.FlatTorus.torusMetricSpace_riemannianEDist_eq_dist Λ) (fun _ => R)
      (fun _ => hR) Lam β Δ σs K σc μ b s b' s' ε γc βc Lmax τ where
  contMDiff_scale := contMDiff_const
  lipschitz_scale := (LipschitzWith.const R).weaken zero_le
  circle := torCircleFamily Λ hR hβ2 hβ2s hL2 hLp N hL0 hL1 hβ3
  slim := torSlim Λ hR hβ2 hβ2s hL2 hLp hβ3
  edge := torEdge Λ hR hβ2 hβ2s hL2 hLp hβ3 hb hs hbs
  exhaustion := fun x => by
    have h := DifferentialGeometry.FlatTorus.TorusPeriods.exists_cover
      (DifferentialGeometry.FlatTorus.toFlatTorusPeriods Λ) hR N hL0 hL1
      (torL2_le_half Λ hR hβ2s hL2) x
    dsimp only [DifferentialGeometry.FlatTorus.toFlatTorusPeriods,
      DifferentialGeometry.FlatTorus.TorusPeriods.centres,
      DifferentialGeometry.FlatTorus.TorusPeriods.dist] at h
    rw [DifferentialGeometry.FlatTorus.torCentres_eq_image Λ R N] at h
    obtain ⟨j, hj, hd⟩ := h
    exact Or.inr (Or.inl ⟨j, hj, mem_ball.mpr (by linarith)⟩)
  circle_cutoff_eq := fun j _ => rfl
  slim_cutoff_eq := fun j hj => absurd hj (notMem_empty j)
  sectional_buffer := fun _ _ _ _ y _ =>
    FlatTorus.torMetric_sectional Λ y (neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg _)))
  edge_coarse := fun j hj => absurd hj (notMem_empty j)

end Families

end DifferentialGeometry.Geometry.Collapse

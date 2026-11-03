module

public import DifferentialGeometry.Geometry.Collapse.ScaleComparisonBounds
public import DifferentialGeometry.Geometry.Fibration.ActiveSupportBound
public import DifferentialGeometry.Geometry.Fibration.BlockBudgets

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

theorem ratio_mem_Ioo_of_lipschitz {Y : Type*} [PseudoMetricSpace Y] {ρ : Y → ℝ} {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hρL : LipschitzWith (Real.toNNReal Λ) ρ) {j p : Y} (hp : 0 < ρ p) {c : ℝ}
    (hd : dist j p ≤ c * ρ p) (hc : Λ * c < 1 / 100) :
    ρ j / ρ p ∈ Ioo (99 / 100 : ℝ) (101 / 100) := by
  have hl := hρL.dist_le_mul j p
  rw [Real.coe_toNNReal _ hΛ, Real.dist_eq] at hl
  have h1 : |ρ j - ρ p| ≤ Λ * c * ρ p := by
    calc |ρ j - ρ p| ≤ Λ * dist j p := hl
      _ ≤ Λ * (c * ρ p) := mul_le_mul_of_nonneg_left hd hΛ
      _ = Λ * c * ρ p := by ring
  have h2 : Λ * c * ρ p < 1 / 100 * ρ p := mul_lt_mul_of_pos_right hc hp
  obtain ⟨h3, h4⟩ := abs_le.mp h1
  constructor
  · rw [lt_div_iff₀ hp]
    linarith
  · rw [div_lt_iff₀ hp]
    linarith

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

local instance instMetricNT
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNT
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCT
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

def circleSplitFst
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (j : X) (hj : j ∈ P.circle.centres) : X → ℝ² :=
  let A := P.circleAdapted j hj
  let sp := A.split
  letI := A.instY
  letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  fun x => (sp.toFun x).fst

theorem circleAdapted_physical
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hγ : 0 ≤ γ) {j : X} (hj : j ∈ P.circle.centres) :
    (∀ x ∈ ball j (200 * ρ j), ‖cgpCircleCoord P.toLocalChartFamily j hj x -
        circleSplitFst P j hj x‖ < γ) ∧
      ∀ y ∈ ball j (200 * ρ j), ∀ z ∈ ball j (200 * ρ j),
        ‖cgpCircleCoord P.toLocalChartFamily j hj y - cgpCircleCoord P.toLocalChartFamily j hj z‖ ≤
          (1 + γ) / ρ j * dist y z := by
  have hrj := hρ j
  have hn : ∀ y ∈ ball j (200 * ρ j), (ρ j)⁻¹ * dist y j < 200 := fun y hy =>
    inv_mul_dist_lt_of_mem_ball hrj hy
  have he : ∀ y z : X, ((Real.toNNReal (1 + γ) : NNReal) : ℝ) * ((ρ j)⁻¹ * dist y z) =
      (1 + γ) / ρ j * dist y z := fun y z => by
    rw [Real.coe_toNNReal _ (by linarith)]
    field_simp
  let A := P.circleAdapted j hj
  have hadapt := A.adapted
  have hlip := A.lipschitz
  refine ⟨fun x hx => hadapt x (hn x hx), fun y hy z hz => ?_⟩
  have h := @LipschitzOnWith.dist_le_mul X ℝ²
    (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))).toPseudoMetricSpace _ _ _ _ hlip y (hn y hy) z
    (hn z hz)
  have h' : ‖cgpCircleCoord P.toLocalChartFamily j hj y - cgpCircleCoord P.toLocalChartFamily j hj z‖
      ≤ ((Real.toNNReal (1 + γ) : NNReal) : ℝ) * ((ρ j)⁻¹ * dist y z) := by
    rw [← dist_eq_norm]
    exact h
  linarith [he y z]

theorem circle_enclosure_physical
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc) {j : X}
    (hj : j ∈ L.circle.centres) {q : X} (hq : q ∈ ball j (200 * ρ j))
    (hη : ‖cgpCircleCoord L j hj q‖ < 100) : q ∈ ball j (102 * ρ j) := by
  have hrj := hρ j
  have hc := L.circle.chart_center j hj
  have hn : (ρ j)⁻¹ * dist q j < 200 := inv_mul_dist_lt_of_mem_ball hrj hq
  have hgoal : (ρ j)⁻¹ * dist q j < 102 → q ∈ ball j (102 * ρ j) := fun h => by
    rw [mem_ball]
    rw [inv_mul_lt_iff₀ hrj] at h
    linarith
  apply hgoal
  let c := L.circle.chart j hj
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  have hc' : c.center = j := hc
  have hq' : q ∈ @ball X mR.toPseudoMetricSpace c.center 200 := by
    change (ρ j)⁻¹ * @dist X mX.toDist q c.center < 200
    rw [hc']
    exact hn
  have h := c.enclosure q hq' hη
  change (ρ j)⁻¹ * @dist X mX.toDist q c.center < 102 at h
  rw [hc'] at h
  exact h

theorem exists_comparison_list_of_circle_centre
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hγ : 0 ≤ γ) {i : X}
    (hi : i ∈ P.circle.centres) :
    (({j | j ∈ P.circle.centres ∧
          (tsupport (P.circle.cutoff j) ∩ ball i (10 * ρ i)).Nonempty}.ncard : ℝ) +
        {j | j ∈ P.slim.centres ∧
          (tsupport (P.slim.cutoff j) ∩ ball i (10 * ρ i)).Nonempty}.ncard +
        {j | j ∈ P.edge.centres ∧
          (tsupport (P.edge.cutoff j) ∩ ball i (10 * ρ i)).Nonempty}.ncard +
        (zeroMeetingList P.zero i 10).ncard ≤ activeSupportBound) ∧
    (∀ j (hj : j ∈ P.circle.centres), (tsupport (P.circle.cutoff j) ∩ ball i (10 * ρ i)).Nonempty →
      ρ j / ρ i ∈ Ioo (99 / 100 : ℝ) (101 / 100) ∧
        ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) ∞ (cgpCircleCoord P.toLocalChartFamily j hj)
          (ball i (10 * ρ i))) ∧
    (∀ j (hj : j ∈ P.slim.centres), (tsupport (P.slim.cutoff j) ∩ ball i (10 * ρ i)).Nonempty →
      ρ j / ρ i ∈ Ioo (99 / 100 : ℝ) (101 / 100) ∧
        ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (P.slim.centre j hj).coord (ball i (10 * ρ i))) ∧
    (∀ j ∈ P.edge.centres, (tsupport (P.edge.cutoff j) ∩ ball i (10 * ρ i)).Nonempty →
      ρ j / ρ i ∈ Ioo (99 / 100 : ℝ) (101 / 100) ∧
        ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (P.edge.coord j) (ball i (10 * ρ i))) ∧
    (∀ k ∈ zeroMeetingList P.zero i 10, ∀ k' ∈ zeroMeetingList P.zero i 10, k = k') ∧
    (∀ k (hk : k ∈ P.zero.centres),
      (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
        ((P.zero.zero k hk).radial y)) ∩ ball i (10 * ρ i)).Nonempty →
      (∀ x ∈ ball i (10 * ρ i), 3 / 20 * (P.zero.zero k hk).radius < dist k x ∧
        dist k x < 19 / 20 * (P.zero.zero k hk).radius) ∧
      ∃ O : Set X, IsOpen O ∧ ball i (10 * ρ i) ⊆ O ∧
        ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (P.zero.zero k hk).radial O) ∧
    (∀ x ∈ ball i (200 * ρ i), ‖cgpCircleCoord P.toLocalChartFamily i hi x -
        circleSplitFst P i hi x‖ < γ) ∧
    (∀ y ∈ ball i (200 * ρ i), ∀ z ∈ ball i (200 * ρ i),
      ‖cgpCircleCoord P.toLocalChartFamily i hi y - cgpCircleCoord P.toLocalChartFamily i hi z‖ ≤
        (1 + γ) / ρ i * dist y z) ∧
    (∀ q ∈ ball i (200 * ρ i), ‖cgpCircleCoord P.toLocalChartFamily i hi q‖ ≤ 8 →
      q ∈ ball i (102 * ρ i)) := by
  obtain ⟨hcount, hC, hS, hE, hZ1, hZ2⟩ := localChartFamily_support_bounds P hΛ hΔ hμ hτ hLΛ hLmax he hT i
  have hri := hρ i
  have hΛ1 : Λ < 1 / 100000000000 := by nlinarith
  have hΔΛ : Δ * Λ < 1 / 100000000000 := by nlinarith
  obtain ⟨hA1, hA2⟩ := circleAdapted_physical P hγ hi
  refine ⟨hcount, fun j hj hmeet => ?_, fun j hj hmeet => ?_, fun j hj hmeet => ?_, hZ1, hZ2,
    hA1, hA2, fun q hq hη => circle_enclosure_physical P.toLocalChartFamily hi hq
      (by linarith)⟩
  · obtain ⟨-, hd, hsub, hsub', -⟩ := hC j hj hmeet
    refine ⟨ratio_mem_Ioo_of_lipschitz hΛ P.lipschitz_scale hri hd (by nlinarith), ?_⟩
    exact (cgpCircleCoord_contMDiffOn P.toLocalChartFamily hj).mono (hsub.trans hsub')
  · obtain ⟨hcm, -, hd, hsub, hsub', -⟩ := hS j hj hmeet
    exact ⟨ratio_mem_Ioo_of_lipschitz hΛ P.lipschitz_scale hri hd (by nlinarith),
      hcm.mono (hsub.trans hsub')⟩
  · obtain ⟨-, hd, hsub, hsub', -⟩ := hE j hj hmeet
    exact ⟨ratio_mem_Ioo_of_lipschitz hΛ P.lipschitz_scale hri hd (by nlinarith),
      (P.edge.contMDiffOn_coord hj).mono (hsub.trans hsub')⟩

local instance instMetricNR
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNR
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCR
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

omit [CompactSpace X] in
theorem zeroModelBall_tsupport_annularCutoff_subset_ball {N' C' : X → Type} [∀ a, MetricSpace (N' a)]
    [∀ a, ChartedSpace E3 (N' a)] [∀ a, MetricSpace (C' a)] {o' : ∀ a, C' a} {δ' εr' e' : ℝ}
    (Zb : ZeroModelBall 𝓘(ℝ, E3) X g N' C' o' δ' εr' e') (hεr : 0 ≤ 1 + εr') (he : e' < 1 / 10) :
    tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile (Zb.radial y)) ⊆
      ball Zb.center Zb.radius := by
  obtain ⟨-, -, -, hts, -⟩ := zeroModelBall_radial_facts Zb hεr
  intro y hy
  have h := (hts hy).2
  have hr := Zb.radius_pos
  rw [mem_ball]
  rw [inv_mul_lt_iff₀ hr] at h
  nlinarith

theorem rowR
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hγ : 0 ≤ γ) (hεr : 0 ≤ εr) {i : X}
    (hi : i ∈ P.circle.centres) :
    (∀ q ∈ ball i (200 * ρ i), ‖cgpCircleCoord P.toLocalChartFamily i hi q‖ ≤ 8 →
      q ∈ ball i (10 * ρ i)) ∧
    (∀ k (hk : k ∈ P.zero.centres),
      (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
        ((P.zero.zero k hk).radial y)) ∩ ball i (10 * ρ i)).Nonempty →
      T / 20 ≤ (P.zero.zero k hk).radius / ρ i) ∧
    (({j | j ∈ P.circle.centres ∧
          (tsupport (P.circle.cutoff j) ∩ ball i (10 * ρ i)).Nonempty}.ncard : ℝ) +
        {j | j ∈ P.slim.centres ∧
          (tsupport (P.slim.cutoff j) ∩ ball i (10 * ρ i)).Nonempty}.ncard +
        {j | j ∈ P.edge.centres ∧
          (tsupport (P.edge.cutoff j) ∩ ball i (10 * ρ i)).Nonempty}.ncard +
        (zeroMeetingList P.zero i 10).ncard ≤ activeSupportBound) ∧
    (∀ k ∈ zeroMeetingList P.zero i 10, ∀ k' ∈ zeroMeetingList P.zero i 10, k = k') := by
  have hrow := exists_comparison_list_of_circle_centre P.toLocalChartAtlasWithEdgeDisk.toLocalChartAtlas hΛ hΔ hμ hτ hLΛ hLmax he hT hγ
    hi
  have hΔΛ : Δ * Λ < 1 / 100000000000 := by nlinarith
  refine ⟨fun q hq h8 => ?_, fun k hk hmeet => ?_, hrow.1, hrow.2.2.2.2.1⟩
  · exact mem_ball.mpr (LocalChartAtlasWithResidual.dist_lt_of_norm_coord_le P hi (mem_ball.mp hq) h8)
  · obtain ⟨y, hy1, hy2⟩ := hmeet
    have hyb := zeroModelBall_tsupport_annularCutoff_subset_ball (P.zero.zero k hk) (by linarith) (by linarith) hy1
    rw [P.zero.zero_center k hk] at hyb
    exact LocalChartAtlasWithResidual.zero_ratio_of_meets P (by nlinarith) (by nlinarith) hk ⟨y, hyb, hy2⟩

end DifferentialGeometry.Geometry.Collapse

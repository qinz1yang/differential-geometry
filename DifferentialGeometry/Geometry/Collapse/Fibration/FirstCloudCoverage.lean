module

public import DifferentialGeometry.Geometry.Collapse.Fibration.FirstCloudRank
public import DifferentialGeometry.Geometry.Metric.L2Product
public import DifferentialGeometry.Geometry.Collapse.Fibration.FirstGraphTagsScalar
public import DifferentialGeometry.Geometry.Collapse.Fibration.InnerSections
public import DifferentialGeometry.Analysis.Calculus.GraphCoverageAdapters
public import DifferentialGeometry.Geometry.Metric.Approximation.GraphCoverage
public import DifferentialGeometry.Analysis.InnerProductSpace.EuclideanProduct
public import DifferentialGeometry.Analysis.Calculus.Derivative.Comp
public import DifferentialGeometry.Geometry.Collapse.Fibration.CircleGram

open DifferentialGeometry.Analysis.Calculus

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Generic

theorem rank_block {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X) (q : X) (c : ℝ)
    {κ : Type*} [Fintype κ] (f : X → ℝ²) (F : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : κ => ℝ²))
    (T : ℝ² →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : κ => ℝ²)) (hT : ∀ z, ‖z‖ ≤ ‖T z‖) {C d e : ℝ}
    (hTC : ‖T‖ ≤ C)
    (hlow : ∀ ξ : ℝ², ‖ξ‖ = 1 → ∃ w : TangentSpace 𝓘(ℝ, E3) q,
      c ^ 2 * g.inner q w w = 1 ∧ ‖mvfderiv 𝓘(ℝ, E3) f q w - ξ‖ ≤ d)
    (hup : ∀ v : TangentSpace 𝓘(ℝ, E3) q,
      ‖mvfderiv 𝓘(ℝ, E3) f q v‖ ≤ 2 * Real.sqrt (c ^ 2 * g.inner q v v))
    (hD : ∀ v : TangentSpace 𝓘(ℝ, E3) q,
      ‖c • mvfderiv 𝓘(ℝ, E3) F q v - T (mvfderiv 𝓘(ℝ, E3) f q v)‖ ≤
        e * Real.sqrt (c ^ 2 * g.inner q v v))
    (hde : d + e ≤ 1 / 5) (heC : e ≤ C) :
    let P := T.range.orthogonalProjectionOnto.comp (c • mvfderiv 𝓘(ℝ, E3) F q)
    Function.Surjective P ∧
      (∀ v, ‖c • mvfderiv 𝓘(ℝ, E3) F q v - (P v : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : κ => ℝ²))‖ ≤
        e * Real.sqrt (c ^ 2 * g.inner q v v)) ∧
      (∀ v, (∀ k, P k = 0 → g.inner q v k = 0) →
        1 / 2 * Real.sqrt (c ^ 2 * g.inner q v v) ≤ ‖P v‖) ∧
      ∀ v, ‖P v‖ ≤ 3 * C * Real.sqrt (c ^ 2 * g.inner q v v) :=
  firstCloud_rank_metric g q c f F T hT hTC hlow hup hD hde heC

end Generic

section Chart

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}

theorem circle_coord_cover
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc) {i : X}
    (hi : i ∈ L.circle.centres) {u : ℝ²} (hu : ‖u‖ < 9) :
    ∃ q ∈ ball i (200 * ρ i), cgpCircleCoord L i hi q = u := by
  have hri := hρ i
  have hcen := L.circle.chart_center i hi
  let c := L.circle.chart i hi
  let mR : MetricSpace X := mX.rescale (ρ i)⁻¹ (inv_pos.mpr (hρ i))
  have hc : c.center = i := hcen
  obtain ⟨sec, -, hs⟩ := c.exists_section (R := 9) (by norm_num) (by norm_num)
  obtain ⟨hco, hb⟩ := hs ⟨u, mem_ball_zero_iff.mpr hu⟩
  rw [hc] at hb
  have hd : (ρ i)⁻¹ * @dist X mX.toDist (sec ⟨u, mem_ball_zero_iff.mpr hu⟩) i < 200 := hb
  rw [inv_mul_lt_iff₀ hri] at hd
  refine ⟨sec ⟨u, mem_ball_zero_iff.mpr hu⟩, ?_, hco⟩
  change @dist X mX.toDist _ i < 200 * ρ i
  linarith

end Chart

section Packets

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

local instance instMetricSpaceNFirstCloudCoverage
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedSpaceNFirstCloudCoverage
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricSpaceCFirstCloudCoverage
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem firstCloud_localization
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    {i : X} (hi : i ∈ P.circle.centres) (j : P.circle.finite_centres.toFinset) (hji : j.1 = i)
    {p q : X} (hp : p ∈ ball i (200 * ρ i))
    (hη : ‖cgpCircleCoord P.toLocalChartFamily i hi p‖ ≤ 7) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < 1 / 100)
    (hpq : dist (cgpGlobalMap P.toLocalChartFamily P.zero q)
      (cgpGlobalMap P.toLocalChartFamily P.zero p) ≤ R * ρ i) :
    q ∈ ball i (200 * ρ i) ∧ P.circle.cutoff i q = 1 ∧
      ‖cgpCircleCoord P.toLocalChartFamily i hi q - cgpCircleCoord P.toLocalChartFamily i hi p‖ <
        1 / 10 ∧ ‖cgpCircleCoord P.toLocalChartFamily i hi q‖ < 8 := by
  obtain ⟨j, hjmem⟩ := j
  change j = i at hji
  subst hji
  have hrj := hρ j
  have hcutp : P.circle.cutoff j p = 1 :=
    circle_cutoff_eq_one_of_coord_le P.toLocalChartFamilyE.toLocalChartFamilyQ P.zero
      ⟨j, hjmem⟩ hp (le_trans hη (by norm_num))
  obtain ⟨e', he'def⟩ : ∃ e', e' = (R + 1 / 100) / 2 := ⟨_, rfl⟩
  have he'0 : 0 < e' := by rw [he'def]; linarith
  have he'R : R < e' := by rw [he'def]; linarith
  have he'1 : e' < 1 / 100 := by rw [he'def]; linarith
  have hblk : dist (cgpGlobalMap P.toLocalChartFamily P.zero q (.inl ⟨j, hjmem⟩))
      (cgpGlobalMap P.toLocalChartFamily P.zero p (.inl ⟨j, hjmem⟩)) ≤ R * ρ j :=
    (PiLp.dist_apply_le _ _ _).trans hpq
  have hblk' : dist (WithLp.toLp 2 ((ρ j * P.circle.cutoff j q) •
      cgpCircleCoord P.toLocalChartFamily j hi q, ρ j * P.circle.cutoff j q))
      (WithLp.toLp 2 ((ρ j * 1) • cgpCircleCoord P.toLocalChartFamily j hi p, ρ j * 1)) <
        ρ j * e' := by
    rw [← hcutp]
    exact lt_of_le_of_lt hblk ((mul_lt_mul_of_pos_right he'R hrj).trans_eq (mul_comm _ _))
  rw [WithLp.prod_dist_smul hrj, one_smul] at hblk'
  have hd : dist (WithLp.toLp 2 (P.circle.cutoff j q • cgpCircleCoord P.toLocalChartFamily j hi q,
      P.circle.cutoff j q))
      (WithLp.toLp 2 (cgpCircleCoord P.toLocalChartFamily j hi p, (1 : ℝ))) < e' :=
    lt_of_mul_lt_mul_left hblk' hrj.le
  obtain ⟨hζ, hv⟩ := DifferentialGeometry.Geometry.Metric.norm_coordinate_sub_lt_of_block_dist he'0 (by linarith) hη hd
  have hloc := marker_localization_lt he'0.le he'1 le_rfl (show (7 : ℝ) ≤ 7 * 1 by norm_num)
  have hv' : ‖cgpCircleCoord P.toLocalChartFamily j hi q -
      cgpCircleCoord P.toLocalChartFamily j hi p‖ < 1 / 10 := hv.trans hloc
  have hcutq_ne : P.circle.cutoff j q ≠ 0 := by
    intro h
    rw [h] at hζ
    linarith
  have hdom : q ∈ ball j (200 * ρ j) := by
    have h1 : (ρ j)⁻¹ * dist q j < 200 := (P.circle.coord_lt_of_cutoff_ne_zero j hi q hcutq_ne).1
    rw [inv_mul_lt_iff₀ hrj] at h1
    rw [mem_ball]
    linarith
  have hqη : ‖cgpCircleCoord P.toLocalChartFamily j hi q‖ < 8 := by
    have := norm_sub_norm_le (cgpCircleCoord P.toLocalChartFamily j hi q)
      (cgpCircleCoord P.toLocalChartFamily j hi p)
    linarith
  refine ⟨hdom, ?_, hv', hqη⟩
  exact circle_cutoff_eq_one_of_coord_le P.toLocalChartFamilyE.toLocalChartFamilyQ P.zero
    ⟨j, hjmem⟩ hdom hqη.le

theorem firstCloud_full_marker
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    {i : X} (hi : i ∈ P.circle.centres) (j : P.circle.finite_centres.toFinset) (hji : j.1 = i)
    {p q : X} (hp : p ∈ ball i (200 * ρ i))
    (hη : ‖cgpCircleCoord P.toLocalChartFamily i hi p‖ ≤ 8)
    (hpq : cgpGlobalMap P.toLocalChartFamily P.zero q =
      cgpGlobalMap P.toLocalChartFamily P.zero p) :
    q ∈ ball i (200 * ρ i) ∧
      cgpCircleCoord P.toLocalChartFamily i hi q = cgpCircleCoord P.toLocalChartFamily i hi p := by
  obtain ⟨j, hjmem⟩ := j
  change j = i at hji
  subst hji
  have hrj := hρ j
  have hcutp : P.circle.cutoff j p = 1 :=
    circle_cutoff_eq_one_of_coord_le P.toLocalChartFamilyE.toLocalChartFamilyQ P.zero
      ⟨j, hjmem⟩ hp hη
  have hblk : WithLp.toLp 2 ((ρ j * P.circle.cutoff j q) •
      cgpCircleCoord P.toLocalChartFamily j hi q, ρ j * P.circle.cutoff j q) =
      (WithLp.toLp 2 ((ρ j * P.circle.cutoff j p) • cgpCircleCoord P.toLocalChartFamily j hi p,
        ρ j * P.circle.cutoff j p) : WithLp 2 (ℝ² × ℝ)) :=
    congrArg (fun y => y (.inl ⟨j, hjmem⟩)) hpq
  have hsnd : ρ j * P.circle.cutoff j q = ρ j * P.circle.cutoff j p :=
    congrArg (fun y : WithLp 2 (ℝ² × ℝ) => y.snd) hblk
  have hfst : (ρ j * P.circle.cutoff j q) • cgpCircleCoord P.toLocalChartFamily j hi q =
      (ρ j * P.circle.cutoff j p) • cgpCircleCoord P.toLocalChartFamily j hi p :=
    congrArg (fun y : WithLp 2 (ℝ² × ℝ) => y.fst) hblk
  rw [hcutp, mul_one] at hsnd
  have hcutq : P.circle.cutoff j q = 1 :=
    mul_left_cancel₀ hrj.ne' (hsnd.trans (mul_one _).symm)
  rw [hcutq, hcutp, mul_one] at hfst
  refine ⟨?_, smul_right_injective _ hrj.ne' hfst⟩
  have h1 : (ρ j)⁻¹ * dist q j < 200 :=
    (P.circle.coord_lt_of_cutoff_ne_zero j hi q (by rw [hcutq]; exact one_ne_zero)).1
  rw [inv_mul_lt_iff₀ hrj] at h1
  rw [mem_ball]
  linarith

theorem firstCloud_own_coordinate
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    {i : X} (hi : i ∈ P.circle.centres) (j : P.circle.finite_centres.toFinset) (hji : j.1 = i) :
    ∃ Pc : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ²,
      (∀ z, ‖Pc z‖ ≤ ‖z‖) ∧
      (∀ (z : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) (a : ℝ²) (m : ℝ),
        z (.inl j) = WithLp.toLp 2 (a, m) → Pc z = a) ∧
      ∀ q ∈ ball i (200 * ρ i), ‖cgpCircleCoord P.toLocalChartFamily i hi q‖ ≤ 8 →
        Pc ((ρ i)⁻¹ • cgpGlobalMap P.toLocalChartFamily P.zero q) =
          cgpCircleCoord P.toLocalChartFamily i hi q := by
  let Pc : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ² :=
    (WithLp.fstL 2 ℝ ℝ² ℝ).comp
      (PiLp.proj 2 (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => WithLp 2 (ℝ² × ℝ)) (.inl j))
  have hPc : ∀ z, Pc z = (z (.inl j)).fst := fun z => rfl
  refine ⟨Pc, fun z => ?_, fun z a m hz => ?_, fun q hq hq8 => ?_⟩
  · rw [hPc]
    exact (WithLp.norm_fst_le _ _).trans (PiLp.norm_apply_le _ _)
  · rw [hPc, hz]
    rfl
  · rw [hPc, PiLp.smul_apply, (tg_own_tag P hi j hji hq hq8).1]
    rfl

theorem firstCloud_scaled_coverage
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    {i : X} (hi : i ∈ P.circle.centres) (j : P.circle.finite_centres.toFinset) (hji : j.1 = i)
    (Φ : ℝ² → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hΦ : ContDiff ℝ 2 Φ) (hown : ∀ a, Φ a (.inl j) = WithLp.toLp 2 (a, 1)) {Cd eg : ℝ}
    (hCd : 0 ≤ Cd) (heg : 0 ≤ eg) (hD2 : ∀ a, ‖fderiv ℝ (fderiv ℝ Φ) a‖ ≤ Cd)
    (hTG : ∀ x ∈ ball i (200 * ρ i), ‖cgpCircleCoord P.toLocalChartFamily i hi x‖ ≤ 8 →
      ‖(ρ i)⁻¹ • cgpGlobalMap P.toLocalChartFamily P.zero x -
        Φ (cgpCircleCoord P.toLocalChartFamily i hi x)‖ < eg)
    {p : X} (hp : p ∈ ball i (200 * ρ i))
    (hη : ‖cgpCircleCoord P.toLocalChartFamily i hi p‖ ≤ 7) {R : ℝ} (hR0 : 0 < R)
    (hR1 : R < 1 / 100) :
    hausdorffDist ((fun q => (ρ i)⁻¹ • cgpGlobalMap P.toLocalChartFamily P.zero q) ''
        circleCloudSet P.toLocalChartFamily P.zero 8 ∩
        closedBall ((ρ i)⁻¹ • cgpGlobalMap P.toLocalChartFamily P.zero p) R)
      ((fun v => (ρ i)⁻¹ • cgpGlobalMap P.toLocalChartFamily P.zero p +
          fderiv ℝ Φ (cgpCircleCoord P.toLocalChartFamily i hi p) v) '' (univ : Set ℝ²) ∩
        closedBall ((ρ i)⁻¹ • cgpGlobalMap P.toLocalChartFamily P.zero p) R) ≤
      3 * (2 * eg + Cd * R ^ 2 / 2) := by
  have hri := hρ i
  obtain ⟨Pc, hP, hread, hPq⟩ := firstCloud_own_coordinate P hi j hji
  have hgraph : ∀ u, Pc (Φ u) = u := fun u => hread _ u 1 (hown u)
  have hp8 : ‖cgpCircleCoord P.toLocalChartFamily i hi p‖ ≤ 8 := le_trans hη (by norm_num)
  have hPx := hPq p hp hp8
  have hpS : p ∈ circleCloudSet P.toLocalChartFamily P.zero 8 := by
    refine ⟨j, ?_, ?_⟩
    · rw [hji]; exact hp
    · obtain ⟨j', hj'⟩ := j
      change j' = i at hji
      subst hji
      exact hp8
  have hlocal : ∀ y ∈ (fun q => (ρ i)⁻¹ • cgpGlobalMap P.toLocalChartFamily P.zero q) ''
      circleCloudSet P.toLocalChartFamily P.zero 8 ∩
      closedBall ((ρ i)⁻¹ • cgpGlobalMap P.toLocalChartFamily P.zero p) R,
      ∃ q ∈ {q | q ∈ ball i (200 * ρ i) ∧ ‖cgpCircleCoord P.toLocalChartFamily i hi q‖ ≤ 8},
        (ρ i)⁻¹ • cgpGlobalMap P.toLocalChartFamily P.zero q = y ∧
          Pc y = cgpCircleCoord P.toLocalChartFamily i hi q := by
    rintro y ⟨⟨q, -, rfl⟩, hy⟩
    have hdist : dist (cgpGlobalMap P.toLocalChartFamily P.zero q)
        (cgpGlobalMap P.toLocalChartFamily P.zero p) ≤ R * ρ i := by
      rw [mem_closedBall, dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hri),
        inv_mul_le_iff₀ hri] at hy
      linarith
    obtain ⟨hqb, -, -, hηq⟩ := firstCloud_localization P hi j hji hp hη hR0.le hR1 hdist
    exact ⟨q, ⟨hqb, hηq.le⟩, rfl, hPq q hqb hηq.le⟩
  have happrox : ∀ q ∈ {q | q ∈ ball i (200 * ρ i) ∧
      ‖cgpCircleCoord P.toLocalChartFamily i hi q‖ ≤ 8},
      dist ((ρ i)⁻¹ • cgpGlobalMap P.toLocalChartFamily P.zero q)
        (Φ (cgpCircleCoord P.toLocalChartFamily i hi q)) ≤ eg := by
    intro q hq
    rw [dist_eq_norm]
    exact (hTG q hq.1 hq.2).le
  have hcover : ∀ u ∈ closedBall (Pc ((ρ i)⁻¹ • cgpGlobalMap P.toLocalChartFamily P.zero p)) R,
      ∃ q ∈ {q | q ∈ ball i (200 * ρ i) ∧ ‖cgpCircleCoord P.toLocalChartFamily i hi q‖ ≤ 8},
        cgpCircleCoord P.toLocalChartFamily i hi q = u ∧
          (ρ i)⁻¹ • cgpGlobalMap P.toLocalChartFamily P.zero q ∈
            (fun q => (ρ i)⁻¹ • cgpGlobalMap P.toLocalChartFamily P.zero q) ''
              circleCloudSet P.toLocalChartFamily P.zero 8 := by
    intro u hu
    rw [hPx, mem_closedBall, dist_eq_norm] at hu
    have hu8 : ‖u‖ ≤ 8 := by
      have := norm_sub_norm_le u (cgpCircleCoord P.toLocalChartFamily i hi p)
      linarith
    obtain ⟨q, hqb, hqu⟩ := circle_coord_cover P.toLocalChartFamily hi
      (lt_of_le_of_lt hu8 (by norm_num))
    have hq8 : ‖cgpCircleCoord P.toLocalChartFamily i hi q‖ ≤ 8 := by rw [hqu]; exact hu8
    refine ⟨q, ⟨hqb, hq8⟩, hqu, q, ?_, rfl⟩
    refine ⟨j, ?_, ?_⟩
    · rw [hji]; exact hqb
    · obtain ⟨j', hj'⟩ := j
      change j' = i at hji
      subst hji
      exact hq8
  have hk := DifferentialGeometry.Geometry.Metric.Approximation.hausdorffDist_coordinate_graph_coverage_le
    (fun q => (ρ i)⁻¹ • cgpGlobalMap P.toLocalChartFamily P.zero q)
    (cgpCircleCoord P.toLocalChartFamily i hi)
    {q | q ∈ ball i (200 * ρ i) ∧ ‖cgpCircleCoord P.toLocalChartFamily i hi q‖ ≤ 8}
    Φ Pc hP hgraph
    ((fun q => (ρ i)⁻¹ • cgpGlobalMap P.toLocalChartFamily P.zero q) ''
      circleCloudSet P.toLocalChartFamily P.zero 8)
    ((ρ i)⁻¹ • cgpGlobalMap P.toLocalChartFamily P.zero p) ⟨p, hpS, rfl⟩ hR0 hCd heg
    (fun u _ => hΦ.contDiffAt)
    (fun u _ => by
      have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := Φ) (x := u) (n := 1)
      rw [norm_iteratedFDeriv_one] at h
      calc ‖iteratedFDeriv ℝ 2 Φ u‖ = ‖iteratedFDeriv ℝ (1 + 1) Φ u‖ := rfl
        _ = ‖fderiv ℝ (fderiv ℝ Φ) u‖ := h.symm
        _ ≤ Cd := hD2 u)
    hlocal happrox hcover
  rw [hPx] at hk
  exact hk

theorem firstCloud_model_reference
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    {i : X} (hi : i ∈ P.circle.centres) (j : P.circle.finite_centres.toFinset) (hji : j.1 = i)
    (Φ : ℝ² → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hΦ : Differentiable ℝ Φ) (hown : ∀ a, Φ a (.inl j) = WithLp.toLp 2 (a, 1)) (a z : ℝ²) :
    ‖z‖ ≤ ‖fderiv ℝ Φ a z‖ := by
  obtain ⟨Pc, hP, hread, -⟩ := firstCloud_own_coordinate P hi j hji
  have hgraph : ∀ u, Pc (Φ u) = u := fun u => hread _ u 1 (hown u)
  have h := hP (fderiv ℝ Φ a z)
  rwa [fderiv_left_inverse Φ Pc hgraph (hΦ a) z] at h

theorem gram_low
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hβ : β 2 ≤ 1 / 10000000) {i : X} (hi : i ∈ P.circle.centres) {q : X}
    (hq : q ∈ ball i (200 * ρ i)) :
    ∀ ξ : ℝ², ‖ξ‖ = 1 → ∃ w : TangentSpace 𝓘(ℝ, E3) q,
      (ρ i)⁻¹ ^ 2 * g.inner q w w = 1 ∧
        ‖mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily i hi) q w - ξ‖ ≤ γ + β 2 := by
  intro ξ hξ
  obtain ⟨w, hw, hlt⟩ := exists_unit_tangent_circle_coord_mvfderiv_close P hβ hi hq ξ hξ
  exact ⟨w, hw, hlt.le⟩

theorem firstCloud_point
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΛ200 : Λ * 200 ≤ 1 / 4)
    {i : X} (hi : i ∈ P.circle.centres) (j : P.circle.finite_centres.toFinset) (hji : j.1 = i)
    (Φ : ℝ² → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hΦ : ContDiff ℝ 2 Φ) (hown : ∀ a, Φ a (.inl j) = WithLp.toLp 2 (a, 1)) {Cd Γ sg eg : ℝ}
    (hD2 : ∀ a, ‖fderiv ℝ (fderiv ℝ Φ) a‖ ≤ Cd) (hΓ : 0 < Γ) (hΓ1 : Γ < 1) (hsg : 0 < sg)
    (hsgΓ : sg < Γ / 200) (hCd : 0 < Cd) (hsgC : sg < Γ ^ 3 / (100 * Cd)) (heg : 0 < eg)
    (hegΓ : eg < Γ * sg / 100)
    (hTG : ∀ x ∈ ball i (200 * ρ i), ‖cgpCircleCoord P.toLocalChartFamily i hi x‖ ≤ 8 →
      ‖(ρ i)⁻¹ • cgpGlobalMap P.toLocalChartFamily P.zero x -
        Φ (cgpCircleCoord P.toLocalChartFamily i hi x)‖ < eg)
    {p : X} (hp : p ∈ ball i (200 * ρ i))
    (hη : ‖cgpCircleCoord P.toLocalChartFamily i hi p‖ ≤ 7) :
    Module.finrank ℝ (fderiv ℝ Φ (cgpCircleCoord P.toLocalChartFamily i hi p)).range = 2 ∧
      hausdorffEDist (cgpGlobalMap P.toLocalChartFamily P.zero ''
          circleCloudSet P.toLocalChartFamily P.zero 8 ∩
          ball (cgpGlobalMap P.toLocalChartFamily P.zero p)
            (DifferentialGeometry.Geometry.Metric.scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg
              (cgpGlobalMap P.toLocalChartFamily P.zero p) / Γ))
        ((AffineSubspace.mk' (cgpGlobalMap P.toLocalChartFamily P.zero p)
            (fderiv ℝ Φ (cgpCircleCoord P.toLocalChartFamily i hi p)).range :
            Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
          ball (cgpGlobalMap P.toLocalChartFamily P.zero p)
            (DifferentialGeometry.Geometry.Metric.scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg
              (cgpGlobalMap P.toLocalChartFamily P.zero p) / Γ)) ≤
        ENNReal.ofReal (Γ * DifferentialGeometry.Geometry.Metric.scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg
          (cgpGlobalMap P.toLocalChartFamily P.zero p)) := by
  have hri := hρ i
  have hTlow := firstCloud_model_reference P hi j hji Φ (hΦ.differentiable (by norm_num)) hown
    (cgpCircleCoord P.toLocalChartFamily i hi p)
  refine ⟨?_, ?_⟩
  · have hinj : Function.Injective (fderiv ℝ Φ (cgpCircleCoord P.toLocalChartFamily i hi p) :
        ℝ² →ₗ[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) := by
      intro z w hzw
      have h := hTlow (z - w)
      have h0 : fderiv ℝ Φ (cgpCircleCoord P.toLocalChartFamily i hi p) (z - w) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr hzw
      rw [h0, norm_zero] at h
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
    have h := LinearMap.finrank_range_of_inj hinj
    rw [finrank_euclideanSpace_fin] at h
    exact h
  · have hrad : DifferentialGeometry.Geometry.Metric.scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg
        (cgpGlobalMap P.toLocalChartFamily P.zero p) = sg * ρ p := by
      rw [DifferentialGeometry.Geometry.Metric.scaleRadius, cgpGlobalMap_scale]
    rw [hrad]
    obtain ⟨hs1, hs2⟩ := scale_mem_of_dist_lt P.lipschitz_scale hΛ hri (mem_ball.mp hp) hΛ200
    have hrad2 := scaled_radius_bounds hsg.le hri hΓ (by linarith only [hs1] : 3 * ρ i / 4 ≤ ρ p)
      (by linarith only [hs2] : ρ p ≤ 5 * ρ i / 4)
    obtain ⟨hrlo, hrhi, hr, hd⟩ := hrad2
    have hpar := scaled_parameter_bounds hΓ hΓ1 hsg hsgΓ hCd hsgC hegΓ hrlo hrhi
    obtain ⟨hRh0, hRh, ht0, ht1, htR0, htR, hbud, hbudt, hslack⟩ := hpar
    have hcovR := firstCloud_scaled_coverage P hi j hji Φ hΦ hown hCd.le heg.le hD2 hTG hp hη
      hRh0 hRh
    have hcovt := firstCloud_scaled_coverage P hi j hji Φ hΦ hown hCd.le heg.le hD2 hTG hp hη
      htR0 htR
    have hp8 : p ∈ circleCloudSet P.toLocalChartFamily P.zero 8 := by
      refine ⟨j, ?_, ?_⟩
      · rw [hji]; exact hp
      · obtain ⟨j', hj'⟩ := j
        change j' = i at hji
        subst hji
        exact le_trans hη (by norm_num)
    exact DifferentialGeometry.Geometry.Metric.Approximation.hausdorffEDist_ball_le_of_scaled_coverage
      (cgpGlobalMap P.toLocalChartFamily P.zero '' circleCloudSet P.toLocalChartFamily P.zero 8)
      ((fun q => (ρ i)⁻¹ • cgpGlobalMap P.toLocalChartFamily P.zero q) ''
        circleCloudSet P.toLocalChartFamily P.zero 8)
      (cgpGlobalMap P.toLocalChartFamily P.zero p) ⟨p, hp8, rfl⟩ hri (Set.image_image _ _ _).symm
      (fderiv ℝ Φ (cgpCircleCoord P.toLocalChartFamily i hi p))
      hRh0 ht0 ht1 (lt_of_le_of_lt hcovR hbud) (lt_of_le_of_lt hcovt hbudt) hslack hr hd

theorem firstCloud_rank_point
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hβ : β 2 ≤ 1 / 10000000) (hγβ : γ + β 2 ≤ 1 / 10)
    {i : X} (hi : i ∈ P.circle.centres) (j : P.circle.finite_centres.toFinset) (hji : j.1 = i)
    (Φ : ℝ² → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hΦ : ContDiff ℝ 2 Φ) (hown : ∀ a, Φ a (.inl j) = WithLp.toLp 2 (a, 1)) {eg : ℝ}
    (hD1 : ∀ a, ‖fderiv ℝ Φ a‖ ≤ tcpGraphConst) (heg1 : eg < 1 / 100)
    (hTGd : ∀ x ∈ ball i (200 * ρ i), ‖cgpCircleCoord P.toLocalChartFamily i hi x‖ ≤ 8 →
      ∀ w : TangentSpace 𝓘(ℝ, E3) x,
        ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) x w -
            fderiv ℝ Φ (cgpCircleCoord P.toLocalChartFamily i hi x)
              (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily i hi) x w)‖ ≤
          eg * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w))
    {p : X} (hp : p ∈ ball i (200 * ρ i))
    (hη : ‖cgpCircleCoord P.toLocalChartFamily i hi p‖ ≤ 7) {q : X}
    (hq : cgpGlobalMap P.toLocalChartFamily P.zero q = cgpGlobalMap P.toLocalChartFamily P.zero p) :
    let Pq := (fderiv ℝ Φ
      (cgpCircleCoord P.toLocalChartFamily i hi p)).range.orthogonalProjectionOnto.comp
        ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) q)
    Function.Surjective Pq ∧
      (∀ v, ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) q v -
          (Pq v : DifferentialGeometry.Geometry.Metric.BlockSpace _)‖ ≤ eg * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner q v v)) ∧
      (∀ v, (∀ k, Pq k = 0 → g.inner q v k = 0) →
        1 / 2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner q v v) ≤ ‖Pq v‖) ∧
      ∀ v, ‖Pq v‖ ≤ 3 * tcpGraphConst * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner q v v) := by
  have hp8 : ‖cgpCircleCoord P.toLocalChartFamily i hi p‖ ≤ 8 := le_trans hη (by norm_num)
  obtain ⟨hqb, hηq⟩ := firstCloud_full_marker P hi j hji hp hp8 hq
  have hq8 : ‖cgpCircleCoord P.toLocalChartFamily i hi q‖ ≤ 8 := by rw [hηq]; exact hp8
  have hTlow := firstCloud_model_reference P hi j hji Φ (hΦ.differentiable (by norm_num)) hown
    (cgpCircleCoord P.toLocalChartFamily i hi p)
  have hlow := gram_low P hβ hi hqb
  have hup := norm_mvfderiv_circleCoord_le P hi hqb
  have hD : ∀ v : TangentSpace 𝓘(ℝ, E3) q,
      ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) q v -
        fderiv ℝ Φ (cgpCircleCoord P.toLocalChartFamily i hi p)
          (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily i hi) q v)‖ ≤
        eg * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner q v v) := by
    intro v
    rw [← hηq]
    exact hTGd q hqb hq8 v
  have hde : γ + β 2 + eg ≤ 1 / 5 := by linarith only [hγβ, heg1]
  have heC : eg ≤ tcpGraphConst := by linarith only [heg1, one_le_tcpGraphConst]
  apply rank_block (κ := GlobalBlockIndex P.toLocalChartFamily P.zero)
  · exact hTlow
  · exact hD1 _
  · exact hlow
  · exact hup
  · exact hD
  · exact hde
  · exact heC

end Packets

end DifferentialGeometry.Geometry.Collapse

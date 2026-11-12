module

public import DifferentialGeometry.Geometry.Fibration.FirstComparisonList
public import DifferentialGeometry.Geometry.Fibration.OriginalSlabs
public import DifferentialGeometry.Geometry.Fibration.WholeSupportCount
public import DifferentialGeometry.Geometry.Metric.ScaleComparison

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Riemannian.VolumeComparison

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

theorem buffer_ratio_of_support_meet {Y : Type*} [PseudoMetricSpace Y] {ρ : Y → ℝ} {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hρL : LipschitzWith (Real.toNNReal Λ) ρ) {i x : Y} (hx : 0 < ρ x)
    {C : ℝ} (hC : 0 ≤ C) (hd : dist i x < 10 * ρ x + C * ρ i)
    (hsmall : Λ * (10 + 2 * C) < 1 / 100) :
    ρ i / ρ x ∈ Ioo (99 / 100 : ℝ) (101 / 100) ∧ dist i x < (10 + 101 / 100 * C) * ρ x := by
  have hl := hρL.dist_le_mul i x
  rw [Real.coe_toNNReal _ hΛ, Real.dist_eq] at hl
  have hle : ρ i - ρ x ≤ Λ * dist i x := (le_abs_self _).trans hl
  have hΛd : Λ * dist i x ≤ Λ * (10 * ρ x + C * ρ i) := mul_le_mul_of_nonneg_left hd.le hΛ
  have h10 : Λ * 10 < 1 / 100 := by nlinarith
  have hρi : ρ i ≤ 2 * ρ x := by nlinarith
  have hd2 : dist i x ≤ (10 + 2 * C) * ρ x := by nlinarith
  have hratio := DifferentialGeometry.Geometry.Metric.ratio_mem_Ioo_of_lipschitz hΛ hρL hx hd2 hsmall
  refine ⟨hratio, ?_⟩
  have hρi' : ρ i < 101 / 100 * ρ x := by
    have := hratio.2
    rwa [div_lt_iff₀ hx] at this
  nlinarith

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

theorem LocalChartFamilyWithZeroSublevelTypes.whole_contributors
    (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax) (he : e < 1 / 40)
    (hT : 1600 * (1000000 * Δ) ≤ T) {x : X} {D : Set X} (hD : D ⊆ ball x (10 * ρ x)) :
    {i | i ∈ P.circle.centres ∧ (tsupport (P.circle.cutoff i) ∩ D).Nonempty} ⊆
        circleSupportCentres P.toLocalChartFamily x ∧
      {i | i ∈ P.edge.centres ∧ (tsupport (P.edge.cutoff i) ∩ D).Nonempty} ⊆
        edgeSupportCentres P.toLocalChartFamily x ∧
      {i | i ∈ P.slim.centres ∧ (tsupport (P.slim.cutoff i) ∩ D).Nonempty} ⊆
        slimSupportCentres P.toLocalChartFamily x ∧
      {i | i ∈ P.circle.centres ∧ (tsupport (P.circle.cutoff i) ∩ D).Nonempty}.Finite ∧
      {i | i ∈ P.edge.centres ∧ (tsupport (P.edge.cutoff i) ∩ D).Nonempty}.Finite ∧
      {i | i ∈ P.slim.centres ∧ (tsupport (P.slim.cutoff i) ∩ D).Nonempty}.Finite ∧
      {i | i ∈ P.circle.centres ∧ (tsupport (P.circle.cutoff i) ∩ D).Nonempty}.ncard +
          {i | i ∈ P.edge.centres ∧ (tsupport (P.edge.cutoff i) ∩ D).Nonempty}.ncard +
          {i | i ∈ P.slim.centres ∧ (tsupport (P.slim.cutoff i) ∩ D).Nonempty}.ncard ≤
        supportCountBound ∧
      {k | ∃ hk : k ∈ P.zero.centres, (tsupport (fun y => Calculus.annularCutoff
          Calculus.cutoffProfile ((P.zero.zero k hk).radial y)) ∩ D).Nonempty}.ncard ≤ 1 := by
  obtain ⟨hcount, hzero⟩ :=
    support_count_family P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections hΛ hΔ hLΛ hLmax he
      hT x
  have hc : {i | i ∈ P.circle.centres ∧ (tsupport (P.circle.cutoff i) ∩ D).Nonempty} ⊆
      circleSupportCentres P.toLocalChartFamily x := fun i hi =>
    ⟨hi.1, hi.2.mono (inter_subset_inter_right _ hD)⟩
  have hed : {i | i ∈ P.edge.centres ∧ (tsupport (P.edge.cutoff i) ∩ D).Nonempty} ⊆
      edgeSupportCentres P.toLocalChartFamily x := fun i hi =>
    ⟨hi.1, hi.2.mono (inter_subset_inter_right _ hD)⟩
  have hs : {i | i ∈ P.slim.centres ∧ (tsupport (P.slim.cutoff i) ∩ D).Nonempty} ⊆
      slimSupportCentres P.toLocalChartFamily x := fun i hi =>
    ⟨hi.1, hi.2.mono (inter_subset_inter_right _ hD)⟩
  have hfc := circleSupportCentres_finite P.toLocalChartFamily x
  have hfe := edgeSupportCentres_finite P.toLocalChartFamily x
  have hfs := slimSupportCentres_finite P.toLocalChartFamily x
  have hz : {k | ∃ hk : k ∈ P.zero.centres, (tsupport (fun y => Calculus.annularCutoff
      Calculus.cutoffProfile ((P.zero.zero k hk).radial y)) ∩ D).Nonempty} ⊆
      zeroMeetingList P.zero x 10 := fun k ⟨hk, hne⟩ =>
    ⟨hk, hne.mono (inter_subset_inter_right _ hD)⟩
  have hfz : (zeroMeetingList P.zero x 10).Finite :=
    P.zero.finite_centres.subset fun k ⟨hk, _⟩ => hk
  have h1 := Set.ncard_le_ncard hc hfc
  have h2 := Set.ncard_le_ncard hed hfe
  have h3 := Set.ncard_le_ncard hs hfs
  refine ⟨hc, hed, hs, hfc.subset hc, hfe.subset hed, hfs.subset hs, by omega,
    (Set.ncard_le_ncard hz hfz).trans hzero⟩

theorem LocalChartFamilyWithZeroSublevelTypes.whole_contributors_radius
    (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM)
    (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) {R : ℝ} (hR : 0 ≤ R)
    (hbudget : Λ * max (R * Δ) (910000 * Δ) ≤ 1 / 4)
    (hL : 4 * (R + 2 * 910000 + 1 / 3) * Δ ≤ Lmax) {x : X} {D : Set X}
    (hD : D ⊆ ball x (R * Δ * ρ x)) :
    ({i | i ∈ P.slim.centres ∧ (tsupport (P.slim.cutoff i) ∩ D).Nonempty}.ncard : ℝ) ≤
        modelVolume (-(1 ^ 2)) 3 (4 * (R + 2 * 910000 + 1 / 3)) /
          modelVolume (-(1 ^ 2)) 3 (1 / 3) ∧
      ({i | i ∈ P.edge.centres ∧ (tsupport (P.edge.cutoff i) ∩ D).Nonempty}.ncard : ℝ) ≤
        modelVolume (-(1 ^ 2)) 3 (4 * (R + 2 * 100 + 1 / 3)) /
          modelVolume (-(1 ^ 2)) 3 (1 / 3) := by
  have hS := P.toLocalChartFamilyQ.whole_count_of_buffer hΛ P.slim.finite_centres
    (fun j => tsupport (P.slim.cutoff j)) (R := R) (C := 910000) hΔ hR (by norm_num) hbudget hL
    (fun j hj => (slim_row P.toLocalChartFamily hΔ hj).1) P.slim.disjoint_centres x
  have hmax : max (R * Δ) (100 * Δ) ≤ max (R * Δ) (910000 * Δ) :=
    max_le_max le_rfl (by nlinarith)
  have hE := P.toLocalChartFamilyQ.whole_count_of_buffer hΛ P.edge.finite_centres
    (fun j => tsupport (P.edge.cutoff j)) (R := R) (C := 100) hΔ hR (by norm_num)
    ((mul_le_mul_of_nonneg_left hmax hΛ).trans hbudget) (by nlinarith)
    (fun j _ => P.edge.tsupport_cutoff_subset j) P.edge.disjoint_centres x
  have hsl : {i | i ∈ P.slim.centres ∧ (tsupport (P.slim.cutoff i) ∩ D).Nonempty} ⊆
      {j | j ∈ P.slim.centres ∧ (tsupport (P.slim.cutoff j) ∩ ball x (R * Δ * ρ x)).Nonempty} :=
    fun i hi => ⟨hi.1, hi.2.mono (inter_subset_inter_right _ hD)⟩
  have hed : {i | i ∈ P.edge.centres ∧ (tsupport (P.edge.cutoff i) ∩ D).Nonempty} ⊆
      {j | j ∈ P.edge.centres ∧ (tsupport (P.edge.cutoff j) ∩ ball x (R * Δ * ρ x)).Nonempty} :=
    fun i hi => ⟨hi.1, hi.2.mono (inter_subset_inter_right _ hD)⟩
  have h1 := Set.ncard_le_ncard hsl (P.slim.finite_centres.subset fun _ hj => hj.1)
  have h2 := Set.ncard_le_ncard hed (P.edge.finite_centres.subset fun _ hj => hj.1)
  exact ⟨(Nat.cast_le.mpr h1).trans hS, (Nat.cast_le.mpr h2).trans hE⟩

theorem LocalChartFamilyWithZeroSublevelTypes.whole_contributor_buffer
    (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) {x : X} {D : Set X}
    (hD : D ⊆ ball x (10 * ρ x)) :
    (∀ i ∈ P.circle.centres, (tsupport (P.circle.cutoff i) ∩ D).Nonempty →
      ρ i / ρ x ∈ Ioo (99 / 100 : ℝ) (101 / 100) ∧ dist i x < (10 + 101 / 100 * 102) * ρ x) ∧
    (∀ i ∈ P.edge.centres, (tsupport (P.edge.cutoff i) ∩ D).Nonempty →
      ρ i / ρ x ∈ Ioo (99 / 100 : ℝ) (101 / 100) ∧
        dist i x < (10 + 101 / 100 * (100 * Δ)) * ρ x) ∧
    (∀ i ∈ P.slim.centres, (tsupport (P.slim.cutoff i) ∩ D).Nonempty →
      ρ i / ρ x ∈ Ioo (99 / 100 : ℝ) (101 / 100) ∧
        dist i x < (10 + 101 / 100 * (910000 * Δ)) * ρ x) := by
  have hx := hρ x
  have hΔ0 : 0 < Δ := by linarith
  have key : ∀ (i : X) (C : ℝ) (S : Set X), S ⊆ closedBall i (C * ρ i) → (S ∩ D).Nonempty →
      dist i x < 10 * ρ x + C * ρ i := by
    intro i C S hS ⟨y, hyS, hyD⟩
    have h1 := mem_closedBall.mp (hS hyS)
    have h2 := mem_ball.mp (hD hyD)
    calc dist i x ≤ dist y i + dist y x := by
          have := dist_triangle i y x
          rw [dist_comm i y] at this
          exact this
      _ < C * ρ i + 10 * ρ x := by linarith
      _ = 10 * ρ x + C * ρ i := by ring
  refine ⟨fun i hi hne => ?_, fun i hi hne => ?_, fun i hi hne => ?_⟩
  · exact buffer_ratio_of_support_meet hΛ P.lipschitz_scale hx (by norm_num)
      (key i 102 _ (P.circle.tsupport_cutoff_subset_closedBall hi) hne) (by nlinarith)
  · exact buffer_ratio_of_support_meet hΛ P.lipschitz_scale hx (by positivity)
      (key i (100 * Δ) _ (fun y hy => by
        have := P.edge.tsupport_cutoff_subset i hy
        rw [mem_closedBall] at this ⊢
        linarith) hne) (by nlinarith)
  · exact buffer_ratio_of_support_meet hΛ P.lipschitz_scale hx (by positivity)
      (key i (910000 * Δ) _ (slim_row P.toLocalChartFamily hΔ0 hi).1 hne) (by nlinarith)

theorem LocalChartFamilyWithZeroSublevelTypes.circle_slab_subset_tsupport
    (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM) {i : X} (hi : i ∈ P.circle.centres) :
    {y | y ∈ ball i (200 * ρ i) ∧ ‖cgpCircleCoord P.toLocalChartFamily i hi y‖ ≤ 8} ⊆
      tsupport (P.circle.cutoff i) := by
  have hr := hρ i
  have hone : ∀ y ∈ @ball X (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hr)).toPseudoMetricSpace i 200,
      ‖cgpCircleCoord P.toLocalChartFamily i hi y‖ ≤ 8 → P.circle.cutoff i y = 1 :=
    P.circle.cutoff_eq_one i hi
  intro y hy
  refine subset_tsupport _ ?_
  rw [mem_support, hone y ((mem_ball_rescale_iff (m := mX) hr (k := 200)).mpr hy.1) hy.2]
  exact one_ne_zero

theorem LocalChartFamilyWithZeroSublevelTypes.slim_slab_subset_tsupport
    (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM) {i : X} (hi : i ∈ P.slim.centres) :
    {y | y ∈ ball i (10 ^ 6 * Δ * ρ i) ∧ |(P.slim.centre i hi).coord y| ≤ 8 * 10 ^ 5 * Δ} ⊆
      tsupport (P.slim.cutoff i) := by
  intro y hy
  refine subset_tsupport _ ?_
  rw [mem_support, slimFamily_cutoff_eq P.toLocalChartFamily hi,
    SlimCentre.cutoff_eq_one_of_abs_coord_le _ hy.1 hy.2]
  exact one_ne_zero

section Consumer

local instance metricSpacePEmpty_FPRE3 : MetricSpace PEmpty.{1} :=
  (MetricSpace.induced (PEmpty.elim : PEmpty.{1} → ℝ) (fun x => x.elim)
    inferInstance).replaceTopology (by ext s; simp only [Set.eq_empty_of_isEmpty s, isOpen_empty])

local instance chartedSpacePEmpty_FPRE3 : ChartedSpace E3 PEmpty.{1} :=
  ChartedSpace.empty E3 PEmpty.{1}

theorem whole_contributors_pempty (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
    (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ) (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) :
    ∃ P : LocalChartFamilyWithZeroSublevelTypes PEmpty.{1} metricPEmpty (fun a => a.elim) (fun a => a.elim)
        (fun a => a.elim) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
        manifoldOrientationPEmpty,
      ∀ (x : PEmpty.{1}) (D : Set PEmpty.{1}),
        D ⊆ ball x (10 * (fun a : PEmpty.{1} => a.elim) x) →
        {i | i ∈ P.circle.centres ∧ (tsupport (P.circle.cutoff i) ∩ D).Nonempty}.ncard +
            {i | i ∈ P.edge.centres ∧ (tsupport (P.edge.cutoff i) ∩ D).Nonempty}.ncard +
            {i | i ∈ P.slim.centres ∧ (tsupport (P.slim.cutoff i) ∩ D).Nonempty}.ncard ≤
          supportCountBound ∧
        ∀ i ∈ P.slim.centres, (tsupport (P.slim.cutoff i) ∩ D).Nonempty →
          (fun a : PEmpty.{1} => a.elim) i / (fun a : PEmpty.{1} => a.elim) x ∈
            Ioo (99 / 100 : ℝ) (101 / 100) := by
  obtain ⟨P⟩ := nonempty_localChartFamilyWithZeroSublevelTypes_pempty Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax
    τ γ δ εr e T V vs ζ Λz manifoldOrientationPEmpty
  exact ⟨P, fun x D hD => ⟨(P.whole_contributors hΛ hΔ hLΛ hLmax he hT hD).2.2.2.2.2.2.1,
    fun i hi hne => ((P.whole_contributor_buffer hΛ hΔ hLΛ hD).2.2 i hi hne).1⟩⟩

end Consumer

end DifferentialGeometry.Geometry.Collapse

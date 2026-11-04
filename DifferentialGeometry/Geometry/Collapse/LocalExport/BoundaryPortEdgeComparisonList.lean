module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedInteriorKernels
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryReplacementStrict
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryWholeSupportCount

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

universe u

section API

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {Δ σc μ b s b' s' ε γc βc : ℝ}
  {U₁ U₂ : Set X}

theorem EdgeFamilyOn.cutoff_eq_one (F : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc U₁ U₂) {j : X}
    (hj : j ∈ F.centres) {x : X} (hx : dist x j < 3 * Δ * ρ j) : F.cutoff j x = 1 := by
  have hd : (ρ j)⁻¹ * dist x j < 3 * Δ := inv_mul_dist_lt_of_mem_ball (hρ j) hx
  have hc := F.chart_center j hj
  unfold Collapse.EdgeFamilyOn.cutoff
  rw [dite_eq_left hj]
  let C := F.chart j hj
  let hMc : CompleteSpace X := ‹CompleteSpace X›
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  have hc' : C.center = j := hc
  have hmem : x ∈ ball C.center (3 * Δ) := by
    rw [hc']
    exact hd
  exact C.cutoff_eq_one hmem

end API

section Lists

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p}
  {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ} {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs : ℝ}
  {U₁ U₂ Ue₁ Ue₂ : Set X}

def edgeComparisonList (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (i : X) : Set X :=
  {j | j ∈ L.edgeB.centres ∧ (tsupport (L.edgeB.cutoff j) ∩ ball i (20 * Δ * ρ i)).Nonempty}

def slimComparisonList (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (i : X) : Set X :=
  {j | j ∈ L.slim.centres ∧ (tsupport (L.slim.cutoff j) ∩ ball i (20 * Δ * ρ i)).Nonempty}

theorem edge_and_slim_list_count
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂) (hΛ : 0 ≤ Λ)
    (hΔ : 0 < Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (i : X) :
    ((edgeComparisonList L i).ncard : ℝ) + (slimComparisonList L i).ncard ≤ edgeSlimListCountBound := by
  have hρL : LipschitzWith (Real.toNNReal Λ) ρ := L.lipschitz_scale
  have hc : ((Real.toNNReal Λ : NNReal) : ℝ) = Λ := Real.coe_toNNReal _ hΛ
  have hΔΛ : 0 ≤ Δ * Λ := mul_nonneg hΔ.le hΛ
  have hnear : ∀ (j : X) (c : ℝ), 0 ≤ c → c ≤ 910000 →
      (closedBall j (c * Δ * ρ j) ∩ ball i (20 * Δ * ρ i)).Nonempty →
      i ∈ ball j (2000000 * (Δ * ρ j)) := by
    intro j c hc0 hc1 hm
    have hm' : (closedBall j ((c * Δ) * ρ j) ∩ ball i ((20 * Δ) * ρ i)).Nonempty := hm
    obtain ⟨h1, -, h3, -⟩ := support_meeting_sharp_bounds hρL (hρ i) (hρ j) (a := 20 * Δ)
      (c := c * Δ) (by positivity) (by positivity) (by rw [hc]; nlinarith)
      (by rw [hc]; nlinarith) hm'
    have hij : 99 / 100 * ρ i < ρ j := by
      have h := (lt_div_iff₀ (hρ i)).mp h1
      linarith
    have hpos := mul_pos hΔ (hρ j)
    have hcoef : 0 ≤ 20 * Δ + 101 / 100 * (c * Δ) := by positivity
    have hstep : (20 * Δ + 101 / 100 * (c * Δ)) * ρ i ≤
        (20 * Δ + 101 / 100 * (c * Δ)) * (100 / 99 * ρ j) :=
      mul_le_mul_of_nonneg_left (by linarith) hcoef
    have hb : (20 * Δ + 101 / 100 * (c * Δ)) * (100 / 99 * ρ j) ≤
        (20 * 100 / 99 + 101 / 99 * 910000) * (Δ * ρ j) := by
      have hcΔ : c * (Δ * ρ j) ≤ 910000 * (Δ * ρ j) := mul_le_mul_of_nonneg_right hc1 hpos.le
      nlinarith
    rw [mem_ball]
    nlinarith
  have hsubE : edgeComparisonList L i ⊆ L.edgeB.centres ∩ {j | i ∈ ball j (2000000 * (Δ * ρ j))} := by
    rintro j ⟨hj, y, hy1, hy2⟩
    refine ⟨hj, hnear j 100 (by norm_num) (by norm_num) ⟨y, ?_, hy2⟩⟩
    exact L.tsupport_edgeB_cutoff_subset_closedBall hΔ j hy1
  have hsubS : slimComparisonList L i ⊆ L.slim.centres ∩ {j | i ∈ ball j (2000000 * (Δ * ρ j))} := by
    rintro j ⟨hj, y, hy1, hy2⟩
    refine ⟨hj, hnear j 910000 (by norm_num) le_rfl ⟨y, ?_, hy2⟩⟩
    have h91 := L.slim.tsupport_cutoff_subset j hy1
    rwa [show 91 / 100 * (10 ^ 6 * Δ) * ρ j = 910000 * Δ * ρ j by ring] at h91
  have hE := Set.ncard_le_ncard hsubE (L.edgeB.finite_centres.inter_of_left _)
  have hS := Set.ncard_le_ncard hsubS (L.slim.finite_centres.inter_of_left _)
  have hE' : ((edgeComparisonList L i).ncard : ℝ) ≤ edgeChartCountBound :=
    (Nat.cast_le.mpr hE).trans (L.edgeB.multiplicity i)
  have hS' : ((slimComparisonList L i).ncard : ℝ) ≤ slimChartCountBound :=
    (Nat.cast_le.mpr hS).trans (L.slim.multiplicity i)
  unfold edgeSlimListCountBound
  linarith

end Lists

section ZeroSupports

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ} {U₁ U₂ : Set X}

theorem subsingleton_annular_supports_meeting_ball
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) {Λ : NNReal}
    (hρL : LipschitzWith Λ ρ) (he : e < 1 / 40) (hT : 0 < T) (p : X) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hsmall : 2 * (ℓ / T) + 2 * (ℓ * Λ) ≤ 1 / 40) :
    (∀ k₁ (hk₁ : k₁ ∈ Z.centres) k₂ (hk₂ : k₂ ∈ Z.centres),
      (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
        ((Z.zero k₁ hk₁).radial y)) ∩ ball p (ℓ * ρ p)).Nonempty →
      (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
        ((Z.zero k₂ hk₂).radial y)) ∩ ball p (ℓ * ρ p)).Nonempty → k₁ = k₂) ∧
    ∀ k (hk : k ∈ Z.centres),
      (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
        ((Z.zero k hk).radial y)) ∩ ball p (ℓ * ρ p)).Nonempty →
      (∀ x ∈ ball p (ℓ * ρ p), 3 / 20 * (Z.zero k hk).radius < dist k x ∧
        dist k x < 19 / 20 * (Z.zero k hk).radius) ∧
      ∃ O : Set X, IsOpen O ∧ ball p (ℓ * ρ p) ⊆ O ∧
        ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (Z.zero k hk).radial O := by
  let ι := {k : X // k ∈ Z.centres}
  let z : ι → X := fun k => k.1
  let R : ι → ℝ := fun k => (Z.zero k.1 k.2).radius
  let S : ι → Set X := fun k => tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
    ((Z.zero k.1 k.2).radial y))
  have hgen := DifferentialGeometry.Geometry.Metric.subsingleton_annular_supports_meeting_ball
    (p := p) (ℓ := ℓ) (T := T) hρL hρ z R S hℓ hT
    (by
      intro k
      exact (Z.radius_mem k.1 k.2).1)
    (by simpa using hsmall)
    (by
      intro k x hx
      dsimp only [S] at hx
      have h := zero_cutoff_tsupport_subset_annulus Z he (k := k.1) k.2 hx
      dsimp only [R, z]
      constructor <;> linarith [h.1, h.2])
    (by
      intro i j hij
      have h := Z.disjoint i.1 i.2 j.1 j.2 (fun h => hij (Subtype.ext h))
      simpa only [R, z] using h)
  refine ⟨?_, ?_⟩
  · intro k₁ hk₁ k₂ hk₂ h₁ h₂
    have h₁' : (S ⟨k₁, hk₁⟩ ∩ ball p (ℓ * ρ p)).Nonempty := by
      simpa only [S] using h₁
    have h₂' : (S ⟨k₂, hk₂⟩ ∩ ball p (ℓ * ρ p)).Nonempty := by
      simpa only [S] using h₂
    exact congrArg Subtype.val (hgen.1 h₁' h₂')
  · intro k hk hmeet
    have hmeet' : (S ⟨k, hk⟩ ∩ ball p (ℓ * ρ p)).Nonempty := by
      simpa only [S] using hmeet
    refine ⟨?_, ?_⟩
    · intro x hx
      have hb := hgen.2 ⟨k, hk⟩ hmeet' x hx
      dsimp only [R, z] at hb
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    · obtain ⟨O, hO, hsub, hsm⟩ := (Z.zero k hk).radial_spec.2.1
      have hc : (Z.zero k hk).center = k := Z.zero_center k hk
      have hR := (Z.zero k hk).radius_pos
      refine ⟨O, hO, fun x hx => hsub ⟨?_, ?_⟩, hsm⟩
      · change 3 / 40 ≤ (Z.zero k hk).radius⁻¹ * dist x (Z.zero k hk).center
        rw [hc, dist_comm, le_inv_mul_iff₀ hR]
        have hb := hgen.2 ⟨k, hk⟩ hmeet' x hx
        dsimp only [R, z] at hb
        linarith [hb.1]
      · change (Z.zero k hk).radius⁻¹ * dist x (Z.zero k hk).center ≤ 11
        rw [hc, dist_comm, inv_mul_le_iff₀ hR]
        have hb := hgen.2 ⟨k, hk⟩ hmeet' x hx
        dsimp only [R, z] at hb
        linarith [hb.2]

end ZeroSupports

section Row

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ vs : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

theorem edge_comparison_list_row
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ)
    (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) {i : X} (hi : i ∈ L.edgeB.centres) :
    ((edgeComparisonList L i).ncard : ℝ) +
        (slimComparisonList L i).ncard ≤ edgeSlimListCountBound ∧
      i ∈ edgeComparisonList L i ∧
      (∀ j ∈ edgeComparisonList L i,
        99 / 100 < ρ j / ρ i ∧ ρ j / ρ i < 101 / 100 ∧ dist i j < 36 * Δ * ρ i ∧
          ball i (20 * Δ * ρ i) ⊆ ball j (57 * Δ * ρ j) ∧
          ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (L.edgeB.coord j) (ball j (57 * Δ * ρ j))) ∧
      (∀ j (hj : j ∈ L.slim.centres),
        (tsupport (L.slim.cutoff j) ∩ ball i (20 * Δ * ρ i)).Nonempty →
        99 / 100 < ρ j / ρ i ∧ ρ j / ρ i < 101 / 100 ∧
          dist i j < 92 / 100 * (1000000 * Δ) * ρ i ∧
          ball i (20 * Δ * ρ i) ⊆ ball j (92 / 100 * (1000000 * Δ) * ρ j) ∧
          ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (L.slim.centre j hj).coord
            (ball j (92 / 100 * (1000000 * Δ) * ρ j))) ∧
      (∀ x ∈ ball i (100 * Δ * ρ i), |L.edgeB.coord i x| ≤ 8 * Δ →
        L.edgeB.smoothing x / ρ x ≤ 8 * Δ → x ∈ ball i (20 * Δ * ρ i)) ∧
      (∀ k₁ (hk₁ : k₁ ∈ Z.centres) k₂ (hk₂ : k₂ ∈ Z.centres),
        (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
          ((Z.zero k₁ hk₁).radial y)) ∩ ball i (20 * Δ * ρ i)).Nonempty →
        (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
          ((Z.zero k₂ hk₂).radial y)) ∩ ball i (20 * Δ * ρ i)).Nonempty → k₁ = k₂) ∧
      ∀ k (hk : k ∈ Z.centres),
        (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
          ((Z.zero k hk).radial y)) ∩ ball i (20 * Δ * ρ i)).Nonempty →
        (∀ x ∈ ball i (20 * Δ * ρ i), 3 / 20 * (Z.zero k hk).radius < dist k x ∧
          dist k x < 19 / 20 * (Z.zero k hk).radius) ∧
        ∃ O : Set X, IsOpen O ∧ ball i (20 * Δ * ρ i) ⊆ O ∧
          ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (Z.zero k hk).radial O := by
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hρL : LipschitzWith (Real.toNNReal Λ) ρ := L.lipschitz_scale
  have hc : ((Real.toNNReal Λ : NNReal) : ℝ) = Λ := Real.coe_toNNReal _ hΛ
  have hΔΛ0 : 0 ≤ Δ * Λ := mul_nonneg hΔ0.le hΛ
  have hΔΛ : 100 * Δ * Λ ≤ 1 / 100 := by linarith only [hLΛ]
  have hLΛ' : 1000000 * Δ * ((Real.toNNReal Λ : NNReal) : ℝ) < 1 / 100000 := by rwa [hc]
  have hT0 : 0 < T := by linarith only [hT, hΔ]
  refine ⟨edge_and_slim_list_count L hΛ hΔ0 hLΛ i, ⟨hi, i, ?_, ?_⟩,
    fun j hj => ?_, fun j hj hmeet => ?_, fun x hx hcx hFx => ?_, ?_⟩
  · refine subset_tsupport _ ?_
    rw [mem_support, L.edgeB.cutoff_eq_one hi (by rw [dist_self]; have := hρ i; positivity)]
    exact one_ne_zero
  · have := hρ i
    exact mem_ball_self (by positivity)
  · obtain ⟨hjc, y, hy1, hy2⟩ := hj
    have h14 := (L.tsupport_edgeB_cutoff_subset hΛ hΔ0 hμ hτ hΔΛ hjc).1 hy1
    have hm : (closedBall j (15 * Δ * ρ j) ∩ ball i (20 * Δ * ρ i)).Nonempty := by
      refine ⟨y, _root_.Metric.closedBall_subset_closedBall ?_ h14, hy2⟩
      linarith only [mul_pos hΔ0 (hρ j)]
    obtain ⟨h1, h2, h3, h4⟩ := edge_comparison_list_edge_bounds hρL (hρ i) (hρ j) hΔ hLΛ' hm
    refine ⟨h1, h2, h3, h4, (L.edgeB.contMDiffOn_coord hjc).mono (_root_.Metric.ball_subset_ball ?_)⟩
    linarith only [mul_pos hΔ0 (hρ j)]
  · obtain ⟨y, hy1, hy2⟩ := hmeet
    have hsl1 : tsupport (L.slim.cutoff j) ⊆ closedBall j ((910000 * Δ) * ρ j) := by
      rw [show (910000 * Δ) * ρ j = 91 / 100 * (10 ^ 6 * Δ) * ρ j by ring]
      exact L.slim.tsupport_cutoff_subset j
    have hm : (closedBall j ((910000 * Δ) * ρ j) ∩ ball i ((20 * Δ) * ρ i)).Nonempty :=
      ⟨y, hsl1 hy1, hy2⟩
    obtain ⟨h1, h2, h3, h4⟩ := support_meeting_sharp_bounds hρL (hρ i) (hρ j) (a := 20 * Δ)
      (c := 910000 * Δ) (by positivity) (by positivity) (by rw [hc]; linarith only [hLΛ])
      (by rw [hc]; linarith only [hLΛ]) hm
    have hpi := mul_pos hΔ0 (hρ i)
    have hpj := mul_pos hΔ0 (hρ j)
    have hsub : ball i (20 * Δ * ρ i) ⊆ ball j (92 / 100 * (1000000 * Δ) * ρ j) :=
      (h4 (20 * Δ) (by positivity)).trans (_root_.Metric.ball_subset_ball (by linarith only [hpj]))
    refine ⟨h1, h2, h3.trans_le (by linarith only [hpi]), hsub,
      (L.slim.centre j hj).contMDiffOn_coord.mono (_root_.Metric.ball_subset_ball ?_)⟩
    linarith only [hpj]
  · have hcut := L.edgeB.cutoff_eq_one_of_le hΔ0 hi hx hcx hFx
    have hsupp : x ∈ tsupport (L.edgeB.cutoff i) := by
      refine subset_tsupport _ ?_
      rw [mem_support, hcut]
      exact one_ne_zero
    have h14 := (L.tsupport_edgeB_cutoff_subset hΛ hΔ0 hμ hτ hΔΛ hi).1 hsupp
    rw [mem_closedBall] at h14
    rw [mem_ball]
    linarith only [h14, mul_pos hΔ0 (hρ i)]
  · have hsmall : 2 * (20 * Δ / T) + 2 * (20 * Δ * ((Real.toNNReal Λ : NNReal) : ℝ)) ≤ 1 / 40 := by
      rw [hc]
      have hq : 20 * Δ / T ≤ 1 / 80000000 := by
        rw [div_le_iff₀ hT0]
        linarith only [hT]
      linarith only [hq, hLΛ]
    exact subsingleton_annular_supports_meeting_ball Z hρL he hT0 i (by positivity) hsmall

end Row

section General

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p}
  {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ} {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs : ℝ}
  {U₁ U₂ Ue₁ Ue₂ : Set X}

theorem edge_cutoff_eq_zero_of_not_mem_comparisonList
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂) {i j x : X}
    (hj : j ∈ L.edgeB.centres) (hjl : j ∉ edgeComparisonList L i) (hx : x ∈ ball i (20 * Δ * ρ i)) :
    L.edgeB.cutoff j x = 0 := by
  by_contra hne
  exact hjl ⟨hj, x, subset_tsupport _ hne, hx⟩

end General

end DifferentialGeometry.Geometry.Collapse

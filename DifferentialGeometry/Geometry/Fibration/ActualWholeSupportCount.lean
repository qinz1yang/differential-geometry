import DifferentialGeometry.Geometry.Fibration.ActualAdjustmentChoice
import DifferentialGeometry.Geometry.Fibration.ActualSlimComparisonList
import DifferentialGeometry.Geometry.Fibration.ActualEdgeComparisonList
import DifferentialGeometry.Geometry.Comparison.Volume.CompleteSupportMeetingMultiplicitySol
import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartPacketsC14

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

theorem modelVolume_neg_one_mono_CNT {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (n : ℕ) :
    modelVolume (-(1 ^ 2)) n r ≤ modelVolume (-(1 ^ 2)) n t := by
  unfold modelVolume
  apply intervalIntegral.integral_mono_interval le_rfl hr hrt
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
    unfold modelArea
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (euclideanUnitBallVolume_pos n).le)
      (pow_nonneg (modelRadius_nonneg hx.1.le ⟨hx.1.le, by norm_num⟩) _)
  · exact (modelArea_continuous _ n).intervalIntegrable _ _

theorem fc08Ratio_mono_CNT {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    modelVolume (-(1 ^ 2)) 3 r / modelVolume (-(1 ^ 2)) 3 (1 / 3) ≤
      modelVolume (-(1 ^ 2)) 3 t / modelVolume (-(1 ^ 2)) 3 (1 / 3) := by
  have hden : 0 < modelVolume (-(1 ^ 2)) 3 (1 / 3) :=
    modelVolume_pos (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
  exact div_le_div_of_nonneg_right (modelVolume_neg_one_mono_CNT hr hrt 3) hden.le

theorem fc08Ratio_nonneg_CNT {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ modelVolume (-(1 ^ 2)) 3 t / modelVolume (-(1 ^ 2)) 3 (1 / 3) := by
  have h := fc08Ratio_mono_CNT le_rfl ht
  simpa only [modelVolume_at_zero, zero_div] using h

def tcp01SupportBoundReal : ℝ :=
  modelVolume (-(1 ^ 2)) 3 (4 * (10 + 2 * 200 + 1 / 3)) / modelVolume (-(1 ^ 2)) 3 (1 / 3) +
    modelVolume (-(1 ^ 2)) 3 (4 * (10 + 2 * 2000000 + 1 / 3)) /
      modelVolume (-(1 ^ 2)) 3 (1 / 3) +
    modelVolume (-(1 ^ 2)) 3 (4 * (10 + 2 * 100 + 1 / 3)) / modelVolume (-(1 ^ 2)) 3 (1 / 3)

def tcp01SupportBound : ℕ := ⌊tcp01SupportBoundReal⌋₊

theorem tcp01SupportBoundReal_nonneg_CNT : 0 ≤ tcp01SupportBoundReal := by
  unfold tcp01SupportBoundReal
  have h1 := fc08Ratio_nonneg_CNT (t := 4 * (10 + 2 * 200 + 1 / 3)) (by norm_num)
  have h2 := fc08Ratio_nonneg_CNT (t := 4 * (10 + 2 * 2000000 + 1 / 3)) (by norm_num)
  have h3 := fc08Ratio_nonneg_CNT (t := 4 * (10 + 2 * 100 + 1 / 3)) (by norm_num)
  linarith

theorem fc07ActiveBound_eq_CNT : fc07ActiveBound = tcp01SupportBoundReal + 1 := rfl

theorem tcp01SupportBound_add_one_CNT : tcp01SupportBound + 1 = gafMultiplicity := by
  unfold gafMultiplicity tcp01SupportBound
  rw [fc07ActiveBound_eq_CNT, Nat.floor_add_one tcp01SupportBoundReal_nonneg_CNT]

theorem nat_le_tcp01SupportBound_CNT {n : ℕ} (h : (n : ℝ) ≤ tcp01SupportBoundReal) :
    n ≤ tcp01SupportBound :=
  Nat.le_floor h

section Lists

variable {X : Type u} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}

def tcp01CircleList (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (i : X) : Set X :=
  {j | j ∈ L.circle.centres ∧ (tsupport (L.circle.cutoff j) ∩ ball i (10 * ρ i)).Nonempty}

def tcp01EdgeList (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (i : X) : Set X :=
  {j | j ∈ L.edge.centres ∧ (tsupport (L.edge.cutoff j) ∩ ball i (10 * ρ i)).Nonempty}

def tcp01SlimList (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (i : X) : Set X :=
  {j | j ∈ L.slim.centres ∧ (tsupport (L.slim.cutoff j) ∩ ball i (10 * ρ i)).Nonempty}

theorem tcp01CircleList_finite_CNT
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc) (i : X) :
    (tcp01CircleList L i).Finite :=
  L.circle.finite_centres.subset fun _ hj => hj.1

theorem tcp01EdgeList_finite_CNT
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc) (i : X) :
    (tcp01EdgeList L i).Finite :=
  L.edge.finite_centres.subset fun _ hj => hj.1

theorem tcp01SlimList_finite_CNT
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc) (i : X) :
    (tcp01SlimList L i).Finite :=
  L.slim.finite_centres.subset fun _ hj => hj.1

end Lists

namespace LocalChartFamilyQ

variable {X : Type u} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax : ℝ}

theorem whole_count_of_buffer_CNT
    (L : LocalChartFamilyQ X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax)
    (hΛ : 0 ≤ Λ) {J : Set X} (hJ : J.Finite) (S : X → Set X) {R C Δc : ℝ} (hΔc : 0 < Δc)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hbudget : Λ * max (R * Δc) (C * Δc) ≤ 1 / 4)
    (hL : 4 * (R + 2 * C + 1 / 3) * Δc ≤ Lmax)
    (hS : ∀ j ∈ J, S j ⊆ closedBall j (C * Δc * ρ j))
    (hdisj : J.PairwiseDisjoint fun j => ball j (Δc * ρ j / 3)) (p : X) :
    ({j | j ∈ J ∧ (S j ∩ ball p (R * Δc * ρ p)).Nonempty}.ncard : ℝ) ≤
      modelVolume (-(1 ^ 2)) 3 (4 * (R + 2 * C + 1 / 3)) /
        modelVolume (-(1 ^ 2)) 3 (1 / 3) := by
  let _ : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E3) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    isContinuousRiemannianBundle_of_smoothRiemannianMetric g
  have : IsRiemannianManifold 𝓘(ℝ, E3) X := by
    constructor
    intro a b
    change edist a b = riemannianEDistOf g a b
    rw [edist_dist, hmetric]
  have hEnorm : IsMetricNorm (I := 𝓘(ℝ, E3)) g := isMetricNorm_of_riemannianBundle g
  have : CompleteSpace X := complete_of_compact
  have hdim : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  set Q : ℝ := 4 * (R + 2 * C + 1 / 3) * Δc with hQdef
  have hQΔ : Δc ≤ Q := by rw [hQdef]; nlinarith
  have hQpos : 0 < Q := hΔc.trans_le hQΔ
  have hcore : ∀ x : X, 1 / 3 * Δc * ρ x = Δc * ρ x / 3 := fun x => by ring
  have h := X81Sol.ncard_supports_meeting_ball_le_of_complete_scaled_ricci_bound g hEnorm
    hJ.toFinset id S L.lipschitz_scale hρ (R := R) (C := C) (a := 1 / 3) (q := 1) hΔc hR hC
    (by norm_num) zero_le_one (by rw [Real.coe_toNNReal _ hΛ]; exact hbudget)
    (fun j hj => hS j (hJ.mem_toFinset.mp hj))
    (by
      intro i hi j hj hij
      have h := hdisj (hJ.mem_toFinset.mp hi) (hJ.mem_toFinset.mp hj) hij
      simpa only [id, hcore] using h) p
    (by
      intro j _ _ x hx v
      have hrj := hρ j
      have hsub : ball j (4 * (R + 2 * C + 1 / 3) * Δc * ρ j) ⊆ ball j (Q * ρ j) := by
        rw [hQdef]
      have hsec := L.sectional_buffer Q hQpos hL j x (hsub hx)
      have hlow := ricci_lower_of_sectionalBoundedBelowAt g x hsec v
      have hgv : 0 ≤ (g.inner x v v : ℝ) := by
        by_cases hv : v = 0
        · subst hv
          simp
        · exact (g.pos x v hv).le
      have hcmp : -(1 / (Δc * ρ j)) ^ 2 ≤ -((Q * ρ j) ^ 2)⁻¹ := by
        rw [one_div, neg_le_neg_iff, ← inv_pow]
        have hpos : 0 < Δc * ρ j := mul_pos hΔc hrj
        have hle : Δc * ρ j ≤ Q * ρ j := mul_le_mul_of_nonneg_right hQΔ hrj.le
        exact pow_le_pow_left₀ (inv_nonneg.mpr (mul_pos hQpos hrj).le) (inv_anti₀ hpos hle) 2
      have hn : (0 : ℝ) ≤ ((Module.finrank ℝ E3 - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      calc ((Module.finrank ℝ E3 - 1 : ℕ) : ℝ) * -((1 / (Δc * ρ (id j))) ^ 2) * (g.inner x v v : ℝ)
          ≤ ((Module.finrank ℝ E3 - 1 : ℕ) : ℝ) * -((Q * ρ j) ^ 2)⁻¹ * (g.inner x v v : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ hgv
            exact mul_le_mul_of_nonneg_left hcmp hn
        _ ≤ _ := hlow)
  rw [hdim] at h
  have hset : {j | j ∈ J ∧ (S j ∩ ball p (R * Δc * ρ p)).Nonempty} =
      {j | j ∈ hJ.toFinset ∧ (S j ∩ ball p (R * Δc * ρ p)).Nonempty} := by
    ext j
    simp only [mem_ofPred_eq, Set.Finite.mem_toFinset]
  rw [hset]
  exact h

theorem whole_support_count_CNT
    (L : LocalChartFamilyQ X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax) (p : X) :
    (tcp01CircleList L.toLocalChartFamily p).ncard + (tcp01EdgeList L.toLocalChartFamily p).ncard +
      (tcp01SlimList L.toLocalChartFamily p).ncard ≤ tcp01SupportBound := by
  apply nat_le_tcp01SupportBound_CNT
  have hΔΛ : 0 ≤ Δ * Λ := mul_nonneg (by linarith) hΛ
  have hc := L.circle_active_count hΛ (by nlinarith) (by nlinarith) p
  have hs := L.slim_active_count hΔ hΛ (by nlinarith) hLmax p
  have he := L.edge_active_count hΔ hΛ (by nlinarith) (by nlinarith) p
  unfold tcp01SupportBoundReal
  push_cast
  unfold tcp01CircleList tcp01EdgeList tcp01SlimList
  linarith

theorem egp02_whole_count_CNT
    (L : LocalChartFamilyQ X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax) (i : X) :
    (egpEdgeList L.toLocalChartFamily i).ncard + (egpSlimList L.toLocalChartFamily i).ncard ≤
      tcp01SupportBound := by
  apply nat_le_tcp01SupportBound_CNT
  have hΔ0 : 0 < Δ := by linarith
  have hΔΛ : 0 ≤ Δ * Λ := mul_nonneg hΔ0.le hΛ
  have hE := L.whole_count_of_buffer_CNT hΛ L.edge.finite_centres
    (fun j => tsupport (L.edge.cutoff j))
    (R := 20) (C := 100) hΔ0 (by norm_num) (by norm_num)
    (by rw [max_eq_right (by nlinarith)]; nlinarith) (by nlinarith)
    (fun j _ => L.edge.tsupport_cutoff_subset j) L.edge.disjoint_centres i
  have hS := L.whole_count_of_buffer_CNT hΛ L.slim.finite_centres
    (fun j => tsupport (L.slim.cutoff j))
    (R := 20) (C := 910000) hΔ0 (by norm_num) (by norm_num)
    (by rw [max_eq_right (by nlinarith)]; nlinarith) (by nlinarith)
    (fun j hj => (fc18_slim_row L.toLocalChartFamily hΔ0 hj).1) L.slim.disjoint_centres i
  have hE' := hE.trans (fc08Ratio_mono_CNT (r := 4 * (20 + 2 * 100 + 1 / 3))
    (t := 4 * (10 + 2 * 200 + 1 / 3)) (by norm_num) (by norm_num))
  have hS' := hS.trans (fc08Ratio_mono_CNT (r := 4 * (20 + 2 * 910000 + 1 / 3))
    (t := 4 * (10 + 2 * 2000000 + 1 / 3)) (by norm_num) (by norm_num))
  have h3 := fc08Ratio_nonneg_CNT (t := 4 * (10 + 2 * 100 + 1 / 3)) (by norm_num)
  unfold tcp01SupportBoundReal
  push_cast
  unfold egpEdgeList egpSlimList
  linarith

theorem sgp01_whole_count_CNT
    (L : LocalChartFamilyQ X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax) (i : X) :
    (sgpSlimList L.slim i).ncard ≤ tcp01SupportBound := by
  apply nat_le_tcp01SupportBound_CNT
  have hΔ0 : 0 < Δ := by linarith
  have hΔΛ : 0 ≤ Δ * Λ := mul_nonneg hΔ0.le hΛ
  have hS := L.whole_count_of_buffer_CNT hΛ L.slim.finite_centres
    (fun j => tsupport (L.slim.cutoff j))
    (R := 950000) (C := 910000) hΔ0 (by norm_num) (by norm_num)
    (by rw [max_eq_left (by nlinarith)]; nlinarith) (by nlinarith)
    (fun j hj => (fc18_slim_row L.toLocalChartFamily hΔ0 hj).1) L.slim.disjoint_centres i
  have hS' := hS.trans (fc08Ratio_mono_CNT (r := 4 * (950000 + 2 * 910000 + 1 / 3))
    (t := 4 * (10 + 2 * 2000000 + 1 / 3)) (by norm_num) (by norm_num))
  have hset : sgpSlimList L.slim i = {j | j ∈ L.slim.centres ∧
      (tsupport (L.slim.cutoff j) ∩ ball i (950000 * Δ * ρ i)).Nonempty} := by
    unfold sgpSlimList
    rw [show 95 / 100 * (1000000 * Δ) * ρ i = 950000 * Δ * ρ i by ring]
  have h1 := fc08Ratio_nonneg_CNT (t := 4 * (10 + 2 * 200 + 1 / 3)) (by norm_num)
  have h3 := fc08Ratio_nonneg_CNT (t := 4 * (10 + 2 * 100 + 1 / 3)) (by norm_num)
  rw [hset]
  unfold tcp01SupportBoundReal
  linarith

theorem lpa06_pointwise_le_CNT
    (L : LocalChartFamilyQ X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax) (x : X) :
    (L.circle.centres ∩ {j | x ∈ tsupport (L.circle.cutoff j)}).ncard +
      (L.slim.centres ∩ {j | x ∈ tsupport (L.slim.cutoff j)}).ncard +
      (L.edge.centres ∩ {j | x ∈ tsupport (L.edge.cutoff j)}).ncard ≤ tcp01SupportBound := by
  have hx : x ∈ ball x (10 * ρ x) := mem_ball_self (by have := hρ x; positivity)
  have hc : (L.circle.centres ∩ {j | x ∈ tsupport (L.circle.cutoff j)}).ncard ≤
      (tcp01CircleList L.toLocalChartFamily x).ncard :=
    Set.ncard_le_ncard (fun j hj => ⟨hj.1, x, hj.2, hx⟩)
      (tcp01CircleList_finite_CNT L.toLocalChartFamily x)
  have hs : (L.slim.centres ∩ {j | x ∈ tsupport (L.slim.cutoff j)}).ncard ≤
      (tcp01SlimList L.toLocalChartFamily x).ncard :=
    Set.ncard_le_ncard (fun j hj => ⟨hj.1, x, hj.2, hx⟩)
      (tcp01SlimList_finite_CNT L.toLocalChartFamily x)
  have he : (L.edge.centres ∩ {j | x ∈ tsupport (L.edge.cutoff j)}).ncard ≤
      (tcp01EdgeList L.toLocalChartFamily x).ncard :=
    Set.ncard_le_ncard (fun j hj => ⟨hj.1, x, hj.2, hx⟩)
      (tcp01EdgeList_finite_CNT L.toLocalChartFamily x)
  have h := L.whole_support_count_CNT hΛ hΔ hLΛ hLmax x
  omega

end LocalChartFamilyQ

section C14

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

local instance instMetricNC14_CNT
    (P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNC14_CNT
    (P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCC14_CNT
    (P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem zeroMeetingList_ncard_le_one_C14_CNT
    (P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (he : e < 1 / 40)
    (hT : 1600 * (1000000 * Δ) ≤ T) (p : X) :
    (zeroMeetingList P.zero p 10).ncard ≤ 1 := by
  have hTpos : 0 < T := by nlinarith
  refine ncard_zeroMeetingList_le_one P.zero P.lipschitz_scale he hTpos p (by norm_num) ?_
  rw [Real.coe_toNNReal _ hΛ]
  have h1 : 10 / T ≤ 1 / 100000000 := by
    rw [div_le_iff₀ hTpos]
    nlinarith
  have h2 : Λ ≤ 1 / 100000000000 := by nlinarith
  linarith

theorem tcp01_support_count_C14
    (P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax) (he : e < 1 / 40)
    (hT : 1600 * (1000000 * Δ) ≤ T) (i : X) :
    (tcp01CircleList P.toLocalChartFamily i).ncard + (tcp01EdgeList P.toLocalChartFamily i).ncard +
        (tcp01SlimList P.toLocalChartFamily i).ncard ≤ tcp01SupportBound ∧
      (zeroMeetingList P.zero i 10).ncard ≤ 1 :=
  ⟨P.toLocalChartFamilyQ.whole_support_count_CNT hΛ hΔ hLΛ hLmax i,
    zeroMeetingList_ncard_le_one_C14_CNT P hΛ hΔ hLΛ he hT i⟩

end C14

end DifferentialGeometry.Geometry.Collapse

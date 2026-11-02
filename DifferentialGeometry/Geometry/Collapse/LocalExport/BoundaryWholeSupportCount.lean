import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeBCutoff
import DifferentialGeometry.Geometry.Collapse.BoundaryZeroSublevelChartFamily
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimCutoffOn
import DifferentialGeometry.Geometry.Fibration.WholeSupportCount
import DifferentialGeometry.Geometry.Metric.ZeroSupportIsolation

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

namespace ChartFamilyQOn

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax : ℝ} {U₁ U₂ : Set X}

theorem active_count_of_buffer
    (L : ChartFamilyQOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax U₁ U₂)
    (hΛ : 0 ≤ Λ) {J : Set X} (hJ : J.Finite) (hJU : J ⊆ U₁) (S : X → Set X) {C₀ Δc : ℝ}
    (hΔ : 1 ≤ Δc) (hC₀ : 0 ≤ C₀) (hbudget : Λ * max 10 (C₀ * Δc) ≤ 1 / 4)
    (hL : 4 * (10 + 2 * (C₀ * Δc) + Δc / 3) ≤ Lmax)
    (hS : ∀ j ∈ J, S j ⊆ closedBall j (C₀ * Δc * ρ j))
    (hdisj : J.PairwiseDisjoint fun j => ball j (Δc * ρ j / 3)) (p : X) :
    ({j | j ∈ J ∧ (S j ∩ ball p (10 * ρ p)).Nonempty}.ncard : ℝ) ≤
      modelVolume (-(1 ^ 2)) 3 (4 * (10 + 2 * C₀ + 1 / 3)) /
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
  have hdim : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  set Q : ℝ := 4 * (10 + 2 * (C₀ * Δc) + Δc / 3) with hQdef
  have hQΔ : Δc ≤ Q := by rw [hQdef]; nlinarith
  have hQpos : 0 < Q := by rw [hQdef]; positivity
  have h := count_of_sectional g hEnorm hJ.toFinset id S L.lipschitz_scale hρ hΔ hC₀
    (by rw [Real.coe_toNNReal _ hΛ]; exact hbudget) le_rfl hQΔ
    (fun j hj => hS j (hJ.mem_toFinset.mp hj))
    (by
      intro i hi j hj hij
      exact hdisj (hJ.mem_toFinset.mp hi) (hJ.mem_toFinset.mp hj) hij) p
    (fun j hj _ y hy => by
      have h := L.sectional_buffer Q hQpos hL j (hJU (hJ.mem_toFinset.mp hj)) y hy
      rw [← inv_pow] at h
      exact h)
  rw [hdim] at h
  have hset : {j | j ∈ J ∧ (S j ∩ ball p (10 * ρ p)).Nonempty} =
      {j | j ∈ hJ.toFinset ∧ (S j ∩ ball p (10 * ρ p)).Nonempty} := by
    ext j
    simp only [mem_ofPred_eq, Set.Finite.mem_toFinset]
  rw [hset]
  exact h

theorem whole_count_of_buffer
    (L : ChartFamilyQOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax U₁ U₂)
    (hΛ : 0 ≤ Λ) {J : Set X} (hJ : J.Finite) (hJU : J ⊆ U₁) (S : X → Set X) {R C Δc : ℝ}
    (hΔc : 0 < Δc) (hR : 0 ≤ R) (hC : 0 ≤ C) (hbudget : Λ * max (R * Δc) (C * Δc) ≤ 1 / 4)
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
  have hdim : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  let ρ' : X → ℝ := fun x => Δc * ρ x
  have hρ'pos : ∀ x, 0 < ρ' x := fun x => mul_pos hΔc (hρ x)
  have hscale : LipschitzWith (Real.toNNReal Δc) (fun t : ℝ => Δc * t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hΔc,
      Real.coe_toNNReal Δc hΔc.le]
  have hρ' : LipschitzWith (Real.toNNReal Δc * Real.toNNReal Λ) ρ' :=
    hscale.comp L.lipschitz_scale
  have hcoef : ((Real.toNNReal Δc * Real.toNNReal Λ : NNReal) : ℝ) = Λ * Δc := by
    rw [NNReal.coe_mul, Real.coe_toNNReal Δc hΔc.le, Real.coe_toNNReal Λ hΛ]
    ring
  have hbudget' : ((Real.toNNReal Δc * Real.toNNReal Λ : NNReal) : ℝ) * max R C ≤ 1 / 4 := by
    rw [hcoef]
    calc
      Λ * Δc * max R C = Λ * (max R C * Δc) := by ring
      _ = Λ * max (R * Δc) (C * Δc) := by rw [max_mul_of_nonneg R C hΔc.le]
      _ ≤ 1 / 4 := hbudget
  set Q : ℝ := 4 * (R + 2 * C + 1 / 3) * Δc with hQdef
  have hQΔ : Δc ≤ Q := by rw [hQdef]; nlinarith
  have hQpos : 0 < Q := hΔc.trans_le hQΔ
  have hrow := ncard_supports_meeting_ball_le_and_scale_ratio (g := g) hEnorm hJ.toFinset id S hρ' hρ'pos
    (R := R) (C := C) (a := 1 / 3) (κ := 1) hR hC (by norm_num) (by norm_num)
    hbudget'
    (by
      intro j hj
      simpa only [id, ρ', mul_assoc] using hS j (hJ.mem_toFinset.mp hj))
    (by
      intro i hi j hj hij
      have h := hdisj (hJ.mem_toFinset.mp hi) (hJ.mem_toFinset.mp hj) hij
      have harg : ∀ x, (1 / 3 : ℝ) * ρ' x = Δc * ρ x / 3 := fun x => by
        dsimp only [ρ']
        ring
      simpa only [id, harg] using h) p
    (by
      intro j hj _ x hx v
      have hrj := hρ j
      have hsub : ball j (4 * (R + 2 * C + 1 / 3) * ρ' j) ⊆ ball j (Q * ρ j) := by
        have hEq : 4 * (R + 2 * C + 1 / 3) * ρ' j = Q * ρ j := by
          rw [hQdef]
          dsimp only [ρ']
          ring
        rw [hEq]
      have hsec := L.sectional_buffer Q hQpos hL j (hJU (hJ.mem_toFinset.mp hj)) x (hsub hx)
      have hlow := ricci_lower_of_sectionalBoundedBelowAt g x hsec v
      have hgv : 0 ≤ (g.inner x v v : ℝ) := by
        by_cases hv : v = 0
        · subst hv
          simp
        · exact (g.pos x v hv).le
      have hcmp : -(1 / ρ' j) ^ 2 ≤ -((Q * ρ j) ^ 2)⁻¹ := by
        rw [one_div, neg_le_neg_iff, ← inv_pow]
        have hpos : 0 < ρ' j := hρ'pos j
        have hle : ρ' j ≤ Q * ρ j := by
          dsimp only [ρ']
          exact mul_le_mul_of_nonneg_right hQΔ hrj.le
        exact pow_le_pow_left₀ (inv_nonneg.mpr (mul_pos hQpos hrj).le) (inv_anti₀ hpos hle) 2
      have hn : (0 : ℝ) ≤ ((Module.finrank ℝ E3 - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      calc ((Module.finrank ℝ E3 - 1 : ℕ) : ℝ) * -((1 / ρ' (id j)) ^ 2) * (g.inner x v v : ℝ)
          ≤ ((Module.finrank ℝ E3 - 1 : ℕ) : ℝ) * -((Q * ρ j) ^ 2)⁻¹ * (g.inner x v v : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ hgv
            exact mul_le_mul_of_nonneg_left hcmp hn
        _ ≤ _ := hlow)
  have h := hrow.1
  rw [hdim] at h
  rw [show R * ρ' p = R * Δc * ρ p by dsimp only [ρ']; ring] at h
  have hset : {j | j ∈ J ∧ (S j ∩ ball p (R * Δc * ρ p)).Nonempty} =
      {j | j ∈ hJ.toFinset ∧ (S j ∩ ball p (R * Δc * ρ p)).Nonempty} := by
    ext j
    simp only [mem_ofPred_eq, Set.Finite.mem_toFinset]
  rw [hset]
  exact h

end ChartFamilyQOn

section ZeroOn

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X} {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ} {U₁ U₂ : Set X}

def zeroMeetingListOn (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)
    (p : X) (ℓ : ℝ) : Set X :=
  {k | ∃ hk : k ∈ Z.centres, (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
    ((Z.zero k hk).radial y)) ∩ ball p (ℓ * ρ p)).Nonempty}

theorem zero_cutoff_tsupport_subset_annulus
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)
    (he : e < 1 / 40) {k : X} (hk : k ∈ Z.centres) {x : X}
    (hx : x ∈ tsupport (fun y =>
      Calculus.annularCutoff Calculus.cutoffProfile ((Z.zero k hk).radial y))) :
    7 / 40 * (Z.zero k hk).radius < dist k x ∧ dist k x < 37 / 40 * (Z.zero k hk).radius := by
  have hspec := (Z.zero k hk).radial_spec.2.2.2.2.2.2.2.2.2.2.2
  have hts := hspec.choose_spec.2.2.2.2.2.1
  have hc : (Z.zero k hk).center = k := Z.zero_center k hk
  have hR := (Z.zero k hk).radius_pos
  obtain ⟨h1, h2⟩ := hts hx
  change 1 / 5 - e < (Z.zero k hk).radius⁻¹ * dist x (Z.zero k hk).center at h1
  change (Z.zero k hk).radius⁻¹ * dist x (Z.zero k hk).center < 9 / 10 + e at h2
  rw [hc, dist_comm] at h1 h2
  rw [lt_inv_mul_iff₀ hR] at h1
  rw [inv_mul_lt_iff₀ hR] at h2
  constructor <;> nlinarith

theorem ncard_zeroMeetingListOn_le_one
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) {Λ : NNReal}
    (hρL : LipschitzWith Λ ρ) (he : e < 1 / 40) (hT : 0 < T) (p : X) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hsmall : 2 * (ℓ / T) + 2 * (ℓ * Λ) ≤ 1 / 40) :
    (zeroMeetingListOn Z p ℓ).ncard ≤ 1 := by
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
  have hfin : (zeroMeetingListOn Z p ℓ).Finite :=
    Z.finite_centres.subset fun k hk => hk.choose
  refine (Set.ncard_le_one hfin).mpr ?_
  rintro k₁ ⟨hk₁, h₁⟩ k₂ ⟨hk₂, h₂⟩
  have h₁' : (S ⟨k₁, hk₁⟩ ∩ ball p (ℓ * ρ p)).Nonempty := by
    simpa only [S] using h₁
  have h₂' : (S ⟨k₂, hk₂⟩ ∩ ball p (ℓ * ρ p)).Nonempty := by
    simpa only [S] using h₂
  exact congrArg Subtype.val (hgen.1 h₁' h₂')

end ZeroOn

section Lists

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

def bdCircleList
    (F : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      U₁ U₂ Ue₁ Ue₂) (p : X) (r : ℝ) : Set X :=
  {j | j ∈ F.circle.centres ∧ (tsupport (F.circle.cutoff j) ∩ ball p r).Nonempty}

def bdEdgeBList
    (F : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      U₁ U₂ Ue₁ Ue₂) (p : X) (r : ℝ) : Set X :=
  {j | j ∈ F.edgeB.centres ∧ (tsupport (F.edgeB.cutoff j) ∩ ball p r).Nonempty}

def bdSlimList
    (F : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      U₁ U₂ Ue₁ Ue₂) (p : X) (r : ℝ) : Set X :=
  {j | j ∈ F.slim.centres ∧ (tsupport (F.slim.cutoff j) ∩ ball p r).Nonempty}

namespace LocalChartFamilyWithEdgeFamilyOn

variable (F : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
  V vs U₁ U₂ Ue₁ Ue₂)

theorem bdCircleList_finite (p : X) (r : ℝ) : (bdCircleList F p r).Finite :=
  F.circle.finite_centres.subset fun _ hj => hj.1

theorem bdEdgeBList_finite (p : X) (r : ℝ) : (bdEdgeBList F p r).Finite :=
  F.edgeB.finite_centres.subset fun _ hj => hj.1

theorem bdSlimList_finite (p : X) (r : ℝ) : (bdSlimList F p r).Finite :=
  F.slim.finite_centres.subset fun _ hj => hj.1

theorem tsupport_edgeB_cutoff_subset_closedBall (hΔ : 0 < Δ) (j : X) :
    tsupport (F.edgeB.cutoff j) ⊆ closedBall j (100 * Δ * ρ j) := by
  refine closure_minimal (fun x hx => ball_subset_closedBall ?_) isClosed_closedBall
  by_contra hxb
  exact hx (F.edgeB.cutoff_eq_zero_of_notMem_ball hΔ hxb)

theorem edgeB_centre_mem_U₁ (hΔ : 0 < Δ) {j : X} (hj : j ∈ F.edgeB.centres) : j ∈ U₁ :=
  F.edgeB_domain j hj (mem_ball_self (by have := hρ j; positivity))

theorem circle_count (hΛ : 0 ≤ Λ) (hΛb : Λ * 200 ≤ 1 / 4)
    (hL : 4 * (10 + 2 * 200 + 1 / 3) ≤ Lmax) (p : X) :
    ((bdCircleList F p (10 * ρ p)).ncard : ℝ) ≤
      modelVolume (-(1 ^ 2)) 3 (4 * (10 + 2 * 200 + 1 / 3)) /
        modelVolume (-(1 ^ 2)) 3 (1 / 3) := by
  refine F.toChartFamilyQOn.active_count_of_buffer (Δc := 1) hΛ F.circle.finite_centres
    (fun _ hj => (F.circle.centres_subset hj).1) (fun j => tsupport (F.circle.cutoff j)) le_rfl
    (by norm_num) ?_ (by simpa using hL) ?_ ?_ p
  · rw [mul_one, max_eq_right (by norm_num)]
    exact hΛb
  · intro j hj
    rw [mul_one]
    exact (F.circle.tsupport_subset_ball j hj).trans ball_subset_closedBall
  · intro i hi j hj hij
    have h := F.circle.disjoint_centres hi hj hij
    simpa only [one_mul] using h

theorem slim_count (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hΛb : Λ * (2000000 * Δ) ≤ 1 / 4)
    (hL : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax) (p : X) :
    ((bdSlimList F p (10 * ρ p)).ncard : ℝ) ≤
      modelVolume (-(1 ^ 2)) 3 (4 * (10 + 2 * 2000000 + 1 / 3)) /
        modelVolume (-(1 ^ 2)) 3 (1 / 3) := by
  refine F.toChartFamilyQOn.active_count_of_buffer hΛ F.slim.finite_centres
    (fun _ hj => (F.slim.centres_subset hj).1) (fun j => tsupport (F.slim.cutoff j)) hΔ
    (by norm_num) ?_ hL ?_ F.slim.disjoint_centres p
  · rw [max_eq_right (by nlinarith)]
    exact hΛb
  · intro j _
    refine (F.slim.tsupport_cutoff_subset j).trans (_root_.Metric.closedBall_subset_closedBall ?_)
    have hr := hρ j
    nlinarith

theorem edgeB_count (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hΛb : Λ * (100 * Δ) ≤ 1 / 4)
    (hL : 4 * (10 + 2 * (100 * Δ) + Δ / 3) ≤ Lmax) (p : X) :
    ((bdEdgeBList F p (10 * ρ p)).ncard : ℝ) ≤
      modelVolume (-(1 ^ 2)) 3 (4 * (10 + 2 * 100 + 1 / 3)) /
        modelVolume (-(1 ^ 2)) 3 (1 / 3) := by
  have hΔ0 : 0 < Δ := by linarith
  refine F.toChartFamilyQOn.active_count_of_buffer hΛ F.edgeB.finite_centres
    (fun _ hj => F.edgeB_centre_mem_U₁ hΔ0 hj) (fun j => tsupport (F.edgeB.cutoff j))
    hΔ (by norm_num) ?_ hL (fun j _ => F.tsupport_edgeB_cutoff_subset_closedBall hΔ0 j)
    F.edgeB.disjoint_centres p
  rw [max_eq_right (by nlinarith)]
  exact hΛb

theorem whole_support_count (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (p : X) :
    (bdCircleList F p (10 * ρ p)).ncard + (bdEdgeBList F p (10 * ρ p)).ncard +
      (bdSlimList F p (10 * ρ p)).ncard ≤ supportCountBound := by
  apply nat_le_supportCountBound
  have hΔΛ : 0 ≤ Δ * Λ := mul_nonneg (by linarith) hΛ
  have hc := F.circle_count hΛ (by nlinarith) (by nlinarith) p
  have hs := F.slim_count hΔ hΛ (by nlinarith) hLmax p
  have he := F.edgeB_count hΔ hΛ (by nlinarith) (by nlinarith) p
  unfold supportCountBoundReal
  push_cast
  linarith

theorem whole_count (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (i : X) :
    (bdEdgeBList F i (20 * Δ * ρ i)).ncard + (bdSlimList F i (20 * Δ * ρ i)).ncard ≤
      supportCountBound := by
  apply nat_le_supportCountBound
  have hΔ0 : 0 < Δ := by linarith
  have hΔΛ : 0 ≤ Δ * Λ := mul_nonneg hΔ0.le hΛ
  have hE := F.toChartFamilyQOn.whole_count_of_buffer hΛ F.edgeB.finite_centres
    (fun _ hj => F.edgeB_centre_mem_U₁ hΔ0 hj) (fun j => tsupport (F.edgeB.cutoff j))
    (R := 20) (C := 100) hΔ0 (by norm_num) (by norm_num)
    (by rw [max_eq_right (by nlinarith)]; nlinarith) (by nlinarith)
    (fun j _ => F.tsupport_edgeB_cutoff_subset_closedBall hΔ0 j) F.edgeB.disjoint_centres i
  have hS := F.toChartFamilyQOn.whole_count_of_buffer hΛ F.slim.finite_centres
    (fun _ hj => (F.slim.centres_subset hj).1) (fun j => tsupport (F.slim.cutoff j))
    (R := 20) (C := 910000) hΔ0 (by norm_num) (by norm_num)
    (by rw [max_eq_right (by nlinarith)]; nlinarith) (by nlinarith)
    (fun j _ => (F.slim.tsupport_cutoff_subset j).trans
      (_root_.Metric.closedBall_subset_closedBall (by have := hρ j; nlinarith)))
    F.slim.disjoint_centres i
  have hE' := hE.trans (negative_modelVolume_ratio_mono (r := 4 * (20 + 2 * 100 + 1 / 3))
    (t := 4 * (10 + 2 * 200 + 1 / 3)) (by norm_num) (by norm_num))
  have hS' := hS.trans (negative_modelVolume_ratio_mono (r := 4 * (20 + 2 * 910000 + 1 / 3))
    (t := 4 * (10 + 2 * 2000000 + 1 / 3)) (by norm_num) (by norm_num))
  have h3 := negative_modelVolume_ratio_nonneg (t := 4 * (10 + 2 * 100 + 1 / 3)) (by norm_num)
  unfold supportCountBoundReal
  push_cast
  unfold bdEdgeBList bdSlimList
  linarith

theorem bdSlimList_ncard_le_wholeSupportBound (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (i : X) :
    (bdSlimList F i (950000 * Δ * ρ i)).ncard ≤ supportCountBound := by
  apply nat_le_supportCountBound
  have hΔ0 : 0 < Δ := by linarith
  have hΔΛ : 0 ≤ Δ * Λ := mul_nonneg hΔ0.le hΛ
  have hS := F.toChartFamilyQOn.whole_count_of_buffer hΛ F.slim.finite_centres
    (fun _ hj => (F.slim.centres_subset hj).1) (fun j => tsupport (F.slim.cutoff j))
    (R := 950000) (C := 910000) hΔ0 (by norm_num) (by norm_num)
    (by rw [max_eq_left (by nlinarith)]; nlinarith) (by nlinarith)
    (fun j _ => (F.slim.tsupport_cutoff_subset j).trans
      (_root_.Metric.closedBall_subset_closedBall (by have := hρ j; nlinarith)))
    F.slim.disjoint_centres i
  have hS' := hS.trans (negative_modelVolume_ratio_mono (r := 4 * (950000 + 2 * 910000 + 1 / 3))
    (t := 4 * (10 + 2 * 2000000 + 1 / 3)) (by norm_num) (by norm_num))
  have h1 := negative_modelVolume_ratio_nonneg (t := 4 * (10 + 2 * 200 + 1 / 3)) (by norm_num)
  have h3 := negative_modelVolume_ratio_nonneg (t := 4 * (10 + 2 * 100 + 1 / 3)) (by norm_num)
  unfold supportCountBoundReal
  unfold bdSlimList
  linarith

theorem pointwise_le (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (x : X) :
    (F.circle.centres ∩ {j | x ∈ tsupport (F.circle.cutoff j)}).ncard +
      (F.slim.centres ∩ {j | x ∈ tsupport (F.slim.cutoff j)}).ncard +
      (F.edgeB.centres ∩ {j | x ∈ tsupport (F.edgeB.cutoff j)}).ncard ≤
        supportCountBound := by
  have hx : x ∈ ball x (10 * ρ x) := mem_ball_self (by have := hρ x; positivity)
  have hc : (F.circle.centres ∩ {j | x ∈ tsupport (F.circle.cutoff j)}).ncard ≤
      (bdCircleList F x (10 * ρ x)).ncard :=
    Set.ncard_le_ncard (fun j hj => ⟨hj.1, x, hj.2, hx⟩) (F.bdCircleList_finite x _)
  have hs : (F.slim.centres ∩ {j | x ∈ tsupport (F.slim.cutoff j)}).ncard ≤
      (bdSlimList F x (10 * ρ x)).ncard :=
    Set.ncard_le_ncard (fun j hj => ⟨hj.1, x, hj.2, hx⟩) (F.bdSlimList_finite x _)
  have he : (F.edgeB.centres ∩ {j | x ∈ tsupport (F.edgeB.cutoff j)}).ncard ≤
      (bdEdgeBList F x (10 * ρ x)).ncard :=
    Set.ncard_le_ncard (fun j hj => ⟨hj.1, x, hj.2, hx⟩) (F.bdEdgeBList_finite x _)
  have h := F.whole_support_count hΛ hΔ hLΛ hLmax x
  omega

end LocalChartFamilyWithEdgeFamilyOn

end Lists

section BFRZ

attribute [local instance] LocalChartFamilyWithZeroModelsOn.instMetricN LocalChartFamilyWithZeroModelsOn.instChartedN
  LocalChartFamilyWithZeroModelsOn.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

theorem zero_list_le_one
    (F : BoundaryLocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (he : e < 1 / 40)
    (hT : 1600 * (1000000 * Δ) ≤ T) (p : X) {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓΔ : ℓ ≤ 950000 * Δ) :
    (zeroMeetingListOn F.zero p ℓ).ncard ≤ 1 := by
  have hTpos : 0 < T := by nlinarith
  refine ncard_zeroMeetingListOn_le_one F.zero F.lipschitz_scale he hTpos p hℓ ?_
  rw [Real.coe_toNNReal _ hΛ]
  have h1 : ℓ / T ≤ 1 / 1000 := by
    rw [div_le_iff₀ hTpos]
    nlinarith
  have h2 : ℓ * Λ ≤ 1 / 100000 := by nlinarith
  linarith

theorem support_count
    (F : BoundaryLocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax) (he : e < 1 / 40)
    (hT : 1600 * (1000000 * Δ) ≤ T) (p : X) :
    (bdCircleList F.toLocalChartFamilyWithEdgeFamilyOn p (10 * ρ p)).ncard +
        (bdEdgeBList F.toLocalChartFamilyWithEdgeFamilyOn p (10 * ρ p)).ncard +
        (bdSlimList F.toLocalChartFamilyWithEdgeFamilyOn p (10 * ρ p)).ncard ≤ supportCountBound ∧
      (zeroMeetingListOn F.zero p 10).ncard ≤ 1 :=
  ⟨F.toLocalChartFamilyWithEdgeFamilyOn.whole_support_count hΛ hΔ hLΛ hLmax p,
    zero_list_le_one F hΛ hΔ hLΛ he hT p (by norm_num) (by linarith)⟩

theorem whole_count
    (F : BoundaryLocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax) (he : e < 1 / 40)
    (hT : 1600 * (1000000 * Δ) ≤ T) (i : X) :
    (bdEdgeBList F.toLocalChartFamilyWithEdgeFamilyOn i (20 * Δ * ρ i)).ncard +
        (bdSlimList F.toLocalChartFamilyWithEdgeFamilyOn i (20 * Δ * ρ i)).ncard ≤ supportCountBound ∧
      (zeroMeetingListOn F.zero i (20 * Δ)).ncard ≤ 1 :=
  ⟨F.toLocalChartFamilyWithEdgeFamilyOn.whole_count hΛ hΔ hLΛ hLmax i,
    zero_list_le_one F hΛ hΔ hLΛ he hT i (by linarith) (by linarith)⟩

theorem slim_count_le
    (F : BoundaryLocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax) (he : e < 1 / 40)
    (hT : 1600 * (1000000 * Δ) ≤ T) (i : X) :
    (bdSlimList F.toLocalChartFamilyWithEdgeFamilyOn i (950000 * Δ * ρ i)).ncard ≤ supportCountBound ∧
      (zeroMeetingListOn F.zero i (950000 * Δ)).ncard ≤ 1 :=
  ⟨F.toLocalChartFamilyWithEdgeFamilyOn.bdSlimList_ncard_le_wholeSupportBound hΛ hΔ hLΛ hLmax i,
    zero_list_le_one F hΛ hΔ hLΛ he hT i (by linarith) le_rfl⟩

theorem pointwise_le
    (F : BoundaryLocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax) (x : X) :
    (F.circle.centres ∩ {j | x ∈ tsupport (F.circle.cutoff j)}).ncard +
      (F.slim.centres ∩ {j | x ∈ tsupport (F.slim.cutoff j)}).ncard +
      (F.edgeB.centres ∩ {j | x ∈ tsupport (F.edgeB.cutoff j)}).ncard ≤
        supportCountBound :=
  F.toLocalChartFamilyWithEdgeFamilyOn.pointwise_le hΛ hΔ hLΛ hLmax x

end BFRZ

end DifferentialGeometry.Geometry.Collapse

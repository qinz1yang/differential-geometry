module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import DifferentialGeometry.Analysis.Calculus.FDeriv.Bounds
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortGlobalBlockMap
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortZeroMeeting
public import DifferentialGeometry.Geometry.Fibration.SlimGraphModel

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Model

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ vs : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

variable (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
  (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)

def zeroMeets (i k : X) (hk : k ∈ Z.centres) : Prop :=
  (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile ((Z.zero k hk).radial y)) ∩
    ball i (95 / 100 * (1000000 * Δ) * ρ i)).Nonempty

open Classical in
def slimModelBlock (i : L.slim.finite_centres.toFinset) (sgn c : X → ℝ)
    (j : L.slim.finite_centres.toFinset) (a : ℝ) : WithLp 2 (ℝ² × ℝ) :=
  if j = i then WithLp.toLp 2 (planeAxis a, 1)
  else if j.1 ∈ slimList L.slim i.1 then
    sgpBlockEmbed (sgpModelBlock (10 ^ 5 * Δ) (ρ j.1 / ρ i.1) (sgn j.1 * a + c j.1))
  else 0

open Classical in
def slimZeroModelBlock (i : L.slim.finite_centres.toFinset) (zsgn zc : X → ℝ)
    (k : Z.finite_centres.toFinset) (a : ℝ) : WithLp 2 (ℝ² × ℝ) :=
  if zeroMeets Z (Δ := Δ) i.1 k.1 ((Set.Finite.mem_toFinset _).mp k.2) then
    sgpBlockEmbed (zeroModelBlock ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius /
      ρ i.1) (zsgn k.1 * a + zc k.1))
  else 0

def modelTag (i : L.slim.finite_centres.toFinset) (sgn c : X → ℝ) :
    BlockTag L Z → ℝ → WithLp 2 (ℝ² × ℝ)
  | .inr (.inl j) => slimModelBlock L i sgn c j
  | _ => fun _ => 0

def modelGraph (i : L.slim.finite_centres.toFinset) (sgn c : X → ℝ) :
    ℝ → BlockSpace (fun _ : BlockTag L Z => ℝ²) :=
  orthogonalBlocks (modelTag L Z i sgn c)

def fullTag (i : L.slim.finite_centres.toFinset) (sgn c zsgn zc : X → ℝ) :
    BlockTag L Z → ℝ → WithLp 2 (ℝ² × ℝ)
  | .inr (.inl j) => slimModelBlock L i sgn c j
  | .inr (.inr (.inr (.inl k))) => slimZeroModelBlock L Z i zsgn zc k
  | _ => fun _ => 0

def fullGraph (i : L.slim.finite_centres.toFinset) (sgn c zsgn zc : X → ℝ) :
    ℝ → BlockSpace (fun _ : BlockTag L Z => ℝ²) :=
  orthogonalBlocks (fullTag L Z i sgn c zsgn zc)

theorem model_graph_apply (i : L.slim.finite_centres.toFinset) (sgn c : X → ℝ) (a : ℝ)
    (t : BlockTag L Z) : modelGraph L Z i sgn c a t = modelTag L Z i sgn c t a := rfl

theorem full_graph_apply (i : L.slim.finite_centres.toFinset) (sgn c zsgn zc : X → ℝ)
    (a : ℝ) (t : BlockTag L Z) :
    fullGraph L Z i sgn c zsgn zc a t = fullTag L Z i sgn c zsgn zc t a := rfl

theorem model_graph_own (i : L.slim.finite_centres.toFinset) (sgn c : X → ℝ) (a : ℝ) :
    modelGraph L Z i sgn c a (.inr (.inl i)) = WithLp.toLp 2 (planeAxis a, 1) := by
  rw [model_graph_apply]
  change slimModelBlock L i sgn c i a = _
  simp [slimModelBlock]

theorem full_graph_own (i : L.slim.finite_centres.toFinset) (sgn c zsgn zc : X → ℝ)
    (a : ℝ) :
    fullGraph L Z i sgn c zsgn zc a (.inr (.inl i)) = WithLp.toLp 2 (planeAxis a, 1) := by
  rw [full_graph_apply]
  change slimModelBlock L i sgn c i a = _
  simp [slimModelBlock]

theorem contDiff_slim_model_block (i : L.slim.finite_centres.toFinset) (sgn c : X → ℝ)
    (j : L.slim.finite_centres.toFinset) : ContDiff ℝ ∞ (slimModelBlock L i sgn c j) := by
  classical
  unfold slimModelBlock
  split_ifs
  · have h : ContDiff ℝ ∞ fun a : ℝ => ((a, (1 : ℝ)) : ℝ × ℝ) :=
      contDiff_id.prodMk contDiff_const
    have h2 : ContDiff ℝ ∞ fun a : ℝ => ((planeAxis a, (1 : ℝ)) : ℝ² × ℝ) :=
      (planeAxis.contDiff).prodMk contDiff_const
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ² ℝ).symm :
      (ℝ² × ℝ) →L[ℝ] WithLp 2 (ℝ² × ℝ)).contDiff.comp h2
  · exact sgpBlockEmbed.toContinuousLinearMap.contDiff.comp
      ((contDiff_sgpModelBlock _ _).comp ((contDiff_const.mul contDiff_id).add contDiff_const))
  · exact contDiff_const

theorem cont_diff_slim_zero_model_block (i : L.slim.finite_centres.toFinset) (zsgn zc : X → ℝ)
    (k : Z.finite_centres.toFinset) : ContDiff ℝ ∞ (slimZeroModelBlock L Z i zsgn zc k) := by
  classical
  unfold slimZeroModelBlock
  split_ifs
  · exact sgpBlockEmbed.toContinuousLinearMap.contDiff.comp
      ((contDiff_zeroModelBlock _).comp ((contDiff_const.mul contDiff_id).add contDiff_const))
  · exact contDiff_const

theorem cont_diff_slim_model_tag (i : L.slim.finite_centres.toFinset) (sgn c : X → ℝ)
    (t : BlockTag L Z) : ContDiff ℝ ∞ (modelTag L Z i sgn c t) := by
  rcases t with j | j | j | k | bb
  · exact contDiff_const
  · exact contDiff_slim_model_block L i sgn c j
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const

theorem cont_diff_slim_full_tag (i : L.slim.finite_centres.toFinset) (sgn c zsgn zc : X → ℝ)
    (t : BlockTag L Z) : ContDiff ℝ ∞ (fullTag L Z i sgn c zsgn zc t) := by
  rcases t with j | j | j | k | bb
  · exact contDiff_const
  · exact contDiff_slim_model_block L i sgn c j
  · exact contDiff_const
  · exact cont_diff_slim_zero_model_block L Z i zsgn zc k
  · exact contDiff_const

theorem cont_diff_slim_model_graph (i : L.slim.finite_centres.toFinset) (sgn c : X → ℝ) :
    ContDiff ℝ ∞ (modelGraph L Z i sgn c) :=
  contDiff_piLp' (p := 2) (cont_diff_slim_model_tag L Z i sgn c)

theorem cont_diff_slim_full_graph (i : L.slim.finite_centres.toFinset) (sgn c zsgn zc : X → ℝ) :
    ContDiff ℝ ∞ (fullGraph L Z i sgn c zsgn zc) :=
  contDiff_piLp' (p := 2) (cont_diff_slim_full_tag L Z i sgn c zsgn zc)

end Model

section Bounds

end Bounds

section Count

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ vs : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

variable (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
  (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)

open Classical in
theorem card_filter_slimList_le (i : L.slim.finite_centres.toFinset) :
    ((Finset.univ.filter fun j : L.slim.finite_centres.toFinset =>
      j = i ∨ j.1 ∈ slimList L.slim i.1).card : ℝ) ≤
      ((slimList L.slim i.1).ncard : ℝ) + 1 := by
  set S := Finset.univ.filter fun j : L.slim.finite_centres.toFinset =>
    j = i ∨ j.1 ∈ slimList L.slim i.1
  have hfin : (slimList L.slim i.1 ∪ {i.1}).Finite :=
    (L.slim.finite_centres.subset fun j hj => hj.1).union (Set.finite_singleton _)
  have hsub : ((S.map (Function.Embedding.subtype _) : Finset X) : Set X) ⊆
      slimList L.slim i.1 ∪ {i.1} := by
    intro x hx
    rw [Finset.coe_map, Set.mem_image] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have hj' := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
    rcases hj' with h | h
    · right
      rw [h]
      rfl
    · left
      exact h
  have h1 : S.card = (S.map (Function.Embedding.subtype _)).card := (Finset.card_map _).symm
  have h2 : ((S.map (Function.Embedding.subtype _)).card : ℝ) ≤
      ((slimList L.slim i.1 ∪ {i.1}).ncard : ℝ) := by
    rw [← Set.ncard_coe_finset]
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  have h3 : ((slimList L.slim i.1 ∪ {i.1}).ncard : ℝ) ≤
      ((slimList L.slim i.1).ncard : ℝ) + 1 := by
    have := Set.ncard_union_le (slimList L.slim i.1) {i.1}
    rw [Set.ncard_singleton] at this
    exact_mod_cast this
  rw [h1]
  exact h2.trans h3

open Classical in
theorem sum_chart_tag_le (i : L.slim.finite_centres.toFinset) (f : BlockTag L Z → ℝ)
    {c Nc : ℝ} (hc : 0 ≤ c) (hcirc : ∀ j, f (.inl j) ≤ 0)
    (hslim : ∀ j : L.slim.finite_centres.toFinset,
      f (.inr (.inl j)) ≤ if j = i ∨ j.1 ∈ slimList L.slim i.1 then c else 0)
    (hedge : ∀ j, f (.inr (.inr (.inl j))) ≤ 0)
    (hzero : ∑ k : Z.finite_centres.toFinset, f (.inr (.inr (.inr (.inl k)))) ≤ c)
    (hbool : ∀ bb, f (.inr (.inr (.inr (.inr bb)))) ≤ 0)
    (hN : ((slimList L.slim i.1).ncard : ℝ) ≤ Nc) :
    ∑ t, f t ≤ (Nc + 2) * c := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∑ j, f (.inl j) ≤ 0 := Finset.sum_nonpos fun j _ => hcirc j
  have h3 : ∑ j, f (.inr (.inr (.inl j))) ≤ 0 := Finset.sum_nonpos fun j _ => hedge j
  have h5 : ∑ bb, f (.inr (.inr (.inr (.inr bb)))) ≤ 0 := Finset.sum_nonpos fun bb _ => hbool bb
  have h2 : ∑ j : L.slim.finite_centres.toFinset, f (.inr (.inl j)) ≤ (Nc + 1) * c := by
    calc ∑ j : L.slim.finite_centres.toFinset, f (.inr (.inl j))
        ≤ ∑ j : L.slim.finite_centres.toFinset,
            (if j = i ∨ j.1 ∈ slimList L.slim i.1 then c else 0) :=
          Finset.sum_le_sum fun j _ => hslim j
      _ = ((Finset.univ.filter fun j : L.slim.finite_centres.toFinset =>
            j = i ∨ j.1 ∈ slimList L.slim i.1).card : ℝ) * c := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Nc + 1) * c := by
          exact mul_le_mul_of_nonneg_right
            ((card_filter_slimList_le L i).trans (add_le_add hN le_rfl)) hc
  calc
    _ ≤ 0 + ((Nc + 1) * c + (0 + (c + 0))) :=
      add_le_add h1 (add_le_add h2 (add_le_add h3 (add_le_add hzero h5)))
    _ = (Nc + 2) * c := by ring

omit [CompleteSpace X] [SigmaCompactSpace X] in
open Classical in
theorem sum_zero_tag_le (i : X) (f : Z.finite_centres.toFinset → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ k : Z.finite_centres.toFinset,
      f k ≤ if zeroMeets Z (Δ := Δ) (ρ := ρ) i k.1 ((Set.Finite.mem_toFinset _).mp k.2) then c
        else 0)
    (huniq : ∀ k₁ k₂ : Z.finite_centres.toFinset,
      zeroMeets Z (Δ := Δ) (ρ := ρ) i k₁.1 ((Set.Finite.mem_toFinset _).mp k₁.2) →
      zeroMeets Z (Δ := Δ) (ρ := ρ) i k₂.1 ((Set.Finite.mem_toFinset _).mp k₂.2) →
      k₁ = k₂) :
    ∑ k, f k ≤ c := by
  by_cases hex : ∃ k₀ : Z.finite_centres.toFinset,
      zeroMeets Z (Δ := Δ) (ρ := ρ) i k₀.1 ((Set.Finite.mem_toFinset _).mp k₀.2)
  · obtain ⟨k₀, hk₀⟩ := hex
    calc ∑ k, f k ≤ ∑ k : Z.finite_centres.toFinset, (if zeroMeets Z (Δ := Δ) (ρ := ρ) i k.1
          ((Set.Finite.mem_toFinset _).mp k.2) then c else 0) := Finset.sum_le_sum fun k _ => hf k
      _ = c := by
          rw [Finset.sum_eq_single k₀
            (fun k _ hk => ite_eq_right (fun hm => hk (huniq k k₀ hm hk₀)))
            (fun h => absurd (Finset.mem_univ k₀) h), ite_eq_left hk₀]
  · calc ∑ k, f k ≤ ∑ _k : Z.finite_centres.toFinset, (0 : ℝ) :=
          Finset.sum_le_sum fun k _ => (hf k).trans_eq (ite_eq_right fun hm => hex ⟨k, hm⟩)
      _ ≤ c := by simp [hc]

end Count

section ModelBounds

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ vs : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

variable (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
  (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)

theorem slim_model_block_iterated_fderiv_le (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (i : L.slim.finite_centres.toFinset) (sgn c : X → ℝ)
    (hsgn : ∀ j, |sgn j| ≤ 1) (j : L.slim.finite_centres.toFinset) (a : ℝ) {n : ℕ}
    (hn1 : 1 ≤ n) (hn : n ≤ 2) :
    ‖iteratedFDeriv ℝ n (slimModelBlock L i sgn c j) a‖ ≤
      (open Classical in if j = i ∨ j.1 ∈ slimList L.slim i.1 then sgpBlockBound else 0) := by
  classical
  have hzero : ‖iteratedFDeriv ℝ n (fun _ : ℝ => (0 : WithLp 2 (ℝ² × ℝ))) a‖ = 0 := by
    rw [iteratedFDeriv_const_of_ne (𝕜 := ℝ) (by omega) (0 : WithLp 2 (ℝ² × ℝ))]
    simp
  have hB := one_le_sgpBlockBound
  by_cases hji : j = i
  · have hf : slimModelBlock L i sgn c j = fun a => WithLp.toLp 2 (planeAxis a, (1 : ℝ)) :=
      funext fun a => by simp only [slimModelBlock, ite_eq_left hji]
    rw [hf, ite_eq_left (Or.inl hji)]
    exact (own_block_derivative_bounds a hn1 hn).trans hB
  by_cases hjl : j.1 ∈ slimList L.slim i.1
  · have hf : slimModelBlock L i sgn c j = fun a => sgpBlockEmbed
        (sgpModelBlock (10 ^ 5 * Δ) (ρ j.1 / ρ i.1) (sgn j.1 * a + c j.1)) :=
      funext fun a => by simp only [slimModelBlock, ite_eq_right hji, ite_eq_left hjl]
    rw [hf, ite_eq_left (Or.inr hjl)]
    have hs := (slim_list_bounds L (lt_of_lt_of_le zero_lt_one hΔ) hΛ hLΛ hjl).2.1
    have hℓ : (1 : ℝ) ≤ 10 ^ 5 * Δ := by nlinarith only [hΔ]
    have hP := le_max_left sgpProfileBound zeroProfileBound
    refine (affine_block_derivative_bounds ((contDiff_sgpModelBlock _ _).of_le (by simp))
      (by linarith only [sgpProfileBound_spec.1])
      (fun y => (sgpModelBlock_derivative_bounds hℓ hs.le y).1)
      (fun y => (sgpModelBlock_derivative_bounds hℓ hs.le y).2) (hsgn j.1) a hn1 hn).trans ?_
    unfold sgpBlockBound
    linarith only [hP]
  · have hf : slimModelBlock L i sgn c j = fun _ => 0 :=
      funext fun a => by simp only [slimModelBlock, ite_eq_right hji, ite_eq_right hjl]
    rw [hf, hzero, ite_eq_right (not_or.mpr ⟨hji, hjl⟩)]

theorem zero_model_block_iterated_fderiv_le (i : L.slim.finite_centres.toFinset)
    (zsgn zc : X → ℝ) (hzsgn : ∀ k, |zsgn k| ≤ 1) (k : Z.finite_centres.toFinset)
    (hs0 : zeroMeets Z (Δ := Δ) (ρ := ρ) i.1 k.1 ((Set.Finite.mem_toFinset _).mp k.2) →
      1 ≤ (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / ρ i.1)
    (a : ℝ) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 2) :
    ‖iteratedFDeriv ℝ n (slimZeroModelBlock L Z i zsgn zc k) a‖ ≤
      (open Classical in if zeroMeets Z (Δ := Δ) (ρ := ρ) i.1 k.1
        ((Set.Finite.mem_toFinset _).mp k.2) then sgpBlockBound else 0) := by
  classical
  have hzero : ‖iteratedFDeriv ℝ n (fun _ : ℝ => (0 : WithLp 2 (ℝ² × ℝ))) a‖ = 0 := by
    rw [iteratedFDeriv_const_of_ne (𝕜 := ℝ) (by omega) (0 : WithLp 2 (ℝ² × ℝ))]
    simp
  by_cases hm : zeroMeets Z (Δ := Δ) (ρ := ρ) i.1 k.1 ((Set.Finite.mem_toFinset _).mp k.2)
  · have hf : slimZeroModelBlock L Z i zsgn zc k = fun a => sgpBlockEmbed (zeroModelBlock
        ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / ρ i.1)
        (zsgn k.1 * a + zc k.1)) :=
      funext fun a => by simp only [slimZeroModelBlock, ite_eq_left hm]
    rw [hf, ite_eq_left hm]
    have hs := hs0 hm
    have hP := le_max_right sgpProfileBound zeroProfileBound
    refine (affine_block_derivative_bounds ((contDiff_zeroModelBlock _).of_le (by simp))
      (by linarith only [zeroProfileBound_spec.1])
      (fun y => (zeroModelBlock_derivative_bounds hs y).1)
      (fun y => (zeroModelBlock_derivative_bounds hs y).2) (hzsgn k.1) a hn1 hn).trans ?_
    unfold sgpBlockBound
    linarith only [hP]
  · have hf : slimZeroModelBlock L Z i zsgn zc k = fun _ => 0 :=
      funext fun a => by simp only [slimZeroModelBlock, ite_eq_right hm]
    rw [hf, hzero, ite_eq_right hm]

private theorem sgp_sq_ite_zero_BAUGP (p : Prop) [Decidable p] (B : ℝ) :
    (if p then B else 0) ^ 2 = if p then B ^ 2 else 0 := by
  by_cases hp : p
  · simp only [ite_eq_left hp]
  · simp only [ite_eq_right hp, zero_pow (by decide : (2 : ℕ) ≠ 0)]

theorem full_graph_iterated_fderiv_le (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (i : L.slim.finite_centres.toFinset)
    (sgn c zsgn zc : X → ℝ) (hsgn : ∀ j, |sgn j| ≤ 1) (hzsgn : ∀ k, |zsgn k| ≤ 1)
    (hs0 : ∀ k (hk : k ∈ Z.centres), zeroMeets Z (Δ := Δ) (ρ := ρ) i.1 k hk →
      1 ≤ (Z.zero k hk).radius / ρ i.1)
    (huniq : ∀ k₁ (hk₁ : k₁ ∈ Z.centres) k₂ (hk₂ : k₂ ∈ Z.centres),
      zeroMeets Z (Δ := Δ) (ρ := ρ) i.1 k₁ hk₁ → zeroMeets Z (Δ := Δ) (ρ := ρ) i.1 k₂ hk₂ →
      k₁ = k₂) (a : ℝ) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 2) :
    ‖iteratedFDeriv ℝ n (fullGraph L Z i sgn c zsgn zc) a‖ ≤ sgpGraphBound := by
  classical
  have hzero : ‖iteratedFDeriv ℝ n (fun _ : ℝ => (0 : WithLp 2 (ℝ² × ℝ))) a‖ = 0 := by
    rw [iteratedFDeriv_const_of_ne (𝕜 := ℝ) (by omega) (0 : WithLp 2 (ℝ² × ℝ))]
    simp
  have hΔ0 : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ
  let bd : BlockTag L Z → ℝ :=
    Sum.elim (fun _ => 0) (Sum.elim
      (fun j => if j = i ∨ j.1 ∈ slimList L.slim i.1 then sgpBlockBound else 0)
      (Sum.elim (fun _ => 0) (Sum.elim
        (fun k => if zeroMeets Z (Δ := Δ) (ρ := ρ) i.1 k.1
          ((Set.Finite.mem_toFinset _).mp k.2) then sgpBlockBound else 0)
        (fun _ => 0))))
  have hbd : ∀ t, ‖iteratedFDeriv ℝ n (fullTag L Z i sgn c zsgn zc t) a‖ ≤ bd t := by
    intro t
    rcases t with j | j | j | k | bb
    · exact (hzero).le
    · exact slim_model_block_iterated_fderiv_le L hΔ hΛ hLΛ i sgn c hsgn j a hn1 hn
    · exact (hzero).le
    · exact zero_model_block_iterated_fderiv_le L Z i zsgn zc hzsgn k (hs0 _ _) a hn1 hn
    · exact (hzero).le
  have hmain := DifferentialGeometry.Analysis.norm_iteratedFDeriv_orthogonalBlocks_le
    (E := ℝ) (fullTag L Z i sgn c zsgn zc)
    (fun t => (cont_diff_slim_full_tag L Z i sgn c zsgn zc t).of_le (by simp)) hn a bd hbd
  have hN := slim_list_ncard_le L hΔ0 hΛ hLΛ i.1
  have hN0 : (0 : ℝ) ≤ ((slimList L.slim i.1).ncard : ℝ) := Nat.cast_nonneg _
  have hsum : ∑ t, bd t ^ 2 ≤ (((slimList L.slim i.1).ncard : ℝ) + 2) * sgpBlockBound ^ 2 := by
    have hzero_sq : (0 : ℝ) ^ 2 ≤ 0 := le_of_eq (zero_pow (by decide : (2 : ℕ) ≠ 0))
    refine sum_chart_tag_le L Z i (fun t => bd t ^ 2) (sq_nonneg sgpBlockBound)
      (fun _ => hzero_sq) (fun j => ?_) (fun _ => hzero_sq) ?_ (fun _ => hzero_sq) le_rfl
    · change (if j = i ∨ j.1 ∈ slimList L.slim i.1 then sgpBlockBound else 0) ^ 2 ≤ _
      exact le_of_eq (sgp_sq_ite_zero_BAUGP _ sgpBlockBound)
    · refine sum_zero_tag_le Z i.1 _ (sq_nonneg sgpBlockBound) (fun k => ?_)
        (fun k₁ k₂ h₁ h₂ => Subtype.ext (huniq _ _ _ _ h₁ h₂))
      change (if zeroMeets Z (Δ := Δ) (ρ := ρ) i.1 k.1 ((Set.Finite.mem_toFinset _).mp k.2)
        then sgpBlockBound else 0) ^ 2 ≤ _
      exact le_of_eq (sgp_sq_ite_zero_BAUGP _ sgpBlockBound)
  exact hmain.trans ((Real.sqrt_le_sqrt hsum).trans (sqrt_count_le_sgpGraphBound hN0 hN))

theorem fullGraph_derivative_bounds (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (i : L.slim.finite_centres.toFinset)
    (sgn c zsgn zc : X → ℝ) (hsgn : ∀ j, |sgn j| ≤ 1) (hzsgn : ∀ k, |zsgn k| ≤ 1)
    (hs0 : ∀ k (hk : k ∈ Z.centres), zeroMeets Z (Δ := Δ) (ρ := ρ) i.1 k hk →
      1 ≤ (Z.zero k hk).radius / ρ i.1)
    (huniq : ∀ k₁ (hk₁ : k₁ ∈ Z.centres) k₂ (hk₂ : k₂ ∈ Z.centres),
      zeroMeets Z (Δ := Δ) (ρ := ρ) i.1 k₁ hk₁ → zeroMeets Z (Δ := Δ) (ρ := ρ) i.1 k₂ hk₂ →
      k₁ = k₂) (a : ℝ) :
    ‖fderiv ℝ (fullGraph L Z i sgn c zsgn zc) a‖ ≤ sgpGraphBound ∧
      ‖fderiv ℝ (fderiv ℝ (fullGraph L Z i sgn c zsgn zc)) a‖ ≤ sgpGraphBound ∧
      ‖iteratedFDeriv ℝ 2 (fullGraph L Z i sgn c zsgn zc) a‖ ≤ sgpGraphBound := by
  have h1 := full_graph_iterated_fderiv_le L Z hΔ hΛ hLΛ i sgn c zsgn zc hsgn hzsgn hs0 huniq a
    le_rfl (by norm_num)
  have h2 := full_graph_iterated_fderiv_le L Z hΔ hΛ hLΛ i sgn c zsgn zc hsgn hzsgn hs0 huniq a
    (by norm_num) le_rfl
  rw [norm_iteratedFDeriv_one] at h1
  refine ⟨h1, ?_, h2⟩
  rw [← norm_iteratedFDeriv_two_eq_fderiv]
  exact h2

theorem modelGraph_derivative_bounds (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (i : L.slim.finite_centres.toFinset) (sgn c : X → ℝ) (hsgn : ∀ j, |sgn j| ≤ 1) (a : ℝ) :
    ‖fderiv ℝ (modelGraph L Z i sgn c) a‖ ≤ sgpGraphBound ∧
      ‖fderiv ℝ (fderiv ℝ (modelGraph L Z i sgn c)) a‖ ≤ sgpGraphBound ∧
      ‖iteratedFDeriv ℝ 2 (modelGraph L Z i sgn c) a‖ ≤ sgpGraphBound := by
  classical
  have hΔ0 : 0 < Δ := by linarith
  have hB := one_le_sgpBlockBound
  have hN := slim_list_ncard_le L hΔ0 hΛ hLΛ i.1
  have hN0 : (0 : ℝ) ≤ ((slimList L.slim i.1).ncard : ℝ) := Nat.cast_nonneg _
  let bd : BlockTag L Z → ℝ
    | .inr (.inl j) => if j = i ∨ j.1 ∈ slimList L.slim i.1 then sgpBlockBound else 0
    | _ => 0
  have hgen : ∀ {n : ℕ}, 1 ≤ n → n ≤ 2 →
      ‖iteratedFDeriv ℝ n (modelGraph L Z i sgn c) a‖ ≤ sgpGraphBound := by
    intro n hn1 hn
    have hzero : ‖iteratedFDeriv ℝ n (fun _ : ℝ => (0 : WithLp 2 (ℝ² × ℝ))) a‖ = 0 := by
      rw [iteratedFDeriv_const_of_ne (𝕜 := ℝ) (by omega) (0 : WithLp 2 (ℝ² × ℝ))]
      simp
    have hbd : ∀ t, ‖iteratedFDeriv ℝ n (modelTag L Z i sgn c t) a‖ ≤ bd t := by
      intro t
      rcases t with j | j | j | k | bb
      · exact (hzero).le
      · exact slim_model_block_iterated_fderiv_le L hΔ hΛ hLΛ i sgn c hsgn j a hn1 hn
      · exact (hzero).le
      · exact (hzero).le
      · exact (hzero).le
    have hmain := DifferentialGeometry.Analysis.norm_iteratedFDeriv_orthogonalBlocks_le
      (E := ℝ) (modelTag L Z i sgn c)
      (fun t => (cont_diff_slim_model_tag L Z i sgn c t).of_le (by simp)) hn a bd hbd
    have hsum : ∑ t, bd t ^ 2 ≤
        (((slimList L.slim i.1).ncard : ℝ) + 2) * sgpBlockBound ^ 2 := by
      refine sum_chart_tag_le L Z i (fun t => bd t ^ 2) (by positivity) (fun j => by simp [bd])
        (fun j => ?_) (fun j => by simp [bd]) ?_ (fun bb => by simp [bd]) le_rfl
      · change (if j = i ∨ j.1 ∈ slimList L.slim i.1 then sgpBlockBound else 0) ^ 2 ≤ _
        split_ifs <;> simp
      · simp only [bd]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero]
        positivity
    exact hmain.trans ((Real.sqrt_le_sqrt hsum).trans (sqrt_count_le_sgpGraphBound hN0 hN))
  have h1 := hgen le_rfl (by norm_num : 1 ≤ 2)
  have h2 := hgen (by norm_num : 1 ≤ 2) le_rfl
  rw [norm_iteratedFDeriv_one] at h1
  refine ⟨h1, ?_, h2⟩
  rw [← norm_iteratedFDeriv_two_eq_fderiv]
  exact h2

end ModelBounds

end DifferentialGeometry.Geometry.Collapse

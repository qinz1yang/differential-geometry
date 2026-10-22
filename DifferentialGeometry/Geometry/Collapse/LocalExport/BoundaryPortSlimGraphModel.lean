import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortGlobalBlockMap
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSlimRawRow
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortZeroMeeting
import DifferentialGeometry.Geometry.Fibration.ActualSlimGraphModel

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

attribute [local instance] nezero_finrank_euclideanThree_LC87

section Model

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ vs : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

variable (L : LocalPacketsOnB X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
  (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)

def sgpZeroMeets_BAUGP (i k : X) (hk : k ∈ Z.centres) : Prop :=
  (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile ((Z.zero k hk).radial y)) ∩
    ball i (95 / 100 * (1000000 * Δ) * ρ i)).Nonempty

open Classical in
def sgpSlimModelBlock_BAUGP (i : L.slim.finite_centres.toFinset) (sgn c : X → ℝ)
    (j : L.slim.finite_centres.toFinset) (a : ℝ) : WithLp 2 (ℝ² × ℝ) :=
  if j = i then WithLp.toLp 2 (planeAxis a, 1)
  else if j.1 ∈ sgpSlimList_BAUGP L.slim i.1 then
    sgpBlockEmbed (sgpModelBlock (10 ^ 5 * Δ) (ρ j.1 / ρ i.1) (sgn j.1 * a + c j.1))
  else 0

open Classical in
def sgpZeroModelBlock_BAUGP (i : L.slim.finite_centres.toFinset) (zsgn zc : X → ℝ)
    (k : Z.finite_centres.toFinset) (a : ℝ) : WithLp 2 (ℝ² × ℝ) :=
  if sgpZeroMeets_BAUGP Z (Δ := Δ) i.1 k.1 ((Set.Finite.mem_toFinset _).mp k.2) then
    sgpBlockEmbed (zeroModelBlock ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius /
      ρ i.1) (zsgn k.1 * a + zc k.1))
  else 0

def sgpModelTag_BAUGP (i : L.slim.finite_centres.toFinset) (sgn c : X → ℝ) :
    CGPTag_BAUGP L Z → ℝ → WithLp 2 (ℝ² × ℝ)
  | .inr (.inl j) => sgpSlimModelBlock_BAUGP L i sgn c j
  | _ => fun _ => 0

def sgpModelGraph_BAUGP (i : L.slim.finite_centres.toFinset) (sgn c : X → ℝ) :
    ℝ → BlockSpace (fun _ : CGPTag_BAUGP L Z => ℝ²) :=
  orthogonalBlocks (sgpModelTag_BAUGP L Z i sgn c)

def sgpFullTag_BAUGP (i : L.slim.finite_centres.toFinset) (sgn c zsgn zc : X → ℝ) :
    CGPTag_BAUGP L Z → ℝ → WithLp 2 (ℝ² × ℝ)
  | .inr (.inl j) => sgpSlimModelBlock_BAUGP L i sgn c j
  | .inr (.inr (.inr (.inl k))) => sgpZeroModelBlock_BAUGP L Z i zsgn zc k
  | _ => fun _ => 0

def sgpFullGraph_BAUGP (i : L.slim.finite_centres.toFinset) (sgn c zsgn zc : X → ℝ) :
    ℝ → BlockSpace (fun _ : CGPTag_BAUGP L Z => ℝ²) :=
  orthogonalBlocks (sgpFullTag_BAUGP L Z i sgn c zsgn zc)

theorem sgpModelGraph_apply_BAUGP (i : L.slim.finite_centres.toFinset) (sgn c : X → ℝ) (a : ℝ)
    (t : CGPTag_BAUGP L Z) : sgpModelGraph_BAUGP L Z i sgn c a t = sgpModelTag_BAUGP L Z i sgn c t a := rfl

theorem sgpFullGraph_apply_BAUGP (i : L.slim.finite_centres.toFinset) (sgn c zsgn zc : X → ℝ)
    (a : ℝ) (t : CGPTag_BAUGP L Z) :
    sgpFullGraph_BAUGP L Z i sgn c zsgn zc a t = sgpFullTag_BAUGP L Z i sgn c zsgn zc t a := rfl

theorem sgpModelGraph_own_BAUGP (i : L.slim.finite_centres.toFinset) (sgn c : X → ℝ) (a : ℝ) :
    sgpModelGraph_BAUGP L Z i sgn c a (.inr (.inl i)) = WithLp.toLp 2 (planeAxis a, 1) := by
  rw [sgpModelGraph_apply_BAUGP]
  change sgpSlimModelBlock_BAUGP L i sgn c i a = _
  simp [sgpSlimModelBlock_BAUGP]

theorem sgpFullGraph_own_BAUGP (i : L.slim.finite_centres.toFinset) (sgn c zsgn zc : X → ℝ)
    (a : ℝ) :
    sgpFullGraph_BAUGP L Z i sgn c zsgn zc a (.inr (.inl i)) = WithLp.toLp 2 (planeAxis a, 1) := by
  rw [sgpFullGraph_apply_BAUGP]
  change sgpSlimModelBlock_BAUGP L i sgn c i a = _
  simp [sgpSlimModelBlock_BAUGP]

theorem contDiff_sgpSlimModelBlock_BAUGP (i : L.slim.finite_centres.toFinset) (sgn c : X → ℝ)
    (j : L.slim.finite_centres.toFinset) : ContDiff ℝ ∞ (sgpSlimModelBlock_BAUGP L i sgn c j) := by
  classical
  unfold sgpSlimModelBlock_BAUGP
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

theorem contDiff_sgpZeroModelBlock_BAUGP (i : L.slim.finite_centres.toFinset) (zsgn zc : X → ℝ)
    (k : Z.finite_centres.toFinset) : ContDiff ℝ ∞ (sgpZeroModelBlock_BAUGP L Z i zsgn zc k) := by
  classical
  unfold sgpZeroModelBlock_BAUGP
  split_ifs
  · exact sgpBlockEmbed.toContinuousLinearMap.contDiff.comp
      ((contDiff_zeroModelBlock _).comp ((contDiff_const.mul contDiff_id).add contDiff_const))
  · exact contDiff_const

theorem contDiff_sgpModelTag_BAUGP (i : L.slim.finite_centres.toFinset) (sgn c : X → ℝ)
    (t : CGPTag_BAUGP L Z) : ContDiff ℝ ∞ (sgpModelTag_BAUGP L Z i sgn c t) := by
  rcases t with j | j | j | k | bb
  · exact contDiff_const
  · exact contDiff_sgpSlimModelBlock_BAUGP L i sgn c j
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const

theorem contDiff_sgpFullTag_BAUGP (i : L.slim.finite_centres.toFinset) (sgn c zsgn zc : X → ℝ)
    (t : CGPTag_BAUGP L Z) : ContDiff ℝ ∞ (sgpFullTag_BAUGP L Z i sgn c zsgn zc t) := by
  rcases t with j | j | j | k | bb
  · exact contDiff_const
  · exact contDiff_sgpSlimModelBlock_BAUGP L i sgn c j
  · exact contDiff_const
  · exact contDiff_sgpZeroModelBlock_BAUGP L Z i zsgn zc k
  · exact contDiff_const

theorem contDiff_sgpModelGraph_BAUGP (i : L.slim.finite_centres.toFinset) (sgn c : X → ℝ) :
    ContDiff ℝ ∞ (sgpModelGraph_BAUGP L Z i sgn c) :=
  contDiff_orthogonalBlocks (contDiff_sgpModelTag_BAUGP L Z i sgn c)

theorem contDiff_sgpFullGraph_BAUGP (i : L.slim.finite_centres.toFinset) (sgn c zsgn zc : X → ℝ) :
    ContDiff ℝ ∞ (sgpFullGraph_BAUGP L Z i sgn c zsgn zc) :=
  contDiff_orthogonalBlocks (contDiff_sgpFullTag_BAUGP L Z i sgn c zsgn zc)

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

variable (L : LocalPacketsOnB X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
  (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)

open Classical in
theorem card_slim_listed_le_SGP3_BAUGP (i : L.slim.finite_centres.toFinset) :
    ((Finset.univ.filter fun j : L.slim.finite_centres.toFinset =>
      j = i ∨ j.1 ∈ sgpSlimList_BAUGP L.slim i.1).card : ℝ) ≤
      ((sgpSlimList_BAUGP L.slim i.1).ncard : ℝ) + 1 := by
  set S := Finset.univ.filter fun j : L.slim.finite_centres.toFinset =>
    j = i ∨ j.1 ∈ sgpSlimList_BAUGP L.slim i.1
  have hfin : (sgpSlimList_BAUGP L.slim i.1 ∪ {i.1}).Finite :=
    (L.slim.finite_centres.subset fun j hj => hj.1).union (Set.finite_singleton _)
  have hsub : ((S.map (Function.Embedding.subtype _) : Finset X) : Set X) ⊆
      sgpSlimList_BAUGP L.slim i.1 ∪ {i.1} := by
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
      ((sgpSlimList_BAUGP L.slim i.1 ∪ {i.1}).ncard : ℝ) := by
    rw [← Set.ncard_coe_finset]
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  have h3 : ((sgpSlimList_BAUGP L.slim i.1 ∪ {i.1}).ncard : ℝ) ≤
      ((sgpSlimList_BAUGP L.slim i.1).ncard : ℝ) + 1 := by
    have := Set.ncard_union_le (sgpSlimList_BAUGP L.slim i.1) {i.1}
    rw [Set.ncard_singleton] at this
    exact_mod_cast this
  rw [h1]
  exact h2.trans h3

open Classical in
theorem sum_cgpTag_le_SGP3_BAUGP (i : L.slim.finite_centres.toFinset) (f : CGPTag_BAUGP L Z → ℝ)
    {c Nc : ℝ} (hc : 0 ≤ c) (hcirc : ∀ j, f (.inl j) ≤ 0)
    (hslim : ∀ j : L.slim.finite_centres.toFinset,
      f (.inr (.inl j)) ≤ if j = i ∨ j.1 ∈ sgpSlimList_BAUGP L.slim i.1 then c else 0)
    (hedge : ∀ j, f (.inr (.inr (.inl j))) ≤ 0)
    (hzero : ∑ k : Z.finite_centres.toFinset, f (.inr (.inr (.inr (.inl k)))) ≤ c)
    (hbool : ∀ bb, f (.inr (.inr (.inr (.inr bb)))) ≤ 0)
    (hN : ((sgpSlimList_BAUGP L.slim i.1).ncard : ℝ) ≤ Nc) :
    ∑ t, f t ≤ (Nc + 2) * c := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∑ j, f (.inl j) ≤ 0 := Finset.sum_nonpos fun j _ => hcirc j
  have h3 : ∑ j, f (.inr (.inr (.inl j))) ≤ 0 := Finset.sum_nonpos fun j _ => hedge j
  have h5 : ∑ bb, f (.inr (.inr (.inr (.inr bb)))) ≤ 0 := Finset.sum_nonpos fun bb _ => hbool bb
  have h2 : ∑ j : L.slim.finite_centres.toFinset, f (.inr (.inl j)) ≤ (Nc + 1) * c := by
    calc ∑ j : L.slim.finite_centres.toFinset, f (.inr (.inl j))
        ≤ ∑ j : L.slim.finite_centres.toFinset,
            (if j = i ∨ j.1 ∈ sgpSlimList_BAUGP L.slim i.1 then c else 0) :=
          Finset.sum_le_sum fun j _ => hslim j
      _ = ((Finset.univ.filter fun j : L.slim.finite_centres.toFinset =>
            j = i ∨ j.1 ∈ sgpSlimList_BAUGP L.slim i.1).card : ℝ) * c := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Nc + 1) * c := by
          exact mul_le_mul_of_nonneg_right
            ((card_slim_listed_le_SGP3_BAUGP L i).trans (add_le_add hN le_rfl)) hc
  calc
    _ ≤ 0 + ((Nc + 1) * c + (0 + (c + 0))) :=
      add_le_add h1 (add_le_add h2 (add_le_add h3 (add_le_add hzero h5)))
    _ = (Nc + 2) * c := by ring

omit [CompleteSpace X] [SigmaCompactSpace X] in
open Classical in
theorem sum_zeroTag_le_SGP3_BAUGP (i : X) (f : Z.finite_centres.toFinset → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ k : Z.finite_centres.toFinset,
      f k ≤ if sgpZeroMeets_BAUGP Z (Δ := Δ) (ρ := ρ) i k.1 ((Set.Finite.mem_toFinset _).mp k.2) then c
        else 0)
    (huniq : ∀ k₁ k₂ : Z.finite_centres.toFinset,
      sgpZeroMeets_BAUGP Z (Δ := Δ) (ρ := ρ) i k₁.1 ((Set.Finite.mem_toFinset _).mp k₁.2) →
      sgpZeroMeets_BAUGP Z (Δ := Δ) (ρ := ρ) i k₂.1 ((Set.Finite.mem_toFinset _).mp k₂.2) →
      k₁ = k₂) :
    ∑ k, f k ≤ c := by
  by_cases hex : ∃ k₀ : Z.finite_centres.toFinset,
      sgpZeroMeets_BAUGP Z (Δ := Δ) (ρ := ρ) i k₀.1 ((Set.Finite.mem_toFinset _).mp k₀.2)
  · obtain ⟨k₀, hk₀⟩ := hex
    calc ∑ k, f k ≤ ∑ k : Z.finite_centres.toFinset, (if sgpZeroMeets_BAUGP Z (Δ := Δ) (ρ := ρ) i k.1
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

variable (L : LocalPacketsOnB X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
  (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)

theorem sgpSlimModelBlock_iteratedFDeriv_le_BAUGP (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (i : L.slim.finite_centres.toFinset) (sgn c : X → ℝ)
    (hsgn : ∀ j, |sgn j| ≤ 1) (j : L.slim.finite_centres.toFinset) (a : ℝ) {n : ℕ}
    (hn1 : 1 ≤ n) (hn : n ≤ 2) :
    ‖iteratedFDeriv ℝ n (sgpSlimModelBlock_BAUGP L i sgn c j) a‖ ≤
      (open Classical in if j = i ∨ j.1 ∈ sgpSlimList_BAUGP L.slim i.1 then sgpBlockBound else 0) := by
  classical
  have hB := one_le_sgpBlockBound
  by_cases hji : j = i
  · have hf : sgpSlimModelBlock_BAUGP L i sgn c j = fun a => WithLp.toLp 2 (planeAxis a, (1 : ℝ)) :=
      funext fun a => by simp only [sgpSlimModelBlock_BAUGP, ite_eq_left hji]
    rw [hf, ite_eq_left (Or.inl hji)]
    exact (own_block_derivative_bounds_SGP3 a hn1 hn).trans hB
  by_cases hjl : j.1 ∈ sgpSlimList_BAUGP L.slim i.1
  · have hf : sgpSlimModelBlock_BAUGP L i sgn c j = fun a => sgpBlockEmbed
        (sgpModelBlock (10 ^ 5 * Δ) (ρ j.1 / ρ i.1) (sgn j.1 * a + c j.1)) :=
      funext fun a => by simp only [sgpSlimModelBlock_BAUGP, ite_eq_right hji, ite_eq_left hjl]
    rw [hf, ite_eq_left (Or.inr hjl)]
    have hs := (sgpSlimList_bounds_BAUGP L (lt_of_lt_of_le zero_lt_one hΔ) hΛ hLΛ hjl).2.1
    have hℓ : (1 : ℝ) ≤ 10 ^ 5 * Δ := by nlinarith only [hΔ]
    have hP := le_max_left sgpProfileBound zeroProfileBound
    refine (affine_block_derivative_bounds_SGP3 ((contDiff_sgpModelBlock _ _).of_le (by simp))
      (by linarith only [sgpProfileBound_spec.1])
      (fun y => (sgpModelBlock_derivative_bounds hℓ hs.le y).1)
      (fun y => (sgpModelBlock_derivative_bounds hℓ hs.le y).2) (hsgn j.1) a hn1 hn).trans ?_
    unfold sgpBlockBound
    linarith only [hP]
  · have hf : sgpSlimModelBlock_BAUGP L i sgn c j = fun _ => 0 :=
      funext fun a => by simp only [sgpSlimModelBlock_BAUGP, ite_eq_right hji, ite_eq_right hjl]
    rw [hf, zero_block_iteratedFDeriv_SGP3 a hn1, ite_eq_right (not_or.mpr ⟨hji, hjl⟩)]

theorem sgpZeroModelBlock_iteratedFDeriv_le_BAUGP (i : L.slim.finite_centres.toFinset)
    (zsgn zc : X → ℝ) (hzsgn : ∀ k, |zsgn k| ≤ 1) (k : Z.finite_centres.toFinset)
    (hs0 : sgpZeroMeets_BAUGP Z (Δ := Δ) (ρ := ρ) i.1 k.1 ((Set.Finite.mem_toFinset _).mp k.2) →
      1 ≤ (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / ρ i.1)
    (a : ℝ) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 2) :
    ‖iteratedFDeriv ℝ n (sgpZeroModelBlock_BAUGP L Z i zsgn zc k) a‖ ≤
      (open Classical in if sgpZeroMeets_BAUGP Z (Δ := Δ) (ρ := ρ) i.1 k.1
        ((Set.Finite.mem_toFinset _).mp k.2) then sgpBlockBound else 0) := by
  classical
  by_cases hm : sgpZeroMeets_BAUGP Z (Δ := Δ) (ρ := ρ) i.1 k.1 ((Set.Finite.mem_toFinset _).mp k.2)
  · have hf : sgpZeroModelBlock_BAUGP L Z i zsgn zc k = fun a => sgpBlockEmbed (zeroModelBlock
        ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / ρ i.1)
        (zsgn k.1 * a + zc k.1)) :=
      funext fun a => by simp only [sgpZeroModelBlock_BAUGP, ite_eq_left hm]
    rw [hf, ite_eq_left hm]
    have hs := hs0 hm
    have hP := le_max_right sgpProfileBound zeroProfileBound
    refine (affine_block_derivative_bounds_SGP3 ((contDiff_zeroModelBlock _).of_le (by simp))
      (by linarith only [zeroProfileBound_spec.1])
      (fun y => (zeroModelBlock_derivative_bounds hs y).1)
      (fun y => (zeroModelBlock_derivative_bounds hs y).2) (hzsgn k.1) a hn1 hn).trans ?_
    unfold sgpBlockBound
    linarith only [hP]
  · have hf : sgpZeroModelBlock_BAUGP L Z i zsgn zc k = fun _ => 0 :=
      funext fun a => by simp only [sgpZeroModelBlock_BAUGP, ite_eq_right hm]
    rw [hf, zero_block_iteratedFDeriv_SGP3 a hn1, ite_eq_right hm]

private theorem sgp_sq_ite_zero_BAUGP (p : Prop) [Decidable p] (B : ℝ) :
    (if p then B else 0) ^ 2 = if p then B ^ 2 else 0 := by
  by_cases hp : p
  · simp only [ite_eq_left hp]
  · simp only [ite_eq_right hp, zero_pow (by decide : (2 : ℕ) ≠ 0)]

theorem sgpFullGraph_iteratedFDeriv_le_BAUGP (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (i : L.slim.finite_centres.toFinset)
    (sgn c zsgn zc : X → ℝ) (hsgn : ∀ j, |sgn j| ≤ 1) (hzsgn : ∀ k, |zsgn k| ≤ 1)
    (hs0 : ∀ k (hk : k ∈ Z.centres), sgpZeroMeets_BAUGP Z (Δ := Δ) (ρ := ρ) i.1 k hk →
      1 ≤ (Z.zero k hk).radius / ρ i.1)
    (huniq : ∀ k₁ (hk₁ : k₁ ∈ Z.centres) k₂ (hk₂ : k₂ ∈ Z.centres),
      sgpZeroMeets_BAUGP Z (Δ := Δ) (ρ := ρ) i.1 k₁ hk₁ → sgpZeroMeets_BAUGP Z (Δ := Δ) (ρ := ρ) i.1 k₂ hk₂ →
      k₁ = k₂) (a : ℝ) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 2) :
    ‖iteratedFDeriv ℝ n (sgpFullGraph_BAUGP L Z i sgn c zsgn zc) a‖ ≤ sgpGraphBound := by
  classical
  have hΔ0 : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ
  let bd : CGPTag_BAUGP L Z → ℝ :=
    Sum.elim (fun _ => 0) (Sum.elim
      (fun j => if j = i ∨ j.1 ∈ sgpSlimList_BAUGP L.slim i.1 then sgpBlockBound else 0)
      (Sum.elim (fun _ => 0) (Sum.elim
        (fun k => if sgpZeroMeets_BAUGP Z (Δ := Δ) (ρ := ρ) i.1 k.1
          ((Set.Finite.mem_toFinset _).mp k.2) then sgpBlockBound else 0)
        (fun _ => 0))))
  have hbd : ∀ t, ‖iteratedFDeriv ℝ n (sgpFullTag_BAUGP L Z i sgn c zsgn zc t) a‖ ≤ bd t := by
    intro t
    rcases t with j | j | j | k | bb
    · exact (zero_block_iteratedFDeriv_SGP3 a hn1).le
    · exact sgpSlimModelBlock_iteratedFDeriv_le_BAUGP L hΔ hΛ hLΛ i sgn c hsgn j a hn1 hn
    · exact (zero_block_iteratedFDeriv_SGP3 a hn1).le
    · exact sgpZeroModelBlock_iteratedFDeriv_le_BAUGP L Z i zsgn zc hzsgn k (hs0 _ _) a hn1 hn
    · exact (zero_block_iteratedFDeriv_SGP3 a hn1).le
  have hmain := norm_iteratedFDeriv_orthogonalBlocks_le_SGP3 (sgpFullTag_BAUGP L Z i sgn c zsgn zc)
    (fun t => (contDiff_sgpFullTag_BAUGP L Z i sgn c zsgn zc t).of_le (by simp)) hn a bd hbd
  have hN := sgpSlimList_ncard_le_ZERO_BAUGP L hΔ0 hΛ hLΛ i.1
  have hN0 : (0 : ℝ) ≤ ((sgpSlimList_BAUGP L.slim i.1).ncard : ℝ) := Nat.cast_nonneg _
  have hsum : ∑ t, bd t ^ 2 ≤ (((sgpSlimList_BAUGP L.slim i.1).ncard : ℝ) + 2) * sgpBlockBound ^ 2 := by
    have hzero_sq : (0 : ℝ) ^ 2 ≤ 0 := le_of_eq (zero_pow (by decide : (2 : ℕ) ≠ 0))
    refine sum_cgpTag_le_SGP3_BAUGP L Z i (fun t => bd t ^ 2) (sq_nonneg sgpBlockBound)
      (fun _ => hzero_sq) (fun j => ?_) (fun _ => hzero_sq) ?_ (fun _ => hzero_sq) le_rfl
    · change (if j = i ∨ j.1 ∈ sgpSlimList_BAUGP L.slim i.1 then sgpBlockBound else 0) ^ 2 ≤ _
      exact le_of_eq (sgp_sq_ite_zero_BAUGP _ sgpBlockBound)
    · refine sum_zeroTag_le_SGP3_BAUGP Z i.1 _ (sq_nonneg sgpBlockBound) (fun k => ?_)
        (fun k₁ k₂ h₁ h₂ => Subtype.ext (huniq _ _ _ _ h₁ h₂))
      change (if sgpZeroMeets_BAUGP Z (Δ := Δ) (ρ := ρ) i.1 k.1 ((Set.Finite.mem_toFinset _).mp k.2)
        then sgpBlockBound else 0) ^ 2 ≤ _
      exact le_of_eq (sgp_sq_ite_zero_BAUGP _ sgpBlockBound)
  exact hmain.trans ((Real.sqrt_le_sqrt hsum).trans (sqrt_count_le_sgpGraphBound hN0 hN))

theorem sgp04_full_model_bounds_BAUGP (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (i : L.slim.finite_centres.toFinset)
    (sgn c zsgn zc : X → ℝ) (hsgn : ∀ j, |sgn j| ≤ 1) (hzsgn : ∀ k, |zsgn k| ≤ 1)
    (hs0 : ∀ k (hk : k ∈ Z.centres), sgpZeroMeets_BAUGP Z (Δ := Δ) (ρ := ρ) i.1 k hk →
      1 ≤ (Z.zero k hk).radius / ρ i.1)
    (huniq : ∀ k₁ (hk₁ : k₁ ∈ Z.centres) k₂ (hk₂ : k₂ ∈ Z.centres),
      sgpZeroMeets_BAUGP Z (Δ := Δ) (ρ := ρ) i.1 k₁ hk₁ → sgpZeroMeets_BAUGP Z (Δ := Δ) (ρ := ρ) i.1 k₂ hk₂ →
      k₁ = k₂) (a : ℝ) :
    ‖fderiv ℝ (sgpFullGraph_BAUGP L Z i sgn c zsgn zc) a‖ ≤ sgpGraphBound ∧
      ‖fderiv ℝ (fderiv ℝ (sgpFullGraph_BAUGP L Z i sgn c zsgn zc)) a‖ ≤ sgpGraphBound ∧
      ‖iteratedFDeriv ℝ 2 (sgpFullGraph_BAUGP L Z i sgn c zsgn zc) a‖ ≤ sgpGraphBound := by
  have h1 := sgpFullGraph_iteratedFDeriv_le_BAUGP L Z hΔ hΛ hLΛ i sgn c zsgn zc hsgn hzsgn hs0 huniq a
    le_rfl (by norm_num)
  have h2 := sgpFullGraph_iteratedFDeriv_le_BAUGP L Z hΔ hΛ hLΛ i sgn c zsgn zc hsgn hzsgn hs0 huniq a
    (by norm_num) le_rfl
  rw [norm_iteratedFDeriv_one] at h1
  refine ⟨h1, ?_, h2⟩
  rw [← norm_iteratedFDeriv_two_eq_SGP3]
  exact h2

theorem sgp04_model_bounds_BAUGP (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (i : L.slim.finite_centres.toFinset) (sgn c : X → ℝ) (hsgn : ∀ j, |sgn j| ≤ 1) (a : ℝ) :
    ‖fderiv ℝ (sgpModelGraph_BAUGP L Z i sgn c) a‖ ≤ sgpGraphBound ∧
      ‖fderiv ℝ (fderiv ℝ (sgpModelGraph_BAUGP L Z i sgn c)) a‖ ≤ sgpGraphBound ∧
      ‖iteratedFDeriv ℝ 2 (sgpModelGraph_BAUGP L Z i sgn c) a‖ ≤ sgpGraphBound := by
  classical
  have hΔ0 : 0 < Δ := by linarith
  have hB := one_le_sgpBlockBound
  have hN := sgpSlimList_ncard_le_ZERO_BAUGP L hΔ0 hΛ hLΛ i.1
  have hN0 : (0 : ℝ) ≤ ((sgpSlimList_BAUGP L.slim i.1).ncard : ℝ) := Nat.cast_nonneg _
  let bd : CGPTag_BAUGP L Z → ℝ
    | .inr (.inl j) => if j = i ∨ j.1 ∈ sgpSlimList_BAUGP L.slim i.1 then sgpBlockBound else 0
    | _ => 0
  have hgen : ∀ {n : ℕ}, 1 ≤ n → n ≤ 2 →
      ‖iteratedFDeriv ℝ n (sgpModelGraph_BAUGP L Z i sgn c) a‖ ≤ sgpGraphBound := by
    intro n hn1 hn
    have hbd : ∀ t, ‖iteratedFDeriv ℝ n (sgpModelTag_BAUGP L Z i sgn c t) a‖ ≤ bd t := by
      intro t
      rcases t with j | j | j | k | bb
      · exact (zero_block_iteratedFDeriv_SGP3 a hn1).le
      · exact sgpSlimModelBlock_iteratedFDeriv_le_BAUGP L hΔ hΛ hLΛ i sgn c hsgn j a hn1 hn
      · exact (zero_block_iteratedFDeriv_SGP3 a hn1).le
      · exact (zero_block_iteratedFDeriv_SGP3 a hn1).le
      · exact (zero_block_iteratedFDeriv_SGP3 a hn1).le
    have hmain := norm_iteratedFDeriv_orthogonalBlocks_le_SGP3 (sgpModelTag_BAUGP L Z i sgn c)
      (fun t => (contDiff_sgpModelTag_BAUGP L Z i sgn c t).of_le (by simp)) hn a bd hbd
    have hsum : ∑ t, bd t ^ 2 ≤
        (((sgpSlimList_BAUGP L.slim i.1).ncard : ℝ) + 2) * sgpBlockBound ^ 2 := by
      refine sum_cgpTag_le_SGP3_BAUGP L Z i (fun t => bd t ^ 2) (by positivity) (fun j => by simp [bd])
        (fun j => ?_) (fun j => by simp [bd]) ?_ (fun bb => by simp [bd]) le_rfl
      · change (if j = i ∨ j.1 ∈ sgpSlimList_BAUGP L.slim i.1 then sgpBlockBound else 0) ^ 2 ≤ _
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
  rw [← norm_iteratedFDeriv_two_eq_SGP3]
  exact h2

end ModelBounds

end DifferentialGeometry.Geometry.Collapse

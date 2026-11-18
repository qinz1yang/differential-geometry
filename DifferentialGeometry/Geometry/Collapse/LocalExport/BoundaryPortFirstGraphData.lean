module

public import DifferentialGeometry.Analysis.InnerProductSpace.Coisometry
public import DifferentialGeometry.Analysis.InnerProductSpace.EuclideanOne
public import DifferentialGeometry.Analysis.InnerProductSpace.EuclideanProduct
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortActiveSupport
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortBlockBudgets
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortRawAlignment
public import DifferentialGeometry.Geometry.Fibration.FirstGraphData

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Calculus DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Card

end Card

section Listed

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}
  {Lmax τ γ vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

def isListedBlockTag (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) (i : X) : BlockTag L Z →
        Prop
  | .inl j => j.1 = i ∨ (tsupport (L.circle.cutoff j.1) ∩ ball i (10 * ρ i)).Nonempty
  | .inr (.inl j) => (tsupport (L.slim.cutoff j.1) ∩ ball i (10 * ρ i)).Nonempty
  | .inr (.inr (.inl _)) => False
  | .inr (.inr (.inr (.inl k))) =>
      (tsupport (blockCutoff L Z (.inr (.inr (.inr (.inl k))))) ∩ ball i (10 * ρ i)).Nonempty
  | .inr (.inr (.inr (.inr _))) => False

open Classical in
def listedBlockTags (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) (i : X) : Finset
        (BlockTag L Z) :=
  Finset.univ.filter (isListedBlockTag L Z i)

open Classical in
def listedEdgeTags (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (i : X) : Finset L.edgeB.finite_centres.toFinset :=
  Finset.univ.filter fun j => (tsupport (L.edgeB.cutoff j.1) ∩ ball i (10 * ρ i)).Nonempty

theorem mem_listedBlockTags
    {L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂}
    {Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂} {i : X} {t : BlockTag L
        Z} :
    t ∈ listedBlockTags L Z i ↔ isListedBlockTag L Z i t := by
  classical
  simp [listedBlockTags]

theorem mem_listedEdgeTags
    {L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂} {i : X}
    {j : L.edgeB.finite_centres.toFinset} :
    j ∈ listedEdgeTags L i ↔ (tsupport (L.edgeB.cutoff j.1) ∩ ball i (10 * ρ
        i)).Nonempty := by
  classical
  simp [listedEdgeTags]

open Classical in
theorem card_listedBlockTags_add_card_listedEdgeTags_le
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) (i : X)
    (hcount : ({j | j ∈ L.circle.centres ∧
          (tsupport (L.circle.cutoff j) ∩ ball i (10 * ρ i)).Nonempty}.ncard : ℝ) +
        {j | j ∈ L.slim.centres ∧
          (tsupport (L.slim.cutoff j) ∩ ball i (10 * ρ i)).Nonempty}.ncard +
        {j | j ∈ L.edgeB.centres ∧
          (tsupport (L.edgeB.cutoff j) ∩ ball i (10 * ρ i)).Nonempty}.ncard +
        (zeroMeetingListOn Z i 10).ncard ≤ activeSupportBound) :
    ((listedBlockTags L Z i).card : ℝ) + (listedEdgeTags L i).card ≤ activeSupportBound + 1 ∧
      ((listedEdgeTags L i).card : ℝ) ≤ activeSupportBound := by
  set Sown : Finset L.circle.finite_centres.toFinset := Finset.univ.filter (fun j => j.1 = i)
    with hSown
  set Sc : Finset L.circle.finite_centres.toFinset := Finset.univ.filter
    (fun j => (tsupport (L.circle.cutoff j.1) ∩ ball i (10 * ρ i)).Nonempty) with hSc
  set Ss : Finset L.slim.finite_centres.toFinset := Finset.univ.filter
    (fun j => (tsupport (L.slim.cutoff j.1) ∩ ball i (10 * ρ i)).Nonempty) with hSs
  set Sz : Finset Z.finite_centres.toFinset := Finset.univ.filter
    (fun k => (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
      ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial y)) ∩
        ball i (10 * ρ i)).Nonempty) with hSz
  have hown : Sown.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
    Subtype.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have hcSc : (Sc.card : ℝ) = {j | j ∈ L.circle.centres ∧
      (tsupport (L.circle.cutoff j) ∩ ball i (10 * ρ i)).Nonempty}.ncard := by
    rw [hSc, Set.Finite.card_filter_toFinset_eq_ncard_pred L.circle.finite_centres
      (fun j => (tsupport (L.circle.cutoff j) ∩ ball i (10 * ρ i)).Nonempty)]
  have hcSs : (Ss.card : ℝ) = {j | j ∈ L.slim.centres ∧
      (tsupport (L.slim.cutoff j) ∩ ball i (10 * ρ i)).Nonempty}.ncard := by
    rw [hSs, Set.Finite.card_filter_toFinset_eq_ncard_pred L.slim.finite_centres
      (fun j => (tsupport (L.slim.cutoff j) ∩ ball i (10 * ρ i)).Nonempty)]
  have hcSe : ((listedEdgeTags L i).card : ℝ) = {j | j ∈ L.edgeB.centres ∧
      (tsupport (L.edgeB.cutoff j) ∩ ball i (10 * ρ i)).Nonempty}.ncard := by
    rw [listedEdgeTags, Set.Finite.card_filter_toFinset_eq_ncard_pred L.edgeB.finite_centres
      (fun j => (tsupport (L.edgeB.cutoff j) ∩ ball i (10 * ρ i)).Nonempty)]
  have hcSz : (Sz.card : ℝ) = (zeroMeetingListOn Z i 10).ncard := by
    rw [hSz, Set.Finite.card_filter_toFinset_eq_ncard Z.finite_centres
      (fun k hk => (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
        ((Z.zero k hk).radial y)) ∩ ball i (10 * ρ i)).Nonempty)]
    rfl
  have hsub : listedBlockTags L Z i ⊆
      ((Sown.image (fun j => (.inl j : BlockTag L Z)) ∪ Sc.image (fun j => (.inl j :
          BlockTag L Z))) ∪
        Ss.image (fun j => (.inr (.inl j) : BlockTag L Z))) ∪
        Sz.image (fun k => (.inr (.inr (.inr (.inl k))) : BlockTag L Z)) := by
    intro t ht
    rw [mem_listedBlockTags] at ht
    simp only [Finset.mem_union, Finset.mem_image]
    rcases t with j | j | j | k | q
    · rcases ht with h | h
      · exact Or.inl (Or.inl (Or.inl ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩))
    · exact Or.inl (Or.inr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩)
    · exact ht.elim
    · exact Or.inr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩
    · exact ht.elim
  have hcard := Finset.card_le_card hsub
  have h1 := Finset.card_union_le
    ((Sown.image (fun j => (.inl j : BlockTag L Z)) ∪ Sc.image (fun j => (.inl j : BlockTag
        L Z))) ∪
      Ss.image (fun j => (.inr (.inl j) : BlockTag L Z)))
    (Sz.image (fun k => (.inr (.inr (.inr (.inl k))) : BlockTag L Z)))
  have h2 := Finset.card_union_le
    (Sown.image (fun j => (.inl j : BlockTag L Z)) ∪ Sc.image (fun j => (.inl j : BlockTag
        L Z)))
    (Ss.image (fun j => (.inr (.inl j) : BlockTag L Z)))
  have h3 := Finset.card_union_le (Sown.image (fun j => (.inl j : BlockTag L Z)))
    (Sc.image (fun j => (.inl j : BlockTag L Z)))
  have i1 := Finset.card_image_le (s := Sown) (f := fun j => (.inl j : BlockTag L Z))
  have i2 := Finset.card_image_le (s := Sc) (f := fun j => (.inl j : BlockTag L Z))
  have i3 := Finset.card_image_le (s := Ss) (f := fun j => (.inr (.inl j) : BlockTag L Z))
  have i4 := Finset.card_image_le (s := Sz)
    (f := fun k => (.inr (.inr (.inr (.inl k))) : BlockTag L Z))
  have htot : (listedBlockTags L Z i).card ≤ 1 + Sc.card + Ss.card + Sz.card := by omega
  have htotR : ((listedBlockTags L Z i).card : ℝ) ≤ 1 + Sc.card + Ss.card + Sz.card := by
    exact_mod_cast htot
  have h0 : (0 : ℝ) ≤ (zeroMeetingListOn Z i 10).ncard := Nat.cast_nonneg _
  have h0c : (0 : ℝ) ≤ {j | j ∈ L.circle.centres ∧
      (tsupport (L.circle.cutoff j) ∩ ball i (10 * ρ i)).Nonempty}.ncard := Nat.cast_nonneg _
  have h0s : (0 : ℝ) ≤ {j | j ∈ L.slim.centres ∧
      (tsupport (L.slim.cutoff j) ∩ ball i (10 * ρ i)).Nonempty}.ncard := Nat.cast_nonneg _
  constructor
  · rw [hcSc, hcSs, hcSz] at htotR
    rw [hcSe]
    linarith only [hcount, htotR]
  · rw [hcSe]
    linarith only [hcount, h0, h0c, h0s]

end Listed

section Rows

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
  {vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

local instance instMetricN_TCP05D_KA7_BAUGP
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedN_TCP05D_KA7_BAUGP
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricC_TCP05D_KA7_BAUGP
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

def circleBlockLinear (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ
    δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
    [∀ a, MetricSpace (C a)] {o : ∀ a, C a}
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)
    (Acf : X → ℝ² →L[ℝ] ℝ²) : BlockTag L Z → ℝ² →L[ℝ] ℝ²
  | .inl j => Acf j.1
  | .inr _ => 0

def circleBlockOffset
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (i : X) : BlockTag P P.zero → ℝ²
  | .inl j => (ρ j.1 / ρ i) • circleRawCoord P j.1 i
  | .inr _ => 0

def scalarBlockLinear (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ
    δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
    [∀ a, MetricSpace (C a)] {o : ∀ a, C a}
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)
    (i : X) (Asf Aef Azf : X → ℝ² →L[ℝ] ℝ¹) : BlockTag L Z → ℝ² →L[ℝ] ℝ
  | .inl _ => 0
  | .inr (.inl j) => (EuclideanSpace.proj (0 : Fin 1)).comp (Asf j.1)
  | .inr (.inr (.inl j)) => (ρ j.1 / ρ i)⁻¹ • (EuclideanSpace.proj (0 : Fin 1)).comp (Aef j.1)
  | .inr (.inr (.inr (.inl k))) => (EuclideanSpace.proj (0 : Fin 1)).comp (Azf k.1)
  | .inr (.inr (.inr (.inr _))) => 0

def scalarBlockOffset (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ
    δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
    [∀ a, MetricSpace (C a)] {o : ∀ a, C a}
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)
    (i : X) : BlockTag L Z → ℝ
  | .inl _ => 0
  | .inr (.inl j) => ρ j.1 / ρ i * slimRawCoord L j.1 i
  | .inr (.inr (.inl j)) => edgeRawCoord L j.1 i
  | .inr (.inr (.inr (.inl k))) =>
      (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / ρ i *
        (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial i
  | .inr (.inr (.inr (.inr _))) => 0

end Rows

section Height

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
  {vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

theorem exists_edgeHeight_approximation
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (hΔ : 1 ≤ Δ) {i : X} (hi : i ∈ P.circle.centres) {θ : ℝ} (hθ : 0 ≤ θ)
    (hball : ∀ j ∈ P.edgeB.centres, (tsupport (P.edgeB.cutoff j) ∩ ball i (10 * ρ
        i)).Nonempty →
      ball i (10 * ρ i) ⊆ ball j (100 * Δ * ρ j))
    (hH : ((∀ j ∈ P.edgeB.centres, ¬ (tsupport (P.edgeB.cutoff j) ∩ ball i (10 * ρ
        i)).Nonempty) →
          ∀ j, ∀ x ∈ ball i (10 * ρ i), P.edgeB.cutoff j x = 0) ∧
        ((∃ j ∈ P.edgeB.centres, (tsupport (P.edgeB.cutoff j) ∩ ball i (10 * ρ i)).Nonempty) →
          (∀ x ∈ ball i (10 * ρ i), P.edgeB.smoothing x / ρ x < 3 * Δ / 20 ∧
            ∀ j ∈ P.edgeB.centres, x ∈ ball j (100 * Δ * ρ j) →
              P.edgeB.cutoff j x = edgeCoordinateProfile (P.edgeB.coord j x / Δ)) ∨
          ∃ B : ℝ² →L[ℝ] ℝ¹, B.comp (ContinuousLinearMap.adjoint B) = ContinuousLinearMap.id ℝ _ ∧
            ∀ x ∈ ball i (10 * ρ i),
              Δ / 10 ≤ P.edgeB.smoothing x / ρ x ∧ P.edgeB.smoothing x / ρ x ≤ 181 * Δ / 20 ∧
              ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun y => P.edgeB.smoothing y / ρ y) x ∧
              ‖EuclideanSpace.single 0 (P.edgeB.smoothing x / ρ x - P.edgeB.smoothing i / ρ i) -
                  B (circleCoord P i hi x -
                    circleCoord P i hi i)‖ ≤ θ / 2 ∧
              ∀ w : TangentSpace 𝓘(ℝ, E3) x,
                ‖EuclideanSpace.single 0
                      (mvfderiv 𝓘(ℝ, E3) (fun y => P.edgeB.smoothing y / ρ y) x w) -
                    B (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w)‖ ≤
                  θ / 20 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) ∧
                |mvfderiv 𝓘(ℝ, E3) (fun y => P.edgeB.smoothing y / ρ y) x w| ≤
                  2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w))) :
    ∃ τf : X → ℝ, ∃ Bτ : ℝ² →L[ℝ] ℝ, ∃ cτ : ℝ, ‖Bτ‖ ≤ 1 ∧
      (∀ y ∈ ball i (10 * ρ i), ∀ k ∈ listedEdgeTags P i,
        P.edgeB.cutoff k.1 y =
          edgeCoordinateProfile (P.edgeB.coord k.1 y / Δ) * edgeHeightProfile (τf y / Δ)) ∧
      (∀ y ∈ ball i (10 * ρ i), τf y = edgeHeight P y ∨
        (τf y = 0 ∧ edgeMarker P y = 0)) ∧
      ∀ x ∈ ball i (10 * ρ i), ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ τf x ∧
        |τf x - (Bτ (circleCoord P i hi x) + cτ)| ≤ θ / 2 ∧
        ∀ w : TangentSpace 𝓘(ℝ, E3) x, |mvfderiv 𝓘(ℝ, E3) τf x w -
          Bτ (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w)| ≤
          θ / 20 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := by
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hg0 : edgeHeightProfile 0 = 1 := descendingIntervalProfile_one (by norm_num) (by norm_num)
  have hconst : ∀ x ∈ ball i (10 * ρ i), ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun _ : X => (0 : ℝ)) x ∧
      |(fun _ : X => (0 : ℝ)) x - ((0 : ℝ² →L[ℝ] ℝ) (circleCoord P i hi x) +
        0)| ≤ θ / 2 ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x, |mvfderiv 𝓘(ℝ, E3) (fun _ : X => (0 : ℝ)) x w -
        (0 : ℝ² →L[ℝ] ℝ) (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w)| ≤
        θ / 20 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := by
    intro x _
    refine ⟨contMDiffAt_const, ?_, fun w => ?_⟩
    · simp only [zero_apply, add_zero, sub_zero, abs_zero]
      linarith only [hθ]
    · rw [mvfderiv_const]
      simp only [zero_apply, sub_zero, abs_zero]
      positivity
  by_cases hex : ∃ j ∈ P.edgeB.centres, (tsupport (P.edgeB.cutoff j) ∩ ball i (10 * ρ
      i)).Nonempty
  · rcases hH.2 hex with hlow | ⟨B, hB, hhigh⟩
    · refine ⟨fun _ => 0, 0, 0, by rw [norm_zero]; exact zero_le_one, ?_, ?_, hconst⟩
      · intro y hy k hk
        have hkl := (mem_listedEdgeTags (i := i)).mp hk
        have hkc := (Set.Finite.mem_toFinset _).mp k.2
        rw [(hlow y hy).2 k.1 hkc (hball k.1 hkc hkl hy), zero_div, hg0, mul_one]
      · intro y hy
        right
        refine ⟨rfl, ?_⟩
        rw [edgeMarker, cgpEdgeH_eq_zero_of_le, zero_mul]
        have h1 := (hlow y hy).1
        rw [edgeHeight, div_le_iff₀ hΔ0]
        linarith only [h1, hΔ0]
    · refine ⟨fun y => P.edgeB.smoothing y / ρ y, (EuclideanSpace.proj (0 : Fin 1)).comp B,
        P.edgeB.smoothing i / ρ i -
          (EuclideanSpace.proj (0 : Fin 1)).comp B (circleCoord P i hi i),
        EuclideanSpace.norm_proj_zero_comp_le B
          (_root_.ContinuousLinearMap.norm_le_one_of_comp_adjoint B hB),
        ?_, fun y _ => Or.inl rfl, fun x hx => ?_⟩
      · intro y hy k hk
        have hkl := (mem_listedEdgeTags (i := i)).mp hk
        have hkc := (Set.Finite.mem_toFinset _).mp k.2
        exact P.edgeB.cutoff_eq_formula hkc (hball k.1 hkc hkl hy)
      · obtain ⟨-, -, hsm, hval, hder⟩ := hhigh x hx
        refine ⟨hsm, ?_, fun w => ?_⟩
        · have h := hval
          rw [DifferentialGeometry.Analysis.norm_single_sub, map_sub] at h
          have he : P.edgeB.smoothing x / ρ x -
              ((EuclideanSpace.proj (0 : Fin 1)).comp B
                  (circleCoord P i hi x) +
                (P.edgeB.smoothing i / ρ i - (EuclideanSpace.proj (0 : Fin 1)).comp B
                  (circleCoord P i hi i))) =
              P.edgeB.smoothing x / ρ x - P.edgeB.smoothing i / ρ i -
                (B (circleCoord P i hi x) -
                  B (circleCoord P i hi i)) 0 := by
            have hp : ∀ v : ℝ¹, (EuclideanSpace.proj (0 : Fin 1) : ℝ¹ →L[ℝ] ℝ) v = v 0 :=
              fun v => rfl
            simp only [ContinuousLinearMap.comp_apply, hp, PiLp.sub_apply]
            ring
          rw [he]
          exact h
        · have h := (hder w).1
          rw [DifferentialGeometry.Analysis.norm_single_sub] at h
          exact h
  · refine ⟨fun _ => 0, 0, 0, by rw [norm_zero]; exact zero_le_one, ?_, ?_, hconst⟩
    · intro y _ k hk
      have hkl := (mem_listedEdgeTags (i := i)).mp hk
      exact (hex ⟨k.1, (Set.Finite.mem_toFinset _).mp k.2, hkl⟩).elim
    · intro y hy
      right
      refine ⟨rfl, ?_⟩
      have hnone : ∀ j ∈ P.edgeB.centres,
          ¬ (tsupport (P.edgeB.cutoff j) ∩ ball i (10 * ρ i)).Nonempty :=
        fun j hj hm => hex ⟨j, hj, hm⟩
      have hsum : edgeCutoffSum P y = 0 := by
        unfold edgeCutoffSum
        exact Finset.sum_eq_zero fun j _ => hH.1 hnone j.1 y hy
      rw [edgeMarker, hsum,
        cfsRamp_eq_zero (fun t ht => edgeTransition_eq_zero ht) (by norm_num) (by norm_num),
        mul_zero]

end Height

end DifferentialGeometry.Geometry.Collapse

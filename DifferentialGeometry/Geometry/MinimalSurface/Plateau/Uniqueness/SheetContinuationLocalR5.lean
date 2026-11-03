module

public import DifferentialGeometry.Geometry.HarmonicMap.ConformalRank
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Embeddedness.SheetCoincidenceDisk
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Uniqueness.BranchAreaR5
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Uniqueness.SheetLocalFactorR5
public import DifferentialGeometry.Topology.LocallyFinite.DiscreteSet

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Function Metric Manifold DifferentialGeometry
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

private instance ballLocallyCompact : LocallyCompactSpace (Metric.ball (0 : ℂ) 1) :=
  (isOpen_ball (x := 0) (ε := 1)).locallyCompactSpace

private theorem finite_morrey_nonregular_inter_compact [T2Space M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {Γ : freeLoop M} {u : C(closedDisk, M)}
    (hu : IsMorreyDisk g Γ u) (hΓ : IsSmoothEmbeddedLoop (E := E) Γ)
    {K : Set (Metric.ball (0 : ℂ) 1)} (hK : IsCompact K) :
    ({z : Metric.ball (0 : ℂ) 1 | ¬ Injective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) (z : ℂ))} ∩ K).Finite := by
  have hKc : IsCompact ((Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ) '' K) :=
    hK.image continuous_subtype_val
  have hKsub : (Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ) '' K ⊆ Metric.ball (0 : ℂ) 1 := by
    rintro _ ⟨z, -, rfl⟩
    exact z.2
  have hfin := hu.finite_not_injective_mfderiv_of_isCompact hΓ hKc hKsub
  refine Finite.of_injOn (f := (Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ)) ?_ ?_ hfin
  · rintro z ⟨hzbad, hzK⟩
    exact ⟨mem_image_of_mem Subtype.val hzK, hzbad⟩
  · exact Subtype.val_injective.injOn

theorem isOpen_morrey_regular [T2Space M] {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {Γ : freeLoop M} {u : C(closedDisk, M)} (hu : IsMorreyDisk g Γ u)
    (hΓ : IsSmoothEmbeddedLoop (E := E) Γ) :
    IsOpen {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z)} := by
  let B : Set (Metric.ball (0 : ℂ) 1) := {z | ¬ Injective
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) (z : ℂ))}
  have hB : ∀ K : Set (Metric.ball (0 : ℂ) 1), IsCompact K → (B ∩ K).Finite :=
    fun K hK => finite_morrey_nonregular_inter_compact hu hΓ hK
  have hopen : IsOpen Bᶜ :=
    (isOpen_compl_and_countable_of_finite_inter_compact (X := Metric.ball (0 : ℂ) 1) hB).1
  have himage : IsOpen ((Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ) '' Bᶜ) :=
    ((isOpen_ball (x := 0) (ε := 1)).isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen).mp
      hopen
  have hset : (Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ) '' Bᶜ =
      {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧
        Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z)} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.2, by simpa [B] using hw⟩
    · rintro ⟨hz, hzi⟩
      exact ⟨⟨z, hz⟩, by simpa [B] using hzi, rfl⟩
  rwa [hset] at himage

theorem countable_morrey_branch [T2Space M] {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {Γ : freeLoop M} {u : C(closedDisk, M)} (hu : IsMorreyDisk g Γ u)
    (hΓ : IsSmoothEmbeddedLoop (E := E) Γ) :
    (ball (0 : ℂ) 1 \ {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z)}).Countable := by
  let B : Set (Metric.ball (0 : ℂ) 1) := {z | ¬ Injective
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) (z : ℂ))}
  have hB : ∀ K : Set (Metric.ball (0 : ℂ) 1), IsCompact K → (B ∩ K).Finite :=
    fun K hK => finite_morrey_nonregular_inter_compact hu hΓ hK
  have hcount : B.Countable :=
    (isOpen_compl_and_countable_of_finite_inter_compact (X := Metric.ball (0 : ℂ) 1) hB).2
  have himage : ((Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ) '' B).Countable :=
    hcount.image Subtype.val
  have hset : (Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ) '' B =
      ball (0 : ℂ) 1 \ {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧
        Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z)} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w.2, ?_⟩
      intro hmem
      have hw' : ¬ Injective
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) w) := by simpa [B] using hw
      exact hw' hmem.2
    · rintro ⟨hz, hznot⟩
      exact ⟨⟨z, hz⟩, by simpa [B] using (fun hi => hznot ⟨hz, hi⟩), rfl⟩
  rwa [hset] at himage

theorem isPreconnected_morrey_regular [T2Space M] {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {Γ : freeLoop M} {u : C(closedDisk, M)} (hu : IsMorreyDisk g Γ u)
    (hΓ : IsSmoothEmbeddedLoop (E := E) Γ) :
    IsPreconnected {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z)} := by
  have h := isPreconnected_ball_diff_countable (c := 0) (r := 1)
    (countable_morrey_branch hu hΓ)
  convert h using 1
  ext z
  constructor
  · intro hz
    exact ⟨hz.1, fun h' => h'.2 hz⟩
  · rintro ⟨hzB, hzn⟩
    by_contra hz
    exact hzn ⟨hzB, hz⟩

theorem nonempty_inter_morrey_regular [T2Space M] {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {Γ : freeLoop M} {u : C(closedDisk, M)} (hu : IsMorreyDisk g Γ u)
    (hΓ : IsSmoothEmbeddedLoop (E := E) Γ) {O : Set ℂ} (hO : IsOpen O) (hOne : O.Nonempty)
    (hOB : O ⊆ ball (0 : ℂ) 1) :
    (O ∩ {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z)}).Nonempty := by
  have hdense := (countable_morrey_branch hu hΓ).dense_compl ℝ
  obtain ⟨z, hzO, hzc⟩ := hdense.inter_open_nonempty O hO hOne
  refine ⟨z, hzO, ?_⟩
  by_contra hz
  exact hzc ⟨hOB hzO, hz⟩

theorem exists_morrey_local_factor {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {Γ γ : freeLoop M} {u q : C(closedDisk, M)} (hu : IsMorreyDisk g Γ u)
    (hq : IsMorreyDisk g γ q)
    (hVrank : ∀ W ∈ ball (0 : ℂ) 1,
      Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) W))
    {z W : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hW : W ∈ ball (0 : ℂ) 1)
    (hval : diskExtension u z = diskExtension q W)
    (hgerm : Filter.map (diskExtension u) (𝓝 z) ≤ Filter.map (diskExtension q) (𝓝 W))
    {O : Set ℂ} (hO : O ∈ 𝓝 W) :
    ∃ (N : Set ℂ) (Φ : ℂ → ℂ), IsOpen N ∧ z ∈ N ∧ N ⊆ ball (0 : ℂ) 1 ∧
      ContDiffOn ℝ ∞ Φ N ∧ Φ z = W ∧ MapsTo Φ N (O ∩ ball (0 : ℂ) 1) ∧
      (∀ z' ∈ N, diskExtension u z' = diskExtension q (Φ z')) ∧
      ∀ z' ∈ N, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z') →
        Filter.map (diskExtension u) (𝓝 z') = Filter.map (diskExtension q) (𝓝 (Φ z')) ∧
        Injective (fderiv ℝ Φ z') ∧ ConformalAt Φ z' := by
  obtain ⟨N, Φ, hNo, hzN, hNB, hΦ, hΦz, hΦmaps, hfac⟩ :=
    exists_local_factor isOpen_ball isOpen_ball hu.smoothInterior hq.smoothInterior hz hW
      (hVrank W hW) hval hgerm hO
  refine ⟨N, Φ, hNo, hzN, hNB, hΦ, hΦz, hΦmaps, hfac, ?_⟩
  intro z' hz' hzi
  have hΦB : Φ z' ∈ ball (0 : ℂ) 1 := (hΦmaps hz').2
  have hVd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) (Φ z') :=
    (hq.smoothInterior.contMDiffAt (isOpen_ball.mem_nhds hΦB)).mdifferentiableAt (by simp)
  have hdinj : Injective (fderiv ℝ Φ z') :=
    injective_fderiv_of_local_factor hNo hz' hΦ hfac hVd hzi
  refine ⟨map_nhds_eq_of_local_factor hNo hz' hΦ hfac hdinj, hdinj, ?_⟩
  exact conformalAt_of_local_factor g hNo hz' hΦ hfac hVd hzi (hVrank _ hΦB)
    (hu.conformal z' (hNB hz')) (hq.conformal _ hΦB)

theorem eq_of_map_nhds_eq_of_coincidentGermPairs {q : C(closedDisk, M)}
    (hcoin : coincidentGermPairs (q : closedDisk → M) = ∅) {W W' : ℂ}
    (hW : W ∈ ball (0 : ℂ) 1) (hW' : W' ∈ ball (0 : ℂ) 1)
    (hval : diskExtension q W = diskExtension q W')
    (hgerm : Filter.map (diskExtension q) (𝓝 W) = Filter.map (diskExtension q) (𝓝 W')) :
    W = W' := by
  by_contra hne
  let x : closedDisk := ⟨W, ball_subset_closedBall hW⟩
  let y : closedDisk := ⟨W', ball_subset_closedBall hW'⟩
  have hmem : (x, y) ∈ coincidentGermPairs (q : closedDisk → M) := by
    refine ⟨fun h => hne (congrArg Subtype.val h), ?_, ?_⟩
    · have h1 := diskExtension_coe (q : closedDisk → M) x
      have h2 := diskExtension_coe (q : closedDisk → M) y
      rw [← h1, ← h2]
      exact hval
    · rw [map_nhds_closedDisk_eq_diskExtension (q : closedDisk → M) x hW,
        map_nhds_closedDisk_eq_diskExtension (q : closedDisk → M) y hW']
      exact hgerm
  rw [hcoin] at hmem
  exact hmem

end DifferentialGeometry.Geometry

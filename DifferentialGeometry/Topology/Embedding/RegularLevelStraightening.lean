module

public import DifferentialGeometry.Topology.Embedding.LevelFamily
public import DifferentialGeometry.Topology.Morse.RegularLevel.Family
public import DifferentialGeometry.Topology.Manifold.RegularLevel.Collar.LevelAtlas

public section

open Set Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Morse

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M]

instance RegularLevelStraightening.instBoundarylessTransEuclidean
    {n : ℕ} {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H) [I.Boundaryless] :
    (I.transContinuousLinearEquiv (EuclideanSpace.equiv (Fin (n + 1)) ℝ)).Boundaryless := ⟨by
  rw [ModelWithCorners.transContinuousLinearEquiv_range, ModelWithCorners.range_eq_univ,
    Set.image_univ]
  exact Set.range_eq_univ.mpr (EuclideanSpace.equiv (Fin (n + 1)) ℝ).surjective⟩

private theorem exists_regular_level_charted_space
    {f : M → ℝ} (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f) {a : ℝ}
    (hr : ∀ x, f x = a → mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ C : ChartedSpace (MorseModel n) {x : M // f x = a},
      let _ := C
      ∃ S : IsManifold (𝓘(ℝ, MorseModel n)) ∞ {x : M // f x = a},
        let _ := S
        IsSmoothEmbedding (𝓘(ℝ, MorseModel n)) (𝓡 (n + 1)) ∞
          (Subtype.val : {x : M // f x = a} → M) := by
  let I := 𝓡 (n + 1)
  let J := I.transContinuousLinearEquiv (EuclideanSpace.equiv (Fin (n + 1)) ℝ)
  have hf' : ContMDiff J 𝓘(ℝ, ℝ) ∞ f := by
    simpa [J] using hf
  let D : M ≃ₘ⟮I, J⟯ M :=
    ContinuousLinearEquiv.toTransContinuousLinearEquiv I M
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ)
  have hdf (x : M) : mfderiv I 𝓘(ℝ, ℝ) f x =
      (mfderiv J 𝓘(ℝ, ℝ) f x).comp (mfderiv I J D x) :=
    mfderiv_comp x (hf'.mdifferentiableAt (by simp)) (D.contMDiff.mdifferentiableAt (by simp))
  have hr' (x : M) (hx : f x = a) : mfderiv J 𝓘(ℝ, ℝ) f x ≠ 0 := by
    intro hz
    apply hr x hx
    change mfderiv I 𝓘(ℝ, ℝ) f x = 0
    rw [hdf, hz]
    rfl
  let C := DifferentialGeometry.Manifold.RegularLevel.levelChartedSpace J hf' hr'
  let _ := C
  let S := DifferentialGeometry.Manifold.RegularLevel.levelIsManifold J hf' hr'
  let _ := S
  have hinc :
      IsSmoothEmbedding (𝓘(ℝ, MorseModel n)) J ∞
        (fun x : {x : M // f x = a} => x.1) :=
    DifferentialGeometry.Manifold.RegularLevel.isSmoothEmbedding_level_inclusion J hf' hr'
  have hD :=
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_of_isLocalDiffeomorph_of_injective
      D.symm.isLocalDiffeomorph D.symm.injective
  have hinc' : IsSmoothEmbedding (𝓘(ℝ, MorseModel n)) I ∞
      (fun x : {x : M // f x = a} => x.1) :=
    hD.comp hinc (by simp)
  exact ⟨C, S, hinc'⟩

@[expose] def heightLift {E : Type*} (t : ℝ) (z : E × ℝ) : E × ℝ := (z.1, t)

@[simp] theorem heightLift_fst {E : Type*} (t : ℝ) (z : E × ℝ) :
    (heightLift t z).1 = z.1 := rfl

@[simp] theorem heightLift_snd {E : Type*} (t : ℝ) (z : E × ℝ) :
    (heightLift t z).2 = t := rfl

theorem exists_height_preserving_regular_slab_diffeomorphism
    {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
    [IsManifold (𝓡 (n + 1)) ∞ M] [CompactSpace M] [T2Space M]
    {e : M → E × ℝ}
    (he : IsSmoothEmbedding (𝓡 (n + 1)) (modelWithCornersSelf ℝ (E × ℝ)) ∞ e)
    {a b c : ℝ} (hc : c ∈ Icc a b)
    (hr : ∀ x, (e x).2 ∈ Icc a b →
      mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) (fun y => (e y).2) x ≠ 0)
    {W : Set ℝ} (hW : IsOpen W) (habW : Icc a b ⊆ W) :
    ∃ D : (E × ℝ) ≃ₘ[ℝ] (E × ℝ),
      (∀ z, (D z).2 = z.2) ∧
      (∀ z, z.2 = c → D z = z) ∧
      (∀ t ∈ Icc a b,
        D '' (heightLift t '' (range e ∩ {z | z.2 = c})) =
          range e ∩ {z | z.2 = t}) ∧
      ∃ K : Set (E × ℝ), IsCompact K ∧ K ⊆ {z | z.2 ∈ W} ∧ EqOn D id Kᶜ := by
  let f : M → ℝ := fun x => (e x).2
  have hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f :=
    contDiff_snd.contMDiff.comp he.contMDiff
  have hcompact : IsCompact (f ⁻¹' Icc a b) :=
    (isClosed_Icc.preimage hf.continuous).isCompact
  have hregular : ∀ x ∈ f ⁻¹' Icc a b,
      ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt (𝓡 (n + 1)) f x := by
    intro x hx
    simpa [DifferentialGeometry.Topology.Morse.IsCriticalPointAt, f] using hr x hx
  obtain ⟨Φ, hΦ, _, _, htrans⟩ :=
    DifferentialGeometry.Topology.Morse.exists_diffeomorph_family_level_transport
      hf hcompact hregular
  have hra (x : M) (hx : f x = a) : mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0 :=
    hr x (by change f x ∈ Icc a b; rw [hx]; exact ⟨le_rfl, le_trans hc.1 hc.2⟩)
  obtain ⟨C, S, hinc⟩ := exists_regular_level_charted_space hf hra
  let L := {x : M // f x = a}
  let _ := C
  let _ := S
  let : CompactSpace L :=
    isCompact_iff_compactSpace.mp (isClosed_eq hf.continuous continuous_const).isCompact
  let H : ℝ × L → E × ℝ := fun p => e (Φ p.1 p.2.val)
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, MorseModel n)))
      𝓘(ℝ, E × ℝ) ∞ H :=
    he.contMDiff.comp (hΦ.comp (contMDiff_fst.prodMk
      (hinc.contMDiff.comp contMDiff_snd)))
  have hHemb (t : ℝ) :
      IsSmoothEmbedding (𝓘(ℝ, MorseModel n))
        𝓘(ℝ, E × ℝ) ∞ (fun x : L => e (Φ t x.val)) := by
    have hD :=
      DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_of_isLocalDiffeomorph_of_injective
        (Φ t).isLocalDiffeomorph (Φ t).injective
    have hcomp : IsSmoothEmbedding (𝓘(ℝ, MorseModel n)) (𝓡 (n + 1)) ∞
        (fun x : L => Φ t x.val) :=
      hD.comp hinc (by simp)
    exact IsSmoothEmbedding.comp (g := e) (f := fun x : L => Φ t x.val)
      he hcomp (by simp)
  have hheight (t : ℝ) (ht : t ∈ Icc a b) (x : L) : (H (t, x)).2 = t :=
    (htrans t ht).1.subset ⟨x.val, x.property, rfl⟩
  obtain ⟨P, hPheight, hPc, hPe, _, K, hK, hKW, hPfix⟩ :=
    exists_height_preserving_diffeomorph_of_level_family_at (c := c) hc hH.contMDiffOn
      (fun t _ => hHemb t) hheight isOpen_univ (subset_univ _) hW habW
  have hDe (t : ℝ) (ht : t ∈ Icc a b) (x : L) :
      P (heightLift t (e (Φ c x.val))) = e (Φ t x.val) := by
    simpa [heightLift, H] using hPe t ht x
  refine ⟨P, hPheight, ?_, ?_, K, hK, ?_, hPfix⟩
  · rintro z hz
    have hz' : z = (z.1, c) := Prod.ext rfl hz
    rw [hz']
    exact hPc z.1
  · intro t ht
    ext z
    constructor
    · rintro ⟨_, ⟨_, ⟨⟨x, rfl⟩, hv⟩, rfl⟩, rfl⟩
      obtain ⟨y, hy, hyx⟩ := (htrans c hc).1.symm.subset hv
      rw [← hyx, hDe t ht ⟨y, hy⟩]
      exact ⟨mem_range_self _, hheight t ht ⟨y, hy⟩⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩
      obtain ⟨y, hy, hyx⟩ := (htrans t ht).1.symm.subset hx
      refine ⟨heightLift t (e (Φ c y)),
        ⟨e (Φ c y), ⟨mem_range_self _, hheight c hc ⟨y, hy⟩⟩, rfl⟩, ?_⟩
      rw [hDe t ht ⟨y, hy⟩, hyx]
  · intro z hz
    exact (hKW hz).2


end Manifold

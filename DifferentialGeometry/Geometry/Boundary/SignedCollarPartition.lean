module

public import DifferentialGeometry.Geometry.Boundary.EmbeddedCollarPartition

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Boundary

open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open DifferentialGeometry.Topology.Manifold

theorem exists_uniform_ordered_partition_of_signed_product_collars :
    ∃ A : ℝ, 0 < A ∧ ∀
    {E H W F G M E' H' N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace W] [ChartedSpace H W] [HasSmoothBoundary E H I]
    [IsManifold I ∞ W] [T2Space W]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace G] (J : ModelWithCorners ℝ F G)
    [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] (L : ModelWithCorners ℝ E' H')
    [TopologicalSpace N] [ChartedSpace H' N] [CompactSpace N],
    ∀ ι : W → M, ContMDiff I J ∞ ι →
    IsEmbedding ι → (∀ w, Function.Injective (mfderiv I J ι w)) →
    Module.finrank ℝ E = Module.finrank ℝ F → ∀ (n : ℕ)
      (O : Fin n → TopologicalSpace.Opens (N × ℝ)) (V : Fin n → TopologicalSpace.Opens M)
      (Φ : ∀ j, O j ≃ₘ⟮L.prod 𝓘(ℝ), J⟯ V j)
      (σ : Fin n → ℝ) (_hσ : ∀ j, σ j = 1 ∨ σ j = -1)
      (scale : Fin n → ℝ) (_hscale : ∀ j, 0 < scale j)
      (axial : Fin n → M → ℝ)
      (_haxial : ∀ j, ContMDiffOn J 𝓘(ℝ) ∞ (axial j) (V j))
      (_hcoordinate : ∀ j (x : O j),
        (x : N × ℝ).2 = σ j * scale j * axial j (Φ j x))
      (l r : Fin n → ℝ) (hlr : ∀ j, l j < r j)
      (hcollar : ∀ j, (univ : Set N) ×ˢ Icc (l j) (r j) ⊆ O j),
      let e := fun j (x : N × Icc (l j) (r j)) ↦
        (Φ j ⟨(x.1, (x.2 : ℝ)), hcollar j ⟨mem_univ _, x.2.property⟩⟩ : M)
      (∀ j x, e j x ∈ interior (range ι)) →
      ∀ P Q : Fin n → Set W,
      (∀ j, IsClosed (P j)) → (∀ j, IsClosed (Q j)) → (∀ j, Disjoint (P j) (Q j)) →
      (∀ j, P j ∪ ι ⁻¹' range (e j) ∪ Q j = univ) →
      (∀ j, P j ∩ ι ⁻¹' range (e j) ⊆
        ι ⁻¹' range (fun p : N ↦ e j (p, ⟨l j, le_rfl, (hlr j).le⟩))) →
      (∀ j, Q j ∩ ι ⁻¹' range (e j) ⊆
        ι ⁻¹' range (fun p : N ↦ e j (p, ⟨r j, (hlr j).le, le_rfl⟩))) →
      (∀ i j, i < j → interior (Q i) ∪ interior (P j) = univ) →
      ∀ (a b : Fin n → ℝ), (∀ j, l j < a j) → (∀ j, a j < b j) → (∀ j, b j < r j) →
      let K := fun j ↦ ι ⁻¹' (e j '' {x | a j ≤ (x.2 : ℝ) ∧ (x.2 : ℝ) ≤ b j})
      ∃ (β : Fin n → ℝ → ℝ) (θ : Fin (n + 2) → C^∞⟮I, W; 𝓘(ℝ), ℝ⟯),
        (∀ i w, θ i w ∈ Icc (0 : ℝ) 1) ∧
        (∀ j, ContDiff ℝ ∞ (β j) ∧ Monotone (β j) ∧
          (∀ w ∈ P j, θ j.succ.castSucc w = 0) ∧
          (∀ w ∈ Q j, θ j.succ.castSucc w = 1) ∧
          (∀ w x, ι w = e j x → θ j.succ.castSucc w = β j (x.2 : ℝ)) ∧
          (∀ t, t ≤ a j → β j t = 0) ∧ (∀ t, b j ≤ t → β j t = 1) ∧
          IsCompact (K j) ∧
          (∀ w ∉ K j, θ j.succ.castSucc w = 0 ∨ θ j.succ.castSucc w = 1) ∧
          (∀ w ∉ K j, mvfderiv I (θ j.succ.castSucc) w = 0) ∧
          ∀ w (v : TangentSpace I w),
            |mvfderiv I (θ j.succ.castSucc) w v| ≤
              (A / (b j - a j)) * scale j * |mvfderiv I (axial j ∘ ι) w v|) ∧
        ∃ (horder : ∀ w, Antitone (fun i ↦ θ i w))
          (hfirst : ∀ w, θ 0 w = 1) (hlast : ∀ w, θ (Fin.last (n + 1)) w = 0),
          let χ := orderedStepPartition θ horder hfirst hlast
          Pairwise (fun i j ↦ Disjoint (K i) (K j)) ∧
          (∀ j : Fin n, tsupport (χ j.castSucc) ∩ tsupport (χ j.succ) ⊆ K j) ∧
          (∀ i j : Fin (n + 1), i.val + 1 < j.val →
            Disjoint (tsupport (χ i)) (tsupport (χ j))) ∧
          (∀ j : Fin n, tsupport (χ j.castSucc) ⊆ (interior (Q j))ᶜ ∧
            tsupport (χ j.succ) ⊆ (interior (P j))ᶜ) ∧
          ∀ j w, w ∈ K j → ∀ i : Fin (n + 1), χ i w ≠ 0 →
            i = j.castSucc ∨ i = j.succ := by
  classical
  obtain ⟨A, hA, hfamily⟩ := exists_uniform_ordered_partition_of_embedded_product_collars
  refine ⟨A, hA, ?_⟩
  intro E H W F G M E' H' N _ _ _ _ I _ _ _ _ _ _ _ _ _ J _ _ _ _ _ _ L _ _ _
  specialize hfamily (W := W) (M := M) (N := N) I J L
  intro ι hι hemb hfull hdim n O V Φ σ _hσ scale _hscale axial _haxial _hcoordinate
    l r hlr hcollar e hinternal P Q hP hQ hPQ hcover hleft hright hsep a b hla hab hbr K
  obtain ⟨β, θ, h01, hlocal, horder, hfirst, hlast, hdisj, hadj, hnon, hwedge, hactive⟩ :=
    hfamily ι hι hemb hfull hdim n O V Φ l r hlr hcollar hinternal
      P Q hP hQ hPQ hcover hleft hright hsep a b hla hab hbr
  refine ⟨β, θ, h01, ?_, horder, hfirst, hlast, hdisj, hadj, hnon, hwedge, hactive⟩
  intro j
  obtain ⟨hβ, hmono, hz, ho, hformula, hβzero, hβone, hcompact, hbinary, hoff, hbound⟩ :=
    hlocal j
  refine ⟨hβ, hmono, hz, ho, hformula, hβzero, hβone, hcompact, hbinary, hoff, ?_⟩
  intro w v
  by_cases hw : w ∈ K j
  · have hwtarget : ι w ∈ (V j : Set M) := by
      obtain ⟨x, _, hx⟩ := hw
      rw [← hx]
      exact (Φ j ⟨(x.1, (x.2 : ℝ)), hcollar j ⟨mem_univ _, x.2.property⟩⟩).property
    let q : M → ℝ := Subtype.val.extend
      (fun y : V j ↦ ((Φ j).symm y : N × ℝ).2) (fun _ ↦ 0)
    have hqlocal : q ∘ ι =ᶠ[𝓝 w] fun z ↦ (σ j * scale j) * axial j (ι z) := by
      filter_upwards [((V j).isOpen.preimage hι.continuous).mem_nhds hwtarget] with z hz
      have hq : q (ι z) = ((Φ j).symm ⟨ι z, hz⟩ : N × ℝ).2 := by
        dsimp only [q]
        exact Subtype.val_injective.extend_apply
          (fun y : V j ↦ ((Φ j).symm y : N × ℝ).2) (fun _ ↦ 0) ⟨ι z, hz⟩
      change q (ι z) = (σ j * scale j) * axial j (ι z)
      rw [hq, _hcoordinate j ((Φ j).symm ⟨ι z, hz⟩)]
      congr 1
      exact congrArg (fun y : V j ↦ axial j y) ((Φ j).right_inv ⟨ι z, hz⟩)
    have hd : mvfderiv I (q ∘ ι) w v =
        (σ j * scale j) * mvfderiv I (axial j ∘ ι) w v := by
      change (show ℝ from mfderiv I 𝓘(ℝ) (q ∘ ι) w v) = _
      rw [hqlocal.mfderiv_eq]
      change mvfderiv I (fun z : W ↦ (σ j * scale j) * axial j (ι z)) w v =
        (σ j * scale j) * mvfderiv I (axial j ∘ ι) w v
      have haxw : MDiffAt (axial j ∘ ι) w :=
        (((_haxial j).contMDiffAt ((V j).isOpen.mem_nhds hwtarget)).comp w hι.contMDiffAt).mdifferentiableAt
          (by decide)
      have hm := mvfderiv_fun_mul (I := I) (f := fun _ : W ↦ σ j * scale j)
        (g := axial j ∘ ι) mdifferentiableAt_const haxw
      simpa only [Function.comp_apply, mvfderiv_const, add_apply, smul_apply, smul_eq_mul,
        zero_apply, mul_zero, add_zero] using DFunLike.congr_fun hm v
    have hσabs : |σ j| = 1 := by
      rcases _hσ j with h | h <;> simp [h]
    have hb := hbound w v
    rw [hd, abs_mul, abs_mul, abs_of_pos (_hscale j), hσabs, one_mul] at hb
    simpa only [mul_assoc] using hb
  · rw [hoff w hw]
    simp only [zero_apply, abs_zero]
    exact mul_nonneg (mul_nonneg (div_nonneg hA.le (sub_pos.mpr (hab j)).le)
      (_hscale j).le) (abs_nonneg _)

end DifferentialGeometry.Geometry.Boundary

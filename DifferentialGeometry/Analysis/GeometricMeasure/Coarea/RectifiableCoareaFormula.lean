/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.Calculus.ContDiff.Lipschitz
public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.RectifiableAreaFormula
public import DifferentialGeometry.Analysis.GeometricMeasure.Coarea.C1ParametricCoarea
public import DifferentialGeometry.Analysis.GeometricMeasure.Coarea.EilenbergInequality
public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.ChartTangentDifferential
public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.SubmanifoldCover
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

open Filter MeasureTheory Module Set
open scoped CompactlySupported ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Coarea

open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable
open DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation
open DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula (approxTangentPlane
  approxTangentPlane_eq_of_has tangentialDifferential tangentialDifferential_eq_of_has
  euclideanHausdorffMeasure_image_eq_zero_of_locallyLipschitzOn)

private noncomputable def coareaJacobianOf {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (T : Submodule ℝ E) (f : E → F) (x : E) : ℝ :=
  Rectifiable.coareaJacobian (tangentialDifferential T f x)
private def CoareaFormula : Prop :=
  ∀ (m k ℓ : ℕ), 0 < k →
    ∀ (M U : Set (EuclideanSpace ℝ (Fin (m + k + ℓ)))) (θ : EuclideanSpace ℝ (Fin (m + k + ℓ)) → ℝ)
      (f : EuclideanSpace ℝ (Fin (m + k + ℓ)) → EuclideanSpace ℝ (Fin m)),
      NullMeasurableSet M μHE[m + k] → CountablyRectifiable (m + k) M →
        IsPositiveLocallyIntegrableWeight (m + k) M θ → IsOpen U → M ⊆ U → LocallyLipschitzOn U f →
        (∀ᵐ x ∂(μHE[m + k] : Measure (EuclideanSpace ℝ (Fin (m + k + ℓ)))), x ∈ M →
            ∃ (P : Submodule ℝ (EuclideanSpace ℝ (Fin (m + k + ℓ))))
              (L : P →L[ℝ] EuclideanSpace ℝ (Fin m)),
              HasWeightedApproximateTangentSpaceAt (m + k) M θ x P ∧
                HasTangentialDifferentialAt P f x L) ∧
        (∀ A ⊆ M, NullMeasurableSet A μHE[m + k] →
            ∫⁻ x in A, ENNReal.ofReal (coareaJacobianOf (approxTangentPlane (m + k) M θ x) f x)
                ∂μHE[m + k] =
              ∫⁻ y, μHE[k] (A ∩ f ⁻¹' {y}) ∂volume) ∧
        ∀ A ⊆ M, NullMeasurableSet A μHE[m + k] →
          ∀ g : EuclideanSpace ℝ (Fin (m + k + ℓ)) → ℝ≥0∞,
            AEMeasurable g ((μHE[m + k] : Measure (EuclideanSpace ℝ (Fin (m + k + ℓ)))).restrict A) →
            ∫⁻ x in A, g x * ENNReal.ofReal (coareaJacobianOf (approxTangentPlane (m + k) M θ x) f x)
                ∂μHE[m + k] =
              ∫⁻ y, (∫⁻ x in A ∩ f ⁻¹' {y}, g x ∂μHE[k]) ∂volume

private def SlicesAreRectifiable : Prop :=
  ∀ (m k ℓ : ℕ), 0 < k →
    ∀ (M U : Set (EuclideanSpace ℝ (Fin (m + k + ℓ))))
      (f : EuclideanSpace ℝ (Fin (m + k + ℓ)) → EuclideanSpace ℝ (Fin m)),
      NullMeasurableSet M μHE[m + k] → CountablyRectifiable (m + k) M → IsOpen U → M ⊆ U →
        LocallyLipschitzOn U f → ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
          CountablyRectifiable k (M ∩ f ⁻¹' {y})

private theorem ae_slice_measure_zero_of_eilenberg : (∀ (N m k : ℕ), ∃ C : ℝ≥0, ∀ (A : Set (EuclideanSpace ℝ (Fin N))) (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m)) (L : ℝ≥0), LipschitzWith L f → ∃ g : EuclideanSpace ℝ (Fin m) → ℝ≥0∞, Measurable g ∧ (∀ y, μHE[k] (A ∩ f ⁻¹' {y}) ≤ g y) ∧ ∫⁻ y, g y ≤ ((C * L ^ m : ℝ≥0) : ℝ≥0∞) * μHE[m + k] A) → ∀ (N m k : ℕ) (U Z : Set (EuclideanSpace ℝ (Fin N))) (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m)), LocallyLipschitzOn U f → Z ⊆ U → μHE[m + k] Z = 0 → ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))), μHE[k] (Z ∩ f ⁻¹' {y}) = 0 := by
  intro hE N m k U Z f hf hZU hZ
  obtain ⟨C, hC⟩ := hE N m k
  have hloc : ∀ x ∈ Z, ∃ V ∈ 𝓝 x, ∃ K : ℝ≥0, LipschitzOnWith K f (V ∩ U) := by
    intro x hx
    obtain ⟨K, t, ht, hft⟩ := hf (hZU hx)
    obtain ⟨V, hV, hVt⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 ht
    exact ⟨V, hV, K, hft.mono hVt⟩
  choose V hV K hK using hloc
  obtain ⟨T, hTc, hZT⟩ := (HereditarilyLindelofSpace.isLindelof Z).elim_nhds_subcover' V hV
  have : Countable T := hTc.to_subtype
  have hpiece : ∀ i : T, ∃ g : EuclideanSpace ℝ (Fin m) → ℝ≥0∞,
      (∀ y, μHE[k] (Z ∩ V i.1.1 i.1.2 ∩ f ⁻¹' {y}) ≤ g y) ∧ ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))), g y = 0 := by
    intro i
    obtain ⟨F, hFL, hfF⟩ := (hK i.1.1 i.1.2).extend_finite_dimension
    obtain ⟨g, hgm, hg, hgi⟩ := hC (Z ∩ V i.1.1 i.1.2) F _ hFL
    refine ⟨g, fun y => ?_, ?_⟩
    · have hslice : Z ∩ V i.1.1 i.1.2 ∩ f ⁻¹' {y} = Z ∩ V i.1.1 i.1.2 ∩ F ⁻¹' {y} := by
        ext z
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
        constructor
        · rintro ⟨⟨hz, hzV⟩, hfz⟩
          exact ⟨⟨hz, hzV⟩, (hfF ⟨hzV, hZU hz⟩).symm.trans hfz⟩
        · rintro ⟨⟨hz, hzV⟩, hFz⟩
          exact ⟨⟨hz, hzV⟩, (hfF ⟨hzV, hZU hz⟩).trans hFz⟩
      rw [hslice]
      exact hg y
    · have h0 : μHE[m + k] (Z ∩ V i.1.1 i.1.2) = 0 := measure_mono_null inter_subset_left hZ
      rw [h0, mul_zero, nonpos_iff_eq_zero] at hgi
      exact (lintegral_eq_zero_iff hgm).1 hgi
  choose g hg hg0 using hpiece
  filter_upwards [ae_all_iff.2 hg0] with y hy
  refine measure_mono_null (t := ⋃ i : T, Z ∩ V i.1.1 i.1.2 ∩ f ⁻¹' {y}) ?_ ?_
  · rintro z ⟨hz, hfz⟩
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hZT hz)
    exact mem_iUnion.2 ⟨⟨i, hi⟩, ⟨hz, hzi⟩, hfz⟩
  · exact measure_iUnion_null fun i => nonpos_iff_eq_zero.1 ((hg i y).trans (hy i).le)
private theorem c1_regular_slice_image_countablyRectifiable : ∀ (m k N : ℕ) (D : Set (EuclideanSpace ℝ (Fin (m + k)))) (ψ : EuclideanSpace ℝ (Fin (m + k)) → EuclideanSpace ℝ (Fin N)) (G : EuclideanSpace ℝ (Fin (m + k)) → EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin m)), IsOpen D → ContDiffOn ℝ 1 ψ D → ContDiff ℝ 1 G → CountablyRectifiable k (ψ '' (D ∩ {u | Function.Surjective (fderiv ℝ G u)} ∩ G ⁻¹' {y})) := by
  intro m k N D ψ G y hD hψ hG
  have himage : ∀ (W : Set (EuclideanSpace ℝ (Fin k))) (h : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin N)), IsOpen W → ContDiffOn ℝ 1 h W →
      CountablyRectifiable k (h '' W) := by
    intro W h hW hh
    let _ : LocallyCompactSpace W := hW.locallyCompactSpace
    obtain ⟨Kc, hKc, hKcover⟩ := SigmaCompactSpace.exists_compact_covering (X := W)
    let C : ℕ → Set (EuclideanSpace ℝ (Fin k)) := fun j => ((↑) : W → EuclideanSpace ℝ (Fin k)) '' Kc j
    have hCc : ∀ j, IsCompact (C j) := fun j => (hKc j).image continuous_subtype_val
    have hCW : ∀ j, C j ⊆ W := by
      rintro j _ ⟨x, -, rfl⟩
      exact x.2
    have hLip : ∀ j, ∃ L : ℝ≥0, LipschitzOnWith L h (C j) := by
      intro j
      apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (hCc j)
      intro x hx
      obtain ⟨L, t, ht, hht⟩ := (hh.contDiffAt (hW.mem_nhds (hCW j hx))).exists_lipschitzOnWith
      exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, hht⟩
    choose L hL using hLip
    choose g hgL hgeq using fun j => (hL j).extend_finite_dimension
    refine (countablyRectifiable_iUnion (fun j => range (g j))
      (fun j => countablyRectifiable_range (hgL j))).mono ?_
    rintro _ ⟨x, hxW, rfl⟩
    have hx : (⟨x, hxW⟩ : W) ∈ ⋃ j, Kc j := by rw [hKcover]; trivial
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨j, x, (hgeq j ⟨⟨x, hxW⟩, hj, rfl⟩).symm⟩
  have hloc : ∀ u₀ : ↥(D ∩ {u | Function.Surjective (fderiv ℝ G u)}),
      ∃ O : Set (EuclideanSpace ℝ (Fin (m + k))), IsOpen O ∧ (u₀ : EuclideanSpace ℝ (Fin (m + k))) ∈ O ∧
        CountablyRectifiable k (ψ '' (O ∩ G ⁻¹' {y})) := by
    rintro ⟨u₀, hu₀D, hu₀S⟩
    set A : EuclideanSpace ℝ (Fin (m + k)) →L[ℝ] EuclideanSpace ℝ (Fin m) := fderiv ℝ G u₀ with hA
    have hrange : LinearMap.range (A : EuclideanSpace ℝ (Fin (m + k)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) = ⊤ := LinearMap.range_eq_top.2 hu₀S
    set K₀ : Submodule ℝ (EuclideanSpace ℝ (Fin (m + k))) := LinearMap.ker (A : EuclideanSpace ℝ (Fin (m + k)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) with hK₀
    have hker : finrank ℝ K₀ = k := by
      have h1 := LinearMap.finrank_range_add_finrank_ker (A : EuclideanSpace ℝ (Fin (m + k)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
      rw [hrange, finrank_top] at h1
      simp only [finrank_euclideanSpace, Fintype.card_fin] at h1
      change m + finrank ℝ K₀ = m + k at h1
      omega
    obtain ⟨ι⟩ : Nonempty (K₀ ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :=
      FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp [hker])
    let π : EuclideanSpace ℝ (Fin (m + k)) →L[ℝ] EuclideanSpace ℝ (Fin k) := (ι : K₀ →L[ℝ] EuclideanSpace ℝ (Fin k)).comp K₀.orthogonalProjectionOnto
    let Φ : EuclideanSpace ℝ (Fin (m + k)) → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) := fun u => (G u, π u)
    have hΦ : ContDiff ℝ 1 Φ := hG.prodMk π.contDiff
    have hΦd : ∀ u, HasFDerivAt Φ ((fderiv ℝ G u).prod π) u := fun u =>
      ((hG.differentiable one_ne_zero u).hasFDerivAt).prodMk π.hasFDerivAt
    have hinj : Function.Injective (A.prod π) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hAv : A v = 0 := congrArg Prod.fst hv
      have hπv : π v = 0 := congrArg Prod.snd hv
      have hvK : v ∈ K₀ := hAv
      have hP : K₀.orthogonalProjectionOnto v = ⟨v, hvK⟩ :=
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨v, hvK⟩
      have : ι ⟨v, hvK⟩ = 0 := by simpa [π, hP] using hπv
      have h0 : (⟨v, hvK⟩ : K₀) = 0 := by simpa using this
      simpa using congrArg Subtype.val h0
    have hdim : finrank ℝ (EuclideanSpace ℝ (Fin (m + k))) = finrank ℝ (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) := by
      simp [Module.finrank_prod]
    let e' : EuclideanSpace ℝ (Fin (m + k)) ≃L[ℝ] EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) :=
      ((A.prod π : EuclideanSpace ℝ (Fin (m + k)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)).linearEquivOfInjective hinj hdim).toContinuousLinearEquiv
    have he' : (e' : EuclideanSpace ℝ (Fin (m + k)) →L[ℝ] EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) = A.prod π := by ext1 v; rfl
    let V : Set (EuclideanSpace ℝ (Fin (m + k))) := (fderiv ℝ Φ) ⁻¹'
      range ((↑) : (EuclideanSpace ℝ (Fin (m + k)) ≃L[ℝ] EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) → EuclideanSpace ℝ (Fin (m + k)) →L[ℝ] EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))
    have hVo : IsOpen V := ContinuousLinearEquiv.isOpen.preimage (hΦ.continuous_fderiv one_ne_zero)
    have hu₀V : u₀ ∈ V := ⟨e', by rw [he', (hΦd u₀).fderiv]⟩
    have hΦa : ContDiffAt ℝ 1 Φ u₀ := hΦ.contDiffAt
    have hΦ'a : HasFDerivAt Φ (e' : EuclideanSpace ℝ (Fin (m + k)) →L[ℝ] EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) u₀ := by
      rw [he']; exact hΦd u₀
    have hstrict := ContDiffAt.hasStrictFDerivAt' hΦa hΦ'a one_ne_zero
    let e := HasStrictFDerivAt.toOpenPartialHomeomorph Φ hstrict
    have hecoe : (e : EuclideanSpace ℝ (Fin (m + k)) → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) = Φ := rfl
    refine ⟨e.source ∩ D ∩ V, (e.open_source.inter hD).inter hVo,
      ⟨⟨HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source hstrict, hu₀D⟩, hu₀V⟩, ?_⟩
    let W : Set (EuclideanSpace ℝ (Fin k)) := (fun z => (y, z)) ⁻¹' (e.target ∩ e.symm ⁻¹' (D ∩ V))
    have hWo : IsOpen W :=
      (e.isOpen_inter_preimage_symm (hD.inter hVo)).preimage (continuous_const.prodMk continuous_id)
    let h : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin N) := fun z => ψ (e.symm (y, z))
    have hh : ContDiffOn ℝ 1 h W := by
      intro z hz
      apply ContDiffAt.contDiffWithinAt
      obtain ⟨hzt, hzD, ⟨L, hL⟩⟩ := hz
      have h1 : ContDiffAt ℝ 1 e.symm (y, z) := by
        refine e.contDiffAt_symm hzt (f₀' := L) ?_ ?_
        · rw [hL, hecoe]
          exact (hΦ.differentiable one_ne_zero _).hasFDerivAt
        · rw [hecoe]; exact hΦ.contDiffAt
      have h2 : ContDiffAt ℝ 1 ψ (e.symm (y, z)) := hψ.contDiffAt (hD.mem_nhds hzD)
      exact h2.comp z (h1.comp z (contDiffAt_const.prodMk contDiffAt_id))
    apply (himage W h hWo hh).mono
    rintro _ ⟨u, ⟨⟨⟨hus, huD⟩, huV⟩, huy⟩, rfl⟩
    have hey : e u = (y, π u) := by
      rw [hecoe]; simp only [Φ]; rw [show G u = y from huy]
    refine ⟨π u, ?_, ?_⟩
    · change (y, π u) ∈ e.target ∩ e.symm ⁻¹' (D ∩ V)
      rw [← hey]
      exact ⟨e.map_source hus, by rw [mem_preimage, e.left_inv hus]; exact ⟨huD, huV⟩⟩
    · change ψ (e.symm (y, π u)) = ψ u
      rw [← hey, e.left_inv hus]
  choose O hOo hmem hrect using hloc
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable O hOo
  have hsub : ψ '' (D ∩ {u | Function.Surjective (fderiv ℝ G u)} ∩ G ⁻¹' {y}) ⊆
      ⋃₀ ((fun i => ψ '' (O i ∩ G ⁻¹' {y})) '' T) := by
    rintro _ ⟨u, ⟨huDS, huy⟩, rfl⟩
    have hu : u ∈ ⋃ i ∈ T, O i := by
      rw [hTU]; exact mem_iUnion.2 ⟨⟨u, huDS⟩, hmem _⟩
    obtain ⟨i, hiT, hui⟩ := mem_iUnion₂.1 hu
    exact ⟨_, ⟨i, hiT, rfl⟩, ⟨u, ⟨hui, huy⟩, rfl⟩⟩
  refine (countablyRectifiable_sUnion (hTc.image _) ?_).mono hsub
  rintro _ ⟨i, -, rfl⟩
  exact hrect i
private theorem normDet_adjoint_eq_normDet_comp_ker_orthogonal : ∀ {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] (P : X →ₗ[ℝ] Y), (Function.Surjective P → (LinearMap.adjoint P).normDet = (P ∘ₗ (LinearMap.ker P)ᗮ.subtype).normDet) ∧ (¬ Function.Surjective P → (LinearMap.adjoint P).normDet = 0) := by
  intro X Y _ _ _ _ _ _ P
  refine ⟨fun hP => ?_, fun hP => ?_⟩
  · set H := (LinearMap.ker P)ᗮ
    set h : H →ₗ[ℝ] Y := P ∘ₗ H.subtype with hh
    have hinj : Function.Injective h := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro u hu
      have hz : (u : X) ∈ LinearMap.ker P ⊓ H := ⟨hu, u.property⟩
      rw [Submodule.inf_orthogonal_eq_bot] at hz
      exact (Submodule.mem_bot ℝ).mpr (Subtype.ext ((Submodule.mem_bot ℝ).mp hz))
    have hsurj : Function.Surjective h := by
      intro y
      obtain ⟨x, rfl⟩ := hP y
      refine ⟨⟨x - (LinearMap.ker P).starProjection x,
        Submodule.sub_starProjection_mem_orthogonal x⟩, ?_⟩
      simp [hh, (LinearMap.mem_ker).mp ((LinearMap.ker P).starProjection_apply_mem x)]
    have hd : finrank ℝ H = finrank ℝ Y := (LinearEquiv.ofBijective h ⟨hinj, hsurj⟩).finrank_eq
    have hm : ∀ y, LinearMap.adjoint P y ∈ H := by
      intro y
      rw [show H = LinearMap.range (LinearMap.adjoint P) from LinearMap.orthogonal_ker P]
      exact ⟨y, rfl⟩
    have ha : (LinearMap.adjoint P).codRestrict H hm = LinearMap.adjoint h := by
      apply (LinearMap.eq_adjoint_iff _ _).mpr
      intro y u
      exact LinearMap.adjoint_inner_left P (u : X) y
    rw [← LinearMap.normDet_codRestrict hm, ha]
    classical
    let bH := stdOrthonormalBasis ℝ H
    let bY := (stdOrthonormalBasis ℝ Y).reindex (finCongr hd.symm)
    rw [(LinearMap.adjoint h).normDet_eq_norm_det_toMatrix bY bH,
      h.normDet_eq_norm_det_toMatrix bH bY, LinearMap.toMatrix_adjoint, Matrix.det_conjTranspose]
    simp
  · rw [LinearMap.normDet_eq_zero_iff_ker_ne_bot, ← LinearMap.orthogonal_range, ne_eq,
      Submodule.orthogonal_eq_bot_iff, LinearMap.range_eq_top]
    exact hP
private theorem normDet_eq_mul_normDet_block : ∀ {V X : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] (f : V →ₗ[ℝ] X) (K : Submodule ℝ V) (W : Submodule ℝ X), Function.Bijective f → W = (K.map f)ᗮ → f.normDet = (f ∘ₗ K.subtype).normDet * ((W.orthogonalProjectionOnto : X →ₗ[ℝ] W) ∘ₗ f ∘ₗ Kᗮ.subtype).normDet := by
  intro V X _ _ _ _ _ _ f K W hf hW
  classical
  obtain ⟨F, hF⟩ : ∃ F : Submodule ℝ X, F = K.map f := ⟨_, rfl⟩
  rw [← hF] at hW
  have hr : finrank ℝ F = finrank ℝ K := by
    rw [hF]; exact (Submodule.equivMapOfInjective f hf.1 K).finrank_eq.symm
  have hVX : finrank ℝ V = finrank ℝ X := (LinearEquiv.ofBijective f hf).finrank_eq
  have e1 := Submodule.finrank_add_finrank_orthogonal K
  have e2 := Submodule.finrank_add_finrank_orthogonal F
  rw [← hW] at e2
  have hs : finrank ℝ W = finrank ℝ Kᗮ := by omega
  let b₁ := stdOrthonormalBasis ℝ K
  let b₂ := stdOrthonormalBasis ℝ Kᗮ
  let c₁ : OrthonormalBasis (Fin (finrank ℝ K)) ℝ F :=
    (stdOrthonormalBasis ℝ F).reindex (finCongr hr)
  let c₂ : OrthonormalBasis (Fin (finrank ℝ Kᗮ)) ℝ W :=
    (stdOrthonormalBasis ℝ W).reindex (finCongr hs)
  let c₂' : OrthonormalBasis (Fin (finrank ℝ Kᗮ)) ℝ Fᗮ := c₂.map (LinearIsometryEquiv.ofEq _ _ hW)
  let β := (b₁.prod b₂).map K.orthogonalDecomposition.symm
  let γ := (c₁.prod c₂').map F.orthogonalDecomposition.symm
  have hβl : ∀ i, β (Sum.inl i) = (b₁ i : V) := by intro i; simp [β]
  have hβr : ∀ j, β (Sum.inr j) = (b₂ j : V) := by intro j; simp [β]
  have hγl : ∀ i, γ (Sum.inl i) = (c₁ i : X) := by intro i; simp [γ]
  have hγr : ∀ j, γ (Sum.inr j) = (c₂ j : X) := by intro j; simp [γ, c₂']
  have hmemF : ∀ k : K, f k ∈ F := fun k => hF ▸ Submodule.mem_map_of_mem k.2
  let fK : K →ₗ[ℝ] F := (f ∘ₗ K.subtype).codRestrict F (fun k => hmemF k)
  let g : Kᗮ →ₗ[ℝ] W := (W.orthogonalProjectionOnto : X →ₗ[ℝ] W) ∘ₗ f ∘ₗ Kᗮ.subtype
  have h1 : (f ∘ₗ K.subtype).normDet = fK.normDet := (LinearMap.normDet_codRestrict _).symm
  rw [h1, LinearMap.normDet_eq_norm_det_toMatrix f β γ,
    LinearMap.normDet_eq_norm_det_toMatrix fK b₁ c₁, LinearMap.normDet_eq_norm_det_toMatrix g b₂ c₂,
    ← norm_mul]
  congr 1
  have hM : LinearMap.toMatrix β.toBasis γ.toBasis f =
      Matrix.fromBlocks (LinearMap.toMatrix b₁.toBasis c₁.toBasis fK)
        (Matrix.of fun i j => inner ℝ (c₁ i : X) (f (b₂ j))) 0
        (LinearMap.toMatrix b₂.toBasis c₂.toBasis g) := by
    ext a b
    rcases a with i | i <;> rcases b with j | j
    · simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis, Matrix.fromBlocks_apply₁₁,
        hβl, hγl]
      rfl
    · simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis, Matrix.fromBlocks_apply₁₂,
        hβr, hγl, Matrix.of_apply]
    · simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis, Matrix.fromBlocks_apply₂₁,
        hβl, hγr, Matrix.zero_apply]
      have hmem : (c₂ i : X) ∈ Fᗮ := hW ▸ (c₂ i).2
      exact Submodule.inner_left_of_mem_orthogonal (hmemF (b₁ j)) hmem
    · simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis, Matrix.fromBlocks_apply₂₂,
        hβr, hγr]
      simp [g]
  rw [hM, Matrix.det_fromBlocks_zero₂₁]
private theorem normDet_comp_eq_mul_normDet : ∀ {V X Y : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] (B : V →ₗ[ℝ] X) (L : X →ₗ[ℝ] Y) (Γ : V →ₗ[ℝ] Y) (K : Submodule ℝ V) (W : Submodule ℝ X), Function.Bijective B → (∀ v, Γ v = L (B v)) → K = LinearMap.ker Γ → W = (LinearMap.ker L)ᗮ → (Γ ∘ₗ Kᗮ.subtype).normDet = (L ∘ₗ W.subtype).normDet * ((W.orthogonalProjectionOnto : X →ₗ[ℝ] W) ∘ₗ B ∘ₗ Kᗮ.subtype).normDet := by
  intro V X Y _ _ _ _ _ _ _ _ _ B L Γ K W hB hΓ hK hW
  have hWperp : Wᗮ = LinearMap.ker L := by
    rw [hW, Submodule.orthogonal_orthogonal]
  have hcomp : Γ ∘ₗ Kᗮ.subtype =
      (L ∘ₗ W.subtype) ∘ₗ ((W.orthogonalProjectionOnto : X →ₗ[ℝ] W) ∘ₗ B ∘ₗ Kᗮ.subtype) := by
    refine LinearMap.ext fun u ↦ ?_
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, ContinuousLinearMap.coe_coe]
    have h : B u - (W.orthogonalProjectionOnto (B u) : X) ∈ Wᗮ :=
      Submodule.sub_starProjection_mem_orthogonal (K := W) (B u)
    rw [hWperp, LinearMap.mem_ker, map_sub, sub_eq_zero] at h
    rw [hΓ]
    exact h
  have hker : LinearMap.ker L = K.map B := by
    ext t
    constructor
    · intro ht
      obtain ⟨v, rfl⟩ := hB.2 t
      refine ⟨v, ?_, rfl⟩
      rw [SetLike.mem_coe, hK, LinearMap.mem_ker, hΓ]
      exact LinearMap.mem_ker.mp ht
    · rintro ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, hK, LinearMap.mem_ker, hΓ] at hv
      exact hv
  have hfin : finrank ℝ Kᗮ = finrank ℝ W := by
    have e1 := Submodule.finrank_add_finrank_orthogonal K
    have e2 := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker L)
    rw [← hW] at e2
    have e3 := (LinearEquiv.ofBijective B hB).finrank_eq
    have e4 := (Submodule.equivMapOfInjective B hB.1 K).finrank_eq
    rw [← hker] at e4
    omega
  rw [hcomp]
  exact LinearMap.normDet_comp_of_finrank_eq _ _ hfin
private theorem normDet_chain_rule : ∀ (n N m : ℕ) (T : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (L : T →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) (Γ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)), Function.Injective A →
    LinearMap.range A = T → (∀ (v : EuclideanSpace ℝ (Fin n)) (hv : A v ∈ T), Γ v = L ⟨A v, hv⟩) →
    (LinearMap.adjoint L).normDet * A.normDet =
      (A ∘ₗ (LinearMap.ker Γ).subtype).normDet * (LinearMap.adjoint Γ).normDet := by
  intro n N m T A L Γ hA hT hΓ
  have hmem : ∀ v, A v ∈ T := fun v ↦ hT ▸ LinearMap.mem_range_self A v
  obtain ⟨A', hA'⟩ : ∃ A' : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] T, A' = A.codRestrict T hmem := ⟨_, rfl⟩
  have hA'v : ∀ v, (A' v : EuclideanSpace ℝ (Fin N)) = A v := fun v ↦ by rw [hA']; rfl
  have hbij : Function.Bijective A' := by
    refine ⟨fun v w h ↦ hA (by rw [← hA'v, ← hA'v, h]), ?_⟩
    rintro ⟨t, ht⟩
    obtain ⟨v, rfl⟩ : t ∈ LinearMap.range A := hT ▸ ht
    exact ⟨v, Subtype.ext (hA'v v)⟩
  have hΓA' : ∀ v, Γ v = L (A' v) := fun v ↦ by
    rw [hΓ v (hmem v)]
    exact congrArg L (Subtype.ext (hA'v v).symm)
  have hnA : A.normDet = A'.normDet := by
    rw [hA', LinearMap.normDet_codRestrict]
  obtain ⟨K, hK⟩ : ∃ K : Submodule ℝ (EuclideanSpace ℝ (Fin n)), K = LinearMap.ker Γ := ⟨_, rfl⟩
  rw [← hK]
  have hnAK : (A ∘ₗ K.subtype).normDet = (A' ∘ₗ K.subtype).normDet := by
    have hKT : ∀ k : K, (A ∘ₗ K.subtype) k ∈ T := fun k ↦ hmem k
    have h : A' ∘ₗ K.subtype = (A ∘ₗ K.subtype).codRestrict T hKT :=
      LinearMap.ext fun k ↦ Subtype.ext (hA'v k)
    rw [h, LinearMap.normDet_codRestrict]
  by_cases hsurj : Function.Surjective Γ
  · have hLsurj : Function.Surjective L := fun y ↦ by
      obtain ⟨v, hv⟩ := hsurj y
      exact ⟨A' v, (hΓA' v).symm.trans hv⟩
    rw [(normDet_adjoint_eq_normDet_comp_ker_orthogonal L).1 hLsurj,
      (normDet_adjoint_eq_normDet_comp_ker_orthogonal Γ).1 hsurj, ← hK]
    have hker : LinearMap.ker L = K.map A' := by
      rw [hK, show Γ = L ∘ₗ A' from LinearMap.ext hΓA', LinearMap.ker_comp,
        Submodule.map_comap_eq_of_surjective hbij.2]
    obtain ⟨W, hW⟩ : ∃ W : Submodule ℝ T, W = (LinearMap.ker L)ᗮ := ⟨_, rfl⟩
    rw [← hW]
    have hblock := normDet_eq_mul_normDet_block A' K W hbij (by rw [hW, hker])
    have hstep := normDet_comp_eq_mul_normDet A' L Γ K W hbij hΓA' hK hW
    rw [hnA, hblock, hnAK, hstep]
    ring
  · have hLsurj : ¬ Function.Surjective L := fun hL ↦ hsurj fun y ↦ by
      obtain ⟨t, ht⟩ := hL y
      obtain ⟨v, rfl⟩ := hbij.2 t
      exact ⟨v, (hΓA' v).trans ht⟩
    rw [(normDet_adjoint_eq_normDet_comp_ker_orthogonal L).2 hLsurj,
      (normDet_adjoint_eq_normDet_comp_ker_orthogonal Γ).2 hsurj, zero_mul, mul_zero]
private theorem c1_slice_image_countablyRectifiable : ∀ (m k N : ℕ) (D : Set (EuclideanSpace ℝ (Fin (m + k)))) (ψ : EuclideanSpace ℝ (Fin (m + k)) → EuclideanSpace ℝ (Fin N)) (G : EuclideanSpace ℝ (Fin (m + k)) → EuclideanSpace ℝ (Fin m)), 0 < k → IsOpen D → ContDiffOn ℝ 1 ψ D → ContDiff ℝ 1 G → ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))), CountablyRectifiable k (ψ '' (D ∩ G ⁻¹' {y})) := by
  intro m k N D ψ G hk hD hψ hG
  filter_upwards [ae_slice_measure_zero_of_fderiv_not_surjective m k G hk hG] with y hy
  have hsplit : ψ '' (D ∩ G ⁻¹' {y}) ⊆
      ⋃₀ {ψ '' (D ∩ {u | Function.Surjective (fderiv ℝ G u)} ∩ G ⁻¹' {y}),
        ψ '' (D ∩ ({u | ¬ Function.Surjective (fderiv ℝ G u)} ∩ G ⁻¹' {y}))} := by
    rw [sUnion_pair]
    rintro _ ⟨u, ⟨huD, huy⟩, rfl⟩
    by_cases hu : Function.Surjective (fderiv ℝ G u)
    · exact Or.inl ⟨u, ⟨⟨huD, hu⟩, huy⟩, rfl⟩
    · exact Or.inr ⟨u, ⟨huD, hu, huy⟩, rfl⟩
  refine (countablyRectifiable_sUnion
    ((countable_singleton _).insert _) ?_).mono hsplit
  rintro S (rfl | rfl)
  · exact c1_regular_slice_image_countablyRectifiable m k N D ψ G y hD hψ hG
  · exact countablyRectifiable_of_measure_zero
      (euclideanHausdorffMeasure_image_eq_zero_of_locallyLipschitzOn (m + k) N k D _ ψ
        (hψ.locallyLipschitzOn_of_isOpen hD) inter_subset_left
        (measure_mono_null inter_subset_right hy))
private theorem exists_lipschitz_open_chart_cover : ∀ (n N m : ℕ) (M U N₀ : Set (EuclideanSpace ℝ (Fin N))) (S : ℕ → Set (EuclideanSpace ℝ (Fin N))) (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m)), IsOpen U → M ⊆ U → LocallyLipschitzOn U f → (∀ i, IsC1EmbeddedSubmanifold n (S i)) → M ⊆ N₀ ∪ ⋃ i, S i → ∃ (D : ℕ → Set (EuclideanSpace ℝ (Fin n))) (ψ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)), (∀ α, IsOpen (D α)) ∧ (∀ α, ContDiffOn ℝ 1 (ψ α) (D α)) ∧ (∀ α, InjOn (ψ α) (D α)) ∧ (∀ α, ∃ K, LipschitzOnWith K (ψ α) (D α)) ∧ (∀ α, ∀ u ∈ D α, Function.Injective (fderiv ℝ (ψ α) u)) ∧ (∀ α, ∃ K, LipschitzOnWith K (f ∘ ψ α) (D α)) ∧ M ⊆ N₀ ∪ ⋃ α, ψ α '' D α := by
  intro n N m M U N₀ S f hU hMU hf hS hcov
  classical
  choose! V W ψ hyW hVo hWo hψC hψinj hψim hψprop hψD using fun i (y : EuclideanSpace ℝ (Fin N)) (hy : y ∈ S i) =>
    (hS i).2 y hy
  clear hψprop
  choose T hTS hTc hTW using fun i ↦
    TopologicalSpace.isOpen_biUnion_countable (S i) (W i) (fun y hy ↦ hWo i y hy)
  obtain ⟨𝔅, h𝔅c, -, h𝔅⟩ := TopologicalSpace.exists_countable_basis (EuclideanSpace ℝ (Fin n))
  obtain ⟨Good, hGood⟩ : ∃ Good : Set (EuclideanSpace ℝ (Fin n)) × (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) → Prop, ∀ p, Good p ↔
      (IsOpen p.1 ∧ ContDiffOn ℝ 1 p.2 p.1 ∧ InjOn p.2 p.1 ∧ (∃ K, LipschitzOnWith K p.2 p.1) ∧
        (∀ u ∈ p.1, Function.Injective (fderiv ℝ p.2 u)) ∧
        ∃ K, LipschitzOnWith K (f ∘ p.2) p.1) := ⟨_, fun _ ↦ Iff.rfl⟩
  have hQc : (insert ((∅ : Set (EuclideanSpace ℝ (Fin n))), (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)))
      (⋃ i, ⋃ y ∈ T i, (fun B ↦ (B, ψ i y)) '' 𝔅)).Countable :=
    (countable_iUnion fun i ↦ (hTc i).biUnion fun y _ ↦ h𝔅c.image _).insert _
  have hPne : {p ∈ insert ((∅ : Set (EuclideanSpace ℝ (Fin n))), (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)))
      (⋃ i, ⋃ y ∈ T i, (fun B ↦ (B, ψ i y)) '' 𝔅) | Good p}.Nonempty :=
    ⟨(∅, 0), mem_insert _ _, (hGood _).mpr ⟨isOpen_empty, contDiffOn_empty, injOn_empty _,
      ⟨0, lipschitzOnWith_empty _ _⟩, fun _ h ↦ h.elim, ⟨0, lipschitzOnWith_empty _ _⟩⟩⟩
  obtain ⟨g, hg⟩ := (hQc.mono (sep_subset _ _)).exists_eq_range hPne
  have hgG : ∀ α, Good (g α) := by
    intro α
    have h : g α ∈ range g := mem_range_self α
    rw [← hg] at h
    exact h.2
  refine ⟨fun α ↦ (g α).1, fun α ↦ (g α).2, fun α ↦ ((hGood _).mp (hgG α)).1,
    fun α ↦ ((hGood _).mp (hgG α)).2.1, fun α ↦ ((hGood _).mp (hgG α)).2.2.1,
    fun α ↦ ((hGood _).mp (hgG α)).2.2.2.1, fun α ↦ ((hGood _).mp (hgG α)).2.2.2.2.1,
    fun α ↦ ((hGood _).mp (hgG α)).2.2.2.2.2, ?_⟩
  intro x hx
  rcases hcov hx with hx0 | hxS
  · exact Or.inl hx0
  right
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hxS
  have hxW : x ∈ ⋃ y ∈ T i, W i y := by
    rw [hTW]
    exact mem_biUnion hxi (hyW i x hxi)
  obtain ⟨y, hyT, hxy⟩ := mem_iUnion₂.mp hxW
  have hy : y ∈ S i := hTS i hyT
  have hxU : x ∈ U := hMU hx
  obtain ⟨u, hu, rfl⟩ : x ∈ ψ i y '' V i y := by
    rw [hψim i y hy]
    exact ⟨hxy, hxi⟩
  obtain ⟨K, t, ht, hKt⟩ := hf hxU
  rw [hU.nhdsWithin_eq hxU] at ht
  obtain ⟨s, hs, hst⟩ := Metric.mem_nhds_iff.mp ht
  have hcont : ContinuousAt (ψ i y) u :=
    (hψC i y hy).continuousOn.continuousAt ((hVo i y hy).mem_nhds hu)
  obtain ⟨δ₁, hδ₁, hδ₁s⟩ := Metric.continuousAt_iff.mp hcont s hs
  obtain ⟨δ₂, hδ₂, hδ₂V⟩ := Metric.isOpen_iff.mp (hVo i y hy) u hu
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have hr0 : 0 < min δ₁ δ₂ / 2 := half_pos hδ
  have hrδ : ∀ v ∈ Metric.closedBall u (min δ₁ δ₂ / 2), dist v u < δ₁ ∧ dist v u < δ₂ :=
    fun v hv ↦ lt_min_iff.mp ((Metric.mem_closedBall.mp hv).trans_lt (half_lt_self hδ))
  have hBV : Metric.closedBall u (min δ₁ δ₂ / 2) ⊆ V i y :=
    fun v hv ↦ hδ₂V (Metric.mem_ball.mpr (hrδ v hv).2)
  obtain ⟨L, hL⟩ := ((hψC i y hy).mono hBV).exists_lipschitzOnWith one_ne_zero
    (convex_closedBall u _) (isCompact_closedBall u _)
  obtain ⟨B, hB𝔅, huB, hBball⟩ :=
    h𝔅.exists_subset_of_mem_open (Metric.mem_ball_self hr0) Metric.isOpen_ball
  have hBcl : B ⊆ Metric.closedBall u (min δ₁ δ₂ / 2) :=
    hBball.trans Metric.ball_subset_closedBall
  have hBP : (B, ψ i y) ∈ {p ∈ insert ((∅ : Set (EuclideanSpace ℝ (Fin n))), (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)))
      (⋃ i, ⋃ y ∈ T i, (fun B ↦ (B, ψ i y)) '' 𝔅) | Good p} := by
    refine ⟨mem_insert_of_mem _ (mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨y, hyT, B, hB𝔅, rfl⟩⟩),
      (hGood _).mpr ⟨h𝔅.isOpen hB𝔅, (hψC i y hy).mono (hBcl.trans hBV),
        (hψinj i y hy).mono (hBcl.trans hBV), ⟨L, hL.mono hBcl⟩,
        fun v hv ↦ hψD i y hy v (hBV (hBcl hv)), ⟨K * L, hKt.comp (hL.mono hBcl) ?_⟩⟩⟩
    intro v hv
    exact hst (Metric.mem_ball.mpr (hδ₁s (hrδ v (hBcl hv)).1))
  rw [hg] at hBP
  obtain ⟨α, hα⟩ := hBP
  refine mem_iUnion.mpr ⟨α, ?_⟩
  change ψ i y u ∈ (g α).2 '' (g α).1
  rw [hα]
  exact mem_image_of_mem _ huB
private theorem lipschitzOn_open_c1_first_order_agreement : ∀ (n m : ℕ), (∀ (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (K : ℝ≥0), LipschitzWith K F → ∀ ε : ℝ≥0∞, 0 < ε → ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m), ContDiff ℝ 1 g ∧ volume {x | F x ≠ g x ∨ fderiv ℝ F x ≠ fderiv ℝ g x} < ε) → ∀ (D : Set (EuclideanSpace ℝ (Fin n))) (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)), IsOpen D → (∃ K, LipschitzOnWith K h D) → ∃ (G : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (E : ℕ → Set (EuclideanSpace ℝ (Fin n))), (∀ i, ContDiff ℝ 1 (G i)) ∧ (∀ i, MeasurableSet (E i)) ∧ (∀ i, E i ⊆ D) ∧ (∀ i, ∀ u ∈ E i, h u = G i u ∧ HasFDerivAt h (fderiv ℝ (G i) u) u) ∧ volume (D \ ⋃ i, E i) = 0 := by
  intro n m hC1 D h hD ⟨K, hK⟩
  obtain ⟨ht, htL, hteq⟩ := hK.extend_finite_dimension
  have hε : ∀ i : ℕ, (0 : ℝ≥0∞) < ((i + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun i ↦
    ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)
  choose G hGC hGv using fun i : ℕ ↦ hC1 ht _ htL _ (hε i)
  refine ⟨G, fun i ↦ D ∩ {u | DifferentiableAt ℝ ht u} ∩ {u | ht u = G i u} ∩
    {u | fderiv ℝ ht u = fderiv ℝ (G i) u}, hGC, fun i ↦ ?_, fun i u hu ↦ hu.1.1.1, ?_, ?_⟩
  · exact ((hD.measurableSet.inter (measurableSet_of_differentiableAt ℝ ht)).inter
      (isClosed_eq htL.continuous (hGC i).continuous).measurableSet).inter
      (measurableSet_eq_fun (measurable_fderiv ℝ ht) (measurable_fderiv ℝ (G i)))
  · rintro i u ⟨⟨⟨huD, hud⟩, hueq⟩, hufd⟩
    refine ⟨(hteq huD).trans hueq, ?_⟩
    rw [← hufd]
    exact hud.hasFDerivAt.congr_of_eventuallyEq (eventuallyEq_of_mem (hD.mem_nhds huD) hteq)
  · have hdiff : volume {u | ¬ DifferentiableAt ℝ ht u} = 0 :=
      ae_iff.1 (htL.ae_differentiableAt (μ := volume))
    have hbad : volume (⋂ i, {x | ht x ≠ G i x ∨ fderiv ℝ ht x ≠ fderiv ℝ (G i) x}) = 0 :=
      nonpos_iff_eq_zero.1 (ge_of_tendsto'
        (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
        fun i ↦ (measure_mono (iInter_subset _ i)).trans (hGv i).le)
    refine measure_mono_null ?_ (measure_union_null hdiff hbad)
    rintro u ⟨huD, huE⟩
    by_cases hud : DifferentiableAt ℝ ht u
    · refine Or.inr (mem_iInter.2 fun i ↦ ?_)
      by_contra hcon
      exact huE (mem_iUnion.2 ⟨i, ⟨⟨huD, hud⟩, not_not.1 fun h₁ ↦ hcon (Or.inl h₁)⟩,
        not_not.1 fun h₂ ↦ hcon (Or.inr h₂)⟩)
    · exact Or.inl hud
private theorem exists_rectifiable_c1_chart_pieces : (∀ (n p : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (K : ℝ≥0), LipschitzWith K f → ∀ ε : ℝ≥0∞, 0 < ε → ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p), ContDiff ℝ 1 g ∧ volume {x | f x ≠ g x ∨ fderiv ℝ f x ≠ fderiv ℝ g x} < ε) → ∀ (n ℓ m : ℕ) (M U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (f : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin m)), CountablyRectifiable n M → IsOpen U → M ⊆ U → LocallyLipschitzOn U f → ∃ (D : ℕ → Set (EuclideanSpace ℝ (Fin n))) (ψ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + ℓ))) (G : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (E : ℕ → Set (EuclideanSpace ℝ (Fin n))), (∀ j, IsOpen (D j)) ∧ (∀ j, ContDiffOn ℝ 1 (ψ j) (D j)) ∧ (∀ j, InjOn (ψ j) (D j)) ∧ (∀ j, ∃ K, LipschitzOnWith K (ψ j) (D j)) ∧ (∀ j, ∀ u ∈ D j, Function.Injective (fderiv ℝ (ψ j) u)) ∧ (∀ j, ContDiff ℝ 1 (G j)) ∧ (∀ j, MeasurableSet (E j)) ∧ (∀ j, E j ⊆ D j) ∧ (∀ j, ∀ u ∈ E j, f (ψ j u) = G j u ∧ HasFDerivAt (f ∘ ψ j) (fderiv ℝ (G j) u) u) ∧ μHE[n] (M \ ⋃ j, ψ j '' E j) = 0 := by
  intro hC1 n ℓ m M U f hM hU hMU hf
  obtain ⟨N₀, S, hN₀, hS, hcov⟩ := (countablyRectifiable_iff_submanifold_cover n ℓ M).1 hM
  obtain ⟨D, ψ, hDo, hψC, hψinj, hψL, hψD, hfψL, hMcov⟩ :=
    exists_lipschitz_open_chart_cover n (n + ℓ) m M U N₀ S f hU hMU hf hS hcov
  choose G E hGC hEm hED hEagr hEnull using fun α ↦
    lipschitzOn_open_c1_first_order_agreement n m (hC1 n m) (D α) (f ∘ ψ α) (hDo α)
      (hfψL α)
  refine ⟨fun j ↦ D j.unpair.1, fun j ↦ ψ j.unpair.1, fun j ↦ G j.unpair.1 j.unpair.2,
    fun j ↦ E j.unpair.1 j.unpair.2, fun j ↦ hDo _, fun j ↦ hψC _, fun j ↦ hψinj _,
    fun j ↦ hψL _, fun j ↦ hψD _, fun j ↦ hGC _ _, fun j ↦ hEm _ _, fun j ↦ hED _ _,
    fun j ↦ hEagr _ _, ?_⟩
  have hnull : ∀ α, μHE[n] (ψ α '' (D α \ ⋃ i, E α i)) = 0 := by
    intro α
    obtain ⟨K, hK⟩ := hψL α
    refine nonpos_iff_eq_zero.1 ?_
    calc μHE[n] (ψ α '' (D α \ ⋃ i, E α i))
        ≤ (K : ℝ≥0∞) ^ n * μHE[n] (D α \ ⋃ i, E α i) :=
          LipschitzOnWith.euclideanHausdorffMeasure_image_le n
            (hK.mono sdiff_subset)
      _ = 0 := by rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, hEnull α, mul_zero]
  refine measure_mono_null ?_ (measure_union_null hN₀ (measure_iUnion_null hnull))
  rintro x ⟨hxM, hxE⟩
  rcases hMcov hxM with hx0 | hxD
  · exact Or.inl hx0
  obtain ⟨α, u, huD, rfl⟩ := mem_iUnion.1 hxD
  refine Or.inr (mem_iUnion.2 ⟨α, u, ⟨huD, fun huE ↦ ?_⟩, rfl⟩)
  obtain ⟨i, hi⟩ := mem_iUnion.1 huE
  refine hxE (mem_iUnion.2 ⟨Nat.pair α i, ?_⟩)
  simp only [Nat.unpair_pair]
  exact mem_image_of_mem _ hi
private theorem chart_coarea_jacobian_identification : ∀ (n N m : ℕ) (M : Set (EuclideanSpace ℝ (Fin N)))
    (θ : EuclideanSpace ℝ (Fin N) → ℝ) (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin N)) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin N)) (Γ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)),
    θ x ≠ 0 → Function.Injective A →
    HasWeightedApproximateTangentSpaceAt n M θ x (LinearMap.range A.toLinearMap) →
    (∀ w : EuclideanSpace ℝ (Fin n), HasLineDerivAt ℝ f (Γ w) x (A w)) →
    approxTangentPlane n M θ x = LinearMap.range A.toLinearMap ∧
    (∃ L : ↥(LinearMap.range A.toLinearMap) →L[ℝ] EuclideanSpace ℝ (Fin m),
      HasTangentialDifferentialAt (LinearMap.range A.toLinearMap) f x L) ∧
    coareaJacobianOf (approxTangentPlane n M θ x) f x * A.toLinearMap.normDet =
      (A.toLinearMap ∘ₗ (LinearMap.ker Γ.toLinearMap).subtype).normDet *
        (LinearMap.adjoint Γ.toLinearMap).normDet := by
  intro n N m M θ f x A Γ hθ hA hT hΓ
  set T : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := LinearMap.range A.toLinearMap
  have hplane : approxTangentPlane n M θ x = T := by
    have h : ∃ P : Submodule ℝ (EuclideanSpace ℝ (Fin N)), HasWeightedApproximateTangentSpaceAt n M θ x P := ⟨T, hT⟩
    rw [approxTangentPlane, dite_eq_left h]
    exact HasWeightedApproximateTangentSpaceAt.unique hθ
      h.choose_spec hT
  let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] T := LinearEquiv.ofInjective A.toLinearMap hA
  have he : ∀ w : EuclideanSpace ℝ (Fin n), (e w : EuclideanSpace ℝ (Fin N)) = A w := fun _ ↦ rfl
  obtain ⟨L, hLe⟩ : ∃ L : T →L[ℝ] EuclideanSpace ℝ (Fin m), ∀ w : EuclideanSpace ℝ (Fin n), L (e w) = Γ w :=
    ⟨LinearMap.toContinuousLinearMap (Γ.toLinearMap ∘ₗ e.symm.toLinearMap), fun w ↦ by simp⟩
  have hL : HasTangentialDifferentialAt T f x L := by
    intro τ
    obtain ⟨w, rfl⟩ := e.surjective τ
    rw [hLe, he]
    exact hΓ w
  have hdiff : tangentialDifferential T f x = L := by
    have h : ∃ L' : T →L[ℝ] EuclideanSpace ℝ (Fin m), HasTangentialDifferentialAt T f x L' := ⟨L, hL⟩
    rw [tangentialDifferential, dite_eq_left h]
    exact ContinuousLinearMap.ext fun τ ↦ (h.choose_spec τ).unique (hL τ)
  refine ⟨hplane, ⟨L, hL⟩, ?_⟩
  rw [coareaJacobianOf, hplane, hdiff, Rectifiable.coareaJacobian]
  refine normDet_chain_rule n N m T A.toLinearMap L.toLinearMap Γ.toLinearMap
    hA rfl fun v hv ↦ ?_
  change Γ v = L ⟨A v, hv⟩
  rw [show (⟨A v, hv⟩ : T) = e v from Subtype.ext (he v).symm, hLe]
private theorem chart_piece_coarea_formula : (∀ (n ℓ p : ℕ) (M U : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
    (θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ) (f : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin p)) (V : Set (EuclideanSpace ℝ (Fin n))) (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + ℓ))),
    NullMeasurableSet M μHE[n] → IsPositiveLocallyIntegrableWeight n M θ → IsOpen U → M ⊆ U →
    LocallyLipschitzOn U f → IsOpen V → ContDiffOn ℝ 1 ψ V →
    (∀ u ∈ V, Function.Injective (fderiv ℝ ψ u)) →
    ∀ᵐ u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), u ∈ V → ψ u ∈ M →
      HasWeightedApproximateTangentSpaceAt n M θ (ψ u)
          (LinearMap.range (fderiv ℝ ψ u).toLinearMap) ∧
        DifferentiableAt ℝ (f ∘ ψ) u ∧
        ∀ w : EuclideanSpace ℝ (Fin n), HasLineDerivAt ℝ f (fderiv ℝ (f ∘ ψ) u w) (ψ u) (fderiv ℝ ψ u w)) →
    ∀ (m k ℓ : ℕ) (M U : Set (EuclideanSpace ℝ (Fin (m + k + ℓ)))) (θ : EuclideanSpace ℝ (Fin (m + k + ℓ)) → ℝ)
      (f : EuclideanSpace ℝ (Fin (m + k + ℓ)) → EuclideanSpace ℝ (Fin m)) (D E : Set (EuclideanSpace ℝ (Fin (m + k)))) (ψ : EuclideanSpace ℝ (Fin (m + k)) → EuclideanSpace ℝ (Fin (m + k + ℓ)))
      (G : EuclideanSpace ℝ (Fin (m + k)) → EuclideanSpace ℝ (Fin m)),
      0 < k → NullMeasurableSet M μHE[m + k] → IsPositiveLocallyIntegrableWeight (m + k) M θ →
      IsOpen U → M ⊆ U → LocallyLipschitzOn U f → IsOpen D → ContDiffOn ℝ 1 ψ D → InjOn ψ D →
      (∃ K, LipschitzOnWith K ψ D) → (∀ u ∈ D, Function.Injective (fderiv ℝ ψ u)) →
      ContDiff ℝ 1 G → MeasurableSet E → E ⊆ D →
      (∀ u ∈ E, f (ψ u) = G u ∧ HasFDerivAt (f ∘ ψ) (fderiv ℝ G u) u) →
      ∀ B ⊆ ψ '' E ∩ M, MeasurableSet B → ∀ φ : EuclideanSpace ℝ (Fin (m + k + ℓ)) → ℝ≥0∞, Measurable φ →
        AEMeasurable (fun y : EuclideanSpace ℝ (Fin m) ↦ ∫⁻ x in B ∩ f ⁻¹' {y}, φ x ∂μHE[k]) volume ∧
          ∫⁻ x in B, φ x * ENNReal.ofReal (coareaJacobianOf (approxTangentPlane (m + k) M θ x) f x)
              ∂μHE[m + k] =
            ∫⁻ y, (∫⁻ x in B ∩ f ⁻¹' {y}, φ x ∂μHE[k]) ∂volume := by
  intro hCT m k ℓ M U θ f D E ψ G hk hM hθ hU hMU hf hD hψ hψinj _ hψD hG hE hED hEG
    B hB hBm φ hφ
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨Subsingleton.measurable.aemeasurable, ?_⟩
    have hslice : ∀ y : EuclideanSpace ℝ (Fin 0), B ∩ f ⁻¹' {y} = B := fun y ↦
      inter_eq_left.2 fun x _ ↦ Subsingleton.elim (f x) y
    have hJ : ∀ x, coareaJacobianOf (approxTangentPlane (0 + k) M θ x) f x = 1 := fun x ↦
      LinearMap.normDet_of_subsingleton _
    have hμ : (μHE[0 + k] : Measure (EuclideanSpace ℝ (Fin (0 + k + ℓ)))) = μHE[k] :=
      congrArg (fun d ↦ (μHE[d] : Measure (EuclideanSpace ℝ (Fin (0 + k + ℓ))))) (Nat.zero_add k)
    simp only [hslice, hJ, hμ, ENNReal.ofReal_one, mul_one, lintegral_const,
      volume_euclideanSpace_eq_dirac, measure_univ]
  set B' : Set (EuclideanSpace ℝ (Fin (m + k))) := E ∩ ψ ⁻¹' B with hB'
  have hB'D : B' ⊆ D := inter_subset_left.trans hED
  have hB'm : MeasurableSet B' := by
    have h := hE.subtype_image (((hψ.continuousOn.mono hED).domRestrict.measurable) hBm)
    rwa [domRestrict_eq, preimage_comp, Subtype.image_preimage_coe] at h
  have himage : ψ '' B' = B := by
    rw [hB', image_inter_preimage]
    exact inter_eq_right.2 fun x hx ↦ (hB hx).1
  have hslice : ∀ y, ψ '' (B' ∩ G ⁻¹' {y}) = B ∩ f ⁻¹' {y} := by
    intro y
    ext x
    constructor
    · rintro ⟨u, ⟨⟨huE, hux⟩, huy⟩, rfl⟩
      refine ⟨hux, ?_⟩
      rw [mem_preimage, (hEG u huE).1]
      exact huy
    · rintro ⟨hxB, hxy⟩
      obtain ⟨u, huE, rfl⟩ := (hB hxB).1
      refine ⟨u, ⟨⟨huE, hxB⟩, ?_⟩, rfl⟩
      rw [mem_preimage, ← (hEG u huE).1]
      exact hxy
  obtain ⟨hmeas, hc1⟩ := c1_parametric_coarea_formula m k (m + k + ℓ) D ψ G hm hk hD
    hψ hψinj hG B' hB'D hB'm φ hφ
  simp only [hslice] at hmeas hc1
  refine ⟨hmeas, ?_⟩
  rw [← hc1]
  have hndcont : Continuous fun L : EuclideanSpace ℝ (Fin (m + k)) →L[ℝ] EuclideanSpace ℝ (Fin (m + k + ℓ)) ↦ L.toLinearMap.normDet := by
    have h1 : Continuous (fun L : EuclideanSpace ℝ (Fin (m + k)) →L[ℝ] EuclideanSpace ℝ (Fin (m + k + ℓ)) ↦
        ContinuousLinearMap.adjoint L ∘L L) :=
      ContinuousLinearMap.adjoint.continuous.clm_comp continuous_id
    have h2 : Continuous (fun L : EuclideanSpace ℝ (Fin (m + k)) →L[ℝ] EuclideanSpace ℝ (Fin (m + k + ℓ)) ↦
        Real.sqrt (ContinuousLinearMap.adjoint L ∘L L).det) :=
      Real.continuous_sqrt.comp (ContinuousLinearMap.continuous_det.comp h1)
    refine h2.congr fun L ↦ ?_
    rw [← ContinuousLinearMap.normDet_sq L]
    exact Real.sqrt_sq (LinearMap.normDet_nonneg _)
  have hwm : Measurable fun u ↦ ENNReal.ofReal (fderiv ℝ ψ u).toLinearMap.normDet :=
    ENNReal.measurable_ofReal.comp (hndcont.measurable.comp (measurable_fderiv ℝ ψ))
  have hemb : MeasurableEmbedding (B'.domRestrict ψ) :=
    ContinuousOn.measurableEmbedding hB'm (hψ.continuousOn.mono hB'D) (hψinj.mono hB'D)
  have hmap : Measure.map (B'.domRestrict ψ) (Measure.comap Subtype.val
      (volume.withDensity fun u ↦ ENNReal.ofReal (fderiv ℝ ψ u).toLinearMap.normDet)) =
      (μHE[m + k] : Measure (EuclideanSpace ℝ (Fin (m + k + ℓ)))).restrict B := by
    ext T hT
    have hS : Subtype.val '' (B'.domRestrict ψ ⁻¹' T) = B' ∩ ψ ⁻¹' T := by
      rw [domRestrict_eq, preimage_comp, Subtype.image_preimage_coe]
    have hSm : MeasurableSet (B' ∩ ψ ⁻¹' T) := hS ▸ hB'm.subtype_image (hemb.measurable hT)
    have hTB : T ∩ B = ψ '' (B' ∩ ψ ⁻¹' T) := by rw [image_inter_preimage, himage, inter_comm]
    have h := lintegral_image_eq_lintegral_mul_normDet (m + k) (m + k + ℓ) D ψ hD hψ hψinj
      (B' ∩ ψ ⁻¹' T) (inter_subset_left.trans hB'D) hSm 1
    simp only [Pi.one_apply, one_mul, setLIntegral_one] at h
    rw [hemb.map_apply, comap_subtype_coe_apply hB'm, hS, withDensity_apply _ hSm,
      Measure.restrict_apply hT, hTB, h]
  have harea : ∫⁻ x in B, φ x * ENNReal.ofReal
        (coareaJacobianOf (approxTangentPlane (m + k) M θ x) f x) ∂μHE[m + k] =
      ∫⁻ u in B', ENNReal.ofReal (fderiv ℝ ψ u).toLinearMap.normDet * (φ (ψ u) *
        ENNReal.ofReal (coareaJacobianOf (approxTangentPlane (m + k) M θ (ψ u)) f (ψ u))) := by
    rw [← hmap, hemb.lintegral_map]
    simp only [domRestrict_apply]
    rw [lintegral_subtype_comap hB'm (fun u ↦ φ (ψ u) *
        ENNReal.ofReal (coareaJacobianOf (approxTangentPlane (m + k) M θ (ψ u)) f (ψ u))),
      setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ hwm _ hB'm
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    rfl
  rw [harea]
  refine setLIntegral_congr_fun_ae hB'm ?_
  filter_upwards [hCT (m + k) ℓ m M U θ f D ψ hM hθ hU hMU hf hD hψ hψD] with u hu huB'
  have huM : ψ u ∈ M := (hB huB'.2).2
  obtain ⟨htan, -, hline⟩ := hu (hB'D huB') huM
  rw [(hEG u huB'.1).2.fderiv] at hline
  have hJ := (chart_coarea_jacobian_identification (m + k) (m + k + ℓ) m M θ f (ψ u)
    (fderiv ℝ ψ u) (fderiv ℝ G u) (hθ.2.1 _ huM).ne' (hψD u (hB'D huB')) htan hline).2.2
  have hJ0 : 0 ≤ coareaJacobianOf (approxTangentPlane (m + k) M θ (ψ u)) f (ψ u) :=
    LinearMap.normDet_nonneg _
  rw [← hJ, ENNReal.ofReal_mul hJ0]
  ring
private theorem gluing_of_pieces : ∀ (N n m k : ℕ) (U M : Set (EuclideanSpace ℝ (Fin N))) (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) (S : ℕ → Set (EuclideanSpace ℝ (Fin N))), IsOpen U → M ⊆ U → ContinuousOn f U →
    (∀ Z ⊆ M, μHE[n] Z = 0 → ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))), μHE[k] (Z ∩ f ⁻¹' {y}) = 0) →
    (∀ j, MeasurableSet (S j)) → μHE[n] (M \ ⋃ j, S j) = 0 →
    (∀ j, ∀ B ⊆ S j, MeasurableSet B → ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ≥0∞, Measurable φ →
      AEMeasurable (fun y : EuclideanSpace ℝ (Fin m) ↦ ∫⁻ x in B ∩ f ⁻¹' {y}, φ x ∂μHE[k]) volume ∧
        ∫⁻ x in B, φ x * w x ∂μHE[n] = ∫⁻ y, (∫⁻ x in B ∩ f ⁻¹' {y}, φ x ∂μHE[k]) ∂volume) →
    ∀ A ⊆ M, NullMeasurableSet A μHE[n] → ∀ g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞,
      AEMeasurable g ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict A) →
      ∫⁻ x in A, g x * w x ∂μHE[n] = ∫⁻ y, (∫⁻ x in A ∩ f ⁻¹' {y}, g x ∂μHE[k]) ∂volume := by
  intro N n m k U M f w S hU hMU hf hNS hS hcov hloc A hAM hA g hg
  have hg'm : Measurable (hg.mk g) := hg.measurable_mk
  have hgg' : g =ᵐ[(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict A] hg.mk g := hg.ae_eq_mk
  obtain ⟨A', hA'A, hA'm, hA'ae⟩ := hA.exists_measurable_subset_ae_eq
  have hTm : ∀ j, MeasurableSet (disjointed (fun j ↦ A' ∩ S j) j) :=
    MeasurableSet.disjointed fun j ↦ hA'm.inter (hS j)
  have hTd := disjoint_disjointed fun j ↦ A' ∩ S j
  have hTS : ∀ j, disjointed (fun j ↦ A' ∩ S j) j ⊆ S j :=
    fun j ↦ (disjointed_subset _ j).trans inter_subset_right
  have hTU : ⋃ j, disjointed (fun j ↦ A' ∩ S j) j = A' ∩ ⋃ j, S j := by
    rw [iUnion_disjointed, inter_iUnion]
  have hA''A : ⋃ j, disjointed (fun j ↦ A' ∩ S j) j ⊆ A := by
    rw [hTU]
    exact inter_subset_left.trans hA'A
  have hZ : μHE[n] (A \ ⋃ j, disjointed (fun j ↦ A' ∩ S j) j) = 0 := by
    have hsub : A \ ⋃ j, disjointed (fun j ↦ A' ∩ S j) j ⊆ (A \ A') ∪ (M \ ⋃ j, S j) := by
      intro x hx
      rw [hTU] at hx
      by_cases hx' : x ∈ A'
      · exact Or.inr ⟨hAM hx.1, fun hxS ↦ hx.2 ⟨hx', hxS⟩⟩
      · exact Or.inl ⟨hx.1, hx'⟩
    exact measure_mono_null hsub (measure_union_null (ae_eq_set.1 hA'ae).2 hcov)
  have hA''ae : A =ᵐ[(μHE[n] : Measure (EuclideanSpace ℝ (Fin N)))] ⋃ j, disjointed (fun j ↦ A' ∩ S j) j := by
    rw [ae_eq_set, sdiff_eq_empty.2 hA''A]
    exact ⟨hZ, measure_empty⟩
  have hL : ∫⁻ x in A, g x * w x ∂μHE[n] =
      ∑' j, ∫⁻ x in disjointed (fun j ↦ A' ∩ S j) j, hg.mk g x * w x ∂μHE[n] := by
    calc ∫⁻ x in A, g x * w x ∂μHE[n] = ∫⁻ x in A, hg.mk g x * w x ∂μHE[n] := by
          refine lintegral_congr_ae ?_
          filter_upwards [hgg'] with x hx
          rw [hx]
      _ = ∫⁻ x in ⋃ j, disjointed (fun j ↦ A' ∩ S j) j, hg.mk g x * w x ∂μHE[n] :=
          setLIntegral_congr hA''ae
      _ = ∑' j, ∫⁻ x in disjointed (fun j ↦ A' ∩ S j) j, hg.mk g x * w x ∂μHE[n] :=
          lintegral_iUnion hTm hTd _
  have hpiece := fun j ↦ hloc j _ (hTS j) (hTm j) (hg.mk g) hg'm
  have hsum : ∑' j, ∫⁻ x in disjointed (fun j ↦ A' ∩ S j) j, hg.mk g x * w x ∂μHE[n] =
      ∫⁻ y, ∑' j, ∫⁻ x in disjointed (fun j ↦ A' ∩ S j) j ∩ f ⁻¹' {y}, hg.mk g x ∂μHE[k]
        ∂volume := by
    rw [lintegral_tsum fun j ↦ (hpiece j).1]
    exact tsum_congr fun j ↦ (hpiece j).2
  have hslice : ∀ y : EuclideanSpace ℝ (Fin m), MeasurableSet (U ∩ f ⁻¹' {y}) := by
    intro y
    have hopen : IsOpen (U ∩ f ⁻¹' {y}ᶜ) := hf.isOpen_inter_preimage hU isOpen_compl_singleton
    have heq : U ∩ f ⁻¹' {y} = U \ (U ∩ f ⁻¹' {y}ᶜ) := by
      ext x
      simp only [mem_inter_iff, Set.mem_sdiff, mem_preimage, mem_compl_iff, mem_singleton_iff]
      tauto
    rw [heq]
    exact hU.measurableSet.diff hopen.measurableSet
  have hTslice : ∀ j (y : EuclideanSpace ℝ (Fin m)), MeasurableSet (disjointed (fun j ↦ A' ∩ S j) j ∩ f ⁻¹' {y}) := by
    intro j y
    have hTU' : disjointed (fun j ↦ A' ∩ S j) j ⊆ U :=
      fun x hx ↦ hMU (hAM (hA''A (mem_iUnion.2 ⟨j, hx⟩)))
    rw [← inter_eq_left.2 hTU', inter_assoc]
    exact (hTm j).inter (hslice y)
  have hsumslice : ∀ y : EuclideanSpace ℝ (Fin m),
      ∑' j, ∫⁻ x in disjointed (fun j ↦ A' ∩ S j) j ∩ f ⁻¹' {y}, hg.mk g x ∂μHE[k] =
        ∫⁻ x in (⋃ j, disjointed (fun j ↦ A' ∩ S j) j) ∩ f ⁻¹' {y}, hg.mk g x ∂μHE[k] := by
    intro y
    rw [iUnion_inter]
    exact (lintegral_iUnion (fun j ↦ hTslice j y)
      (fun i j hij ↦ Disjoint.mono inter_subset_left inter_subset_left (hTd hij)) _).symm
  have hY : μHE[n] {x | x ∈ A ∧ g x ≠ hg.mk g x} = 0 := by
    have h := (ae_restrict_iff'₀ hA).1 hgg'
    rw [ae_iff] at h
    refine measure_mono_null (fun x hx ↦ ?_) h
    simp only [mem_ofPred_eq, not_imp]
    exact hx
  have hae : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
      ∫⁻ x in (⋃ j, disjointed (fun j ↦ A' ∩ S j) j) ∩ f ⁻¹' {y}, hg.mk g x ∂μHE[k] =
        ∫⁻ x in A ∩ f ⁻¹' {y}, g x ∂μHE[k] := by
    filter_upwards [hNS _ (fun x hx ↦ hAM hx.1) hZ, hNS _ (fun x hx ↦ hAM hx.1) hY]
      with y hZy hYy
    have hset : (⋃ j, disjointed (fun j ↦ A' ∩ S j) j) ∩ f ⁻¹' {y}
        =ᵐ[(μHE[k] : Measure (EuclideanSpace ℝ (Fin N)))] A ∩ f ⁻¹' {y} := by
      rw [ae_eq_set, sdiff_eq_empty.2 (inter_subset_inter_left _ hA''A)]
      refine ⟨measure_empty, measure_mono_null (fun x hx ↦ ?_) hZy⟩
      exact ⟨⟨hx.1.1, fun h ↦ hx.2 ⟨h, hx.1.2⟩⟩, hx.1.2⟩
    have hfun : ∀ᵐ x ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin N))),
        x ∈ (⋃ j, disjointed (fun j ↦ A' ∩ S j) j) ∩ f ⁻¹' {y} → hg.mk g x = g x := by
      rw [ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) hYy
      simp only [mem_ofPred_eq, not_imp] at hx
      exact ⟨⟨hA''A hx.1.1, fun h ↦ hx.2 h.symm⟩, hx.1.2⟩
    have hmeas : MeasurableSet ((⋃ j, disjointed (fun j ↦ A' ∩ S j) j) ∩ f ⁻¹' {y}) := by
      rw [iUnion_inter]
      exact MeasurableSet.iUnion fun j ↦ hTslice j y
    rw [setLIntegral_congr_fun_ae hmeas hfun]
    exact setLIntegral_congr hset
  calc ∫⁻ x in A, g x * w x ∂μHE[n]
      = ∑' j, ∫⁻ x in disjointed (fun j ↦ A' ∩ S j) j, hg.mk g x * w x ∂μHE[n] := hL
    _ = ∫⁻ y, ∑' j, ∫⁻ x in disjointed (fun j ↦ A' ∩ S j) j ∩ f ⁻¹' {y}, hg.mk g x ∂μHE[k]
          ∂volume := hsum
    _ = ∫⁻ y, ∫⁻ x in (⋃ j, disjointed (fun j ↦ A' ∩ S j) j) ∩ f ⁻¹' {y}, hg.mk g x ∂μHE[k]
          ∂volume := lintegral_congr hsumslice
    _ = ∫⁻ y, (∫⁻ x in A ∩ f ⁻¹' {y}, g x ∂μHE[k]) ∂volume := lintegral_congr_ae hae
private theorem ae_tangent_and_tangentialDifferential :
    (∀ (n p : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (K : ℝ≥0), LipschitzWith K f → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p), ContDiff ℝ 1 g ∧
        volume {x | f x ≠ g x ∨ fderiv ℝ f x ≠ fderiv ℝ g x} < ε) →
    (∀ (n ℓ p : ℕ) (M U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ) (f : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin p))
      (V : Set (EuclideanSpace ℝ (Fin n))) (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + ℓ))), NullMeasurableSet M μHE[n] →
      IsPositiveLocallyIntegrableWeight n M θ → IsOpen U → M ⊆ U → LocallyLipschitzOn U f →
      IsOpen V → ContDiffOn ℝ 1 ψ V → (∀ u ∈ V, Function.Injective (fderiv ℝ ψ u)) →
      ∀ᵐ u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), u ∈ V → ψ u ∈ M →
        HasWeightedApproximateTangentSpaceAt n M θ (ψ u)
            (LinearMap.range (fderiv ℝ ψ u).toLinearMap) ∧
          DifferentiableAt ℝ (f ∘ ψ) u ∧
          ∀ w : EuclideanSpace ℝ (Fin n), HasLineDerivAt ℝ f (fderiv ℝ (f ∘ ψ) u w) (ψ u) (fderiv ℝ ψ u w)) →
    ∀ (n ℓ p : ℕ) (M U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ) (f : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin p)),
      NullMeasurableSet M μHE[n] → CountablyRectifiable n M →
      IsPositiveLocallyIntegrableWeight n M θ → IsOpen U → M ⊆ U → LocallyLipschitzOn U f →
      ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))), x ∈ M →
        ∃ (P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))) (L : P →L[ℝ] EuclideanSpace ℝ (Fin p)),
          HasWeightedApproximateTangentSpaceAt n M θ x P ∧ HasTangentialDifferentialAt P f x L := by
  intro hC1 hCT n ℓ p M U θ f hM hrect hθ hU hMU hf
  obtain ⟨D, ψ, G, E, hDo, hψC, -, hψL, hDψ, -, -, hED, -, hcov⟩ :=
    exists_rectifiable_c1_chart_pieces hC1 n ℓ p M U f hrect hU hMU hf
  choose T hTae hTgood using fun j ↦
    (hCT n ℓ p M U θ f (D j) (ψ j) hM hθ hU hMU hf (hDo j) (hψC j) (hDψ j)).exists_mem
  have hnull : ∀ j, μHE[n] (ψ j '' (D j \ T j)) = 0 := by
    intro j
    obtain ⟨K, hK⟩ := hψL j
    have hvol : volume (D j \ T j) = 0 :=
      measure_mono_null (fun u hu ↦ hu.2) (mem_ae_iff.1 (hTae j))
    refine le_antisymm ?_ zero_le
    calc μHE[n] (ψ j '' (D j \ T j))
        ≤ (K : ℝ≥0∞) ^ n * μHE[n] (D j \ T j) :=
          LipschitzOnWith.euclideanHausdorffMeasure_image_le n
            (hK.mono Set.sdiff_subset)
      _ = 0 := by rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, hvol, mul_zero]
  rw [ae_iff]
  refine measure_mono_null ?_ (measure_union_null hcov (measure_iUnion_null hnull))
  intro x hx
  obtain ⟨hxM, hxbad⟩ := not_imp.1 hx
  by_cases hxcov : x ∈ ⋃ j, ψ j '' E j
  · obtain ⟨j, u, hu, rfl⟩ := mem_iUnion.1 hxcov
    refine Or.inr (mem_iUnion.2 ⟨j, u, ⟨hED j hu, fun huT ↦ hxbad ?_⟩, rfl⟩)
    obtain ⟨hT, -, hline⟩ := hTgood j u huT (hED j hu) hxM
    obtain ⟨-, ⟨L, hL⟩, -⟩ := chart_coarea_jacobian_identification n (n + ℓ) p M θ f
      (ψ j u) (fderiv ℝ (ψ j) u) (fderiv ℝ (f ∘ ψ j) u) (hθ.2.1 _ hxM).ne' (hDψ j u (hED j hu)) hT
      hline
    exact ⟨_, L, hT, hL⟩
  · exact Or.inl ⟨hxM, hxcov⟩
private theorem coarea_formula_and_slices : CoareaFormula ∧ SlicesAreRectifiable := by
  refine ⟨?_, ?_⟩
  · intro m k ℓ hk M U θ f hM hrect hθ hU hMU hf
    obtain ⟨D, ψ, G, E, hDo, hψC, hψi, hψL, hψd, hGC, hEm, hED, hfG, hnull⟩ :=
      exists_rectifiable_c1_chart_pieces         exists_contDiff_one_approx_of_lipschitz (m + k) ℓ m M U f hrect hU hMU hf
    obtain ⟨Mb, hMbM, hMbm, hMbae⟩ := hM.exists_measurable_subset_ae_eq
    have hS : ∀ j, MeasurableSet (ψ j '' E j ∩ Mb) := fun j =>
      ((hEm j).image_of_continuousOn_injOn ((hψC j).continuousOn.mono (hED j))
        ((hψi j).mono (hED j))).inter hMbm
    have hSnull : μHE[m + k] (M \ ⋃ j, (ψ j '' E j ∩ Mb)) = 0 := by
      refine measure_mono_null ?_ (measure_union_null hnull (ae_eq_set.1 hMbae).2)
      rintro x ⟨hxM, hx⟩
      by_cases hxb : x ∈ Mb
      · refine Or.inl ⟨hxM, fun hxU => hx ?_⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 hxU
        exact mem_iUnion.2 ⟨j, hj, hxb⟩
      · exact Or.inr ⟨hxM, hxb⟩
    have hc := gluing_of_pieces (m + k + ℓ) (m + k) m k U M f
      (fun x => ENNReal.ofReal (coareaJacobianOf (approxTangentPlane (m + k) M θ x) f x))
      (fun j => ψ j '' E j ∩ Mb) hU hMU hf.continuousOn
      (fun Z hZM hZ => ae_slice_measure_zero_of_eilenberg
        eilenberg_inequality (m + k + ℓ) m k U Z f hf (hZM.trans hMU) hZ)
      hS hSnull
      (fun j B hB hBm φ hφ => chart_piece_coarea_formula
        ae_hasWeightedApproximateTangentSpaceAt_and_hasLineDerivAt_chart m k ℓ M U θ f (D j) (E j) (ψ j) (G j)
        hk hM hθ hU hMU hf (hDo j) (hψC j) (hψi j) (hψL j) (hψd j) (hGC j) (hEm j) (hED j) (hfG j)
        B (fun x hx => ⟨(hB hx).1, hMbM (hB hx).2⟩) hBm φ hφ)
    refine ⟨ae_tangent_and_tangentialDifferential       exists_contDiff_one_approx_of_lipschitz ae_hasWeightedApproximateTangentSpaceAt_and_hasLineDerivAt_chart
      (m + k) ℓ m M U θ f hM hrect hθ hU hMU hf, fun A hAM hA => ?_, hc⟩
    simpa only [one_mul, setLIntegral_one] using hc A hAM hA (fun _ => 1) aemeasurable_const
  · intro m k ℓ hk M U f _ hrect hU hMU hf
    obtain ⟨D, ψ, G, E, hDo, hψC, -, -, -, hGC, -, hED, hfG, hnull⟩ :=
      exists_rectifiable_c1_chart_pieces         exists_contDiff_one_approx_of_lipschitz (m + k) ℓ m M U f hrect hU hMU hf
    have hZ := ae_slice_measure_zero_of_eilenberg
      eilenberg_inequality (m + k + ℓ) m k U (M \ ⋃ j, ψ j '' E j) f hf
      (Set.sdiff_subset.trans hMU) hnull
    have hR : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))), ∀ j,
        CountablyRectifiable k (ψ j '' (D j ∩ G j ⁻¹' {y})) :=
      ae_all_iff.2 fun j => c1_slice_image_countablyRectifiable m k (m + k + ℓ) (D j)
        (ψ j) (G j) hk (hDo j) (hψC j) (hGC j)
    filter_upwards [hZ, hR] with y hy hyR
    obtain ⟨M₀, hM₀, F, hF, hcov⟩ := countablyRectifiable_iUnion _ hyR
    refine ⟨M₀ ∪ ((M \ ⋃ j, ψ j '' E j) ∩ f ⁻¹' {y}), measure_union_null hM₀ hy, F, hF, ?_⟩
    rintro x ⟨hxM, hxy⟩
    by_cases hx : x ∈ ⋃ j, ψ j '' E j
    · obtain ⟨j, u, hu, rfl⟩ := mem_iUnion.1 hx
      rcases hcov (mem_iUnion.2 ⟨j, u, ⟨hED j hu, (hfG j u hu).1.symm.trans hxy⟩, rfl⟩) with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · exact Or.inl (Or.inr ⟨⟨hxM, hx⟩, hxy⟩)
theorem coarea_formula_of_countablyRectifiable (m k ℓ : ℕ) (hk : 0 < k)
    (M U : Set (EuclideanSpace ℝ (Fin (m + k + ℓ))))
    (θ : EuclideanSpace ℝ (Fin (m + k + ℓ)) → ℝ)
    (f : EuclideanSpace ℝ (Fin (m + k + ℓ)) → EuclideanSpace ℝ (Fin m))
    (hM : NullMeasurableSet M μHE[m + k]) (hrect : CountablyRectifiable (m + k) M)
    (hθ : IsPositiveLocallyIntegrableWeight (m + k) M θ) (hU : IsOpen U) (hMU : M ⊆ U)
    (hf : LocallyLipschitzOn U f) :
    ∃ J : EuclideanSpace ℝ (Fin (m + k + ℓ)) → ℝ,
      (∀ᵐ x ∂(μHE[m + k] : Measure (EuclideanSpace ℝ (Fin (m + k + ℓ)))), x ∈ M →
        ∃ (P : Submodule ℝ (EuclideanSpace ℝ (Fin (m + k + ℓ))))
          (L : P →L[ℝ] EuclideanSpace ℝ (Fin m)),
          HasWeightedApproximateTangentSpaceAt (m + k) M θ x P ∧
            HasTangentialDifferentialAt P f x L ∧
            J x = (LinearMap.adjoint L.toLinearMap).normDet) ∧
      (∀ A ⊆ M, NullMeasurableSet A μHE[m + k] →
        ∫⁻ x in A, ENNReal.ofReal (J x) ∂μHE[m + k] =
          ∫⁻ y, μHE[k] (A ∩ f ⁻¹' {y}) ∂volume) ∧
      ∀ A ⊆ M, NullMeasurableSet A μHE[m + k] →
        ∀ g : EuclideanSpace ℝ (Fin (m + k + ℓ)) → ℝ≥0∞,
          AEMeasurable g ((μHE[m + k] : Measure (EuclideanSpace ℝ (Fin (m + k + ℓ)))).restrict A) →
          ∫⁻ x in A, g x * ENNReal.ofReal (J x) ∂μHE[m + k] =
            ∫⁻ y, (∫⁻ x in A ∩ f ⁻¹' {y}, g x ∂μHE[k]) ∂volume := by
  obtain ⟨hc, -⟩ := coarea_formula_and_slices
  obtain ⟨hae, hform, hweighted⟩ := hc m k ℓ hk M U θ f hM hrect hθ hU hMU hf
  refine ⟨fun x => coareaJacobianOf (approxTangentPlane (m + k) M θ x) f x, ?_, hform, hweighted⟩
  filter_upwards [hae] with x hx hxM
  obtain ⟨P, L, hP, hL⟩ := hx hxM
  refine ⟨P, L, hP, hL, ?_⟩
  rw [coareaJacobianOf, approxTangentPlane_eq_of_has (hθ.2.1 x hxM).ne' hP,
    tangentialDifferential_eq_of_has hL]
  rfl
theorem ae_countablyRectifiable_preimage_singleton_of_locallyLipschitzOn (m k ℓ : ℕ) (hk : 0 < k)
    (M U : Set (EuclideanSpace ℝ (Fin (m + k + ℓ))))
    (f : EuclideanSpace ℝ (Fin (m + k + ℓ)) → EuclideanSpace ℝ (Fin m))
    (hM : NullMeasurableSet M μHE[m + k]) (hrect : CountablyRectifiable (m + k) M)
    (hU : IsOpen U) (hMU : M ⊆ U) (hf : LocallyLipschitzOn U f) :
    ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
      CountablyRectifiable k (M ∩ f ⁻¹' {y}) :=
  coarea_formula_and_slices.2 m k ℓ hk M U f hM hrect hU hMU hf
theorem coarea_formula_of_countablyRectifiable_apply (m k ℓ : ℕ) (hk : 0 < k)
    (M U : Set (EuclideanSpace ℝ (Fin (m + k + ℓ))))
    (θ : EuclideanSpace ℝ (Fin (m + k + ℓ)) → ℝ)
    (f : EuclideanSpace ℝ (Fin (m + k + ℓ)) → EuclideanSpace ℝ (Fin m))
    (hM : NullMeasurableSet M μHE[m + k]) (hrect : CountablyRectifiable (m + k) M)
    (hθ : IsPositiveLocallyIntegrableWeight (m + k) M θ) (hU : IsOpen U) (hMU : M ⊆ U)
    (hf : LocallyLipschitzOn U f) (J : EuclideanSpace ℝ (Fin (m + k + ℓ)) → ℝ)
    (hJ : ∀ᵐ x ∂(μHE[m + k] : Measure (EuclideanSpace ℝ (Fin (m + k + ℓ)))), x ∈ M →
      ∃ (P : Submodule ℝ (EuclideanSpace ℝ (Fin (m + k + ℓ))))
        (L : P →L[ℝ] EuclideanSpace ℝ (Fin m)),
        HasWeightedApproximateTangentSpaceAt (m + k) M θ x P ∧
          HasTangentialDifferentialAt P f x L ∧
          J x = (LinearMap.adjoint L.toLinearMap).normDet) :
    (∀ A ⊆ M, NullMeasurableSet A μHE[m + k] →
        ∫⁻ x in A, ENNReal.ofReal (J x) ∂μHE[m + k] =
          ∫⁻ y, μHE[k] (A ∩ f ⁻¹' {y}) ∂volume) ∧
      ∀ A ⊆ M, NullMeasurableSet A μHE[m + k] →
        ∀ g : EuclideanSpace ℝ (Fin (m + k + ℓ)) → ℝ≥0∞,
          AEMeasurable g ((μHE[m + k] : Measure (EuclideanSpace ℝ (Fin (m + k + ℓ)))).restrict A) →
          ∫⁻ x in A, g x * ENNReal.ofReal (J x) ∂μHE[m + k] =
            ∫⁻ y, (∫⁻ x in A ∩ f ⁻¹' {y}, g x ∂μHE[k]) ∂volume := by
  obtain ⟨hc, -⟩ := coarea_formula_and_slices
  obtain ⟨-, hform, hweighted⟩ := hc m k ℓ hk M U θ f hM hrect hθ hU hMU hf
  have hjeq : ∀ᵐ x ∂(μHE[m + k] : Measure (EuclideanSpace ℝ (Fin (m + k + ℓ)))), x ∈ M →
      J x = coareaJacobianOf (approxTangentPlane (m + k) M θ x) f x := by
    filter_upwards [hJ] with x hx hxM
    obtain ⟨P, L, hP, hL, hJx⟩ := hx hxM
    rw [hJx, coareaJacobianOf, approxTangentPlane_eq_of_has (hθ.2.1 x hxM).ne' hP,
      tangentialDifferential_eq_of_has hL]
    rfl
  have hcongr : ∀ A ⊆ M, NullMeasurableSet A μHE[m + k] →
      (fun x => ENNReal.ofReal (J x)) =ᵐ[(μHE[m + k] : Measure (EuclideanSpace ℝ (Fin (m + k + ℓ)))).restrict A]
        (fun x => ENNReal.ofReal (coareaJacobianOf (approxTangentPlane (m + k) M θ x) f x)) := by
    intro A hAM hA
    exact (ae_restrict_iff'₀ hA).2 (hjeq.mono fun x hx hxA => congrArg ENNReal.ofReal (hx (hAM hxA)))
  constructor
  · intro A hAM hA
    exact (lintegral_congr_ae (hcongr A hAM hA)).trans (hform A hAM hA)
  · intro A hAM hA g hg
    have hmul : (fun x => g x * ENNReal.ofReal (J x)) =ᵐ[
        (μHE[m + k] : Measure (EuclideanSpace ℝ (Fin (m + k + ℓ)))).restrict A]
        (fun x => g x * ENNReal.ofReal (coareaJacobianOf (approxTangentPlane (m + k) M θ x) f x)) := by
      filter_upwards [hcongr A hAM hA] with x hx
      rw [hx]
    exact (lintegral_congr_ae hmul).trans (hweighted A hAM hA g hg)
theorem ae_exists_weighted_tangent_and_tangentialDifferential (m k ℓ : ℕ) (hk : 0 < k)
    (M U : Set (EuclideanSpace ℝ (Fin (m + k + ℓ))))
    (θ : EuclideanSpace ℝ (Fin (m + k + ℓ)) → ℝ)
    (f : EuclideanSpace ℝ (Fin (m + k + ℓ)) → EuclideanSpace ℝ (Fin m))
    (hM : NullMeasurableSet M μHE[m + k]) (hrect : CountablyRectifiable (m + k) M)
    (hθ : IsPositiveLocallyIntegrableWeight (m + k) M θ) (hU : IsOpen U) (hMU : M ⊆ U)
    (hf : LocallyLipschitzOn U f) :
    ∀ᵐ x ∂(μHE[m + k] : Measure (EuclideanSpace ℝ (Fin (m + k + ℓ)))), x ∈ M →
      ∃ (P : Submodule ℝ (EuclideanSpace ℝ (Fin (m + k + ℓ))))
        (L : P →L[ℝ] EuclideanSpace ℝ (Fin m)),
        HasWeightedApproximateTangentSpaceAt (m + k) M θ x P ∧
          HasTangentialDifferentialAt P f x L := by
  obtain ⟨hc, -⟩ := coarea_formula_and_slices
  exact (hc m k ℓ hk M U θ f hM hrect hθ hU hMU hf).1
end DifferentialGeometry.Analysis.GeometricMeasure.Coarea

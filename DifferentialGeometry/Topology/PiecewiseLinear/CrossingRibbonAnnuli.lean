module

public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsIsPLBallSupersetOfExteriorCompression
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.LoopTheoremDiskTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalAnnuli
public import DifferentialGeometry.Topology.PiecewiseLinear.MarkedCellSides

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCylindricalDiagram.exists_annulus_chart_of_base_arc_with_levels
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E × ℝ → F} {P B : Set E} {S : Set F}
    (hf : IsCylindricalDiagram f P S) (hends : ∀ x ∈ P, f (x, 0) = f (x, 1))
    {γ : ℝ → E} (hγ : IsPLHomeomorphOn γ (Icc 0 1) B) (hBP : B ⊆ P) :
    ∃ ρ : (Fin 3 → ℝ) × ℝ → F,
      IsPLHomeomorphOn ρ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (f '' (B ×ˢ Icc (0 : ℝ) 1)) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ρ (stdTriangleLoop t, r) = f (γ r, t)) ∧
      ∀ Q ⊆ Icc (0 : ℝ) 1,
        ρ '' (stdSimplexBoundary 2 ×ˢ Q) = f '' ((γ '' Q) ×ˢ Icc (0 : ℝ) 1) := by
  have hB : IsPolyhedron B :=
    ((isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).of_isPLHomeomorphOn hγ).isPolyhedron
  have hg := (hf.restrict_base_of_eq_ends hB hBP hends).precomp_base_equivalence hγ
  obtain ⟨ρ, hρ, hconj⟩ := hg.exists_isPLHomeomorphOn_annulus_of_eq_ends
    (fun x hx => hends (γ x) (hBP (hγ.bijOn.mapsTo hx)))
  refine ⟨ρ, hρ, hconj, ?_⟩
  intro Q hQ
  apply Subset.antisymm
  · rintro _ ⟨⟨z, r⟩, ⟨hz, hr⟩, rfl⟩
    obtain ⟨t, ht, rfl⟩ := stdTriangleLoop_image.symm.subset hz
    exact ⟨(γ r, t), ⟨mem_image_of_mem γ hr, ht⟩, (hconj r (hQ hr) t ht).symm⟩
  · rintro _ ⟨⟨z, t⟩, ⟨⟨r, hr, rfl⟩, ht⟩, rfl⟩
    exact ⟨(stdTriangleLoop t, r),
      ⟨stdTriangleLoop_image.subset (mem_image_of_mem stdTriangleLoop ht), hr⟩,
      hconj r (hQ hr) t ht⟩

private theorem spoke_param_isPLHomeomorphOn (i : Fin 4) :
    IsPLHomeomorphOn (fun r : ℝ => r • fourSpokeModelLeaf i) (Icc 0 1)
      (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i)) := by
  have himage : (fun r : ℝ => r • fourSpokeModelLeaf i) '' Icc 0 1 =
      segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) := by
    simpa using (segment_eq_image ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i)).symm
  rw [← himage]
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
    (isPiecewiseAffineOn_of_affine_of_isHPolytope
      ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (fourSpokeModelLeaf i)).toAffineMap
      isHPolytope_Icc)
    (smul_left_injective ℝ (fourSpokeModelLeaf_ne_zero i)).injOn.bijOn_image

open Classical in
theorem IsCylindricalDiagram.exists_crossing_ribbon_annulus_charts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : (ℝ × ℝ) × ℝ → E} {C : Set E} (hf : IsCylindricalDiagram f spliceSquare C)
    (hends : ∀ x ∈ spliceSquare, f (x, 0) = f (x, 1)) :
    ∃ ρ : Fin 4 → (Fin 3 → ℝ) × ℝ → E,
      (∀ i, IsPLHomeomorphOn (ρ i) (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (f '' markedRibbon i)) ∧
      (∀ i r, r ∈ Icc (0 : ℝ) 1 → ∀ t ∈ Icc (0 : ℝ) 1,
        ρ i (stdTriangleLoop t, r) = f (r • fourSpokeModelLeaf i, t)) ∧
      (∀ i j z, z ∈ stdSimplexBoundary 2 → ρ i (z, 0) = ρ j (z, 0)) ∧
      (∀ i, ρ i '' (stdSimplexBoundary 2 ×ˢ {0}) = f '' markedAxis) ∧
      (∀ i, ρ i '' (stdSimplexBoundary 2 ×ˢ {1}) =
        f '' ({fourSpokeModelLeaf i} ×ˢ Icc (0 : ℝ) 1)) ∧
      ∀ i r s, 0 ≤ r → s ≤ 1 →
        IsPLHomeomorphOn (ρ i) (stdSimplexBoundary 2 ×ˢ Icc r s)
          (f '' (((fun t : ℝ => t • fourSpokeModelLeaf i) '' Icc r s) ×ˢ Icc (0 : ℝ) 1)) := by
  have hex (i : Fin 4) := hf.exists_annulus_chart_of_base_arc_with_levels hends
    (spoke_param_isPLHomeomorphOn i) (segment_zero_fourSpokeModelLeaf_subset i)
  choose ρ hρ hconj hlevels using hex
  refine ⟨ρ, hρ, hconj, ?_, ?_, ?_, ?_⟩
  · intro i j z hz
    obtain ⟨t, ht, rfl⟩ := stdTriangleLoop_image.symm.subset hz
    rw [hconj i 0 (by norm_num) t ht, hconj j 0 (by norm_num) t ht]
    simp
  · intro i
    simpa [markedAxis] using hlevels i {0} (by norm_num)
  · intro i
    simpa using hlevels i {1} (by norm_num)
  · intro i r s hr hs
    have hsub : Icc r s ⊆ Icc (0 : ℝ) 1 := fun _ ht => ⟨hr.trans ht.1, ht.2.trans hs⟩
    have hrestrict := (hρ i).restrict
      (isPolyhedron_stdSimplexBoundary_two.prod isHPolytope_Icc.isPolyhedron)
      (prod_mono_right hsub)
    rwa [hlevels i (Icc r s) hsub] at hrestrict

end DifferentialGeometry.Topology.PiecewiseLinear

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_coherent_annulus_core_reparametrization
    {A E ι : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (i₀ : ι) {Q : Set A} (hQ : IsPolyhedron Q) {J : Set E} {σ : A → E}
    (hσ : IsPLHomeomorphOn σ Q J) {τ : ι → A × ℝ → E} {T : ι → Set E}
    (hτ : ∀ i, IsPLHomeomorphOn (τ i) (Q ×ˢ Icc (0 : ℝ) 1) (T i))
    (hzero : τ i₀ '' (Q ×ˢ {0}) = J)
    (hcore : ∀ i x, x ∈ Q → τ i (x, 0) = τ i₀ (x, 0)) :
    ∃ ν : A → A, IsPLHomeomorphOn ν Q Q ∧
      (∀ i, IsPLHomeomorphOn (τ i ∘ Prod.map ν id) (Q ×ˢ Icc (0 : ℝ) 1) (T i)) ∧
      (∀ i x, x ∈ Q → τ i (ν x, 0) = σ x) ∧
      ∀ i (I : Set ℝ), (τ i ∘ Prod.map ν id) '' (Q ×ˢ I) = τ i '' (Q ×ˢ I) := by
  let r : A → E := fun x => τ i₀ (x, 0)
  have hr : IsPLHomeomorphOn r Q J := by
    have h := (hQ.isPLHomeomorphOn_prod_const (0 : ℝ)).trans
      ((hτ i₀).restrict (hQ.prod (isHPolytope_singleton (0 : ℝ)).isPolyhedron)
        (prod_mono_right (by norm_num : ({0} : Set ℝ) ⊆ Icc 0 1)))
    rwa [hzero] at h
  let ν := Function.invFunOn r Q ∘ σ
  have hν : IsPLHomeomorphOn ν Q Q := hσ.trans hr.symm
  have hI : IsPolyhedron (Icc (0 : ℝ) 1) := isHPolytope_Icc.isPolyhedron
  have hprod := hν.prodMap hI.isPLHomeomorphOn_id
  refine ⟨ν, hν, fun i => hprod.trans (hτ i), ?_, ?_⟩
  · intro i x hx
    rw [hcore i (ν x) (hν.bijOn.mapsTo hx)]
    exact hr.bijOn.invOn_invFunOn.2 (hσ.bijOn.mapsTo hx)
  · intro i I
    rw [image_comp, prodMap_image_prod, hν.image_eq, image_id]

theorem IsCylindricalDiagram.exists_crossing_ribbon_charts_with_prescribed_core
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : (ℝ × ℝ) × ℝ → E} {C : Set E} (hf : IsCylindricalDiagram f spliceSquare C)
    (hends : ∀ x ∈ spliceSquare, f (x, 0) = f (x, 1))
    {σ : (Fin 3 → ℝ) → E}
    (hσ : IsPLHomeomorphOn σ (stdSimplexBoundary 2) (f '' markedAxis)) :
    ∃ ρ : Fin 4 → (Fin 3 → ℝ) × ℝ → E,
      (∀ i, IsPLHomeomorphOn (ρ i) (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (f '' markedRibbon i)) ∧
      (∀ i z, z ∈ stdSimplexBoundary 2 → ρ i (z, 0) = σ z) ∧
      ∀ i r s, 0 ≤ r → s ≤ 1 →
        IsPLHomeomorphOn (ρ i) (stdSimplexBoundary 2 ×ˢ Icc r s)
          (f '' (((fun t : ℝ => t • fourSpokeModelLeaf i) '' Icc r s) ×ˢ Icc (0 : ℝ) 1)) := by
  obtain ⟨τ, hτ, -, hcore, hzero, -, hlevels⟩ :=
    hf.exists_crossing_ribbon_annulus_charts hends
  obtain ⟨ν, hν, hντ, hνcore, -⟩ := exists_coherent_annulus_core_reparametrization
    (0 : Fin 4) isPolyhedron_stdSimplexBoundary_two hσ hτ (hzero 0)
      (fun i z hz => hcore i 0 z hz)
  refine ⟨fun i => τ i ∘ Prod.map ν id, hντ, hνcore, ?_⟩
  intro i r s hr hs
  exact (hν.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id).trans
    (hlevels i r s hr hs)

theorem IsCylindricalDiagram.exists_ribbon_charts_matching_cylindrical_core
    {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : (ℝ × ℝ) × ℝ → E} {C : Set E} (hf : IsCylindricalDiagram f spliceSquare C)
    (hends : ∀ x ∈ spliceSquare, f (x, 0) = f (x, 1))
    {g : A × ℝ → E} {P B : Set A} {S : Set E} (hg : IsCylindricalDiagram g P S)
    (hgends : ∀ x ∈ P, g (x, 0) = g (x, 1)) {γ : ℝ → A}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) B) (hBP : B ⊆ P)
    (haxis : f '' markedAxis = g '' ({γ 0} ×ˢ Icc (0 : ℝ) 1)) :
    ∃ ρ : Fin 4 → (Fin 3 → ℝ) × ℝ → E,
      (∀ i, IsPLHomeomorphOn (ρ i) (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (f '' markedRibbon i)) ∧
      (∀ i t, t ∈ Icc (0 : ℝ) 1 → ρ i (stdTriangleLoop t, 0) = g (γ 0, t)) ∧
      ∀ i r s, 0 ≤ r → s ≤ 1 →
        IsPLHomeomorphOn (ρ i) (stdSimplexBoundary 2 ×ˢ Icc r s)
          (f '' (((fun t : ℝ => t • fourSpokeModelLeaf i) '' Icc r s) ×ˢ Icc (0 : ℝ) 1)) := by
  obtain ⟨τ, hτ, hconj, hlevels⟩ :=
    hg.exists_annulus_chart_of_base_arc_with_levels hgends hγ hBP
  have hσ : IsPLHomeomorphOn (fun z => τ (z, 0)) (stdSimplexBoundary 2)
      (f '' markedAxis) := by
    have h := (isPolyhedron_stdSimplexBoundary_two.isPLHomeomorphOn_prod_const (0 : ℝ)).trans
      (hτ.restrict (isPolyhedron_stdSimplexBoundary_two.prod
        (isHPolytope_singleton (0 : ℝ)).isPolyhedron)
        (prod_mono_right (by norm_num : ({0} : Set ℝ) ⊆ Icc 0 1)))
    rw [hlevels {0} (by norm_num), image_singleton, ← haxis] at h
    exact h
  obtain ⟨ρ, hρ, hcore, hsmall⟩ := hf.exists_crossing_ribbon_charts_with_prescribed_core hends hσ
  refine ⟨ρ, hρ, ?_, hsmall⟩
  intro i t ht
  exact (hcore i _ (stdTriangleLoop_image.subset (mem_image_of_mem stdTriangleLoop ht))).trans
    (hconj 0 (by norm_num) t ht)

end DifferentialGeometry.Topology.PiecewiseLinear

end

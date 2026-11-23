module

public import Mathlib.Algebra.Homology.Augment
public import DifferentialGeometry.Topology.PiecewiseLinear.AnnularChainOpenCellCoordinates
public import DifferentialGeometry.Topology.PiecewiseLinear.CrossingNeighborhoodQuadrants
public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalAnnuli
public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalCancellation
public import DifferentialGeometry.Topology.PiecewiseLinear.LateralAnnulusLevels
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsIsPLBallSupersetOfExteriorCompression
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.LoopTheoremDiskTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.PLAnnulusReversal

@[expose] public section

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphOn.isPLAnnulusWithEnds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {J : Set E} {X : Set (EuclideanSpace ℝ (Fin 3))}
    {ρ : E × ℝ → EuclideanSpace ℝ (Fin 3)} (hJ : IsPLSphere 1 J)
    (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (0 : ℝ) 1) X) :
    IsPLAnnulusWithEnds X (ρ '' (J ×ˢ {0})) (ρ '' (J ×ˢ {1})) := by
  let J₀ := ρ '' (J ×ˢ {0})
  let η := fun x : E => ρ (x, 0)
  have hη : IsPLHomeomorphOn η J J₀ :=
    (hJ.isPolyhedron.isPLHomeomorphOn_prod_const 0).trans
      (hρ.restrict (hJ.isPolyhedron.prod (isHPolytope_singleton (0 : ℝ)).isPolyhedron)
        (prod_mono_right (singleton_subset_iff.mpr (by norm_num))))
  let ψ := ρ ∘ Prod.map (Function.invFunOn η J) id
  have hψ : IsPLHomeomorphOn ψ (J₀ ×ˢ Icc (0 : ℝ) 1) X :=
    (hη.symm.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id).trans hρ
  refine ⟨J₀, ψ, hJ.of_isPLHomeomorphOn hη, hψ, ?_, ?_⟩
  · change J₀ = (ρ ∘ Prod.map (Function.invFunOn η J) id) '' (J₀ ×ˢ {0})
    rw [image_comp, prodMap_image_prod, hη.symm.image_eq, image_id]
  · change ρ '' (J ×ˢ {1}) = (ρ ∘ Prod.map (Function.invFunOn η J) id) '' (J₀ ×ˢ {1})
    rw [image_comp, prodMap_image_prod, hη.symm.image_eq, image_id]

theorem IsPLAnnulusWithEnds.union_two_rim_annuli
    {X Y₀ Y₁ J₀ J₁ K₀ K₁ : Set (EuclideanSpace ℝ (Fin 3))}
    (hX : IsPLAnnulusWithEnds X J₀ J₁)
    (hY₀ : IsPLAnnulusWithEnds Y₀ J₀ K₀) (hY₁ : IsPLAnnulusWithEnds Y₁ J₁ K₁)
    (hXY₀ : X ∩ Y₀ = J₀) (hXY₁ : X ∩ Y₁ = J₁) (hdis : Disjoint Y₀ Y₁) :
    IsPLAnnulusWithEnds (X ∪ (Y₀ ∪ Y₁)) K₀ K₁ := by
  have hfirst := hY₀.symm.union hX (inter_comm _ _ ▸ hXY₀)
  have hsecond : (Y₀ ∪ X) ∩ Y₁ = J₁ := by
    rw [union_inter_distrib_right, hdis.inter_eq, empty_union, hXY₁]
  have hall := hfirst.union hY₁ hsecond
  simpa only [union_assoc, union_comm Y₀ X, union_left_comm Y₀ X Y₁] using hall

theorem IsCylindricalDiagram.isPLAnnulusWithEnds_base_arc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E × ℝ → EuclideanSpace ℝ (Fin 3)} {P B : Set E}
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hf : IsCylindricalDiagram f P C)
    (hends : ∀ x ∈ P, f (x, 0) = f (x, 1)) {γ : ℝ → E}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) B) (hBP : B ⊆ P) :
    IsPLAnnulusWithEnds (f '' (B ×ˢ Icc (0 : ℝ) 1))
      (f '' ({γ 0} ×ˢ Icc (0 : ℝ) 1)) (f '' ({γ 1} ×ˢ Icc (0 : ℝ) 1)) := by
  obtain ⟨ρ, hρ, hzero, hone⟩ := hf.exists_annulus_chart_of_base_arc hends hγ hBP
  simpa only [hzero, hone] using hρ.isPLAnnulusWithEnds
    ⟨id, isPolyhedron_stdSimplexBoundary_two.isPLHomeomorphOn_id⟩

theorem IsCylindricalDiagram.isPLAnnulusWithEnds_radial_band
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E × ℝ → EuclideanSpace ℝ (Fin 3)} {P : Set E}
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hf : IsCylindricalDiagram f P C)
    (hends : ∀ x ∈ P, f (x, 0) = f (x, 1)) {v : E} (hv : v ≠ 0)
    {d : ℝ} (hd : 0 < d) (hBP : (fun r : ℝ => r • v) '' Icc 0 d ⊆ P) :
    IsPLAnnulusWithEnds (f '' (((fun r : ℝ => r • v) '' Icc 0 d) ×ˢ Icc (0 : ℝ) 1))
      (f '' ({0} ×ˢ Icc (0 : ℝ) 1)) (f '' ({d • v} ×ˢ Icc (0 : ℝ) 1)) := by
  have hδ : IsPLHomeomorphOn (fun r : ℝ => r • v) (Icc 0 d)
      ((fun r : ℝ => r • v) '' Icc 0 d) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
      (isPiecewiseAffineOn_of_affine_of_isHPolytope
        ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight v).toAffineMap isHPolytope_Icc)
      (smul_left_injective ℝ hv).injOn.bijOn_image
  have hγ := (isPLHomeomorphOn_mul_add_Icc hd
    (show d * 0 + 0 = 0 by ring) (show d * 1 + 0 = d by ring)).trans hδ
  simpa only [Function.comp_apply, mul_zero, zero_add, zero_smul, mul_one, add_zero] using
    hf.isPLAnnulusWithEnds_base_arc hends hγ hBP

theorem IsPLAnnulusWithEnds.rims_subset {X J₀ J₁ : Set (EuclideanSpace ℝ (Fin 3))}
    (hX : IsPLAnnulusWithEnds X J₀ J₁) : J₀ ⊆ X ∧ J₁ ⊆ X := by
  obtain ⟨J, ρ, -, hρ, rfl, rfl⟩ := hX
  exact ⟨(image_mono (prod_mono_right (singleton_subset_iff.mpr (by norm_num)))).trans
    hρ.image_eq.subset,
    (image_mono (prod_mono_right (singleton_subset_iff.mpr (by norm_num)))).trans
      hρ.image_eq.subset⟩

theorem IsPLAnnulusWithEnds.union_two_external_annuli
    {X R Y₀ Y₁ J₀ J₁ K₀ K₁ : Set (EuclideanSpace ℝ (Fin 3))}
    (hX : IsPLAnnulusWithEnds X J₀ J₁) (hXR : X ⊆ R)
    (hY₀ : IsPLAnnulusWithEnds Y₀ J₀ K₀) (hY₁ : IsPLAnnulusWithEnds Y₁ J₁ K₁)
    (hY₀R : Y₀ ∩ R = J₀) (hY₁R : Y₁ ∩ R = J₁) (hdis : Disjoint Y₀ Y₁) :
    IsPLAnnulusWithEnds (X ∪ (Y₀ ∪ Y₁)) K₀ K₁ := by
  have h₀ : X ∩ Y₀ = J₀ := Subset.antisymm
    (fun _ h => hY₀R.subset ⟨h.2, hXR h.1⟩)
    (fun _ h => ⟨hX.rims_subset.1 h, (hY₀R.symm.subset h).1⟩)
  have h₁ : X ∩ Y₁ = J₁ := Subset.antisymm
    (fun _ h => hY₁R.subset ⟨h.2, hXR h.1⟩)
    (fun _ h => ⟨hX.rims_subset.2 h, (hY₁R.symm.subset h).1⟩)
  exact hX.union_two_rim_annuli hY₀ hY₁ h₀ h₁ hdis

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCylindricalDiagram.inter_region_of_base_inter_eq_zero
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × ℝ → F} {P B Q : Set E} {C R : Set F}
    (hf : IsCylindricalDiagram f P C) (hends : ∀ p ∈ P, f (p, 0) = f (p, 1))
    (hBP : B ⊆ P) (hQP : Q ⊆ P) (hBQ : B ∩ Q = {0})
    (hregion : f '' (Q ×ˢ Icc (0 : ℝ) 1) = C ∩ R) :
    f '' (B ×ˢ Icc (0 : ℝ) 1) ∩ R = f '' ({0} ×ˢ Icc (0 : ℝ) 1) := by
  have hBC : f '' (B ×ˢ Icc (0 : ℝ) 1) ⊆ C :=
    (image_mono (prod_mono_left hBP)).trans hf.image_eq.subset
  calc
    f '' (B ×ˢ Icc (0 : ℝ) 1) ∩ R = f '' (B ×ˢ Icc (0 : ℝ) 1) ∩ (C ∩ R) := by
      ext x
      exact ⟨fun h => ⟨h.1, hBC h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    _ = f '' ({0} ×ˢ Icc (0 : ℝ) 1) := by
      rw [← hregion, hf.inter_images_base_regions hends hBP hQP, hBQ]

theorem outgoing_radial_bases (a b : Bool) {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    let B₀ := (fun r : ℝ => r • (if a then (-1 : ℝ) else 1, (0 : ℝ))) '' Icc 0 d
    let B₁ := (fun r : ℝ => r • ((0 : ℝ), if b then (-1 : ℝ) else 1)) '' Icc 0 d
    B₀ ⊆ spliceSquare ∧ B₁ ⊆ spliceSquare ∧
      B₀ ∩ crossingQuadrant a b = {0} ∧
      B₁ ∩ crossingQuadrant a b = {0} := by
  dsimp only
  have h₀ : (fun r : ℝ => r • (if a then (-1 : ℝ) else 1, (0 : ℝ))) '' Icc 0 d ⊆
      spliceSquare := by
    rintro _ ⟨r, hr, rfl⟩
    cases a <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.smul_mk, smul_eq_mul,
      mul_neg_one, mul_one, mul_zero, spliceSquare, mem_prod, mem_Icc]
    all_goals constructor <;> constructor <;> linarith [hr.1, hr.2]
  have h₁ : (fun r : ℝ => r • ((0 : ℝ), if b then (-1 : ℝ) else 1)) '' Icc 0 d ⊆
      spliceSquare := by
    rintro _ ⟨r, hr, rfl⟩
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.smul_mk, smul_eq_mul,
      mul_neg_one, mul_one, mul_zero, spliceSquare, mem_prod, mem_Icc]
    all_goals constructor <;> constructor <;> linarith [hr.1, hr.2]
  refine ⟨h₀, h₁, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨⟨r, hr, rfl⟩, hq⟩
      have hr0 : r = 0 := by
        cases a <;> cases b <;>
          simp only [crossingQuadrant, Bool.false_eq_true, ↓reduceIte,
            Prod.smul_mk, smul_eq_mul, mul_neg_one, mul_one, mul_zero,
            mem_prod, mem_Icc] at hq <;> linarith [hr.1]
      simp [hr0]
    · rintro p (rfl : p = 0)
      exact ⟨⟨0, ⟨le_rfl, hd⟩, zero_smul _ _⟩,
        by cases a <;> cases b <;> norm_num [crossingQuadrant, Prod.le_def]⟩
  · apply Subset.antisymm
    · rintro _ ⟨⟨r, hr, rfl⟩, hq⟩
      have hr0 : r = 0 := by
        cases a <;> cases b <;>
          simp only [crossingQuadrant, Bool.false_eq_true, ↓reduceIte,
            Prod.smul_mk, smul_eq_mul, mul_neg_one, mul_one, mul_zero,
            mem_prod, mem_Icc] at hq <;> linarith [hr.1]
      simp [hr0]
    · rintro p (rfl : p = 0)
      exact ⟨⟨0, ⟨le_rfl, hd⟩, zero_smul _ _⟩,
        by cases a <;> cases b <;> norm_num [crossingQuadrant, Prod.le_def]⟩

theorem IsCylindricalDiagram.outgoing_ribbon_annuli
    {f : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    {C R : Set (EuclideanSpace ℝ (Fin 3))} (hf : IsCylindricalDiagram f spliceSquare C)
    (hends : ∀ p ∈ spliceSquare, f (p, 0) = f (p, 1)) {a b : Bool} {d : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1)
    (hregion : f '' (crossingQuadrant a b ×ˢ Icc (0 : ℝ) 1) = C ∩ R) :
    let v₀ : ℝ × ℝ := (if a then -1 else 1, 0)
    let v₁ : ℝ × ℝ := (0, if b then -1 else 1)
    let Y₀ := f '' (((fun r : ℝ => r • v₀) '' Icc 0 d) ×ˢ Icc (0 : ℝ) 1)
    let Y₁ := f '' (((fun r : ℝ => r • v₁) '' Icc 0 d) ×ˢ Icc (0 : ℝ) 1)
    IsPLAnnulusWithEnds Y₀ (f '' markedAxis)
      (f '' ({d • v₀} ×ˢ Icc (0 : ℝ) 1)) ∧
    IsPLAnnulusWithEnds Y₁ (f '' markedAxis)
      (f '' ({d • v₁} ×ˢ Icc (0 : ℝ) 1)) ∧
    Y₀ ⊆ C ∧ Y₁ ⊆ C ∧ Y₀ ∩ R = f '' markedAxis ∧
      Y₁ ∩ R = f '' markedAxis := by
  obtain ⟨hB₀, hB₁, hB₀Q, hB₁Q⟩ := outgoing_radial_bases a b hd.le hd1
  have hv₀ : (if a then (-1 : ℝ) else 1, (0 : ℝ)) ≠ 0 := by cases a <;> norm_num
  have hv₁ : ((0 : ℝ), if b then (-1 : ℝ) else 1) ≠ 0 := by cases b <;> norm_num
  exact ⟨hf.isPLAnnulusWithEnds_radial_band hends hv₀ hd hB₀,
    hf.isPLAnnulusWithEnds_radial_band hends hv₁ hd hB₁,
    (image_mono (prod_mono_left hB₀)).trans hf.image_eq.subset,
    (image_mono (prod_mono_left hB₁)).trans hf.image_eq.subset,
    hf.inter_region_of_base_inter_eq_zero hends hB₀
      (crossing_quadrant_subset_square a b) hB₀Q hregion,
    hf.inter_region_of_base_inter_eq_zero hends hB₁
      (crossing_quadrant_subset_square a b) hB₁Q hregion⟩

end DifferentialGeometry.Topology.PiecewiseLinear

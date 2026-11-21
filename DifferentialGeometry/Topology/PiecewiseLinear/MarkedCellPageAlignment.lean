module

public import DifferentialGeometry.Topology.PiecewiseLinear.MarkedCellSides

@[expose] public section

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem ribbon_images_of_core_sides
    {E : Type*} [TopologicalSpace E] {G : (ℝ × ℝ) × ℝ → E} {C S X : Set E}
    {i j : Fin 4} (hS : G '' (markedRibbon i ∪ markedRibbon j) = C ∩ S)
    (haxis : MapsTo G markedAxis (frontier X)) (hX : IsClosed X)
    (hpos : G '' markedRibbonCore i ⊆ interior X)
    (hneg : G '' markedRibbonCore j ⊆ Xᶜ) :
    G '' markedRibbon i = (C ∩ S) ∩ X ∧
      G '' markedRibbon j = (C ∩ S) \ interior X := by
  constructor
  · apply Subset.antisymm
    · rintro x ⟨p, hp, rfl⟩
      refine ⟨hS.subset ⟨p, Or.inl hp, rfl⟩, ?_⟩
      by_cases hp0 : p.1 = 0
      · exact hX.frontier_subset (haxis ⟨hp0, hp.2⟩)
      · exact interior_subset (hpos ⟨p, ⟨⟨hp.1, hp0⟩, hp.2⟩, rfl⟩)
    · rintro x ⟨hx, hxX⟩
      obtain ⟨p, hp, rfl⟩ := hS.symm.subset hx
      rcases hp with hp | hp
      · exact ⟨p, hp, rfl⟩
      · by_cases hp0 : p.1 = 0
        · exact ⟨p, marked_axis_subset_ribbon i ⟨hp0, hp.2⟩, rfl⟩
        · exact (hneg ⟨p, ⟨⟨hp.1, hp0⟩, hp.2⟩, rfl⟩ hxX).elim
  · apply Subset.antisymm
    · rintro x ⟨p, hp, rfl⟩
      refine ⟨hS.subset ⟨p, Or.inr hp, rfl⟩, ?_⟩
      by_cases hp0 : p.1 = 0
      · exact fun h => disjoint_left.mp disjoint_interior_frontier h (haxis ⟨hp0, hp.2⟩)
      · exact fun h => hneg ⟨p, ⟨⟨hp.1, hp0⟩, hp.2⟩, rfl⟩ (interior_subset h)
    · rintro x ⟨hx, hxX⟩
      obtain ⟨p, hp, rfl⟩ := hS.symm.subset hx
      rcases hp with hp | hp
      · by_cases hp0 : p.1 = 0
        · exact ⟨p, marked_axis_subset_ribbon j ⟨hp0, hp.2⟩, rfl⟩
        · exact (hxX (hpos ⟨p, ⟨⟨hp.1, hp0⟩, hp.2⟩, rfl⟩)).elim
      · exact ⟨p, hp, rfl⟩

theorem HasPLCrossingAt.opposite_marked_cell_ribbon_images
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S X C : Set E}
    {G : (ℝ × ℝ) × ℝ → E} (hG : IsPLHomeomorphOn G spliceCylinder C) (i : Fin 4)
    (hS : G '' (markedRibbon i ∪ markedRibbon (i + 2)) = C ∩ S)
    (hF : G '' (markedRibbon (i + 1) ∪ markedRibbon (i + 3)) =
      C ∩ frontier X)
    (hc : G (0, 1 / 2) ∈ interior C)
    (hcross : HasPLCrossingAt S (frontier X) (G (0, 1 / 2)))
    (hball : ∀ N ∈ 𝓝 (G (0, 1 / 2)),
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (g : EuclideanSpace ℝ (Fin 2) → E),
        0 < r ∧ ContinuousOn g (Metric.ball c r) ∧ InjOn g (Metric.ball c r) ∧
          MapsTo g (Metric.ball c r) (S ∩ N) ∧ g c = G (0, 1 / 2))
    (hX : IsClosed X) (hreg : closure (interior X) = X) :
    (G '' markedRibbon i = (C ∩ S) ∩ X ∧
      G '' markedRibbon (i + 2) = (C ∩ S) \ interior X) ∨
    (G '' markedRibbon i = (C ∩ S) \ interior X ∧
      G '' markedRibbon (i + 2) = (C ∩ S) ∩ X) := by
  have haxis : MapsTo G markedAxis (frontier X) := fun p hp =>
    (hF.subset ⟨p, Or.inl (marked_axis_subset_ribbon (i + 1) hp), rfl⟩).2
  rcases hcross.opposite_marked_cell_ribbon_sides hG i hS hF hc hball hX hreg with h | h
  · exact Or.inl (ribbon_images_of_core_sides hS haxis hX h.1 h.2)
  · have hS' := (congrArg (fun Z => G '' Z) (union_comm _ _)).trans hS
    exact Or.inr (ribbon_images_of_core_sides hS' haxis hX h.2 h.1).symm

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

def squareSign (a b : Bool) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
  (if a then LinearEquiv.neg ℝ else LinearEquiv.refl ℝ ℝ).prodCongr
    (if b then LinearEquiv.neg ℝ else LinearEquiv.refl ℝ ℝ)

def cellSign (a b : Bool) : ((ℝ × ℝ) × ℝ) ≃ₗ[ℝ] ((ℝ × ℝ) × ℝ) :=
  (squareSign a b).prodCongr (LinearEquiv.refl ℝ ℝ)

def spokeSignPerm (a b : Bool) : Equiv.Perm (Fin 4) :=
  (if a then Equiv.swap 0 2 else Equiv.refl _).trans
    (if b then Equiv.swap 1 3 else Equiv.refl _)

private theorem square_sign_involutive (a b : Bool) :
    Function.Involutive (squareSign a b) := by
  intro p
  cases a <;> cases b <;> simp [squareSign]

private theorem square_sign_mapsTo (a b : Bool) :
    MapsTo (squareSign a b) spliceSquare spliceSquare := by
  rintro ⟨x, y⟩ ⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩
  cases a <;> cases b <;>
    simp only [squareSign, Bool.false_eq_true, ↓reduceIte, LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply, LinearEquiv.neg_apply, spliceSquare,
      mem_prod, mem_Icc] <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem square_sign_image (a b : Bool) :
    squareSign a b '' spliceSquare = spliceSquare := by
  apply Subset.antisymm (image_subset_iff.mpr (square_sign_mapsTo a b))
  intro p hp
  exact ⟨squareSign a b p, square_sign_mapsTo a b hp,
    square_sign_involutive a b p⟩

private theorem square_sign_leaf (a b : Bool) (i : Fin 4) :
    squareSign a b (fourSpokeModelLeaf i) =
      fourSpokeModelLeaf (spokeSignPerm a b i) := by
  cases a <;> cases b <;> fin_cases i <;>
    norm_num [squareSign, spokeSignPerm, fourSpokeModelLeaf,
      Equiv.swap_apply_def, Fin.ext_iff]

theorem cell_sign_axis (a b : Bool) (t : ℝ) :
    cellSign a b (0, t) = (0, t) := by
  simp [cellSign]

theorem cell_sign_face_image (a b : Bool) (T : Set ℝ) :
    cellSign a b '' (spliceSquare ×ˢ T) = spliceSquare ×ˢ T := by
  change Prod.map (squareSign a b) id '' _ = _
  rw [prodMap_image_prod, square_sign_image, image_id]

theorem cell_sign_ribbon_image (a b : Bool) (i : Fin 4) :
    cellSign a b '' markedRibbon i =
      markedRibbon (spokeSignPerm a b i) := by
  change Prod.map (squareSign a b) id '' _ = _
  rw [markedRibbon, prodMap_image_prod, image_id]
  have h := image_segment ℝ (squareSign a b).toLinearMap.toAffineMap
    (0 : ℝ × ℝ) (fourSpokeModelLeaf i)
  change squareSign a b '' _ =
    segment ℝ (squareSign a b 0)
      (squareSign a b (fourSpokeModelLeaf i)) at h
  rw [map_zero, square_sign_leaf] at h
  rw [h]
  rfl

theorem isPLHomeomorphOn_cell_sign (a b : Bool) :
    IsPLHomeomorphOn (cellSign a b) spliceCylinder spliceCylinder := by
  have hpoly := isHPolytope_spliceCylinder.isPolyhedron
  have h := isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hpoly
    ((isPiecewiseAffineOn_of_affine
      (cellSign a b).toLinearMap.toAffineMap isOpen_univ).mono_of_isPolyhedron
        hpoly (subset_univ _)) (cellSign a b).injective.injOn.bijOn_image
  change IsPLHomeomorphOn (cellSign a b) spliceCylinder
    (cellSign a b '' (spliceSquare ×ˢ Icc (0 : ℝ) 1)) at h
  rwa [cell_sign_face_image] at h

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem exists_cell_sign_for_opposite_pairs
    {E : Type*} {G : (ℝ × ℝ) × ℝ → E} {P : Fin 4 → Set E}
    (heven : (G '' markedRibbon 0 = P 0 ∧
        G '' markedRibbon 2 = P 2) ∨
      (G '' markedRibbon 0 = P 2 ∧ G '' markedRibbon 2 = P 0))
    (hodd : (G '' markedRibbon 1 = P 1 ∧
        G '' markedRibbon 3 = P 3) ∨
      (G '' markedRibbon 1 = P 3 ∧ G '' markedRibbon 3 = P 1)) :
    ∃ a b : Bool, ∀ i, G '' markedRibbon (spokeSignPerm a b i) = P i := by
  rcases heven with he | he <;> rcases hodd with ho | ho
  · refine ⟨false, false, ?_⟩
    intro i
    fin_cases i <;> simp only [spokeSignPerm, Bool.false_eq_true,
      ↓reduceIte, Equiv.trans_apply, Equiv.refl_apply] <;>
      first | exact he.1 | exact he.2 | exact ho.1 | exact ho.2
  · refine ⟨false, true, ?_⟩
    intro i
    fin_cases i <;> simp only [spokeSignPerm, Bool.false_eq_true,
      ↓reduceIte, Equiv.trans_apply, Equiv.refl_apply, Equiv.swap_apply_def] <;>
      norm_num [Fin.ext_iff] <;> first | exact he.1 | exact he.2 | exact ho.1 | exact ho.2
  · refine ⟨true, false, ?_⟩
    intro i
    fin_cases i <;> simp only [spokeSignPerm, Bool.false_eq_true,
      ↓reduceIte, Equiv.trans_apply, Equiv.refl_apply, Equiv.swap_apply_def] <;>
      norm_num [Fin.ext_iff] <;> first | exact he.1 | exact he.2 | exact ho.1 | exact ho.2
  · refine ⟨true, true, ?_⟩
    intro i
    fin_cases i <;> simp only [spokeSignPerm, ↓reduceIte,
      Equiv.trans_apply, Equiv.swap_apply_def] <;>
      norm_num [Fin.ext_iff] <;> first | exact he.1 | exact he.2 | exact ho.1 | exact ho.2

theorem exists_marked_cell_side_alignment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S₀ S₁ X Y C : Set E} {G : (ℝ × ℝ) × ℝ → E}
    (hG : IsPLHomeomorphOn G spliceCylinder C)
    (hS₀ : G '' (markedRibbon 0 ∪ markedRibbon 2) = C ∩ S₀)
    (hS₁ : G '' (markedRibbon 1 ∪ markedRibbon 3) = C ∩ S₁)
    (hFX : C ∩ S₀ = C ∩ frontier X) (hFY : C ∩ S₁ = C ∩ frontier Y)
    (hc : G (0, 1 / 2) ∈ interior C)
    (hcross : HasPLCrossingAt S₀ S₁ (G (0, 1 / 2)))
    (hball₀ : ∀ N ∈ 𝓝 (G (0, 1 / 2)),
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (g : EuclideanSpace ℝ (Fin 2) → E),
        0 < r ∧ ContinuousOn g (Metric.ball c r) ∧ InjOn g (Metric.ball c r) ∧
          MapsTo g (Metric.ball c r) (S₀ ∩ N) ∧ g c = G (0, 1 / 2))
    (hball₁ : ∀ N ∈ 𝓝 (G (0, 1 / 2)),
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (g : EuclideanSpace ℝ (Fin 2) → E),
        0 < r ∧ ContinuousOn g (Metric.ball c r) ∧ InjOn g (Metric.ball c r) ∧
          MapsTo g (Metric.ball c r) (S₁ ∩ N) ∧ g c = G (0, 1 / 2))
    (hX : IsClosed X) (hY : IsClosed Y)
    (hregX : closure (interior X) = X) (hregY : closure (interior Y) = Y) :
    ∃ H : (ℝ × ℝ) × ℝ → E, IsPLHomeomorphOn H spliceCylinder C ∧
      (∀ t, H (0, t) = G (0, t)) ∧
      (∀ T : Set ℝ, H '' (spliceSquare ×ˢ T) = G '' (spliceSquare ×ˢ T)) ∧
      H '' markedRibbon 0 = (C ∩ S₀) ∩ Y ∧
      H '' markedRibbon 2 = (C ∩ S₀) \ interior Y ∧
      H '' markedRibbon 1 = (C ∩ S₁) ∩ X ∧
      H '' markedRibbon 3 = (C ∩ S₁) \ interior X := by
  have hcross₀ : HasPLCrossingAt S₀ (frontier Y) (G (0, 1 / 2)) := by
    apply hcross.congr (Filter.Eventually.of_forall fun _ => Iff.rfl)
    filter_upwards [isOpen_interior.mem_nhds hc] with x hx
    exact ⟨fun h => (hFY.subset ⟨interior_subset hx, h⟩).2,
      fun h => (hFY.symm.subset ⟨interior_subset hx, h⟩).2⟩
  have hcross₁ : HasPLCrossingAt S₁ (frontier X) (G (0, 1 / 2)) := by
    apply hcross.symm.congr (Filter.Eventually.of_forall fun _ => Iff.rfl)
    filter_upwards [isOpen_interior.mem_nhds hc] with x hx
    exact ⟨fun h => (hFX.subset ⟨interior_subset hx, h⟩).2,
      fun h => (hFX.symm.subset ⟨interior_subset hx, h⟩).2⟩
  have heven := hcross₀.opposite_marked_cell_ribbon_images hG 0 hS₀
    (hS₁.trans hFY) hc hball₀ hY hregY
  have hodd := hcross₁.opposite_marked_cell_ribbon_images hG 1 hS₁
    ((congrArg (fun Z => G '' Z) (union_comm _ _)).trans (hS₀.trans hFX))
      hc hball₁ hX hregX
  let P : Fin 4 → Set E := ![(C ∩ S₀) ∩ Y, (C ∩ S₁) ∩ X,
    (C ∩ S₀) \ interior Y, (C ∩ S₁) \ interior X]
  obtain ⟨a, b, hab⟩ := exists_cell_sign_for_opposite_pairs (P := P) heven hodd
  let H := G ∘ cellSign a b
  have himage (i : Fin 4) : H '' markedRibbon i = P i := by
    rw [show H = G ∘ cellSign a b from rfl, image_comp,
      cell_sign_ribbon_image, hab]
  refine ⟨H, (isPLHomeomorphOn_cell_sign a b).trans hG, ?_, ?_,
    himage 0, himage 2, himage 1, himage 3⟩
  · intro t
    exact congrArg G (cell_sign_axis a b t)
  · intro T
    rw [show H = G ∘ cellSign a b from rfl, image_comp,
      cell_sign_face_image]

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_marked_cell_page_alignment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S₀ S₁ X Y C N W₀ W₁ : Set E} {P : Fin 4 → Set E}
    {G : (ℝ × ℝ) × ℝ → E} (hG : IsPLHomeomorphOn G spliceCylinder C)
    (hS₀ : G '' (markedRibbon 0 ∪ markedRibbon 2) = C ∩ S₀)
    (hS₁ : G '' (markedRibbon 1 ∪ markedRibbon 3) = C ∩ S₁)
    (hFX : C ∩ S₀ = C ∩ frontier X) (hFY : C ∩ S₁ = C ∩ frontier Y)
    (hc : G (0, 1 / 2) ∈ interior C)
    (hcross : HasPLCrossingAt S₀ S₁ (G (0, 1 / 2)))
    (hball₀ : ∀ O ∈ 𝓝 (G (0, 1 / 2)),
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (g : EuclideanSpace ℝ (Fin 2) → E),
        0 < r ∧ ContinuousOn g (Metric.ball c r) ∧ InjOn g (Metric.ball c r) ∧
          MapsTo g (Metric.ball c r) (S₀ ∩ O) ∧ g c = G (0, 1 / 2))
    (hball₁ : ∀ O ∈ 𝓝 (G (0, 1 / 2)),
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (g : EuclideanSpace ℝ (Fin 2) → E),
        0 < r ∧ ContinuousOn g (Metric.ball c r) ∧ InjOn g (Metric.ball c r) ∧
          MapsTo g (Metric.ball c r) (S₁ ∩ O) ∧ g c = G (0, 1 / 2))
    (hX : IsClosed X) (hY : IsClosed Y)
    (hregX : closure (interior X) = X) (hregY : closure (interior Y) = Y)
    (hCN : C ⊆ N) (hNW₀ : N ∩ S₀ = N ∩ W₀) (hNW₁ : N ∩ S₁ = N ∩ W₁)
    (hP₀ : P 0 = W₀ ∩ Y) (hP₂ : P 2 = W₀ \ interior Y)
    (hP₁ : P 1 = W₁ ∩ X) (hP₃ : P 3 = W₁ \ interior X) :
    ∃ H : (ℝ × ℝ) × ℝ → E, IsPLHomeomorphOn H spliceCylinder C ∧
      (∀ t, H (0, t) = G (0, t)) ∧
      (∀ T : Set ℝ, H '' (spliceSquare ×ˢ T) = G '' (spliceSquare ×ˢ T)) ∧
      ∀ i, H '' markedRibbon i = C ∩ P i := by
  have hCW₀ : C ∩ S₀ = C ∩ W₀ := by
    have h := congrArg (fun A => C ∩ A) hNW₀
    rwa [← inter_assoc, inter_eq_left.mpr hCN, ← inter_assoc, inter_eq_left.mpr hCN] at h
  have hCW₁ : C ∩ S₁ = C ∩ W₁ := by
    have h := congrArg (fun A => C ∩ A) hNW₁
    rwa [← inter_assoc, inter_eq_left.mpr hCN, ← inter_assoc, inter_eq_left.mpr hCN] at h
  obtain ⟨H, hH, haxis, hfaces, h₀, h₂, h₁, h₃⟩ := exists_marked_cell_side_alignment hG
    hS₀ hS₁ hFX hFY hc hcross hball₀ hball₁ hX hY hregX hregY
  refine ⟨H, hH, haxis, hfaces, ?_⟩
  intro i
  fin_cases i
  · change H '' markedRibbon 0 = C ∩ P 0
    simpa only [hP₀, hCW₀, inter_assoc] using h₀
  · change H '' markedRibbon 1 = C ∩ P 1
    simpa only [hP₁, hCW₁, inter_assoc] using h₁
  · change H '' markedRibbon 2 = C ∩ P 2
    simpa only [hP₂, hCW₀, inter_sdiff_assoc] using h₂
  · change H '' markedRibbon 3 = C ∩ P 3
    simpa only [hP₃, hCW₁, inter_sdiff_assoc] using h₃

end DifferentialGeometry.Topology.PiecewiseLinear

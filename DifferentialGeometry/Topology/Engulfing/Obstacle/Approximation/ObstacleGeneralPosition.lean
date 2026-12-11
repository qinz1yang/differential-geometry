module

public import DifferentialGeometry.Topology.Engulfing.Obstacle.Augmentation.ObstacleAugmentation
public import DifferentialGeometry.Topology.PiecewiseLinear.Approximation.RelativeApproximation
public import DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.BarycentricSubcomplex
public import DifferentialGeometry.Topology.PiecewiseLinear.Approximation.RelativeSimplicialApproximation
public import DifferentialGeometry.Topology.SimplicialComplex.Refinement.RefinementRestriction
public import DifferentialGeometry.Topology.SimplicialComplex.Stellar.GridSubdivision
public import DifferentialGeometry.Topology.Engulfing.Obstacle.Augmentation.ObstacleExpansionCompatibility

@[expose] public section

namespace DifferentialGeometry.Topology.Engulfing

open Set _root_.Geometry _root_.Topology

noncomputable section

variable {E : Type*} [DecidableEq E]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n d p : ℕ}

structure RelativeGeneralPositionApproximation
    (K L : SimplicialComplex ℝ E) (T : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (f : C(K.space, EuclideanSpace ℝ (Fin n))) (d p : ℕ) (ε : ℝ) where
  augmentation : ObstacleAugmentation K L T f d p
  expansions : augmentation.preservesSourceExpansions
  vertices : EuclideanSpace ℝ (Fin augmentation.ambientDimension) → EuclideanSpace ℝ (Fin n)
  correction : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)
  approximation : C(K.space, EuclideanSpace ℝ (Fin n))
  generalPosition : ∀ s : Finset (EuclideanSpace ℝ (Fin augmentation.ambientDimension)),
    (s : Set (EuclideanSpace ℝ (Fin augmentation.ambientDimension))) ⊆ augmentation.joint.vertices →
      s.card ≤ n + 1 → AffineIndependent ℝ (fun x : s => vertices x.val)
  fixed_exact : ∀ x : augmentation.joint.space, x.val ∈ augmentation.fixedImage.space →
    PiecewiseLinear.Approximation.correctedInterpolant augmentation.joint augmentation.joint_finite vertices correction x =
      augmentation.oldMap x
  source_exact : ∀ x, approximation x =
    PiecewiseLinear.Approximation.correctedInterpolant augmentation.joint augmentation.joint_finite vertices correction
      (augmentation.sourceMap x)
  relative : ∀ x : K.space, x.val ∈ L.space → approximation x = f x
  near : ∀ x, ‖approximation x - f x‖ < ε
  correction_near : ∀ y, ‖correction y - y‖ < ε
  inverse_near : ∀ y, ‖correction.symm y - y‖ < ε
  obstacle_image : T.space = ⋃ s ∈ augmentation.obstacleImage.faces,
    correction '' convexHull ℝ (vertices ''
      (s : Set (EuclideanSpace ℝ (Fin augmentation.ambientDimension))))
  raw_oscillation : ∀ s ∈ augmentation.joint.faces, ∀ x y : augmentation.joint.space,
    x.val ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin augmentation.ambientDimension))) →
    y.val ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin augmentation.ambientDimension))) →
    ‖PiecewiseLinear.interpolateVertices augmentation.joint augmentation.joint_finite vertices x -
      PiecewiseLinear.interpolateVertices augmentation.joint augmentation.joint_finite vertices y‖ < 5 * ε

section

variable {E : Type*} [DecidableEq E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n d p : ℕ}

omit [DecidableEq E] in
theorem correctedInterpolant_image_subcomplex
    (K J : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hJK : J.faces ⊆ K.faces)
    (w : E → EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)) :
    PiecewiseLinear.Approximation.correctedInterpolant K hK w H '' {x : K.space | x.val ∈ J.space} =
      ⋃ s ∈ J.faces, H '' convexHull ℝ (w '' (s : Set E)) := by
  classical
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
    apply mem_iUnion₂.mpr
    refine ⟨s, hs, mem_image_of_mem H ?_⟩
    exact (PiecewiseLinear.Approximation.interpolateVertices_image_face K hK w ⟨s, hJK hs⟩).subset
      (mem_image_of_mem _ hxs)
  · intro hy
    obtain ⟨s, hs, z, hz, rfl⟩ := mem_iUnion₂.mp hy
    obtain ⟨x, hx, he⟩ := (PiecewiseLinear.Approximation.interpolateVertices_image_face K hK w ⟨s, hJK hs⟩).symm.subset hz
    refine ⟨x, J.convexHull_subset_space hs hx, ?_⟩
    exact congrArg H he

omit [DecidableEq E] [FiniteDimensional ℝ E] in
theorem ObstacleAugmentation.exists_approximation
    {K L : SimplicialComplex ℝ E}
    {T : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))}
    {f : C(K.space, EuclideanSpace ℝ (Fin n))}
    (a : ObstacleAugmentation K L T f d p) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ w : EuclideanSpace ℝ (Fin a.ambientDimension) → EuclideanSpace ℝ (Fin n),
      ∃ H : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
      ∃ g : C(K.space, EuclideanSpace ℝ (Fin n)),
      let P := DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivisionIter a.joint N
      let hP := DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivisionIter_finite_faces a.joint a.joint_finite N
      let hspace := DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivisionIter_space a.joint N
      (∀ s : Finset (EuclideanSpace ℝ (Fin a.ambientDimension)),
        (s : Set (EuclideanSpace ℝ (Fin a.ambientDimension))) ⊆ P.vertices → s.card ≤ n + 1 →
          AffineIndependent ℝ (fun x : s => w x.val)) ∧
      (∀ x, g x = PiecewiseLinear.Approximation.correctedInterpolant P hP w H ((Homeomorph.setCongr hspace).symm (a.sourceMap x))) ∧
      (∀ x : K.space, x.val ∈ L.space → g x = f x) ∧
      (∀ x, ‖g x - f x‖ < ε) ∧
      (∀ y, ‖H y - y‖ < ε) ∧ (∀ y, ‖H.symm y - y‖ < ε) ∧
      (T.space = ⋃ s ∈ (DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivisionIter a.obstacleImage N).faces,
        H '' convexHull ℝ (w '' (s : Set (EuclideanSpace ℝ (Fin a.ambientDimension))))) ∧
      ∃ R : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin a.ambientDimension)),
        R.faces.Finite ∧ R.space = P.space ∧ DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.simplicialRefines R P ∧
        (∀ s ∈ R.faces, s.card ≤ d + 1) ∧
        ∀ s ∈ R.faces, ∃ B : EuclideanSpace ℝ (Fin a.ambientDimension) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
          ∀ x : P.space,
            x.val ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin a.ambientDimension))) →
              PiecewiseLinear.Approximation.correctedInterpolant P hP w H x = B x.val := by
  classical
  obtain ⟨N, w, H, hgp, hrel, hnear, hPL, hHsmall, hHinv⟩ :=
    PiecewiseLinear.Approximation.exists_relative_barycentric_approximation a.joint a.joint_finite
      a.fixedImage a.fixedImage_faces a.joint_dimension a.oldMap a.fixed_affine a.fixed_injective hε
  let P := DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivisionIter a.joint N
  let hP := DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivisionIter_finite_faces a.joint a.joint_finite N
  let hspace := DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivisionIter_space a.joint N
  let e : P.space ≃ₜ a.joint.space := Homeomorph.setCongr hspace
  let C := PiecewiseLinear.Approximation.correctedInterpolant P hP w H
  let g : C(K.space, EuclideanSpace ℝ (Fin n)) :=
    (C.comp (⟨e.symm, e.symm.continuous⟩ : C(a.joint.space, P.space))).comp a.sourceMap
  have hJimage : C '' {x : P.space | x.val ∈ a.obstacleImage.space} = T.space := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, hz⟩ := a.obstacleImage_space.subset hx
      have he : a.obstacleMap z = e x := Subtype.ext hz
      have hc : C x = a.oldMap (e x) := hrel x (a.obstacle_fixed hx)
      rw [hc, ← he, a.oldMap_obstacle]
      exact z.property
    · intro hy
      let z : T.space := ⟨y, hy⟩
      have hzT : (a.obstacleMap z).val ∈ a.obstacleImage.space :=
        a.obstacleImage_space.symm.subset (mem_range_self z)
      refine ⟨e.symm (a.obstacleMap z), hzT, ?_⟩
      have hc := hrel (e.symm (a.obstacleMap z)) (a.obstacle_fixed hzT)
      change C (e.symm (a.obstacleMap z)) = a.oldMap (e (e.symm (a.obstacleMap z))) at hc
      rw [e.apply_symm_apply, a.oldMap_obstacle] at hc
      exact hc
  refine ⟨N, w, H, g, hgp, fun _ => rfl, ?_, ?_, hHsmall, hHinv, ?_, hPL⟩
  · intro x hx
    have he := hrel (e.symm (a.sourceMap x)) (a.source_fixed x hx)
    change g x = a.oldMap (e (e.symm (a.sourceMap x))) at he
    simpa only [e.apply_symm_apply, a.oldMap_source] using he
  · intro x
    have he := hnear (e.symm (a.sourceMap x))
    change ‖g x - a.oldMap (e (e.symm (a.sourceMap x)))‖ < ε at he
    simpa only [e.apply_symm_apply, a.oldMap_source] using he
  · let J := DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivisionIter a.obstacleImage N
    have hJP : J.faces ⊆ P.faces := DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivisionIter_faces_subset a.obstacleImage_faces N
    have hJs : J.space = a.obstacleImage.space := DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivisionIter_space a.obstacleImage N
    rw [← correctedInterpolant_image_subcomplex P J hP hJP w H]
    exact hJimage.symm.trans (by rw [hJs])

end

section

variable {E : Type*} [DecidableEq E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n d p : ℕ}

omit [DecidableEq E] [FiniteDimensional ℝ E] in
theorem ObstacleAugmentation.exists_stellar_approximation
    {K L : SimplicialComplex ℝ E}
    {T : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))}
    {f : C(K.space, EuclideanSpace ℝ (Fin n))}
    (a : ObstacleAugmentation K L T f d p) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin a.ambientDimension)),
      ∃ hP : P.faces.Finite, ∃ hspace : P.space = a.joint.space,
      ∃ w : EuclideanSpace ℝ (Fin a.ambientDimension) → EuclideanSpace ℝ (Fin n),
      ∃ H : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
      ∃ g : C(K.space, EuclideanSpace ℝ (Fin n)),
      DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.simplicialRefines P a.joint ∧ (∀ s ∈ P.faces, s.card ≤ d + 1) ∧
      (∀ A C, DifferentialGeometry.Topology.SimplicialComplex.Expansion.FiniteSimplexExpansionIn a.joint A C → DifferentialGeometry.Topology.SimplicialComplex.Expansion.FiniteSimplexExpansionIn P A C) ∧
      (∀ s : Finset (EuclideanSpace ℝ (Fin a.ambientDimension)),
        (s : Set (EuclideanSpace ℝ (Fin a.ambientDimension))) ⊆ P.vertices → s.card ≤ n + 1 →
          AffineIndependent ℝ (fun x : s => w x.val)) ∧
      (∀ x : P.space, x.val ∈ a.fixedImage.space →
        PiecewiseLinear.Approximation.correctedInterpolant P hP w H x = a.oldMap (Homeomorph.setCongr hspace x)) ∧
      (∀ x, g x = PiecewiseLinear.Approximation.correctedInterpolant P hP w H ((Homeomorph.setCongr hspace).symm (a.sourceMap x))) ∧
      (∀ x : K.space, x.val ∈ L.space → g x = f x) ∧
      (∀ x, ‖g x - f x‖ < ε) ∧
      (∀ y, ‖H y - y‖ < ε) ∧ (∀ y, ‖H.symm y - y‖ < ε) ∧
      (T.space = ⋃ s ∈ (DifferentialGeometry.Topology.SimplicialComplex.Refinement.complexRestriction P a.obstacleImage).faces,
        H '' convexHull ℝ (w '' (s : Set (EuclideanSpace ℝ (Fin a.ambientDimension))))) ∧
      (∃ R : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin a.ambientDimension)),
        R.faces.Finite ∧ R.space = P.space ∧ DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.simplicialRefines R P ∧
        (∀ s ∈ R.faces, s.card ≤ d + 1) ∧
        ∀ s ∈ R.faces, ∃ B : EuclideanSpace ℝ (Fin a.ambientDimension) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
          ∀ x : P.space,
            x.val ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin a.ambientDimension))) →
              PiecewiseLinear.Approximation.correctedInterpolant P hP w H x = B x.val) ∧
      (∀ s ∈ P.faces, ∀ x y : P.space,
        x.val ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin a.ambientDimension))) →
        y.val ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin a.ambientDimension))) →
        ‖PiecewiseLinear.interpolateVertices P hP w x - PiecewiseLinear.interpolateVertices P hP w y‖ < 5 * ε) := by
  classical
  obtain ⟨P, hP, hspace, w, H, href, hdim, hexp, hgp, hrel, hnear, hPL, hHsmall, hHinv, hosc⟩ :=
    PiecewiseLinear.Approximation.exists_relative_stellar_approximation_preserving_expansions a.joint a.joint_finite
      a.fixedImage a.fixedImage_faces a.joint_dimension a.oldMap a.fixed_affine a.fixed_injective hε
  let e : P.space ≃ₜ a.joint.space := Homeomorph.setCongr hspace
  let C := PiecewiseLinear.Approximation.correctedInterpolant P hP w H
  let g : C(K.space, EuclideanSpace ℝ (Fin n)) :=
    (C.comp (⟨e.symm, e.symm.continuous⟩ : C(a.joint.space, P.space))).comp a.sourceMap
  have hJimage : C '' {x : P.space | x.val ∈ a.obstacleImage.space} = T.space := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, hz⟩ := a.obstacleImage_space.subset hx
      have he : a.obstacleMap z = e x := Subtype.ext hz
      have hc : C x = a.oldMap (e x) := hrel x (a.obstacle_fixed hx)
      rw [hc, ← he, a.oldMap_obstacle]
      exact z.property
    · intro hy
      let z : T.space := ⟨y, hy⟩
      have hzT : (a.obstacleMap z).val ∈ a.obstacleImage.space :=
        a.obstacleImage_space.symm.subset (mem_range_self z)
      refine ⟨e.symm (a.obstacleMap z), hzT, ?_⟩
      have hc := hrel (e.symm (a.obstacleMap z)) (a.obstacle_fixed hzT)
      change C (e.symm (a.obstacleMap z)) = a.oldMap (e (e.symm (a.obstacleMap z))) at hc
      rw [e.apply_symm_apply, a.oldMap_obstacle] at hc
      exact hc
  refine ⟨P, hP, hspace, w, H, g, href, hdim, hexp, hgp, hrel,
    fun _ => rfl, ?_, ?_, hHsmall, hHinv, ?_, hPL, hosc⟩
  · intro x hx
    have he := hrel (e.symm (a.sourceMap x)) (a.source_fixed x hx)
    change g x = a.oldMap (e (e.symm (a.sourceMap x))) at he
    simpa only [e.apply_symm_apply, a.oldMap_source] using he
  · intro x
    have he := hnear (e.symm (a.sourceMap x))
    change ‖g x - a.oldMap (e (e.symm (a.sourceMap x)))‖ < ε at he
    simpa only [e.apply_symm_apply, a.oldMap_source] using he
  · let J := DifferentialGeometry.Topology.SimplicialComplex.Refinement.complexRestriction P a.obstacleImage
    have hJP : J.faces ⊆ P.faces := DifferentialGeometry.Topology.SimplicialComplex.Refinement.complexRestriction_faces_subset P a.obstacleImage
    have hJs : J.space = a.obstacleImage.space :=
      DifferentialGeometry.Topology.SimplicialComplex.Refinement.complexRestriction_space_of_refines P a.joint a.obstacleImage href hspace a.obstacleImage_faces
    rw [← correctedInterpolant_image_subcomplex P J hP hJP w H]
    exact hJimage.symm.trans (by rw [hJs])

end

section

variable {E : Type*} [DecidableEq E]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n d p : ℕ} {K L : SimplicialComplex ℝ E}
  {T : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))}
  {f : C(K.space, EuclideanSpace ℝ (Fin n))}

omit [FiniteDimensional ℝ E] in
theorem ObstacleAugmentation.exists_compatible_generalPosition
    (a : ObstacleAugmentation K L T f d p) (ha : a.preservesSourceExpansions)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ObstacleAugmentation K L T f d p, b.preservesSourceExpansions ∧
      ∃ w : EuclideanSpace ℝ (Fin b.ambientDimension) → EuclideanSpace ℝ (Fin n),
      ∃ H : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
      ∃ g : C(K.space, EuclideanSpace ℝ (Fin n)),
      (∀ s : Finset (EuclideanSpace ℝ (Fin b.ambientDimension)),
        (s : Set (EuclideanSpace ℝ (Fin b.ambientDimension))) ⊆ b.joint.vertices →
          s.card ≤ n + 1 → AffineIndependent ℝ (fun x : s => w x.val)) ∧
      (∀ x : b.joint.space, x.val ∈ b.fixedImage.space →
        PiecewiseLinear.Approximation.correctedInterpolant b.joint b.joint_finite w H x = b.oldMap x) ∧
      (∀ x, g x = PiecewiseLinear.Approximation.correctedInterpolant b.joint b.joint_finite w H (b.sourceMap x)) ∧
      (∀ x : K.space, x.val ∈ L.space → g x = f x) ∧
      (∀ x, ‖g x - f x‖ < ε) ∧
      (∀ y, ‖H y - y‖ < ε) ∧ (∀ y, ‖H.symm y - y‖ < ε) ∧
      (T.space = ⋃ s ∈ b.obstacleImage.faces,
        H '' convexHull ℝ (w '' (s : Set (EuclideanSpace ℝ (Fin b.ambientDimension))))) ∧
      (∀ s ∈ b.joint.faces, ∀ x y : b.joint.space,
        x.val ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin b.ambientDimension))) →
        y.val ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin b.ambientDimension))) →
        ‖PiecewiseLinear.interpolateVertices b.joint b.joint_finite w x -
          PiecewiseLinear.interpolateVertices b.joint b.joint_finite w y‖ < 5 * ε) := by
  obtain ⟨P, hP, hspace, w, H, g, href, hdim, hexp, hgp, hfixed, hg,
    hrel, hnear, hH, hHinv, hT, hPL, hosc⟩ := a.exists_stellar_approximation hε
  let b := a.refine P hP href hspace
  refine ⟨b, ha.refine P hP href hspace hexp, w, H, g,
    hgp, ?_, hg, hrel, hnear, hH, hHinv, hT, hosc⟩
  intro x hx
  apply hfixed x
  exact (a.refine_fixedImage_space P hP href hspace).subset hx

end

section

omit [FiniteDimensional ℝ E] in
theorem ObstacleAugmentation.exists_relativeGeneralPositionApproximation
    {K L : SimplicialComplex ℝ E} {T : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))}
    {f : C(K.space, EuclideanSpace ℝ (Fin n))}
    (a : ObstacleAugmentation K L T f d p) (ha : a.preservesSourceExpansions)
    {ε : ℝ} (hε : 0 < ε) : Nonempty (RelativeGeneralPositionApproximation K L T f d p ε) := by
  obtain ⟨b, hb, w, H, g, hgp, hfix, hg, hrel, hnear, hH, hHinv, hT, hosc⟩ :=
    a.exists_compatible_generalPosition ha hε
  exact ⟨⟨b, hb, w, H, g, hgp, hfix, hg, hrel, hnear, hH, hHinv, hT, hosc⟩⟩

theorem exists_relativeGeneralPositionApproximation
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hLK : L.faces ⊆ K.faces)
    (T : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))) (hT : T.faces.Finite)
    (hKd : ∀ s ∈ K.faces, s.card ≤ d + 1)
    (hTp : ∀ s ∈ T.faces, s.card ≤ p + 1) (hpd : p ≤ d)
    (f : C(K.space, EuclideanSpace ℝ (Fin n)))
    (hPL : ∀ s ∈ L.faces, ∃ A : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ x : K.space, x.val ∈ convexHull ℝ (s : Set E) → f x = A x.val)
    (hinj : InjOn f (Subtype.val ⁻¹' L.space)) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (RelativeGeneralPositionApproximation K L T f d p ε) := by
  obtain ⟨a⟩ := exists_obstacleAugmentation K L hK hLK T hT hKd hTp hpd f hPL hinj
  obtain ⟨b, hb⟩ := a.exists_preserving_source_expansions hK hKd
  exact b.exists_relativeGeneralPositionApproximation hb hε

end

end

end DifferentialGeometry.Topology.Engulfing

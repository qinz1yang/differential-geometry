module

public import DifferentialGeometry.Topology.Engulfing.Obstacle.Augmentation.ObstacleRefinement
public import DifferentialGeometry.Topology.Engulfing.Obstacle.Augmentation.ObstacleSourceSubdivision
public import DifferentialGeometry.Topology.SimplicialComplex.Expansion.ExpansionImageRefinement
public import DifferentialGeometry.Topology.SimplicialComplex.Refinement.RelativeTriangulationExtension

@[expose] public section

namespace DifferentialGeometry.Topology.Engulfing

open Set _root_.Geometry _root_.Topology

noncomputable section

variable {E : Type*} [DecidableEq E]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n d p : ℕ} {K L : SimplicialComplex ℝ E}
  {T : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))}
  {f : C(K.space, EuclideanSpace ℝ (Fin n))}

def ObstacleAugmentation.preservesSourceExpansions
    (a : ObstacleAugmentation K L T f d p) : Prop :=
  ∀ A C, C ⊆ K.space → DifferentialGeometry.Topology.SimplicialComplex.Expansion.FiniteSimplexExpansionIn K A C →
    DifferentialGeometry.Topology.SimplicialComplex.Expansion.FiniteSimplexExpansionIn a.joint
      ((fun x : K.space => (a.sourceMap x).val) '' (Subtype.val ⁻¹' A))
      ((fun x : K.space => (a.sourceMap x).val) '' (Subtype.val ⁻¹' C))

omit [FiniteDimensional ℝ E] in
theorem ObstacleAugmentation.preservesSourceExpansions.refine
    {a : ObstacleAugmentation K L T f d p} (h : a.preservesSourceExpansions)
    (P : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin a.ambientDimension)))
    (hP : P.faces.Finite) (href : DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.simplicialRefines P a.joint)
    (hspace : P.space = a.joint.space)
    (hexp : ∀ A C, DifferentialGeometry.Topology.SimplicialComplex.Expansion.FiniteSimplexExpansionIn a.joint A C → DifferentialGeometry.Topology.SimplicialComplex.Expansion.FiniteSimplexExpansionIn P A C) :
    (a.refine P hP href hspace).preservesSourceExpansions := by
  intro A C hC he
  exact hexp _ _ (h A C hC he)

theorem ObstacleAugmentation.exists_preserving_source_expansions_of_relative_extension
    (a : ObstacleAugmentation K L T f d p) (hK : K.faces.Finite)
    (hd : ∀ s ∈ K.faces, s.card ≤ d + 1)
    (hextend : ∀ J : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin a.ambientDimension)),
      J.faces.Finite → J.space = a.sourceImage.space → DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.simplicialRefines J a.sourceImage →
      ∃ P : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin a.ambientDimension)),
        P.faces.Finite ∧ P.space = a.joint.space ∧ DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.simplicialRefines P a.joint ∧
        J.faces ⊆ P.faces) :
    ∃ b : ObstacleAugmentation K L T f d p, b.preservesSourceExpansions := by
  obtain ⟨j, J, hj, hJ, hJs, hJref, hJdim, hJexp⟩ :=
    DifferentialGeometry.Topology.SimplicialComplex.Expansion.exists_image_refinement_preserving_expansions K a.sourceImage hK
      (a.joint_finite.subset a.sourceImage_faces) a.sourceHomeomorph
      a.sourceHomeomorph_affine_inverse hd
  obtain ⟨P, hP, hPs, href, hJP⟩ := hextend J hJ hJs hJref
  let b := a.refine P hP href hPs
  have himage (A : Set E) (hA : A ⊆ K.space) :
      j '' A = (fun x : K.space => (a.sourceMap x).val) '' (Subtype.val ⁻¹' A) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hA hx⟩, hx, (hj ⟨x, hA hx⟩).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.val, hx, hj x⟩
  refine ⟨b, ?_⟩
  intro A C hC he
  have h := (hJexp A C hC he).mono hJP
  rw [himage A (he.subset.trans hC), himage C hC] at h
  exact h

theorem ObstacleAugmentation.exists_preserving_source_expansions
    (a : ObstacleAugmentation K L T f d p) (hK : K.faces.Finite)
    (hd : ∀ s ∈ K.faces, s.card ≤ d + 1) :
    ∃ b : ObstacleAugmentation K L T f d p, b.preservesSourceExpansions := by
  apply a.exists_preserving_source_expansions_of_relative_extension hK hd
  intro J hJ hJs hJD
  obtain ⟨P, hP, hPs, href, hJP, hdim⟩ := DifferentialGeometry.Topology.SimplicialComplex.Refinement.exists_relative_triangulation
    a.joint a.sourceImage J a.joint_finite a.sourceImage_faces hJ hJD hJs a.joint_dimension
  exact ⟨P, hP, hPs, href, hJP⟩

end

end DifferentialGeometry.Topology.Engulfing

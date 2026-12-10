module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import DifferentialGeometry.Geometry.Boundary.Manifold.SectionExtension

public section

set_option autoImplicit false
noncomputable section
open Set Bundle DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.TensorField.BilinearForm

variable {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

theorem exists_contMDiffOn_bilinear_extension_across_cylinder_boundary
    (b : ∀ q : S × ℝ, TangentSpace (I.prod 𝓘(ℝ)) q →L[ℝ]
      TangentSpace (I.prod 𝓘(ℝ)) q →L[ℝ] ℝ)
    {A : ℝ} (hA : 0 < A)
    (hb : ContMDiffOn (I.prod 𝓘(ℝ))
      ((I.prod 𝓘(ℝ)).prod 𝓘(ℝ, (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ)) ∞
      (fun q : S × ℝ => TotalSpace.mk' ((E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ) q (b q))
      (univ ×ˢ Ioc (-A) 0))
    (q : S × ℝ) (hq : q.2 = 0) :
    ∃ U : TopologicalSpace.Opens (S × ℝ), q ∈ U ∧
      (U : Set (S × ℝ)) ⊆ univ ×ˢ Ioi (-A) ∧
      ∃ B : ∀ y : S × ℝ, TangentSpace (I.prod 𝓘(ℝ)) y →L[ℝ]
        TangentSpace (I.prod 𝓘(ℝ)) y →L[ℝ] ℝ,
        ContMDiffOn (I.prod 𝓘(ℝ))
          ((I.prod 𝓘(ℝ)).prod 𝓘(ℝ, (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ)) ∞
          (fun y : S × ℝ => TotalSpace.mk' ((E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ) y (B y)) U ∧
        ∀ y ∈ (U : Set (S × ℝ)) ∩ (univ ×ˢ Ioc (-A) 0), B y = b y := by
  let F := (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ
  exact DifferentialGeometry.Geometry.Boundary.exists_contMDiffOn_section_extension_across_boundary
    (S := S) (I := I) (F := F)
    (V := fun q : S × ℝ => TangentSpace (I.prod 𝓘(ℝ)) q →L[ℝ]
      TangentSpace (I.prod 𝓘(ℝ)) q →L[ℝ] ℝ)
    b hA hb q hq

end DifferentialGeometry.Geometry.TensorField.BilinearForm

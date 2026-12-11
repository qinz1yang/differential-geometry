module

public import DifferentialGeometry.Topology.Handle.Manifold
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingDiffeomorph
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingFromOpen
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Analysis.Matrix.Continuity

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

structure SmoothSphericalRegion (P : EventData.OrientedThreeStage.{u}) where
  region : Set P.Carrier
  compact : IsCompact region
  connected : IsConnected region
  [charts : ChartedSpace (EuclideanHalfSpace 3) region]
  [smooth : IsManifold (𝓡∂ 3) ∞ region]
  induced : IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Subtype.val : region → P.Carrier)
  interior_connected : IsConnected ((Subtype.val : region → P.Carrier) '' (𝓡∂ 3).interior region)
  Boundary : Type
  [finiteBoundary : Fintype Boundary]
  sphere : Boundary → C(DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, region)
  sphere_smooth : ∀ b, IsSmoothEmbedding (𝓡 2) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (sphere b y).1)
  sphere_disjoint : Pairwise fun b c => Disjoint (Set.range (sphere b)) (Set.range (sphere c))
  boundary_eq : (𝓡∂ 3).boundary region = ⋃ b, Set.range (sphere b)

end DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

open DifferentialGeometry.Topology.Manifold.Background
open DifferentialGeometry.Topology.Handle (chartedSpaceOfHomeomorph isManifoldOfHomeomorph
  contMDiff_homeomorph_of_chartedSpaceOfHomeomorph
  contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph)

theorem exists_smoothSphericalRegion_of_manifoldWithBoundary {P : EventData.OrientedThreeStage.{u}}
    (U : TopologicalSpace.Opens P.Carrier) (C : Set U)
    [ChartedSpace (EuclideanHalfSpace 3) C] [IsManifold (𝓡∂ 3) ∞ C]
    (hcompact : IsCompact C) (hconnected : IsConnected C)
    (hinduced : IsSmoothEmbedding (𝓡∂ 3) ThreeModel ∞ (Subtype.val : C → U))
    (hinterior : IsConnected ((Subtype.val : C → U) '' (𝓡∂ 3).interior C))
    {ι : Type u} [Finite ι] (sphere : ι → C(DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, C))
    (hsmooth : ∀ i, IsSmoothEmbedding (𝓡 2) ThreeModel ∞
      (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (sphere i y).val))
    (hdisjoint : Pairwise fun i j => Disjoint (range (sphere i)) (range (sphere j)))
    (hboundary : (𝓡∂ 3).boundary C = ⋃ i, range (sphere i)) :
    ∃ (S : SmoothSphericalRegion P) (label : ι ≃ S.Boundary),
      S.region = Subtype.val '' C ∧
      ∀ i y, (S.sphere (label i) y).val = (sphere i y).val.val := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let R : Set P.Carrier := Subtype.val '' C
  let e : C ≃ₜ R := _root_.Topology.IsEmbedding.subtypeVal.homeomorphImage C
  let _ : ChartedSpace (EuclideanHalfSpace 3) R := chartedSpaceOfHomeomorph e.symm
  let _ : IsManifold (𝓡∂ 3) ∞ R := isManifoldOfHomeomorph (𝓡∂ 3) e.symm
  let D : R ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ C :=
    { toEquiv := e.symm.toEquiv
      contMDiff_toFun := contMDiff_homeomorph_of_chartedSpaceOfHomeomorph e.symm (𝓡∂ 3) ∞
      contMDiff_invFun := contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph e.symm (𝓡∂ 3) ∞ }
  have hval (x : C) : (D.symm x).val = x.val.val := rfl
  have hval' (x : R) : (D x).val.val = x.val := by
    have h := hval (D x)
    have hh : x.val = (D x).val.val := by simpa only [D.symm_apply_apply] using h
    exact hh.symm
  let label : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let spheres : Fin (Fintype.card ι) → C(DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, R) := fun j =>
    ⟨fun z => D.symm (sphere (label.symm j) z),
      D.symm.contMDiff.continuous.comp (sphere (label.symm j)).continuous⟩
  have hind : IsSmoothEmbedding (𝓡∂ 3) ThreeModel ∞ (Subtype.val : R → P.Carrier) := by
    have h := DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_diffeomorph_precomp
      (Subtype.val ∘ (Subtype.val : C → U))
      (DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_fromOpen
        (𝓡∂ 3) ThreeModel U (Subtype.val : C → U) hinduced) D
    simpa only [Function.comp_def, hval'] using h
  refine ⟨{ region := R
            compact := hcompact.image continuous_subtype_val
            connected := hconnected.image Subtype.val continuous_subtype_val.continuousOn
            induced := hind
            interior_connected := ?_
            Boundary := Fin (Fintype.card ι)
            finiteBoundary := inferInstance
            sphere := spheres
            sphere_smooth := ?_
            sphere_disjoint := ?_
            boundary_eq := ?_ }, label, rfl, ?_⟩
  · have hset : (Subtype.val : R → P.Carrier) '' (𝓡∂ 3).interior R =
        Subtype.val '' ((Subtype.val : C → U) '' (𝓡∂ 3).interior C) := by
      rw [← D.symm.image_interior (by simp), image_image, image_image]
      rfl
    rw [hset]
    exact hinterior.image Subtype.val continuous_subtype_val.continuousOn
  · intro j
    exact DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_fromOpen
      (𝓡 2) ThreeModel U (fun y => (sphere (label.symm j) y).val) (hsmooth _)
  · intro i j hij
    apply disjoint_left.mpr
    rintro z ⟨p, hp⟩ ⟨q, hq⟩
    have heq : sphere (label.symm i) p = sphere (label.symm j) q :=
      D.symm.injective (hp.trans hq.symm)
    exact disjoint_left.mp (hdisjoint (fun h => hij (label.symm.injective h)))
      (mem_range_self p) ⟨q, heq.symm⟩
  · rw [← D.symm.image_boundary (by simp), hboundary, image_iUnion]
    ext z
    simp only [mem_iUnion, mem_image, mem_range]
    constructor
    · rintro ⟨i, x, ⟨y, rfl⟩, hz⟩
      exact ⟨label i, y, by simpa only [spheres, ContinuousMap.coe_mk, label.symm_apply_apply] using hz⟩
    · rintro ⟨j, y, hy⟩
      exact ⟨label.symm j, sphere (label.symm j) y, ⟨y, rfl⟩, hy⟩
  · intro i y
    change (D.symm (sphere (label.symm (label i)) y)).val = _
    rw [label.symm_apply_apply, hval]

end DifferentialGeometry.Topology.ThreeManifold

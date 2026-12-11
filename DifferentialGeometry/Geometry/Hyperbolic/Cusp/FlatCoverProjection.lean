/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Geometry.Exponential.Flat.ShortGeodesicTorusExp
public import DifferentialGeometry.Geometry.Hyperbolic.Cusp.FlatUniversalCover

public section

set_option autoImplicit false
noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.Covering
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Hyperbolic.HyperbolicCusp

theorem exists_flat_cover_projection (C : HyperbolicCusp) :
    ∃ (p₀ : Topology.Torus) (q : DifferentialGeometry.Geometry.Exponential.Flat.TorusPlane → Topology.Torus),
      IsCoveringMap q ∧ Function.Surjective q ∧
      IsLocalDiffeomorph 𝓘(ℝ, DifferentialGeometry.Geometry.Exponential.Flat.TorusPlane) torusModel ∞ q ∧
      ∀ (z : DifferentialGeometry.Geometry.Exponential.Flat.TorusPlane) (v w : DifferentialGeometry.Geometry.Exponential.Flat.TorusPlane),
        C.torusMetric.inner (q z)
            (mfderiv 𝓘(ℝ, DifferentialGeometry.Geometry.Exponential.Flat.TorusPlane) torusModel q z v)
            (mfderiv 𝓘(ℝ, DifferentialGeometry.Geometry.Exponential.Flat.TorusPlane) torusModel q z w) =
          C.torusMetric.inner p₀ v w := by
  let : LocallyPathConnectedSpace
      (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) :=
    torusModel.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace Topology.Torus :=
    ChartedSpace.locallyPathConnectedSpace
      (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) Topology.Torus
  let : SemilocallySimplyConnectedSpace Topology.Torus :=
    manifold_semilocallySimplyConnectedSpace (I := torusModel)
  let : Inhabited Topology.Torus := ⟨Classical.choice (inferInstance : Nonempty Topology.Torus)⟩
  obtain ⟨p, F, hF⟩ := C.torus_hasEuclideanUniversalCover
  let q : DifferentialGeometry.Geometry.Exponential.Flat.TorusPlane → Topology.Torus := UniversalCover.proj ∘ F
  have hcover : IsCoveringMap q :=
    UniversalCover.proj_isCoveringMap.comp_homeomorph F.toHomeomorph
  have hsurj : Function.Surjective q := by
    let : PathConnectedSpace Topology.Torus := PathConnectedSpace.of_locallyPathConnectedSpace
    intro x
    let x' : UniversalCover Topology.Torus :=
      ⟨x, ⟦PathConnectedSpace.somePath default x⟧⟩
    refine ⟨F.symm x', ?_⟩
    change UniversalCover.proj (F (F.symm x')) = x
    rw [F.apply_symm_apply]
    rfl
  have hlocal : IsLocalDiffeomorph 𝓘(ℝ, DifferentialGeometry.Geometry.Exponential.Flat.TorusPlane) torusModel ∞ q :=
    isLocalDiffeomorph_comp
      (UniversalCover.proj_localDiffeo (I := torusModel) (M := Topology.Torus))
      F.isLocalDiffeomorph
  refine ⟨UniversalCover.proj p, q, hcover, hsurj, hlocal, ?_⟩
  intro z v w
  have hderiv (a : DifferentialGeometry.Geometry.Exponential.Flat.TorusPlane) :
      mfderiv 𝓘(ℝ, DifferentialGeometry.Geometry.Exponential.Flat.TorusPlane) torusModel q z a =
        mfderiv 𝓘(ℝ, DifferentialGeometry.Geometry.Exponential.Flat.TorusPlane) torusModel F z a := by
    change mfderiv 𝓘(ℝ, DifferentialGeometry.Geometry.Exponential.Flat.TorusPlane) torusModel
      ((UniversalCover.proj : UniversalCover Topology.Torus → Topology.Torus) ∘ F) z a = _
    rw [mfderiv_comp_apply z
      (UniversalCover.proj_hasMFDerivAt_id (I := torusModel) (F z)).mdifferentiableAt
      (F.mdifferentiable (by decide) z) a,
      (UniversalCover.proj_hasMFDerivAt_id (I := torusModel) (F z)).mfderiv]
    rfl
  rw [hderiv v, hderiv w]
  exact hF z v w

end DifferentialGeometry.Geometry.Hyperbolic.HyperbolicCusp

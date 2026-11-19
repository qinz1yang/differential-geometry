module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Topology.Manifold.OneManifold.GraphAtlas

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Topology Manifold Filter
open scoped ContDiff

namespace DifferentialGeometry.Topology.Ehresmann

open DifferentialGeometry.Topology

section Structures

variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {ι : Type*} {Bs : Set H}
  {EF HF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [TopologicalSpace HF]
  {IF : ModelWithCorners ℝ EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]

structure ProperSmoothSurfaceSubmersion (I : ModelWithCorners ℝ E HM) (M : Type*)
    [TopologicalSpace M] [ChartedSpace HM M] (ι : Type*) (Bs : Set H) where
  toFun : M → H
  smooth : ContMDiff I 𝓘(ℝ, H) ∞ toFun
  isOpen_source : IsOpen (toFun ⁻¹' Bs)
  proper : ∀ K : Set H, IsCompact K → K ⊆ Bs → IsCompact (toFun ⁻¹' K)
  atlas : GraphAtlas1 ι Bs
  region : ι → Set H
  isOpen_region : ∀ i, IsOpen (region i)
  region_cover : Bs ⊆ ⋃ i, region i
  region_piece : ∀ i, region i ∩ Bs ⊆ atlas.param i '' atlas.dom i
  submersion : ∀ i x, toFun x ∈ region i ∩ Bs →
    Function.Surjective (mfderiv I 𝓘(ℝ, ℝ) (fun y => atlas.coord i (toFun y)) x)

structure SmoothEmbeddedBaseArc (Bs : Set H) where
  toFun : ℝ → H
  smooth : ContDiffOn ℝ ∞ toFun (Icc 0 1)
  injOn : InjOn toFun (Icc 0 1)
  deriv_ne : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin toFun (Icc 0 1) t ≠ 0
  mapsTo : MapsTo toFun (Icc 0 1) Bs

structure StandardWholeSurfaceFibre (P : ProperSmoothSurfaceSubmersion I M ι Bs)
    (IF : ModelWithCorners ℝ EF HF) (F : Type*) [TopologicalSpace F] [ChartedSpace HF F]
    (w : H) where
  emb : F → M
  isSmoothEmbedding : IsSmoothEmbedding IF I ∞ emb
  range_eq : range emb = P.toFun ⁻¹' {w}

structure WholeSurfaceIntervalProduct (P : ProperSmoothSurfaceSubmersion I M ι Bs)
    (γ : SmoothEmbeddedBaseArc Bs) (F₀ : StandardWholeSurfaceFibre P IF F (γ.toFun 0))
    where
  map : F × Icc (0 : ℝ) 1 → M
  smooth : ContMDiff (IF.prod (𝓡∂ 1)) I ∞ map
  injective : Function.Injective map
  fullRank : ∀ z, Function.Injective (mfderiv (IF.prod (𝓡∂ 1)) I map z)
  range_eq : range map = P.toFun ⁻¹' (γ.toFun '' Icc 0 1)
  proj_eq : ∀ z, P.toFun (map z) = γ.toFun z.2
  start_eq : ∀ x, map (x, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = F₀.emb x
  end_range : range (fun x => map (x, ⟨1, right_mem_Icc.mpr zero_le_one⟩)) =
    P.toFun ⁻¹' {γ.toFun 1}

end Structures

end DifferentialGeometry.Topology.Ehresmann

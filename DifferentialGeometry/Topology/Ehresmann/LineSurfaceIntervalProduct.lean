module

public import DifferentialGeometry.Topology.Ehresmann.SurfaceIntervalProduct
public import DifferentialGeometry.Topology.Embedding.Graph
public import DifferentialGeometry.Topology.Embedding.LinearEquiv

public section

set_option autoImplicit false

noncomputable section

open Set Function Topology Manifold
open scoped ContDiff

namespace DifferentialGeometry.Topology.Ehresmann

open DifferentialGeometry.Topology

local notation "F0" => EuclideanSpace ℝ (Fin 0)

def lineSubmersion : ProperSmoothSurfaceSubmersion 𝓘(ℝ) ℝ Unit (univ : Set ℝ) where
  toFun := id
  smooth := contMDiff_id
  isOpen_source := isOpen_univ
  proper := fun _ hK _ => hK
  atlas := lineGraphAtlas
  region := fun _ => univ
  isOpen_region := fun _ => isOpen_univ
  region_cover := fun _ _ => mem_iUnion.mpr ⟨(), mem_univ _⟩
  region_piece := fun _ w _ => ⟨w, mem_univ _, rfl⟩
  submersion := fun _ x _ => by
    change Surjective (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ) id x)
    rw [mfderiv_id]
    exact fun v => ⟨v, rfl⟩

@[expose] def unitArc : SmoothEmbeddedBaseArc (univ : Set ℝ) where
  toFun := id
  smooth := contDiffOn_id
  injOn := injOn_id _
  deriv_ne := fun t ht => by
    rw [derivWithin_id _ _ (uniqueDiffOn_Icc zero_lt_one t ht)]
    exact one_ne_zero
  mapsTo := fun _ _ => mem_univ _

def pointProdEquiv : (F0 × ℝ) ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

private theorem pointProdEquiv_zero (x : F0) : pointProdEquiv (x, 0) = 0 := by
  have hx : x = 0 := Subsingleton.elim _ _
  rw [hx, ← Prod.zero_eq_mk, map_zero]

def pointFibre : StandardWholeSurfaceFibre lineSubmersion 𝓘(ℝ, F0) F0 0 where
  emb := pointProdEquiv ∘ fun x => (id x, (fun _ : F0 => (0 : ℝ)) (id x))
  isSmoothEmbedding := (IsSmoothEmbedding.id.graph contDiff_const).continuousLinearEquiv_comp _
  range_eq := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact pointProdEquiv_zero x
    · intro hy
      refine ⟨0, ?_⟩
      change pointProdEquiv (0, 0) = y
      rw [pointProdEquiv_zero]
      exact hy.symm

theorem nonempty_pointIntervalProduct :
    Nonempty (WholeSurfaceIntervalProduct lineSubmersion unitArc pointFibre) :=
  exists_standard_surface_interval_product _ _ _

end DifferentialGeometry.Topology.Ehresmann

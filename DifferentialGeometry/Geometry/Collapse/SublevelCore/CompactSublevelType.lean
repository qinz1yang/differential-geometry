module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Dynamics.Flow
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Separation.CompletelyRegular
public import DifferentialGeometry.Geometry.Collapse.SublevelCore.CompactTransfer
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphCompactTarget
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict
public import DifferentialGeometry.Topology.Manifold.OpenEmbedding
public import DifferentialGeometry.Topology.Sublevel
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [instE : NormedAddCommGroup E] [instER : NormedSpace ℝ E]
  [instEF : FiniteDimensional ℝ E]
  {H : Type*} [instH : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [instIB : I.Boundaryless]
  {N M : Type*} [instN : TopologicalSpace N] [instNC : ChartedSpace H N]
  [instNM : IsManifold I ∞ N] [instNCompact : CompactSpace N] [instNNonempty : Nonempty N]
  [instM : TopologicalSpace M] [instMC : ChartedSpace H M] [instMM : IsManifold I ∞ M]
  [instMConnected : ConnectedSpace M] [instMT2 : T2Space M]

theorem exists_compact_model_diffeomorph (j : N → M) (hj : Manifold.IsSmoothEmbedding I I ∞ j) :
    ∃ d : Diffeomorph I I N M ∞, ∀ x, d x = j x := by
  have hloc := DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv
    j hj.contMDiff (hj.isImmersion.mfderiv_injective (by simp)) rfl
  have hrange : range j = univ := IsClopen.eq_univ
    ⟨by simpa only [image_univ] using
      (isCompact_univ.image hj.contMDiff.continuous).isClosed,
      hloc.isOpenMap.isOpen_range⟩ (Set.range_nonempty j)
  have hsurj : Function.Surjective j := Set.range_eq_univ.mp hrange
  exact ⟨hloc.diffeomorphOfBijective ⟨hj.isEmbedding.injective, hsurj⟩, fun x => rfl⟩

theorem compact_sublevel_diffeomorph (j : N → M)
    (hj : Manifold.IsSmoothEmbedding I I ∞ j) {η : M → ℝ}
    (hη : ∀ x, η x < 1 / 5) {ρ : ℝ} (hρ : 1 / 5 ≤ ρ) :
    ∃ hA : IsOpen {x : M | η x ≤ ρ},
      let A : Opens M := ⟨{x : M | η x ≤ ρ}, hA⟩
      ∃ d : Diffeomorph I I N A ∞,
        (∀ x, (d x).val = j x) ∧ (A : Set M) = univ := by
  have hset : {x : M | η x ≤ ρ} = univ :=
    Topology.sublevel_eq_univ_of_lt hη hρ
  have hA : IsOpen {x : M | η x ≤ ρ} := hset ▸ isOpen_univ
  let A : Opens M := ⟨{x : M | η x ≤ ρ}, hA⟩
  obtain ⟨d, hd⟩ := exists_compact_model_diffeomorph j hj
  have hmem (x : N) : d x ∈ A := (hη (d x)).le.trans hρ
  have hloc : IsLocalDiffeomorph I I ∞ (fun x => (⟨d x, hmem x⟩ : A)) :=
    fun x => DifferentialGeometry.isLocalDiffeomorphAt_subtypeCodRestrict hmem
      (d.isLocalDiffeomorph x)
  have hbij : Function.Bijective (fun x => (⟨d x, hmem x⟩ : A)) := by
    constructor
    · intro x y hxy
      exact d.injective (congrArg Subtype.val hxy)
    · intro y
      refine ⟨d.symm y.val, Subtype.ext (d.apply_symm_apply y.val)⟩
  exact ⟨hA, hloc.diffeomorphOfBijective hbij, hd, hset⟩

end DifferentialGeometry.Geometry.Collapse

module

public import DifferentialGeometry.Topology.Manifold.SubmersionFiber
public import DifferentialGeometry.Topology.Manifold.OpenEmbedding
public import DifferentialGeometry.Topology.Manifold.Immersion
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Quotient
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function Manifold Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Manifold.RegularLevel

open DifferentialGeometry.Topology.Manifold

variable {E ES H HS M S : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES]
  [TopologicalSpace H] [TopologicalSpace HS] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {IS : ModelWithCorners ℝ ES HS} [IS.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]

theorem regular_level_diffeomorph_of_embedding (f : M → ℝ) (c : ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x, f x = c → Surjective (mfderiv I 𝓘(ℝ, ℝ) f x)) {e : S → M}
    (he : IsSmoothEmbedding IS I ∞ e) (hr : range e = {x | f x = c})
    (hdim : Module.finrank ℝ ES = Module.finrank ℝ E - Module.finrank ℝ ℝ) :
    let := regularFiberChartedSpace f c hf hreg
    ∃ Θ : Diffeomorph IS 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ) → ℝ) S
        {x : M // f x = c} ∞, ∀ s, (Θ s).val = e s := by
  let := regularFiberChartedSpace f c hf hreg
  let := regularFiberIsManifold f c hf hreg
  have horder : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hmem : ∀ s, f (e s) = c := fun s => by
    have : e s ∈ range e := mem_range_self s
    rw [hr] at this
    exact this
  let ê : S → {x : M // f x = c} := fun s => ⟨e s, hmem s⟩
  have hê : ContMDiff IS
      𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ) → ℝ) ∞ ê :=
    (contMDiff_regularFiber_iff f c hf hreg ê).mpr he.contMDiff
  have hval := contMDiff_regularFiberInclusion f c hf hreg
  have hdê : ∀ s, Injective
      (mfderiv IS 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ) → ℝ) ê s) := by
    intro s
    have hcomp : mfderiv IS I (Subtype.val ∘ ê) s =
        (mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ) → ℝ) I
          (Subtype.val : {x : M // f x = c} → M) (ê s)).comp
          (mfderiv IS 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ) → ℝ) ê s) :=
      mfderiv_comp s (hval.mdifferentiableAt (x := ê s) horder)
        (hê.mdifferentiableAt (x := s) horder)
    have hι : Subtype.val ∘ ê = e := rfl
    rw [hι] at hcomp
    intro v w hvw
    apply he.isImmersion.mfderiv_injective horder s
    rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hvw]
  have hdim' : Module.finrank ℝ ES =
      Module.finrank ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ) → ℝ) := by
    simpa only [Module.finrank_fin_fun] using hdim
  have hloc := isLocalDiffeomorph_of_injective_mfderiv ê hê hdê hdim'
  have hbij : Bijective ê := by
    refine ⟨fun s t h => he.isEmbedding.injective (congrArg Subtype.val h), fun y => ?_⟩
    have : (y : M) ∈ range e := by
      rw [hr]
      exact y.2
    obtain ⟨s, hs⟩ := this
    exact ⟨s, Subtype.ext hs⟩
  exact ⟨hloc.diffeomorphOfBijective hbij, fun s => rfl⟩

end DifferentialGeometry.Manifold.RegularLevel

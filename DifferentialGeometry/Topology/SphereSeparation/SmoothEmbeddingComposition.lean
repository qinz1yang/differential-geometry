module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Immersion

@[expose] public section

set_option autoImplicit false

open Function Set
open scoped Manifold ContDiff Topology

namespace Manifold

universe u v

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G}
  {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type u} {N' : Type v} [TopologicalSpace N] [ChartedSpace G N]
  [TopologicalSpace N'] [ChartedSpace G N'] [IsManifold J n N']
  {f : M → N}

namespace IsSmoothEmbedding

theorem postcomp_diffeomorph
    (hf : IsSmoothEmbedding I J n f) (ψ : Diffeomorph J J N N' n) :
    IsSmoothEmbedding I J n (ψ ∘ f) :=
  ⟨hf.isImmersion.comp_diffeomorph ψ,
    ψ.toHomeomorph.isEmbedding.comp hf.isEmbedding⟩

end IsSmoothEmbedding

end Manifold

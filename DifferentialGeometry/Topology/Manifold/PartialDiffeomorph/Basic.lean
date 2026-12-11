module

public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

open Set Filter TopologicalSpace
open scoped ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold.PartialDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
variable {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
variable {m n : WithTop ℕ∞}

def ofLE (Φ : PartialDiffeomorph I J M N n) (h : m ≤ n) :
    PartialDiffeomorph I J M N m where
  toPartialEquiv := Φ.toPartialEquiv
  open_source := Φ.open_source
  open_target := Φ.open_target
  contMDiffOn_toFun := Φ.contMDiffOn_toFun.of_le h
  contMDiffOn_invFun := Φ.contMDiffOn_invFun.of_le h

@[simp]
theorem ofLE_toPartialEquiv (Φ : PartialDiffeomorph I J M N n) (h : m ≤ n) :
    (ofLE Φ h).toPartialEquiv = Φ.toPartialEquiv := rfl

end DifferentialGeometry.Topology.Manifold.PartialDiffeomorph

namespace DifferentialGeometry.Topology.Manifold.PartialDiffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

theorem isLocalDiffeomorph_codRestrict (O : Opens N) {f : M → N}
    (hf : IsLocalDiffeomorph I J ∞ f) (hO : ∀ x, f x ∈ O) :
    IsLocalDiffeomorph I J ∞ (fun x => (⟨f x, hO x⟩ : O)) := by
  intro x
  have hfAt : IsLocalDiffeomorphAt I J ∞ f x := hf x
  have hΘ : IsLocalDiffeomorphAt J J ∞ (Subtype.val : O → N) (⟨f x, hO x⟩ : O) :=
    isLocalDiffeomorph_subtype_val (I := J) O ⟨f x, hO x⟩
  have hcomp : IsLocalDiffeomorphAt I J ∞ (hΘ.localInverse ∘ f) x :=
    IsLocalDiffeomorphAt.comp J O hfAt hΘ.localInverse_isLocalDiffeomorphAt
  have hsrc : ∀ᶠ y in 𝓝 x, f y ∈ hΘ.localInverse.source :=
    hfAt.contMDiffAt.continuousAt.preimage_mem_nhds
      (hΘ.localInverse_open_source.mem_nhds hΘ.localInverse_mem_source)
  have hev : (hΘ.localInverse ∘ f) =ᶠ[𝓝 x] (fun y => (⟨f y, hO y⟩ : O)) := by
    filter_upwards [hsrc] with y hy
    exact Subtype.ext (hΘ.localInverse_right_inv hy)
  exact DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq hev.symm hcomp

end DifferentialGeometry.Topology.Manifold.PartialDiffeomorph

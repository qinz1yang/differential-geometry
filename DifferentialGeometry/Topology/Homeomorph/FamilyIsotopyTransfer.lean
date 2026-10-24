import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Maps.OpenQuotient
import DifferentialGeometry.Topology.Homeomorph.OpenEmbeddingExtension

set_option autoImplicit false
open Set Function Topology
noncomputable section
namespace DifferentialGeometry.RicciFlow.LongTime

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def extendAlong (ι : X → Y) (e : X → X) : Y → Y := Function.extend ι (ι ∘ e) id

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem extendAlong_apply {ι : X → Y} (hι : Function.Injective ι) (e : X → X) (x : X) :
    extendAlong ι e (ι x) = ι (e x) := by
  unfold extendAlong
  rw [hι.extend_apply]; rfl

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem extendAlong_apply_of_notMem (ι : X → Y) (e : X → X) {y : Y} (hy : y ∉ range ι) :
    extendAlong ι e y = y := by
  unfold extendAlong
  rw [Function.extend_apply' _ _ _ (by simpa using hy)]; rfl

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem extendAlong_eq_self {ι : X → Y} (hι : Function.Injective ι) {C : Set X} {e : X → X}
    (hsupp : ∀ x, x ∉ C → e x = x) {y : Y} (hy : y ∉ ι '' C) : extendAlong ι e y = y := by
  by_cases hr : y ∈ range ι
  · obtain ⟨x, rfl⟩ := hr
    rw [extendAlong_apply hι, hsupp x (fun hx => hy ⟨x, hx, rfl⟩)]
  · exact extendAlong_apply_of_notMem ι e hr

theorem continuous_extendAlong [T2Space Y] {ι : X → Y} (hι : IsOpenEmbedding ι) {C : Set X}
    (hC : IsCompact C) {e : X → X} (he : Continuous e) (hsupp : ∀ x, x ∉ C → e x = x) :
    Continuous (extendAlong ι e) := by
  exact DifferentialGeometry.Topology.Homeomorph.continuous_extend_of_isOpenEmbedding
    hι hC he hsupp

theorem exists_homeo_extension [T2Space Y] {ι : X → Y} (hι : IsOpenEmbedding ι) {C : Set X}
    (hC : IsCompact C) (e : X ≃ₜ X) (hsupp : ∀ x, x ∉ C → e x = x) :
    ∃ e' : Y ≃ₜ Y, (∀ x, e' (ι x) = ι (e x)) ∧ ∀ y, y ∉ ι '' C → e' y = y := by
  exact DifferentialGeometry.Topology.Homeomorph.exists_extension_of_isOpenEmbedding hι hC e hsupp

end DifferentialGeometry.RicciFlow.LongTime

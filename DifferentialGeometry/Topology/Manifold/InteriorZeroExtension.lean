module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Manifold

section General

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [TopologicalSpace M] [NormedSpace ℝ V] in
theorem extend_zero_val {O : Set M} (f : O → V) (x : O) :
    Subtype.val.extend f 0 (x : M) = f x :=
  Subtype.val_injective.extend_apply f 0 x

omit [TopologicalSpace M] [NormedSpace ℝ V] in
theorem extend_zero_eq_zero_of_notMem {O : Set M} (f : O → V) {y : M} (hy : y ∉ O) :
    Subtype.val.extend f 0 y = 0 :=
  extend_apply' f (0 : M → V) y fun ⟨a, ha⟩ => hy (ha ▸ a.2)

omit [NormedSpace ℝ V] in
theorem extend_zero_eq_zero_of_notMem_of_tsupport {O : Set M} {f : O → V} {K : Set M}
    (hsupp : tsupport f ⊆ Subtype.val ⁻¹' K) {y : M} (hy : y ∉ K) :
    Subtype.val.extend f 0 y = 0 := by
  by_cases hyO : y ∈ O
  · have h0 : f ⟨y, hyO⟩ = 0 := by
      by_contra hne
      exact hy (hsupp (subset_tsupport f hne))
    rw [show y = ((⟨y, hyO⟩ : O) : M) from rfl, extend_zero_val, h0]
  · exact extend_zero_eq_zero_of_notMem f hyO

theorem contMDiff_extend_zero_of_tsupport_subset [T2Space M] {n : ℕ∞ω} {O : Opens M}
    {f : O → V} {K U : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hUO : U ⊆ O) (hsupp : tsupport f ⊆ Subtype.val ⁻¹' K)
    (hf : ContMDiffOn I 𝓘(ℝ, V) n f (Subtype.val ⁻¹' U)) :
    ContMDiff I 𝓘(ℝ, V) n (Subtype.val.extend f 0) := by
  intro x
  by_cases hx : x ∈ K
  · lift x to O using hUO (hKU hx)
    rw [← contMDiffAt_subtype_iff]
    have hfun : (fun y : O => Subtype.val.extend f 0 (y : M)) = f :=
      funext (extend_zero_val f)
    rw [hfun]
    exact hf.contMDiffAt ((hU.preimage continuous_subtype_val).mem_nhds (hKU hx))
  · refine (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact extend_zero_eq_zero_of_notMem_of_tsupport hsupp hy

end General

section PieceInterior

open DifferentialGeometry.Topology.ThreeManifold

universe u

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem contMDiff_extend_zero_pieceInterior (W : CompactCarrier.{u})
    {f : W.pieceInterior ⊤ → V} {K U : Set W.Carrier} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hUO : U ⊆ W.pieceInterior ⊤) (hsupp : tsupport f ⊆ Subtype.val ⁻¹' K)
    (hf : letI := interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
      ContMDiffOn (𝓡 3) 𝓘(ℝ, V) ∞ f (Subtype.val ⁻¹' U)) :
    ContMDiff W.model 𝓘(ℝ, V) ∞ (Subtype.val.extend f 0) := by
  refine contMDiff_extend_zero_of_tsupport_subset hK hU hKU hUO hsupp ?_
  let _ := interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
  have hid := contMDiff_id_interiorAtlas W.model ∞ (M := W.pieceInterior ⊤)
  exact hf.comp hid.contMDiffOn fun _ hx => hx

end PieceInterior

end DifferentialGeometry.Manifold

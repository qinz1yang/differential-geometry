module

public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Sequences
public import DifferentialGeometry.Geometry.Metric.Comparison.RadialProperSublevel

@[expose] public section

set_option autoImplicit false

open Set
open scoped NNReal

namespace DifferentialGeometry.Topology

theorem isClosed_relImage_of_proper {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    {f : X → Y} {U : Set X} {Bs : Set Y} (hcont : ContinuousOn f U) (himg : f '' U = Bs)
    (hproper : ∀ Kc ⊆ Bs, IsCompact Kc → IsCompact (U ∩ f ⁻¹' Kc)) {M : Set X}
    (hM : IsClosed M) : IsClosed (Subtype.val ⁻¹' (f '' (M ∩ U)) : Set Bs) := by
  have hmaps : ∀ p ∈ U, f p ∈ Bs := fun p hp => himg ▸ mem_image_of_mem f hp
  let g : U → Bs := fun p => ⟨f p, hmaps p.1 p.2⟩
  have hgc : Continuous g := (continuousOn_iff_continuous_domRestrict.mp hcont).subtype_mk _
  have hgp : IsProperMap g := by
    refine _root_.isProperMap_iff_isCompact_preimage.mpr ⟨hgc, fun K hK => ?_⟩
    have hK' : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
    have hc := hproper _ (Subtype.coe_image_subset _ _) hK'
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    convert hc using 1
    ext q
    constructor
    · rintro ⟨q', hq', rfl⟩
      exact ⟨q'.2, g q', hq', rfl⟩
    · rintro ⟨hqU, z, hzK, hz⟩
      refine ⟨⟨q, hqU⟩, ?_, rfl⟩
      have : g ⟨q, hqU⟩ = z := Subtype.ext hz.symm
      change g ⟨q, hqU⟩ ∈ K
      rw [this]
      exact hzK
  have hclosed : IsClosed (g '' {x : U | x.1 ∈ M}) :=
    hgp.isClosedMap _ (hM.preimage continuous_subtype_val)
  convert hclosed using 1
  ext y
  constructor
  · rintro ⟨q, ⟨hqM, hqU⟩, hq⟩
    exact ⟨⟨q, hqU⟩, hqM, Subtype.ext hq⟩
  · rintro ⟨x, hxM, rfl⟩
    exact ⟨x.1, ⟨hxM, x.2⟩, rfl⟩

variable {X : Type*} [MetricSpace X] [ProperSpace X]

theorem isProperMap_of_lipschitz_sub_dist {p : X} {η : X → ℝ} {ε : ℝ≥0}
    (hlip : LipschitzWith ε (fun x => η x - dist p x)) {e : ℝ}
    (hclose : ∀ x, |η x - dist p x| < e) : IsProperMap η := by
  have hη : Continuous η :=
    (hlip.continuous.add (continuous_const.dist continuous_id)).congr
      (fun x => sub_add_cancel (η x) (dist p x))
  exact isProperMap_iff_isCompact_preimage.mpr ⟨hη, fun _ hS => DifferentialGeometry.Geometry.Metric.Comparison.isCompact_preimage_of_abs_sub_dist_lt hη hclose hS⟩

theorem isCompact_sublevel_of_lipschitz_sub_dist {p : X} {η : X → ℝ} {ε : ℝ≥0}
    (hlip : LipschitzWith ε (fun x => η x - dist p x)) {e : ℝ}
    (hclose : ∀ x, |η x - dist p x| < e) (t : ℝ) : IsCompact {x | η x ≤ t} := by
  have hset : {x | η x ≤ t} = η ⁻¹' Icc (-e) t := by
    ext x
    have h := abs_lt.mp (hclose x)
    have hd := dist_nonneg (x := p) (y := x)
    simp only [mem_ofPred_eq, mem_preimage, mem_Icc]
    exact ⟨fun hx => ⟨by linarith, hx⟩, fun hx => hx.2⟩
  rw [hset]
  exact (isProperMap_of_lipschitz_sub_dist hlip hclose).isCompact_preimage isCompact_Icc

end DifferentialGeometry.Topology

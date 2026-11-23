module

public import DifferentialGeometry.Topology.PiecewiseLinear.LensImages
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Linarith
public import DifferentialGeometry.Topology.PiecewiseLinear.LocallyFinitePLTopology

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem exists_positive_separation_margins
    {X Y ι : Type*} [TopologicalSpace X] [MetricSpace Y]
    {U : Set X} {h : X → Y} (hh : Topology.IsEmbedding (U.domRestrict h))
    {F : ι → Set X} (hcomp : ∀ i, IsCompact (F i)) (hFU : ∀ i, F i ⊆ U)
    (hlf : LocallyFinite fun i => {x : U | (x : X) ∈ F i})
    (R : ι → ι → Prop) (hR : ∀ i j, R i j → Disjoint (F i) (F j))
    (cap : ι → ℝ) (hmargin : ι → ι → ℝ) {c : ℝ}
    (hc : 0 < c) (hcap : ∀ i, 0 < cap i)
    (hmargin_ge : ∀ i j, R i j → c ≤ hmargin i j) :
    ∃ ε : ι → ℝ, (∀ i, 0 < ε i) ∧ (∀ i, ε i < cap i) ∧
      ∀ i j, R i j →
        ε i + ε j < hmargin i j ∧
          ∀ x ∈ F i, ∀ y ∈ F j, ε i + ε j < dist (h x) (h y) := by
  classical
  have hcont : ContinuousOn h U := continuousOn_iff_continuous_domRestrict.mpr hh.continuous
  have hinj : InjOn h U := fun x hx y hy hxy =>
    congrArg Subtype.val (@hh.injective ⟨x, hx⟩ ⟨y, hy⟩ hxy)
  have hcomp_image : ∀ i, IsCompact (h '' F i) := fun i =>
    (hcomp i).image_of_continuousOn (hcont.mono (hFU i))
  have hlf_image : LocallyFinite fun i =>
      {y : h '' U | (y : Y) ∈ h '' F i} :=
    PiecewiseLinear.locallyFinite_image_of_embedding hh hFU hlf
  let cap' : ι → ℝ := fun i => min (cap i / 2) (c / 2)
  have hcap' : ∀ i, 0 < cap' i := fun i =>
    lt_min (by linarith [hcap i]) (by linarith)
  obtain ⟨ε, hε, hεcap, hsep⟩ := PiecewiseLinear.exists_separation_scales_of_locallyFinite_on
    (Ω := h '' U) (A := fun i => h '' F i)
    hcomp_image (fun i => image_mono (hFU i)) hlf_image
    (cap := cap') hcap'
  refine ⟨ε, hε, ?_, ?_⟩
  · intro i
    have hle : cap' i ≤ cap i / 2 := min_le_left _ _
    linarith [hεcap i, hcap i]
  · intro i j hij
    have hdisj : Disjoint (h '' F i) (h '' F j) :=
      (hR i j hij).image hinj (hFU i) (hFU j)
    constructor
    · have hi : ε i < c / 2 := (hεcap i).trans_le (min_le_right _ _)
      have hj : ε j < c / 2 := (hεcap j).trans_le (min_le_right _ _)
      linarith [hmargin_ge i j hij]
    · intro x hx y hy
      exact hsep i j hdisj (h x) (mem_image_of_mem h hx) (h y) (mem_image_of_mem h hy)

end DifferentialGeometry.Topology

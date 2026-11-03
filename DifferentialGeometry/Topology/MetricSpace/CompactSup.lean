module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Compact

@[expose] public section

namespace DifferentialGeometry

open Set

theorem image_eq_of_subtype_eqOn {X Y Z : Type*} {Ω K : Set X} (hK : K ⊆ Ω) (Φ : X → Y)
    (f : Ω → Y) (heq : EqOn (fun p : Ω => Φ p) f (Subtype.val ⁻¹' K)) (d : X → Y → Z) :
    (fun p : X => d p (Φ p)) '' K =
      (fun p : Ω => d p (f p)) '' (Subtype.val ⁻¹' K) := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, hK hp⟩, hp, congrArg (d p) (heq hp).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.val, hp, congrArg (d p.val) (heq hp)⟩

theorem sSup_dist_subtype_lt_of_compact {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] {Ω K U : Set X} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hUK : U ⊆ K) (hU : U.Nonempty) (e Φ : X → Y) (f : Ω → Y)
    (he : ContinuousOn e K) (hΦ : ContinuousOn Φ K)
    (heq : EqOn (fun p : Ω => Φ p) f (Subtype.val ⁻¹' K)) {ζ : ℝ}
    (hclose : sSup ((fun p : X => dist (e p) (Φ p)) '' K) < ζ) :
    sSup ((fun p : Ω => dist (e p) (f p)) '' (Subtype.val ⁻¹' U)) < ζ := by
  have himage := image_eq_of_subtype_eqOn hKΩ Φ f heq (fun p y => dist (e p) y)
  have hbdd : BddAbove ((fun p : X => dist (e p) (Φ p)) '' K) :=
    hK.bddAbove_image (continuous_dist.comp_continuousOn (he.prodMk hΦ))
  have hbdd' : BddAbove ((fun p : Ω => dist (e p) (f p)) '' (Subtype.val ⁻¹' K)) :=
    himage ▸ hbdd
  have hclosed : sSup ((fun p : Ω => dist (e p) (f p)) '' (Subtype.val ⁻¹' K)) < ζ :=
    himage ▸ hclose
  have hne : ((fun p : Ω => dist (e p) (f p)) '' (Subtype.val ⁻¹' U)).Nonempty := by
    obtain ⟨p, hp⟩ := hU
    exact ⟨_, ⟨p, hKΩ (hUK hp)⟩, hp, rfl⟩
  exact (csSup_le_csSup hbdd' hne (image_mono (preimage_mono hUK))).trans_lt hclosed

end DifferentialGeometry

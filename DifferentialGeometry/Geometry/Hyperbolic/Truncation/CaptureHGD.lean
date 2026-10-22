import DifferentialGeometry.Geometry.Hyperbolic.Truncation.DepthTowerGlobalHGD
import DifferentialGeometry.Geometry.Hyperbolic.TruncationEnds
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff ENNReal Topology
open Set MeasureTheory Filter DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Hyperbolic

universe u

theorem exists_truncation_core_superset_HGD (H : FiniteVolumeHyperbolicModel.{u})
    {K : Set H.Carrier} (hK : IsCompact K) :
    ∃ Tr : HyperbolicTruncation H, K ⊆ range Tr.inclusion := by
  obtain ⟨Tr₀, hT⟩ := exists_depth_tower_HGD H
  have hdepth : ∀ i : Fin Tr₀.count, ∃ b : ℝ,
      ∀ p ∈ Tr₀.cuspMap i ⁻¹' K, p.2.val 0 ≤ b := by
    intro i
    have hc : IsCompact (Tr₀.cuspMap i ⁻¹' K) :=
      (Tr₀.cuspMap_isClosedEmbedding i).isCompact_preimage hK
    have hcont : Continuous (fun p : CuspHalfSpace => p.2.val 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)
    obtain ⟨b, hb⟩ := (hc.image hcont).bddAbove
    exact ⟨b, fun p hp => hb ⟨p, hp, rfl⟩⟩
  choose b hb using hdepth
  set S : ℝ := ∑ i, |b i| with hSdef
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg (b i)
  have hbS : ∀ i, b i ≤ S := fun i =>
    (le_abs_self (b i)).trans (Finset.single_le_sum (f := fun i => |b i|)
      (fun j _ => abs_nonneg (b j)) (Finset.mem_univ i))
  obtain ⟨Tr, hTr⟩ := hT S hS
  refine ⟨Tr, fun x hx => ?_⟩
  by_contra hxn
  have hxT : x ∈ (range Tr.inclusion)ᶜ := hxn
  rw [hTr] at hxT
  obtain ⟨i, hi⟩ := mem_iUnion.mp hxT
  obtain ⟨p, hp, rfl⟩ := hi
  have hpK : p ∈ Tr₀.cuspMap i ⁻¹' K := hx
  have := hb i p hpK
  have hp' : S < p.2.val 0 := hp
  linarith [hbS i]

theorem exists_truncation_dist_HGD (H : FiniteVolumeHyperbolicModel.{u}) (o : H.Carrier)
    (R : ℝ) :
    ∃ Tr : HyperbolicTruncation H, ∀ x, x ∉ range Tr.inclusion →
      ENNReal.ofReal R < riemannianEDistOf H.metric o x := by
  obtain ⟨Tr, hTr⟩ := exists_truncation_core_superset_HGD H
    (H.complete.closedEBall_isCompact o R)
  exact ⟨Tr, fun x hx => lt_of_not_ge fun hle => hx (hTr hle)⟩

end DifferentialGeometry.Geometry.Hyperbolic

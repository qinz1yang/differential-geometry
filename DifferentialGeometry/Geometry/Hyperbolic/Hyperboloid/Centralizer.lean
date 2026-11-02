import Mathlib.GroupTheory.Torsion
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.UniformSpace.Ascoli
import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.BoundaryOrbit
import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.Geodesic
import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.Proper
import DifferentialGeometry.Geometry.Metric.Isometry.ProperDiscontinuity
import DifferentialGeometry.Topology.GroupAction.CompactLifting
import DifferentialGeometry.Geometry.Hyperbolic.Isometry.Axis

noncomputable section

open scoped Topology

namespace DifferentialGeometry.Hyperboloid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem cosh_dist_eq_neg_lorentzForm (x y : Hyperboloid E) :
    Real.cosh (dist x y) = -lorentzForm E (x.time, x.space) (y.time, y.space) := by
  rw [cosh_dist, lorentzForm_apply]
  ring

private theorem exists_geodesicLine_dist_le_of_fixedPoint
    (f : Hyperboloid E ≃ᵢ Hyperboloid E) (p : Hyperboloid E)
    (hfp : f p = p) (hf : f ≠ IsometryEquiv.refl (Hyperboloid E)) :
    ∃ (v : ℝ × E) (hv : lorentzForm E v v = 1)
      (ho : lorentzForm E (p.time, p.space) v = 0),
      ∀ (a : Hyperboloid E ≃ᵢ Hyperboloid E),
        (∀ x : Hyperboloid E, f (a x) = a (f x)) →
        ∀ t : ℝ, 0 ≤ t →
          dist p (a p) ≤ dist (geodesicLine p v hv ho t) (a (geodesicLine p v hv ho t)) ∧
          t ≤ dist (geodesicLine p v hv ho t) (a p) :=
  DifferentialGeometry.Geometry.Hyperbolic.exists_geodesicLine_commuting_displacement
    f p hfp hf
private theorem exists_pos_le_dist_apply
    [FiniteDimensional ℝ E] (Γ : Subgroup (Hyperboloid E ≃ᵢ Hyperboloid E))
    [DiscreteTopology Γ]
    (hfree : ∀ γ : Γ, γ ≠ 1 → ∀ x : Hyperboloid E,
      (γ : Hyperboloid E ≃ᵢ Hyperboloid E) x ≠ x) (p : Hyperboloid E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ γ : Γ, γ ≠ 1 →
      δ ≤ dist p ((γ : Hyperboloid E ≃ᵢ Hyperboloid E) p) := by
  let _ : IsIsometricSMul Γ (Hyperboloid E) := ⟨fun γ => γ.val.isometry⟩
  obtain ⟨U, hU, hd⟩ := ProperlyDiscontinuousSMul.exists_nhds_disjoint_image Γ p
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨δ, hδ, ?_⟩
  intro γ hγ
  by_contra hn
  have hpU : p ∈ U := mem_of_mem_nhds hU
  have hγpU : (γ : Hyperboloid E ≃ᵢ Hyperboloid E) p ∈ U :=
    hball (Metric.mem_ball'.mpr (lt_of_not_ge hn))
  exact Set.disjoint_left.mp (hd γ (hfree γ hγ p)) ⟨p, hpU, rfl⟩ hγpU

private theorem exists_fixedPoint_of_commutes
    [FiniteDimensional ℝ E] (Γ : Subgroup (Hyperboloid E ≃ᵢ Hyperboloid E))
    (hfree : ∀ γ : Γ, γ ≠ 1 → ∀ x : Hyperboloid E,
      (γ : Hyperboloid E ≃ᵢ Hyperboloid E) x ≠ x)
    (hno : ¬ ∃ ξ : Metric.sphere (0 : E) 1,
      ∀ γ : Γ, boundaryHomeomorph (γ : Hyperboloid E ≃ᵢ Hyperboloid E) ξ = ξ)
    (f : Hyperboloid E ≃ᵢ Hyperboloid E)
    (hcomm : ∀ (γ : Γ) (x : Hyperboloid E),
      f ((γ : Hyperboloid E ≃ᵢ Hyperboloid E) x) =
        (γ : Hyperboloid E ≃ᵢ Hyperboloid E) (f x)) :
    ∃ p : Hyperboloid E, f p = p := by
  by_contra h
  have hn : ∀ p : Hyperboloid E, f p ≠ p := by simpa only [not_exists] using h
  obtain ⟨ξ, hξ⟩ := fixedPoints_boundaryHomeomorph_nonempty f hn
  have hfinite := Set.finite_of_encard_le_coe (fixedPoints_boundaryHomeomorph_encard_le_two f hn)
  have horbit : (Set.range (fun γ : Γ =>
      boundaryHomeomorph (γ : Hyperboloid E ≃ᵢ Hyperboloid E) ξ)).Finite := by
    apply hfinite.subset
    rintro η ⟨γ, rfl⟩
    change boundaryHomeomorph f (boundaryHomeomorph (γ : Hyperboloid E ≃ᵢ Hyperboloid E) ξ) = _
    have hfg : (γ : Hyperboloid E ≃ᵢ Hyperboloid E).trans f =
        f.trans (γ : Hyperboloid E ≃ᵢ Hyperboloid E) := IsometryEquiv.ext (hcomm γ)
    have hb := congrArg (fun a => boundaryHomeomorph a ξ) hfg
    rw [boundaryHomeomorph_trans, boundaryHomeomorph_trans] at hb
    change boundaryHomeomorph f (boundaryHomeomorph (γ : Hyperboloid E ≃ᵢ Hyperboloid E) ξ) =
      boundaryHomeomorph (γ : Hyperboloid E ≃ᵢ Hyperboloid E) (boundaryHomeomorph f ξ) at hb
    change boundaryHomeomorph f ξ = ξ at hξ
    rw [hξ] at hb
    exact hb
  exact hno ⟨ξ, boundaryHomeomorph_eq_self_of_finite_orbit Γ hfree ξ horbit⟩

theorem eq_refl_of_commutes_of_compact_thick_part
    [FiniteDimensional ℝ E] (Γ : Subgroup (Hyperboloid E ≃ᵢ Hyperboloid E))
    [DiscreteTopology Γ]
    (hfree : ∀ γ : Γ, γ ≠ 1 → ∀ x : Hyperboloid E,
      (γ : Hyperboloid E ≃ᵢ Hyperboloid E) x ≠ x)
    (hthick : ∀ δ : ℝ, 0 < δ →
      IsCompact ((Quotient.mk (MulAction.orbitRel Γ (Hyperboloid E))) ''
        {x : Hyperboloid E | ∀ γ : Γ, γ ≠ 1 →
          δ ≤ dist x ((γ : Hyperboloid E ≃ᵢ Hyperboloid E) x)}))
    (hno : ¬ ∃ ξ : Metric.sphere (0 : E) 1,
      ∀ γ : Γ, boundaryHomeomorph (γ : Hyperboloid E ≃ᵢ Hyperboloid E) ξ = ξ)
    (f : Hyperboloid E ≃ᵢ Hyperboloid E)
    (hcomm : ∀ (γ : Γ) (x : Hyperboloid E),
      f ((γ : Hyperboloid E ≃ᵢ Hyperboloid E) x) =
        (γ : Hyperboloid E ≃ᵢ Hyperboloid E) (f x)) :
    f = IsometryEquiv.refl (Hyperboloid E) := by
  let _ : IsIsometricSMul Γ (Hyperboloid E) := ⟨fun γ => γ.val.isometry⟩
  by_contra hf
  obtain ⟨p, hp⟩ := exists_fixedPoint_of_commutes Γ hfree hno f hcomm
  obtain ⟨v, hv, ho, hray⟩ := exists_geodesicLine_dist_le_of_fixedPoint f p hp hf
  obtain ⟨δ, hδ, hgap⟩ := exists_pos_le_dist_apply Γ hfree p
  obtain ⟨K, hK, hrep⟩ := MulAction.exists_compact_representatives (hthick δ hδ)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall p
  let t := max R 0 + 1
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  let c := geodesicLine p v hv ho t
  have hct : ∀ γ : Γ, γ ≠ 1 → δ ≤ dist c ((γ : Hyperboloid E ≃ᵢ Hyperboloid E) c) := by
    intro γ hγ
    exact (hgap γ hγ).trans (hray γ (hcomm γ) t ht).1
  obtain ⟨γ, hγ⟩ := hrep c ⟨c, hct, rfl⟩
  have hle : t ≤ dist (γ • c) p := by
    have h := (hray (γ⁻¹ : Γ) (hcomm (γ⁻¹ : Γ)) t ht).2
    have he : dist (γ • c) p = dist c ((γ⁻¹ : Γ) • p) := by
      rw [← dist_smul γ c ((γ⁻¹ : Γ) • p), smul_inv_smul]
    rwa [he]
  have hb : dist (γ • c) p ≤ R := hR hγ
  have hmax : R ≤ max R 0 := le_max_left _ _
  dsimp only [t] at hle
  linarith

end DifferentialGeometry.Hyperboloid

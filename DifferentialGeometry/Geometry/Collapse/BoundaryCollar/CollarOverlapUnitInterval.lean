module

public import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.CollarOverlapProduct
public import DifferentialGeometry.Topology.Ehresmann.Interval
public import DifferentialGeometry.Geometry.Collapse.BoundaryProductPresentation
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
   DifferentialGeometry.Topology.Ehresmann
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}

def torusIccUnitDiffeomorph {a b : ℝ} [Fact (a < b)]
    (D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc a b) W.Carrier ∞) :
    Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc (0 : ℝ) 1) W.Carrier ∞ :=
  ((Diffeomorph.refl torusModel Topology.Torus ∞).prodCongr (affineIntervalDiffeomorph a b)).trans D

theorem torusIccUnitDiffeomorph_apply {a b : ℝ} [Fact (a < b)]
    (D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc a b) W.Carrier ∞)
    (p : Topology.Torus × Icc (0 : ℝ) 1) :
    torusIccUnitDiffeomorph D p = D (p.1, affineIntervalDiffeomorph a b p.2) := rfl

theorem torusIccUnitDiffeomorph_mem_iff_bot {a b : ℝ} [Fact (a < b)]
    (D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc a b) W.Carrier ∞)
    {S : Set W.Carrier} (hS : ∀ p, D p ∈ S ↔ p.2.1 = a) {p : Topology.Torus × Icc (0 : ℝ) 1} :
    torusIccUnitDiffeomorph D p ∈ S ↔ p.2.1 = 0 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Fact.out : a < b).ne'
  rw [torusIccUnitDiffeomorph_apply, hS,
    show ((affineIntervalDiffeomorph a b p.2 : Set.Icc a b) : ℝ) = (b - a) * p.2.1 + a from
      iccHomeoI_symm_apply_coe a b _ p.2]
  constructor
  · intro h
    have h' : (b - a) * p.2.1 = 0 := by linarith
    exact (mul_eq_zero.mp h').resolve_left hba
  · intro h
    rw [h]
    ring

theorem torusIccUnitDiffeomorph_mem_iff_top {a b : ℝ} [Fact (a < b)]
    (D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc a b) W.Carrier ∞)
    {S : Set W.Carrier} (hS : ∀ p, D p ∈ S ↔ p.2.1 = b) {p : Topology.Torus × Icc (0 : ℝ) 1} :
    torusIccUnitDiffeomorph D p ∈ S ↔ p.2.1 = 1 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Fact.out : a < b).ne'
  rw [torusIccUnitDiffeomorph_apply, hS,
    show ((affineIntervalDiffeomorph a b p.2 : Set.Icc a b) : ℝ) = (b - a) * p.2.1 + a from
      iccHomeoI_symm_apply_coe a b _ p.2]
  constructor
  · intro h
    have h' : (b - a) * (p.2.1 - 1) = 0 := by linarith
    have := (mul_eq_zero.mp h').resolve_left hba
    linarith
  · intro h
    rw [h]
    ring

theorem NearlyCuspidalBoundary.product_unit [ConnectedSpace W.Carrier]
    (B : NearlyCuspidalBoundary W g K δ) (hK : 1 ≤ K) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 1000)
    {i j : Fin B.count} (hij : i ≠ j)
    (hover : ((B.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92} ∩
      (B.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}).Nonempty) :
    ∃ (u : W.Carrier → ℝ) (a b : ℝ), a < b ∧ ContMDiff W.model 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ x, mfderiv W.model 𝓘(ℝ, ℝ) u x ≠ 0) ∧
      ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc (0 : ℝ) 1) W.Carrier ∞,
        (∀ p, u (D p) = a + (b - a) * p.2.1) ∧ (∀ p, D p ∈ B.component i ↔ p.2.1 = 0) ∧
          ∀ p, D p ∈ B.component j ↔ p.2.1 = 1 := by
  obtain ⟨u, a, b, hab, hu, hureg, D, hDu, hDi, hDj⟩ := B.product_of_overlapping_collars hK hδ0 hδ hij hover
  have hfact_BCP23b : Fact (a < b) := ⟨hab⟩
  refine ⟨u, a, b, hab, hu, hureg, torusIccUnitDiffeomorph D, fun p => ?_,
    fun _ => torusIccUnitDiffeomorph_mem_iff_bot D hDi,
    fun _ => torusIccUnitDiffeomorph_mem_iff_top D hDj⟩
  rw [torusIccUnitDiffeomorph_apply, hDu,
    show ((affineIntervalDiffeomorph a b p.2 : Set.Icc a b) : ℝ) = (b - a) * p.2.1 + a from
      iccHomeoI_symm_apply_coe a b _ p.2]
  ring

theorem NearlyCuspidalBoundary.product_unit_or_separated_collars [ConnectedSpace W.Carrier]
    (B : NearlyCuspidalBoundary W g K δ) (hK : 1 ≤ K) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 1000) :
    (∃ (i j : Fin B.count), i ≠ j ∧
      ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc (0 : ℝ) 1) W.Carrier ∞,
        (∀ p, D p ∈ B.component i ↔ p.2.1 = 0) ∧ ∀ p, D p ∈ B.component j ↔ p.2.1 = 1) ∨
    ∀ i j : Fin B.count, i ≠ j →
      Disjoint ((B.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
        ((B.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}) ∧
      ∃ Fi Fj : W.Carrier → ℝ, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ Fi ∧
        ContMDiff W.model 𝓘(ℝ, ℝ) ∞ Fj ∧ (∀ x ∈ B.component i, Fi x ≤ 90) ∧
        (∀ x ∈ B.component j, Fj x ≤ 90) ∧ Disjoint {x | Fi x ≤ 90} {y | Fj y ≤ 90} ∧
        ∀ x y, Fi x ≤ 90 → Fj y ≤ 90 → ENNReal.ofReal 1 ≤ riemannianEDistOf g x y := by
  rcases B.product_diffeomorph_or_separated_collars hK hδ0 hδ with ⟨i, j, hij, -, a, b, hab, -, -, D, -, hDi, hDj⟩ | hdisj
  · have hfact_BCP23b : Fact (a < b) := ⟨hab⟩
    exact Or.inl ⟨i, j, hij, torusIccUnitDiffeomorph D,
      fun _ => torusIccUnitDiffeomorph_mem_iff_bot D hDi,
      fun _ => torusIccUnitDiffeomorph_mem_iff_top D hDj⟩
  · exact Or.inr hdisj

end DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.Geometry.Collapse

theorem exists_boundary_graph_conclusion_of_product {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g K δ)
    (e : annulusCircleCarrier.{u}.Carrier ≃ₘ⟮annulusCircleCarrier.{u}.model, W.model⟯ W.Carrier) :
    ∃ G : Geometrization.GraphPresentation.RawGraphPresentation W,
      ∃ e : Fin B.count ≃ Fin G.externalCount,
        ∀ i, Set.range (G.external.torusMap (e i)) = B.component i := by
  obtain ⟨G, -, -, -, he⟩ := exists_boundary_presentation_of_product B e
  exact ⟨G, he⟩

theorem isEmpty_torusProduct_diffeomorph_of_count {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g K δ) (hB : B.count ≠ 2) :
    IsEmpty (annulusCircleCarrier.{u}.Carrier ≃ₘ⟮annulusCircleCarrier.{u}.model, W.model⟯
      W.Carrier) :=
  ⟨fun e => hB (B.count_eq_two_of_torusProduct e)⟩

end DifferentialGeometry.Geometry.Collapse

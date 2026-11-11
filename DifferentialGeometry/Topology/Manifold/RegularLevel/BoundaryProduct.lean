module

public import DifferentialGeometry.Geometry.Boundary.LevelComponents
public import DifferentialGeometry.Geometry.Boundary.Model.EuclideanHalfSpace
public import DifferentialGeometry.Topology.Ehresmann.BoundaryInterval
public import DifferentialGeometry.Topology.Manifold.Boundary.SmoothMap
public import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.FiniteInteriorPatch
public import DifferentialGeometry.Topology.Manifold.SmoothApproximation.SmoothDiffeomorph
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.LatticeIntervals
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.Compact
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open DifferentialGeometry.Geometry.Boundary

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m + 1)) M]

variable [IsManifold (𝓡∂ (m + 1)) ∞ M]
variable {F G T : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  [TopologicalSpace T] [ChartedSpace G T] [IsManifold J ∞ T]

private theorem contMDiff_opens_iff {E' H' X : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace X] [ChartedSpace H' X] {E'' H'' : Type*} [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H'' Y] {U : TopologicalSpace.Opens Y}
    {n : ℕ∞ω} {g : X → U} :
    ContMDiff I' I'' n (Subtype.val ∘ g) ↔ ContMDiff I' I'' n g :=
  forall_congr' fun x => ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (U := U) g univ x

theorem exists_diffeomorph_prod_Icc_of_boundary_param [T2Space M] [CompactSpace M]
    [Nonempty T] [CompactSpace T] [T2Space T] (hdim : Module.finrank ℝ F = m)
    {u : M → ℝ} {a b : ℝ} (hab : a < b) (hu : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ u)
    (hreg : ∀ x, mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) u x ≠ 0) {Y : Set M}
    (hYb : ∀ x ∈ Y, u x = b) (hY : Y.Nonempty)
    {k : ℕ} (hk : 1 ≤ k) {j : T → M} (hj : ContMDiff J (𝓡∂ (m + 1)) k j)
    (hjinj : Injective j) (hjd : ∀ t, Injective (mfderiv J (𝓡∂ (m + 1)) j t))
    (hjbd : ∀ t, (𝓡∂ (m + 1)).IsBoundaryPoint (j t)) (hja : ∀ t, u (j t) = a)
    (hbd : ∀ x, (𝓡∂ (m + 1)).IsBoundaryPoint x → x ∈ range j ∨ x ∈ Y) :
    haveI : Fact (a < b) := ⟨hab⟩
    ∃ D : Diffeomorph (J.prod (𝓡∂ 1)) (𝓡∂ (m + 1)) (T × Icc a b) M ∞,
      (∀ p, u (D p) = p.2.1) ∧ (∀ p, D p ∈ range j ↔ p.2.1 = a) ∧
        ∀ p, D p ∈ Y ↔ p.2.1 = b := by
  classical
  have : Fact (a < b) := ⟨hab⟩
  have hboundary : ∀ x, (𝓡∂ (m + 1)).IsBoundaryPoint x → u x = a ∨ u x = b := by
    intro x hx
    rcases hbd x hx with ⟨t, rfl⟩ | hy
    · exact Or.inl (hja t)
    · exact Or.inr (hYb x hy)
  obtain ⟨t₀⟩ := (inferInstance : Nonempty T)
  obtain ⟨y₀, hy₀⟩ := hY
  obtain ⟨Θ, hΘu, -⟩ := DifferentialGeometry.Topology.Ehresmann.exists_boundary_interval_trivialization hab hu hreg hboundary
    ⟨j t₀, hja t₀⟩ ⟨y₀, hYb y₀ hy₀⟩
  let L := boundaryLevel u a b hab.ne hu.continuous hboundary
  let φ : T → L := fun t => ⟨⟨j t, hjbd t⟩, hja t⟩
  let ιL : L → M := fun y => y.1.1
  have hιL : ContMDiff (HasSmoothBoundary.boundaryModel (𝓡∂ (m + 1))) (𝓡∂ (m + 1)) ∞ ιL :=
    contMDiff_boundaryLevelInclusion u a b hab.ne hu.continuous hboundary
  have hφ : ContMDiff J (HasSmoothBoundary.boundaryModel (𝓡∂ (m + 1))) k φ := by
    rw [← contMDiff_opens_iff (U := L)]
    rw [DifferentialGeometry.Manifold.Boundary.contMDiff_boundary_iff
      (by exact_mod_cast le_top)]
    exact hj
  have hk0 : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hk)
  have hφd : ∀ t, Injective
      (mfderiv J (HasSmoothBoundary.boundaryModel (𝓡∂ (m + 1))) φ t) := by
    intro t v w hvw
    apply hjd t
    have hcomp : mfderiv J (𝓡∂ (m + 1)) (ιL ∘ φ) t =
        (mfderiv (HasSmoothBoundary.boundaryModel (𝓡∂ (m + 1))) (𝓡∂ (m + 1)) ιL (φ t)).comp
          (mfderiv J (HasSmoothBoundary.boundaryModel (𝓡∂ (m + 1))) φ t) :=
      mfderiv_comp t ((hιL (φ t)).mdifferentiableAt (by simp))
        ((hφ t).mdifferentiableAt hk0)
    have hιφ : ιL ∘ φ = j := rfl
    rw [hιφ] at hcomp
    rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hvw]
  have hdimL : Module.finrank ℝ F =
      Module.finrank ℝ (HasSmoothBoundary.boundaryModelE (𝓡∂ (m + 1))) := by
    change Module.finrank ℝ F = Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1 - 1)))
    rw [finrank_euclideanSpace, Fintype.card_fin, Nat.add_sub_cancel, hdim]
  have hφloc : IsLocalDiffeomorph J (HasSmoothBoundary.boundaryModel (𝓡∂ (m + 1))) k φ := by
    intro t
    obtain ⟨Ψ, htΨ, -, hφΨ, -, -⟩ :=
      DifferentialGeometry.Topology.Manifold.exists_finiteInteriorPatch hk isOpen_univ
        hφ.contMDiffOn (mem_univ t) BoundarylessManifold.isInteriorPoint
        BoundarylessManifold.isInteriorPoint hdimL (hφd t)
    exact ⟨Ψ, htΨ, hφΨ⟩
  have hφbij : Bijective φ := by
    refine ⟨fun t₁ t₂ h => hjinj (congrArg (fun y : L => y.1.1) h), fun y => ?_⟩
    have hya : u y.1.1 = a := y.2
    rcases hbd y.1.1 y.1.2 with ⟨t, ht⟩ | hy
    · exact ⟨t, Subtype.ext (Subtype.ext ht)⟩
    · exact absurd (hya.symm.trans (hYb _ hy)) hab.ne
  let d : T ≃ₘ^k⟮J, HasSmoothBoundary.boundaryModel (𝓡∂ (m + 1))⟯ L :=
    hφloc.diffeomorphOfBijective hφbij
  obtain ⟨d'⟩ := SmoothApproximation.nonempty_diffeomorph_of_diffeomorph k hk d
  let D := (d'.prodCongr (Diffeomorph.refl (𝓡∂ 1) (Icc a b) ∞)).trans Θ
  have hDu : ∀ p, u (D p) = p.2.1 := fun p => hΘu (d' p.1, p.2)
  have hDbd : ∀ p, (𝓡∂ (m + 1)).IsBoundaryPoint (D p) ↔ (p.2.1 = a ∨ p.2.1 = b) := by
    intro p
    rw [← (D.isLocalDiffeomorph p).isBoundaryPoint_iff (by decide)]
    change p ∈ (J.prod (𝓡∂ 1)).boundary (T × Icc a b) ↔ _
    rw [J.boundary_of_boundaryless_left, boundary_Icc]
    constructor
    · rintro ⟨-, h | h⟩
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (congrArg Subtype.val (show p.2 = _ from h))
    · rintro (h | h)
      · exact ⟨mem_univ _, Or.inl (Subtype.ext h)⟩
      · exact ⟨mem_univ _, Or.inr (Subtype.ext h)⟩
  refine ⟨D, hDu, fun p => ?_, fun p => ?_⟩
  · constructor
    · rintro ⟨t, ht⟩
      rw [← hDu p, ← ht]
      exact hja t
    · intro hp
      rcases hbd (D p) ((hDbd p).mpr (Or.inl hp)) with h | h
      · exact h
      · exact absurd (hp.symm.trans ((hDu p).symm.trans (hYb _ h))) hab.ne
  · constructor
    · intro h
      rw [← hDu p]
      exact hYb _ h
    · intro hp
      rcases hbd (D p) ((hDbd p).mpr (Or.inr hp)) with ⟨t, ht⟩ | h
      · exact absurd ((hja t).symm.trans ((congrArg u ht).trans ((hDu p).trans hp))) hab.ne
      · exact h

end DifferentialGeometry.Topology.Manifold

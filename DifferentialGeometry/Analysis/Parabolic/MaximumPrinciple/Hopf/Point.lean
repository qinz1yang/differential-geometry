module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.CompactSet

public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Parabolic

noncomputable section

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem hopf_deriv_nonneg_at_right_endpoint
    {f : Real → Real} {a d : Real} (ha : 0 < a)
    (hmin : IsMinOn f (Set.Icc 0 a) 0)
    (hderiv : HasDerivAt f d 0) :
    0 ≤ d := by
  have hdir : a - 0 ∈ posTangentConeAt (Set.Icc 0 a) 0 := by
    have hseg : segment Real 0 a ⊆ Set.Icc 0 a := by
      rw [segment_eq_Icc ha.le]
    exact sub_mem_posTangentConeAt_of_segment_subset hseg
  have hnonneg : 0 ≤
      (fderivWithin Real f (Set.Icc 0 a) 0 : Real →L[Real] Real) (a - 0) :=
    hmin.isLocalMinOn.fderivWithin_nonneg hdir
  have huniq : UniqueDiffWithinAt Real (Set.Icc 0 a) 0 :=
    (uniqueDiffOn_Icc ha).uniqueDiffWithinAt (left_mem_Icc.mpr ha.le)
  have hderivWithin : derivWithin f (Set.Icc 0 a) 0 = d := by
    exact hderiv.hasDerivWithinAt.derivWithin huniq
  have hlin :
      (fderivWithin Real f (Set.Icc 0 a) 0 : Real →L[Real] Real) (a - 0) =
        (a - 0) * derivWithin f (Set.Icc 0 a) 0 := by
    rw [← fderivWithin_derivWithin (f := f) (s := Set.Icc 0 a) (x := 0)]
    simpa [smul_eq_mul] using
      ((fderivWithin Real f (Set.Icc 0 a) 0 : Real →L[Real] Real).map_smul
        (a - 0) (1 : Real))
  rw [hlin, hderivWithin] at hnonneg
  exact nonneg_of_mul_nonneg_left (by simpa [mul_comm] using hnonneg) ha

theorem hopf_boundary_point_of_isInteriorPoint
    [T2Space M]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    (T : Real) (hT : 0 ≤ T)
    (X : Real → (x : M) → TangentSpace I x)
    {K : Set M} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKinterior : interior K ⊆ I.interior M)
    (u v : Real → M → Real)
    (hcont : ContinuousOn (fun p : Real × M => u p.1 p.2 - v p.1 p.2)
      (Set.Icc 0 T ×ˢ K))
    (hinit : ∀ x ∈ K, 0 ≤ u 0 x - v 0 x)
    (hboundary : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ frontier K,
      0 ≤ u t x - v t x)
    (htime : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      DifferentiableWithinAt Real (fun s => u s x - v s x) (Set.Icc 0 T) t)
    (hmdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      MDifferentiableAt I 𝓘(Real, Real) (fun y => u t y - v t y) x)
    (hgrad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric t)
        (fun z => u t z - v t z) y) x)
    (hoperator : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      u t x - v t x < 0 → 0 ≤
        parabolicOperatorWithDrift (I := I) G T X
          (fun s y => u s y - v s y) t x)
    {p : M} (hp : p ∈ frontier K)
    (gamma : Real → M) {a du dv : Real} (ha : 0 < a)
    (hgamma0 : gamma 0 = p)
    (hgamma : Set.MapsTo gamma (Set.Icc 0 a) K)
    (heq : u T p = v T p)
    (hu_deriv : HasDerivAt (fun s => u T (gamma s)) du 0)
    (hv_deriv : HasDerivAt (fun s => v T (gamma s)) dv 0)
    (hdv : 0 < dv) :
    0 < du := by
  let w : Real → M → Real := fun t x => u t x - v t x
  have hw_nonneg := nonnegative_of_parabolicOperator_nonneg_on_negative_interior
    (I := I) G T hT X hK hKne w
    (fun _ _ _ hx _ => hKinterior hx)
    hcont hinit hboundary
    (fun t ht htpos x hx _ => htime t ht htpos x hx)
    (fun t ht htpos x hx _ => hmdiff t ht htpos x hx)
    (fun t ht htpos x hx _ => hgrad t ht htpos x hx)
    hoperator
  have hpK : p ∈ K := by
    have hpcl : p ∈ closure K := frontier_subset_closure hp
    simpa [hK.isClosed.closure_eq] using hpcl
  let f : Real → Real := fun s => u T (gamma s) - v T (gamma s)
  have hf0 : f 0 = 0 := by
    dsimp [f]
    rw [hgamma0, heq, sub_self]
  have hf_nonneg : ∀ s ∈ Set.Icc 0 a, 0 ≤ f s := by
    intro s hs
    by_cases hs0 : s = 0
    · subst s
      dsimp [f]
      rw [hgamma0]
      exact hw_nonneg T ⟨hT, le_rfl⟩ p hpK
    · exact hw_nonneg T ⟨hT, le_rfl⟩ (gamma s) (hgamma hs)
  have hfmin : IsMinOn f (Set.Icc 0 a) 0 := by
    intro s hs
    rw [hf0]
    exact hf_nonneg s hs
  have hfderiv : HasDerivAt f (du - dv) 0 := by
    exact hu_deriv.sub hv_deriv
  have hdiff : 0 ≤ du - dv :=
    hopf_deriv_nonneg_at_right_endpoint ha hfmin hfderiv
  linarith

theorem hopf_boundary_point
    [I.Boundaryless]
    [T2Space M]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    (T : Real) (hT : 0 ≤ T)
    (X : Real → (x : M) → TangentSpace I x)
    {K : Set M} (hK : IsCompact K) (hKne : K.Nonempty)
    (u v : Real → M → Real)
    (hcont : ContinuousOn (fun p : Real × M => u p.1 p.2 - v p.1 p.2)
      (Set.Icc 0 T ×ˢ K))
    (hinit : ∀ x ∈ K, 0 ≤ u 0 x - v 0 x)
    (hboundary : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ frontier K,
      0 ≤ u t x - v t x)
    (htime : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      DifferentiableWithinAt Real (fun s => u s x - v s x) (Set.Icc 0 T) t)
    (hmdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      MDifferentiableAt I 𝓘(Real, Real) (fun y => u t y - v t y) x)
    (hgrad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric t)
        (fun z => u t z - v t z) y) x)
    (hoperator : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      u t x - v t x < 0 → 0 ≤
        parabolicOperatorWithDrift (I := I) G T X
          (fun s y => u s y - v s y) t x)
    {p : M} (hp : p ∈ frontier K)
    (gamma : Real → M) {a du dv : Real} (ha : 0 < a)
    (hgamma0 : gamma 0 = p)
    (hgamma : Set.MapsTo gamma (Set.Icc 0 a) K)
    (heq : u T p = v T p)
    (hu_deriv : HasDerivAt (fun s => u T (gamma s)) du 0)
    (hv_deriv : HasDerivAt (fun s => v T (gamma s)) dv 0)
    (hdv : 0 < dv) :
    0 < du :=
  hopf_boundary_point_of_isInteriorPoint (I := I)
    G T hT X hK hKne (fun _ _ => BoundarylessManifold.isInteriorPoint)
    u v hcont hinit hboundary htime hmdiff hgrad hoperator hp
    gamma ha hgamma0 hgamma heq hu_deriv hv_deriv hdv

end

end DifferentialGeometry.Analysis.Parabolic

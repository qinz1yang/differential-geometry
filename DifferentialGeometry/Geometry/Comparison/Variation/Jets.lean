module

public import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.Jets
public import DifferentialGeometry.Geometry.Connection.Coordinates.ComponentNorm

public section

set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Comparison.Variation




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [T2Space M] [SigmaCompactSpace M] in
theorem hasDerivAt_binomial_inner_covFstIter
    (g : SmoothRiemannianMetric I M) {f : Real -> Real -> M}
    (V : forall r t : Real, TangentSpace I (f r t))
    (hV : ContMDiff
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent ∞
      (fun q : Real × Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (f q.1 q.2) (V q.1 q.2) : TangentBundle I M)))
    (n : Nat) (r t : Real) :
    HasDerivAt
      (fun s : Real => ∑ i ∈ Finset.range (n + 1),
        (n.choose i : Real) * g.inner (f s t)
          (Variation.Covariant.covFstIter (I := I) g f i V s t)
          (Variation.Covariant.covFstIter (I := I) g f (n - i) V s t))
      (∑ i ∈ Finset.range (n + 2),
        ((n + 1).choose i : Real) * g.inner (f r t)
          (Variation.Covariant.covFstIter (I := I) g f i V r t)
          (Variation.Covariant.covFstIter (I := I) g f (n + 1 - i) V r t)) r := by
  classical
  let q : Nat -> Real := fun i =>
    g.inner (f r t)
      (Variation.Covariant.covFstIter (I := I) g f i V r t)
      (Variation.Covariant.covFstIter (I := I) g f (n + 1 - i) V r t)
  have hterms : ∀ i ∈ Finset.range (n + 1),
      HasDerivAt
        (fun s : Real =>
          (n.choose i : Real) *
            g.inner (f s t)
              (Variation.Covariant.covFstIter (I := I) g f i V s t)
              (Variation.Covariant.covFstIter (I := I) g f (n - i) V s t))
        ((n.choose i : Real) * (q (i + 1) + q i)) r := by
    intro i hi
    have hi_le : i ≤ n := by
      have hi_lt := Finset.mem_range.mp hi
      omega
    have hsub_succ : n + 1 - (i + 1) = n - i := by omega
    have hsub : n + 1 - i = (n - i) + 1 := by omega
    have hinner :=
      Variation.Covariant.innerJet_deriv (I := I) g f V V hV hV i (n - i) r t
    simpa only [q, Nat.succ_eq_add_one, hsub_succ, hsub] using
      hinner.const_mul (n.choose i : Real)
  have hfun :
      (∑ i ∈ Finset.range (n + 1), fun s : Real =>
        (n.choose i : Real) *
          g.inner (f s t)
            (Variation.Covariant.covFstIter (I := I) g f i V s t)
            (Variation.Covariant.covFstIter (I := I) g f (n - i) V s t)) =
        (fun s : Real => ∑ i ∈ Finset.range (n + 1),
          (n.choose i : Real) * g.inner (f s t)
            (Variation.Covariant.covFstIter (I := I) g f i V s t)
            (Variation.Covariant.covFstIter (I := I) g f (n - i) V s t)) := by
    funext s
    simp only [Finset.sum_apply]
  have hsumRaw := HasDerivAt.sum hterms
  rw [hfun] at hsumRaw
  have hsum :
      HasDerivAt
        (fun s : Real => ∑ i ∈ Finset.range (n + 1),
          (n.choose i : Real) * g.inner (f s t)
            (Variation.Covariant.covFstIter (I := I) g f i V s t)
            (Variation.Covariant.covFstIter (I := I) g f (n - i) V s t))
        ((∑ i ∈ Finset.range (n + 1),
            (n.choose i : Real) * q (i + 1)) +
          ∑ i ∈ Finset.range (n + 1), (n.choose i : Real) * q i) r := by
    simpa only [mul_add, Finset.sum_add_distrib] using hsumRaw
  rw [DifferentialGeometry.Geometry.Connection.pascal_sum n q] at hsum
  simpa only [q] using hsum




end DifferentialGeometry.Geometry.Comparison.Variation

end

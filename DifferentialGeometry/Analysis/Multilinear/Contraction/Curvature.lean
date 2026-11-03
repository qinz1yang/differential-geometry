module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Tensor.Contraction

open scoped BigOperators

def traceWedge {ι : Type*} [DecidableEq ι]
    (v : ι → Real) (r a b : ι) : Real :=
  (1 / 2 : Real) *
    (v a * (if b = r then 1 else 0) - v b * (if a = r then 1 else 0))

def ricciContraction {ι : Type*} [Fintype ι]
    (R : ι → ι → ι → ι → Real) (a b : ι) : Real :=
  ∑ r, R r a b r

private theorem sum_reorder_rpq
    {ι : Type*} [Fintype ι] (f : ι → ι → ι → Real) :
    (∑ r, ∑ p, ∑ q, f r p q) = ∑ p, ∑ q, ∑ r, f r p q := by
  calc
    (∑ r, ∑ p, ∑ q, f r p q) = ∑ p, ∑ r, ∑ q, f r p q := by
      rw [Finset.sum_comm]
    _ = ∑ p, ∑ q, ∑ r, f r p q := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]

theorem curvature_reaction_eq_ricci
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → ι → ι → Real) (v : ι → Real)
    (hFirst : ∀ a b c d, R a b c d = -R b a c d)
    (hLast : ∀ a b c d, R a b c d = -R a b d c)
    (hPair : ∀ a b c d, R a b c d = R c d a b) :
    (∑ r, ∑ p, ∑ i, ∑ q, ∑ j,
        R p i j q * traceWedge v r p i * traceWedge v r q j) =
      ∑ a, ∑ b, ricciContraction R a b * v a * v b := by
  classical
  simp [traceWedge, ricciContraction,
    mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, ite_mul]
  ring_nf
  have hRicSymm (a b : ι) :
      (∑ r, R r a b r) = ∑ r, R r b a r := by
    calc
      (∑ r, R r a b r) = ∑ r, R b r r a := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hPair]
      _ = ∑ r, R r b a r := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hLast, hFirst]
        ring
  have hpack (f : ι → ι → ι → Real) :
      (∑ r, ∑ p, ∑ q, f r p q * v p * v q) =
        ∑ p, ∑ q, (∑ r, f r p q) * v p * v q := by
    rw [sum_reorder_rpq]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr rfl fun q _ => ?_
    calc
      (∑ r, f r p q * v p * v q) =
          (∑ r, f r p q * v p) * v q := by rw [Finset.sum_mul]
      _ = ((∑ r, f r p q) * v p) * v q := by rw [← Finset.sum_mul]
      _ = (∑ r, f r p q) * v p * v q := by ring
  have hA :
      (∑ r, ∑ p, ∑ q, R p r r q * v p * v q) =
        ∑ p, ∑ q, (∑ r, R r p q r) * v p * v q := by
    rw [hpack]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr rfl fun q _ => ?_
    have hsumR : (∑ r, R p r r q) = ∑ r, R r p q r := by
      calc
        (∑ r, R p r r q) = ∑ r, (-R p r q r) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hLast]
        _ = ∑ r, R r q p r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hPair, hFirst]
          ring
        _ = ∑ r, R r p q r := hRicSymm q p
    rw [hsumR]
  have hB :
      (∑ r, ∑ p, ∑ q, R r p r q * v p * v q) =
        -(∑ p, ∑ q, (∑ r, R r p q r) * v p * v q) := by
    calc
      (∑ r, ∑ p, ∑ q, R r p r q * v p * v q) =
          ∑ r, ∑ p, ∑ q, (-R r p q r) * v p * v q := by
            refine Finset.sum_congr rfl fun r _ => ?_
            refine Finset.sum_congr rfl fun p _ => ?_
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [hLast]
      _ = -(∑ r, ∑ p, ∑ q, R r p q r * v p * v q) := by
            simp
      _ = -(∑ p, ∑ q, (∑ r, R r p q r) * v p * v q) := by
            rw [hpack]
  have hC :
      (∑ r, ∑ p, ∑ q, R p r q r * v p * v q) =
        -(∑ p, ∑ q, (∑ r, R r p q r) * v p * v q) := by
    calc
      (∑ r, ∑ p, ∑ q, R p r q r * v p * v q) =
          ∑ p, ∑ q, (∑ r, R p r q r) * v p * v q :=
        hpack (fun r p q => R p r q r)
      _ = ∑ p, ∑ q, (-(∑ r, R r q p r)) * v p * v q := by
        refine Finset.sum_congr rfl fun p _ => ?_
        refine Finset.sum_congr rfl fun q _ => ?_
        have hsumR : (∑ r, R p r q r) = -(∑ r, R r q p r) := by
          calc
            (∑ r, R p r q r) = ∑ r, (-R r q p r) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              calc
                R p r q r = R q r p r := hPair p r q r
                _ = -R r q p r := hFirst q r p r
            _ = -(∑ r, R r q p r) := by simp
        rw [hsumR]
      _ = -(∑ p, ∑ q, (∑ r, R r p q r) * v p * v q) := by
        simp only [neg_mul, Finset.sum_neg_distrib]
        have hswap :
            (∑ p : ι, ∑ q : ι, (∑ r : ι, R r q p r) * v p * v q) =
              ∑ p : ι, ∑ q : ι, (∑ r : ι, R r p q r) * v p * v q := by
          calc
            (∑ p : ι, ∑ q : ι, (∑ r : ι, R r q p r) * v p * v q) =
                ∑ q : ι, ∑ p : ι, (∑ r : ι, R r q p r) * v p * v q := by
                  rw [Finset.sum_comm]
            _ = ∑ q : ι, ∑ p : ι, (∑ r : ι, R r p q r) * v p * v q := by
                  refine Finset.sum_congr rfl fun q _ => ?_
                  refine Finset.sum_congr rfl fun p _ => ?_
                  rw [hRicSymm]
            _ = ∑ p : ι, ∑ q : ι, (∑ r : ι, R r p q r) * v p * v q := by
                  rw [Finset.sum_comm]
        exact congrArg Neg.neg hswap
  have hD :
      (∑ r, ∑ p, ∑ q, R r p q r * v p * v q) =
        ∑ p, ∑ q, (∑ r, R r p q r) * v p * v q :=
    hpack (fun r p q => R r p q r)
  have hquarter (f : ι → ι → ι → Real) :
      (∑ r, ∑ p, ∑ q, f r p q * v p * v q * (1 / 4 : Real)) =
        (∑ r, ∑ p, ∑ q, f r p q * v p * v q) * (1 / 4 : Real) := by
    calc
      (∑ r, ∑ p, ∑ q, f r p q * v p * v q * (1 / 4 : Real)) =
          ∑ r, ∑ p, (∑ q, f r p q * v p * v q) * (1 / 4 : Real) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_mul]
      _ = ∑ r, (∑ p, ∑ q, f r p q * v p * v q) * (1 / 4 : Real) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_mul]
      _ = (∑ r, ∑ p, ∑ q, f r p q * v p * v q) * (1 / 4 : Real) := by
            rw [Finset.sum_mul]
  rw [hquarter, hquarter, hquarter, hquarter, hA, hB, hC, hD]
  ring

end DifferentialGeometry.Tensor.Contraction

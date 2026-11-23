module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Analysis.Spectral.BlockAlgebra

@[expose] public section

section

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
end
end

section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Spectral

open scoped BigOperators

def hamiltonTraceWeight {ι : Type*} [DecidableEq ι] (r a : ι) : Real :=
  if a = r then 1 else 0

def hamiltonTraceWedge {ι : Type*} [DecidableEq ι]
    (v : ι → Real) (r a b : ι) : Real :=
  (1 / 2 : Real) *
    (v a * hamiltonTraceWeight r b - v b * hamiltonTraceWeight r a)

theorem hamilton_trace_M_contraction
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ι → Real) :
    (∑ r, ∑ a, ∑ b, M a b * hamiltonTraceWeight r a * hamiltonTraceWeight r b) =
      ∑ a, M a a := by
  classical
  simp [hamiltonTraceWeight]

theorem hamilton_trace_P_contraction
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → ι → ι → Real) (v dR : ι → Real)
    (hFirst : ∀ a, (∑ c, P c a c) = -(1 / 2 : Real) * dR a)
    (hSecond : ∀ a, (∑ c, P a c c) = (1 / 2 : Real) * dR a) :
    (∑ r, ∑ p, ∑ i, ∑ j,
        2 * P p i j * hamiltonTraceWedge v r p i * hamiltonTraceWeight r j) =
      ∑ a, dR a * v a := by
  classical
  simp [hamiltonTraceWedge, hamiltonTraceWeight, mul_sub,
    Finset.sum_sub_distrib, mul_ite]
  ring_nf
  calc
    (∑ x, ∑ x_1, P x_1 x x * v x_1) -
        ∑ x, ∑ x_1, P x x_1 x * v x_1 =
      (∑ x_1, (∑ x, P x_1 x x) * v x_1) -
        ∑ x_1, (∑ x, P x x_1 x) * v x_1 := by
          congr 1
          · calc
              (∑ x, ∑ x_1, P x_1 x x * v x_1) =
                  ∑ x_1, ∑ x, P x_1 x x * v x_1 := Finset.sum_comm
              _ = ∑ x_1, (∑ x, P x_1 x x) * v x_1 := by
                refine Finset.sum_congr rfl fun x_1 _ => ?_
                rw [Finset.sum_mul]
          · calc
              (∑ x, ∑ x_1, P x x_1 x * v x_1) =
                  ∑ x_1, ∑ x, P x x_1 x * v x_1 := Finset.sum_comm
              _ = ∑ x_1, (∑ x, P x x_1 x) * v x_1 := by
                refine Finset.sum_congr rfl fun x_1 _ => ?_
                rw [Finset.sum_mul]
    _ = ∑ x, dR x * v x := by
      simp_rw [hSecond, hFirst]
      have hsum (c : Real) :
          (∑ x, c * dR x * v x) = c * (∑ x, dR x * v x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
      have hsum' (c : Real) :
          (∑ x, c * dR x * v x) = c * (∑ x, dR x * v x) := hsum c
      rw [hsum' (1 / 2 : Real), hsum' (-(1 / 2 : Real))]
      ring

theorem hamilton_trace_curvature_contraction
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → ι → ι → Real) (v : ι → Real)
    (hFirst : ∀ a b c d, R a b c d = -R b a c d)
    (hLast : ∀ a b c d, R a b c d = -R a b d c)
    (hPair : ∀ a b c d, R a b c d = R c d a b) :
    (∑ r, ∑ p, ∑ i, ∑ q, ∑ j,
        R p i j q * hamiltonTraceWedge v r p i * hamiltonTraceWedge v r q j) =
      ∑ a, ∑ b, DifferentialGeometry.Tensor.Contraction.ricciContraction R a b * v a * v b := by
  simpa only [hamiltonTraceWedge, hamiltonTraceWeight,
    DifferentialGeometry.Tensor.Contraction.traceWedge,
    DifferentialGeometry.Tensor.Contraction.ricciContraction] using
      DifferentialGeometry.Tensor.Contraction.curvature_reaction_eq_ricci
        R v hFirst hLast hPair

end DifferentialGeometry.Analysis.Spectral
end
end

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Spectral

open scoped BigOperators
open DifferentialGeometry.Analysis.Spectral

theorem hamilton_trace_from_block_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → ι → ι → Real)
    (P : ι → ι → ι → Real)
    (M : ι → ι → Real)
    (v dR : ι → Real)
    (hBlock : ∀ r, 0 ≤ hamiltonBlockPolarized
      (fun a b c d => R a b d c) P M
      (fun a b => hamiltonTraceWedge v r a b)
      (fun a b => hamiltonTraceWedge v r a b)
      (hamiltonTraceWeight r) (hamiltonTraceWeight r))
    (hPFirst : ∀ a, (∑ c, P c a c) = -(1 / 2 : Real) * dR a)
    (hPSecond : ∀ a, (∑ c, P a c c) = (1 / 2 : Real) * dR a)
    (hRFirst : ∀ a b c d, R a b c d = -R b a c d)
    (hRLast : ∀ a b c d, R a b c d = -R a b d c)
    (hRPair : ∀ a b c d, R a b c d = R c d a b) :
    0 ≤ (∑ a, M a a) + ∑ a, dR a * v a +
      ∑ a, ∑ b, Tensor.Contraction.ricciContraction R a b * v a * v b := by
  have hsum : 0 ≤ ∑ r, hamiltonBlockPolarized
      (fun a b c d => R a b d c) P M
      (fun a b => hamiltonTraceWedge v r a b)
      (fun a b => hamiltonTraceWedge v r a b)
      (hamiltonTraceWeight r) (hamiltonTraceWeight r) :=
    Finset.sum_nonneg (fun r _ => hBlock r)
  calc
    0 ≤ ∑ r, hamiltonBlockPolarized
      (fun a b c d => R a b d c) P M
      (fun a b => hamiltonTraceWedge v r a b)
      (fun a b => hamiltonTraceWedge v r a b)
      (hamiltonTraceWeight r) (hamiltonTraceWeight r) := hsum
    _ = (∑ r, ∑ a, ∑ b, ∑ c, ∑ d,
        R a b d c * hamiltonTraceWedge v r a b *
          hamiltonTraceWedge v r c d) +
        (∑ r, ∑ a, ∑ b, ∑ c,
          2 * P a b c * hamiltonTraceWedge v r a b *
            hamiltonTraceWeight r c) +
        ∑ r, ∑ a, ∑ b, M a b *
          hamiltonTraceWeight r a * hamiltonTraceWeight r b := by
      simp only [hamiltonBlockPolarized, mul_add, Finset.sum_add_distrib]
      have hdouble (f : ι → ι → ι → ι → Real) :
          (∑ r, ∑ a, ∑ b, ∑ c, f r a b c) +
              ∑ r, ∑ a, ∑ b, ∑ c, f r a b c =
            ∑ r, ∑ a, ∑ b, ∑ c, 2 * f r a b c := by
        calc
          (∑ r, ∑ a, ∑ b, ∑ c, f r a b c) +
                ∑ r, ∑ a, ∑ b, ∑ c, f r a b c =
              ∑ r, ∑ a, ∑ b, ∑ c, (f r a b c + f r a b c) := by
                simp only [Finset.sum_add_distrib]
          _ = ∑ r, ∑ a, ∑ b, ∑ c, 2 * f r a b c := by
                refine Finset.sum_congr rfl fun r _ => ?_
                refine Finset.sum_congr rfl fun a _ => ?_
                refine Finset.sum_congr rfl fun b _ => ?_
                refine Finset.sum_congr rfl fun c _ => ?_
                ring
      simpa [mul_assoc] using hdouble
        (fun r a b c => P a b c * hamiltonTraceWedge v r a b *
          hamiltonTraceWeight r c)
    _ = (∑ a, ∑ b, Tensor.Contraction.ricciContraction R a b * v a * v b) +
        (∑ a, dR a * v a) + ∑ a, M a a := by
      rw [← DifferentialGeometry.Analysis.Spectral.hamilton_trace_curvature_contraction
        R v hRFirst hRLast hRPair]
      rw [← DifferentialGeometry.Analysis.Spectral.hamilton_trace_P_contraction
        P v dR hPFirst hPSecond]
      rw [← DifferentialGeometry.Analysis.Spectral.hamilton_trace_M_contraction M]
    _ = (∑ a, M a a) + ∑ a, dR a * v a +
        ∑ a, ∑ b, Tensor.Contraction.ricciContraction R a b * v a * v b := by ring

end DifferentialGeometry.Analysis.Spectral

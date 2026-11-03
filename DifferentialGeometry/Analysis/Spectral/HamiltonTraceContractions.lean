module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import DifferentialGeometry.Analysis.Multilinear.Contraction.Curvature

@[expose] public section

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

def hamiltonRicciContraction {ι : Type*} [Fintype ι]
    (R : ι → ι → ι → ι → Real) (a b : ι) : Real :=
  ∑ r, R r a b r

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
      ∑ a, ∑ b, hamiltonRicciContraction R a b * v a * v b := by
  simpa only [hamiltonTraceWedge, hamiltonTraceWeight, hamiltonRicciContraction,
    DifferentialGeometry.Tensor.Contraction.traceWedge,
    DifferentialGeometry.Tensor.Contraction.ricciContraction] using
      DifferentialGeometry.Tensor.Contraction.curvature_reaction_eq_ricci
        R v hFirst hLast hPair

end DifferentialGeometry.Analysis.Spectral

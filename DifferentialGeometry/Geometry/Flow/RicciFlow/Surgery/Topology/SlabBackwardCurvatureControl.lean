module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ClosedWindowScalarPropagation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RmNormFromEigenvalues
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData

public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem scalar_le_on_backward_cylinder_of_canonicalWitness
    {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)
    {eps C1 C2 Q t' : ℝ} {x' : P.Carrier} (hC2 : 0 ≤ C2) (hQ : 0 < Q)
    (hx' : G.flow.scalar t' x' ≤ Q) (ht' : t' < s)
    (ha : a < t' - 2 * localPropagationRadius C2 / Q)
    (hcan : ∀ (y : P.Carrier) (t : ℝ), a < t → t ≤ t' → 2 * Q ≤ G.flow.scalar t y →
      Nonempty (CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) eps C1 C2 y t))
    {y : P.Carrier} {t : ℝ}
    (hy : y ∈ riemannianClosedBallOf (I := ThreeManifold.CapCore.ThreeSpaceModel) (G.flow.metric t') x'
      (localPropagationRadius C2 / Real.sqrt (2 * Q)))
    (ht : t ∈ Icc (t' - localPropagationRadius C2 / (2 * Q)) t') :
    G.flow.scalar t y ≤ 8 * Q := by
  have : IsManifold ThreeManifold.CapCore.ThreeSpaceModel 1 P.Carrier := IsManifold.of_le (n := ∞) (by decide)
  have hc : 0 < localPropagationRadius C2 := localPropagationRadius_pos hC2
  have hh := scalar_le_of_left_derivative_bounds (I := ThreeManifold.CapCore.ThreeSpaceModel) G.equation
    (CStar := C2) (Q := Q) (Hd := 2 * localPropagationRadius C2) (L := 2) (t0 := t')
    (s := t') (v := t) (z := x') (y := y) hC2 hQ one_le_two le_rfl
    (fun r hr => show r ∈ Ico a s from ⟨ha.le.trans hr.1, hr.2.trans_lt ht'⟩)
    (fun r hr => Filter.mem_of_superset (Icc_mem_nhdsLE (ha.trans_le hr.1))
      (fun q hq => show q ∈ Ico a s from
        ⟨hq.1, hq.2.trans_lt (hr.2.trans_lt ht')⟩))
    (by
      intro w r hr hR
      obtain ⟨W⟩ := hcan w r (ha.trans_le hr.1) hr.2 hR
      refine ⟨fun v => ?_, W.time_derivative⟩
      have hR0 : 0 ≤ G.flow.scalar r w := W.Q_pos.le
      have hnn : 0 ≤ C2 * (G.flow.scalar r w * Real.sqrt (G.flow.scalar r w)) *
          Real.sqrt ((G.flow.metric r).inner w v v) :=
        mul_nonneg (mul_nonneg hC2 (mul_nonneg hR0 (Real.sqrt_nonneg _)))
          (Real.sqrt_nonneg _)
      linarith only [W.gradient v, hnn])
    ⟨sub_le_self _ (div_nonneg (mul_nonneg zero_le_two hc.le)
      (mul_nonneg zero_le_two hQ.le)), le_rfl⟩
    (by rw [show (2 : ℝ) - 1 = 1 by norm_num, mul_one]; exact hx')
    (by rw [mul_comm Q 2]; exact hy)
    (by rw [mul_comm Q 2]; exact ht)
  linarith only [hh]

theorem sqrt_rmNormSq_le_on_backward_cylinder_of_canonicalWitness
    {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)
    {eps C1 C2 Q t' : ℝ} {x' : P.Carrier} {Phi : ℝ → ℝ} (hC2 : 0 ≤ C2) (hQ : 0 < Q)
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : RicciFlow.Perelman.PhiAlmostNonnegative G.flow (Ico a s) Phi)
    (hx' : G.flow.scalar t' x' ≤ Q) (ht' : t' < s)
    (ha : a < t' - 2 * localPropagationRadius C2 / Q)
    (hcan : ∀ (y : P.Carrier) (t : ℝ), a < t → t ≤ t' → 2 * Q ≤ G.flow.scalar t y →
      Nonempty (CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) eps C1 C2 y t))
    {y : P.Carrier} {t : ℝ}
    (hy : y ∈ riemannianClosedBallOf (I := ThreeManifold.CapCore.ThreeSpaceModel) (G.flow.metric t') x'
      (localPropagationRadius C2 / Real.sqrt (2 * Q)))
    (ht : t ∈ Icc (t' - localPropagationRadius C2 / (2 * Q)) t') :
    Real.sqrt (RicciFlow.Noncollapsing.FlowMetricBall.rmNormSq G.flow t y) ≤
      4 * Real.sqrt 3 * (2 * Q + Phi (8 * Q) + Phi 0) := by
  have : IsManifold ThreeManifold.CapCore.ThreeSpaceModel 1 P.Carrier := IsManifold.of_le (n := ∞) (by decide)
  have hscalar := G.scalar_le_on_backward_cylinder_of_canonicalWitness hC2 hQ hx' ht' ha
    hcan hy ht
  have hc : 0 < localPropagationRadius C2 := localPropagationRadius_pos hC2
  have hshift : localPropagationRadius C2 / (2 * Q) ≤ 2 * localPropagationRadius C2 / Q :=
    (div_le_div_of_nonneg_left hc.le hQ
      (le_mul_of_one_le_left hQ.le one_le_two)).trans
      (div_le_div_of_nonneg_right (le_mul_of_one_le_left hc.le one_le_two) hQ.le)
  have htmem : t ∈ Ico a s :=
    ⟨ha.le.trans ((sub_le_sub_left hshift t').trans ht.1), ht.2.trans_lt ht'⟩
  have hdim : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := finrank_euclideanSpace_fin
  have hbridge : RmNormBoundOn G.flow (2 * Real.sqrt 3) :=
    fun r w basis horth c hc' =>
      sqrt_rmNormSq_le_of_abs_orderedSectionalCurvaturesAt_le (I := ThreeManifold.CapCore.ThreeSpaceModel) G.flow r w basis horth hc'
  have hrm := sqrt_rmNormSq_le_of_scalar_le (I := ThreeManifold.CapCore.ThreeSpaceModel)
    (mul_nonneg zero_le_two (Real.sqrt_nonneg 3)) hbridge hPhi hpinch hdim htmem y
    (mul_pos zero_lt_two hQ)
    (by linarith only [hscalar])
  rw [show 4 * (2 * Q) = 8 * Q by ring] at hrm
  exact hrm.trans_eq (by ring)



end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab

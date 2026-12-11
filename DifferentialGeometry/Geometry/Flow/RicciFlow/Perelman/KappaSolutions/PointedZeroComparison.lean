module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedExtensionTimeJets
public import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.TimeTower
public import DifferentialGeometry.Geometry.Metric.TensorInner.QuadraticComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedUniformMetricTime
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry

public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

section Pointed

open CanonicalNeighborhood CanonicalNeighborhood
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem eventually_pointed_zero_order_comparison
    {X : PointedFlowSeq.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)}
    {L : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) X.D} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) X (L.atTime (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0) phi)
    {kappa : ℝ} (hsource : ∀ i, KLim (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa (X.term i))
    (hlimit : KLim (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa L)
    {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) (K : Set L.M) (hK : IsCompact K)
    (hconv : ∀ t ∈ Icc a 0,
      ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (Phi.atTime (L := L) t),
        ∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
          (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (Phi.atTime (L := L) t) k)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn
      (fun s => L.S.metric s) (fun s => (X.term (phi i)).S.metric s)
      (Phi.map i) K (Icc a b) 0 ε) := by
  classical
  obtain ⟨G, J, hJzero, hJderiv, hG⟩ := exists_pointed_metric_error_time_jets
    Phi hlimit.carrier_eq hlimit.regular_eq
  let δ : ℝ := ε / 13
  have hδ : 0 < δ := div_pos hε (by norm_num)
  have hδε : δ ≤ ε := by dsimp only [δ]; linarith only [hε]
  have hsmall : 12 * δ ≤ ε := by dsimp only [δ]; linarith only [hε]
  filter_upwards [pointed_metric_quadratic_uniform_on_closed_time Phi hsource
    (hab.trans hb) K hK hconv δ hδ, hG K hK] with i hi hGi
  obtain ⟨U, _hU, hKU, _hUsource, hpair⟩ := hGi
  have hquadratic (t : ℝ) (ht : t ∈ Icc a b) (x : L.M) (hx : x ∈ K)
      (v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :
      |(G i t).inner x v v - (L.S.metric t).inner x v v| ≤
        δ * (L.S.metric t).inner x v v := by
    rw [hpair t x (hKU hx) v v]
    exact (hi.2 t ⟨ht.1, ht.2.trans hb⟩ x hx v).trans
      (mul_le_mul_of_nonneg_left (hlimit.metric_inner_le (ht.2.trans hb) le_rfl x v) hδ.le)
  have hzeroBound (t : ℝ) (ht : t ∈ Icc a b) (x : L.M) (hx : x ∈ K) :
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0 (J i 0 t)
        (L.S.metric t) (L.S.metric t) x ≤ ε := by
    rw [hJzero i t]
    have h := DifferentialGeometry.Geometry.Metric.metric_error_norm_le_of_quadratic_control (G i t) (L.S.metric t) x
      hδ.le (hquadratic t ht x hx)
    have hdim : Module.finrank ℝ (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) = 3 := by
      change Module.finrank ℝ ThreeSpace = 3
      simp [ThreeSpace]
    rw [hdim] at h
    norm_num only [Nat.cast_ofNat] at h
    exact h.trans hsmall
  let jet : ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.M) (n := ∞) 2 :=
    fun q t => if a = b ∧ q ≠ 0 then 0 else J i q t
  have hjzero (t : ℝ) : jet 0 t = J i 0 t := by simp only [jet, ne_eq, not_true_eq_false,
    and_false, ↓reduceIte]
  refine ⟨{
    pullback := fun t => metricTensorField (G i t)
    pullback_eq := ?_
    jet := jet
    jet_zero := ?_
    jet_succ := ?_
    equivalence := ?_
    close := ?_ }⟩
  · intro t x hx v
    exact (metricTensorField_apply (G i t) x v).trans
      (hpair t x (hKU hx) (v 0) (v 1))
  · intro t x v
    rw [hjzero t, hJzero i t]
    rfl
  · intro q t ht x _hx v
    by_cases heq : a = b
    · have htEq : t = a := by rw [← heq] at ht; exact le_antisymm ht.2 ht.1
      subst t
      have hz : jet (q + 1) a x v = 0 := by
        have htest : a = b ∧ q + 1 ≠ 0 := ⟨heq, Nat.add_one_ne_zero q⟩
        simp only [jet, ite_eq_left htest]
        rfl
      rw [hz]
      symm
      apply derivWithin_zero_of_not_accPt
      rw [← heq, Icc_self, accPt_iff_clusterPt, inf_principal]
      simp [ClusterPt]
    · have hab' : a < b := lt_of_le_of_ne hab heq
      have hjet (r : ℕ) (s : ℝ) : jet r s = J i r s := by simp only [jet, heq,
        false_and, ↓reduceIte]
      simp only [hjet]
      exact DifferentialGeometry.Analysis.Calculus.tensor_time_tower_derivWithin_Icc (J i) (hJderiv i) hab' hb q t ht x v
  · intro t ht x hx v
    have h := abs_le.mp (hquadratic t ht x hx v)
    have hnn : 0 ≤ (L.S.metric t).inner x v v := by
      by_cases hv : v = 0
      · subst v; simp
      · exact ((L.S.metric t).pos x v hv).le
    change (1 - ε) * (L.S.metric t).inner x v v ≤ (G i t).inner x v v ∧
      (G i t).inner x v v ≤ (1 + ε) * (L.S.metric t).inner x v v
    have hmul := mul_le_mul_of_nonneg_right hδε hnn
    constructor
    · linarith only [h.1, hmul]
    · linarith only [h.2, hmul]
  · intro p q hpq t ht x hx
    have hp : p = 0 := Nat.eq_zero_of_le_zero ((Nat.le_add_right p (2 * q)).trans hpq)
    have hqq : q ≤ 2 * q := by simpa only [two_mul] using Nat.le_add_right q q
    have hq : q = 0 := Nat.eq_zero_of_le_zero
      ((hqq.trans (Nat.le_add_left (2 * q) p)).trans hpq)
    subst p
    subst q
    rw [hjzero t]
    exact hzeroBound t ht x hx

end Pointed

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

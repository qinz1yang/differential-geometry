module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Partition.NormalBump
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Source.ChartConvergence

public section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Exponential.NormalBall


open Set _root_.Bundle _root_.Manifold
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Geometry.Exponential.GaussLemma
open DifferentialGeometry.Geometry.Comparison.NormalCoordinates

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

theorem quadNormal_eq_bump_dist_sq
    (Y : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (P : Compactness.CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) Y) {p q : Y.M}
    (f : ContDiffBump (0 : Real))
    (hR :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space Y.M := Y.t2
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      Real.sqrt f.rOut < metricCoerciveExpRadius (I := I) Y.metric p) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space Y.M := Y.t2
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : MetricSpace Y.M := P.ms
    Compactness.CheegerGromov.Gluing.Partition.quadNormal Y.metric p f q = f ((dist p q) ^ 2) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : MetricSpace Y.M := P.ms
  have hlocal (hdist : dist p q < Real.sqrt f.rOut) :
      Compactness.CheegerGromov.Gluing.Partition.quadNormal Y.metric p f q = f ((dist p q) ^ 2) := by
    obtain ⟨v, hvtgt, _hvdom, hvlen, hqexp⟩ :=
      Compactness.CheegerGromov.Gluing.Source.properBallNormal (I := I) Y P hR (by
        rw [Metric.mem_ball, dist_comm]
        exact hdist)
    let ψ := normalChartAt (I := I) Y.metric p
    have hsymm : ψ.symm v =
        expMap (I := I) Y.metric p (show TangentSpace I p from v) := by
      simpa only [ψ] using
        normalChartAt_symm_apply (I := I) Y.metric p hvtgt
    have hqSymm : q = ψ.symm v := hqexp.trans hsymm.symm
    have hqsrc : q ∈ ψ.source := by
      rw [hqSymm]
      exact ψ.symm.map_source hvtgt
    have hchart : ψ q = v := by
      rw [hqSymm]
      exact ψ.toPartialEquiv.right_inv hvtgt
    have hquad_nonneg : 0 ≤ Y.metric.inner p v v :=
      DifferentialGeometry.metric_inner_self_nonneg (I := I) Y.metric p v
    rw [Compactness.CheegerGromov.Gluing.Partition.quadNormal_of_mem Y.metric p f (by simpa only [ψ] using hqsrc)]
    rw [show normalChartAt (I := I) Y.metric p q = v by
      simpa only [ψ] using hchart]
    congr 1
    calc
      Y.metric.inner p v v = (Real.sqrt (Y.metric.inner p v v)) ^ 2 :=
        (Real.sq_sqrt hquad_nonneg).symm
      _ = (dist p q) ^ 2 := by rw [hvlen]
  by_cases hdist : dist p q < Real.sqrt f.rOut
  · exact hlocal hdist
  · have hquad : Compactness.CheegerGromov.Gluing.Partition.quadNormal Y.metric p f q = 0 := by
      by_contra hq0
      have hsupp : q ∈ Function.support (Compactness.CheegerGromov.Gluing.Partition.quadNormal Y.metric p f) := by
        simpa only [Function.mem_support] using hq0
      obtain ⟨v, hv, hqv⟩ := Compactness.CheegerGromov.Gluing.Partition.quadNormal_tsupport Y.metric p f hR
        (subset_tsupport _ hsupp)
      have hsmall : Real.sqrt (Y.metric.inner p v v) <
          metricCoerciveExpRadius (I := I) Y.metric p :=
        (Real.sqrt_le_sqrt hv).trans_lt hR
      have hvtgt : v ∈ (normalChartAt (I := I) Y.metric p).target := by
        exact ball_subset_normalChartAt_target (I := I) Y.metric p
          (norm_lt_expMapC2Radius_of_sqrt_inner_lt (I := I) Y.metric p hsmall)
      have hsymm : (normalChartAt (I := I) Y.metric p).symm v =
          expMap (I := I) Y.metric p (show TangentSpace I p from v) :=
        normalChartAt_symm_apply (I := I) Y.metric p hvtgt
      have hqexp : q =
          expMap (I := I) Y.metric p (show TangentSpace I p from v) :=
        hqv.symm.trans hsymm
      have hqsrc : q ∈ (normalChartAt (I := I) Y.metric p).source := by
        by_contra hnot
        exact hq0 (Compactness.CheegerGromov.Gluing.Partition.quadNormal_of_notMem Y.metric p f hnot)
      have hfne : f (Y.metric.inner p
          (normalChartAt (I := I) Y.metric p q)
          (normalChartAt (I := I) Y.metric p q)) ≠ 0 := by
        intro hzero
        apply hq0
        rw [Compactness.CheegerGromov.Gluing.Partition.quadNormal_of_mem Y.metric p f hqsrc, hzero]
      have hchart : normalChartAt (I := I) Y.metric p q = v := by
        rw [hqexp, ← hsymm]
        exact (normalChartAt (I := I) Y.metric p).toPartialEquiv.right_inv hvtgt
      have hfne' : f (Y.metric.inner p v v) ≠ 0 := by
        simpa only [hchart] using hfne
      have hmem : Y.metric.inner p v v ∈ Function.support f := by
        simpa only [Function.mem_support] using hfne'
      rw [f.support_eq] at hmem
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (DifferentialGeometry.metric_inner_self_nonneg (I := I) Y.metric p v)] at hmem
      have hstrict : Real.sqrt (Y.metric.inner p v v) < Real.sqrt f.rOut :=
        Real.sqrt_lt_sqrt (DifferentialGeometry.metric_inner_self_nonneg (I := I) Y.metric p v) hmem
      exact hdist (by
        rw [hqexp, Compactness.CheegerGromov.Gluing.Source.properExpDist (I := I) Y P p (hstrict.trans hR)]
        exact hstrict)
    have hsq : f.rOut ≤ (dist p q) ^ 2 := by
      have hge : Real.sqrt f.rOut ≤ dist p q := not_lt.mp hdist
      have hs := (sq_le_sq₀ (Real.sqrt_nonneg f.rOut) dist_nonneg).2 hge
      simpa only [Real.sq_sqrt f.rOut_pos.le] using hs
    have hf : f ((dist p q) ^ 2) = 0 := by
      by_contra hne
      have hmem : (dist p q) ^ 2 ∈ Function.support f := by
        simpa only [Function.mem_support] using hne
      rw [f.support_eq] at hmem
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg (dist p q))] at hmem
      linarith
    exact hquad.trans hf.symm


end DifferentialGeometry.Geometry.Exponential.NormalBall

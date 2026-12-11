module

public import DifferentialGeometry.Geometry.Metric.Convergence.EndRayCompactBalls
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NormalizedReindexing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalParabolicScalarComparison
public import DifferentialGeometry.Analysis.Calculus.LimitInequalities
public import DifferentialGeometry.Analysis.Pinching.Admissible

public section


set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology NNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations

universe u v

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

variable {W : Type v} [MetricSpace W]

theorem exists_scalar_mul_sq_distance_limit_lower_bound
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            ∀ centers points : ∀ i, (X.term i).M,
              (∀ᶠ i in atTop, 2 ≤ (X.term i).S.scalar 0 (centers i)) →
              Tendsto (fun i => (X.term i).S.scalar 0 (points i)) atTop atTop →
              ∀ Q r : ℝ,
                Tendsto (fun i => (X.term i).S.scalar 0 (centers i)) atTop (nhds Q) →
                Tendsto (fun i => DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric 0)
                  (centers i) (points i)) atTop (nhds r) →
                1 ≤ Q * r ^ 2 := by
  obtain ⟨epsStar, D, hepsStar, hD, hcmp⟩ :=
    exists_scalar_le_mul_scalar_of_modelCurvatureBound hmod
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hsmall sigma hsigma Phi hPhi X centers points hhigh hcurv Q r hQ hr
  have hQtwo : 2 ≤ Q := ge_of_tendsto hQ hhigh
  have hQpos : 0 < Q := by linarith
  apply Analysis.one_le_mul_sq_of_tendsto_inv_sqrt_lt hQ hr hQpos
  filter_upwards [hhigh, hQ.eventually_lt_const (show Q < Q + 1 by linarith),
    hcurv.eventually_gt_atTop (D * (Q + 1))] with i hi hQi hpi
  let _ : ConnectedSpace (X.term i).M := X.connected i
  have hpos : 0 < (X.term i).S.scalar 0 (centers i) := by linarith
  by_contra hnot
  have hdist : riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0)
      (centers i) (points i) ≤
        ENNReal.ofReal (1 / Real.sqrt ((X.term i).S.scalar 0 (centers i))) :=
    (ENNReal.le_ofReal_iff_toReal_le
      (riemannianEDistOf_ne_top (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0)
        (centers i) (points i)) (by positivity)).mpr
      (by simpa only [DifferentialGeometry.Geometry.Neck.metricDistance] using le_of_not_gt hnot)
  have htime : (0 : ℝ) ∈ Set.Icc (-X.depth i) 0 :=
    ⟨neg_nonpos.mpr (X.depth_pos i).le, le_rfl⟩
  have hbound := hcmp eps heps hsmall sigma hsigma Phi hPhi X i 0 htime
    (centers i) hi (points i) hdist
  have hlt := mul_lt_mul_of_pos_left hQi hD
  exact (not_lt_of_ge hbound) (hlt.trans hpi)

theorem exists_endRay_subseq_of_source_scalar_convergence
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            ∀ ell : ℝ, 0 < ell →
              ∀ (y : ∀ i, ℝ → (X.term i).M) (points : ∀ i, (X.term i).M),
              ∀ beta : ℕ → ℝ → W,
              (∀ s ∈ Ico 0 ell, ∃ K : Set W, IsCompact K ∧
                ∀ᶠ i in atTop, beta i s ∈ K) →
              (∀ r ∈ Ioo 0 ell, ∃ L : ℝ≥0,
                ∀ᶠ i in atTop, LipschitzOnWith L (beta i) (Icc 0 r)) →
              (∀ s ∈ Ico 0 ell, ∀ t ∈ Ico 0 ell,
                Tendsto (fun i => dist (beta i s) (beta i t)) atTop (𝓝 |s - t|)) →
              ∀ f : W → ℝ, Continuous f →
              (∀ s ∈ Ico 0 ell, ∀ᶠ i in atTop,
                2 ≤ (X.term i).S.scalar 0 (y i s)) →
              Tendsto (fun i => (X.term i).S.scalar 0 (points i)) atTop atTop →
              (∀ s ∈ Ico 0 ell, Tendsto
                (fun i => (X.term i).S.scalar 0 (y i s) - f (beta i s)) atTop (𝓝 0)) →
              (∀ s ∈ Ico 0 ell, Tendsto
                (fun i => DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric 0) (y i s) (points i))
                atTop (𝓝 (ell - s))) →
              ∃ (phi : ℕ → ℕ) (E : UniformSpace.Completion W) (a : Geometry.EndRay E),
                StrictMono phi ∧ a.length = ell ∧
                (∀ r : ℝ, r < ell → TendstoUniformlyOn
                  (fun i (s : Ico 0 ell) => beta (phi i) s)
                  (fun s : Ico 0 ell => a.point (ell - s)) atTop {s | (s : ℝ) ≤ r}) ∧
                (∀ s ∈ Ioc 0 ell, 1 ≤ f (a.point s) * s ^ 2) ∧
                (∀ x : W, (x : UniformSpace.Completion W) ≠ E) := by
  obtain ⟨epsStar, hepsStar, hlower⟩ := exists_scalar_mul_sq_distance_limit_lower_bound hmod
  exact ⟨epsStar, hepsStar, fun eps heps hsmall sigma hsigma Phi hPhi X ell hell y points beta
      hcompact hLip hpair f hf hhigh hcurv hscalar hdistance =>
    DifferentialGeometry.Geometry.Metric.Convergence.exists_endRay_subseq_of_eventually_lipschitzOnWith hell beta hcompact hLip hpair f hf
      (fun phi hphi s hs w hw =>
        hlower eps heps hsmall sigma hsigma Phi hPhi (X.reindex phi hphi)
          (fun i => y (phi i) s) (fun i => points (phi i))
          (hphi.tendsto_atTop.eventually (hhigh s hs)) (hcurv.comp hphi.tendsto_atTop)
          (f w) (ell - s)
          (by
            have hsum := ((hscalar s hs).comp hphi.tendsto_atTop).add
              (hf.continuousAt.tendsto.comp hw)
            simp only [Function.comp_def, sub_add_cancel, zero_add] at hsum
            exact hsum)
          ((hdistance s hs).comp hphi.tendsto_atTop))⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

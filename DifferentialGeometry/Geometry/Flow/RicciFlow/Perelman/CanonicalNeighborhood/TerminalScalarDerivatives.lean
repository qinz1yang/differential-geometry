module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.TerminalBall
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelCurvaturePropagation
public import DifferentialGeometry.Analysis.Pinching.Admissible

public section

section

noncomputable section

open Set Filter
open scoped Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem exists_uniform_recentered_backward_curvature_bound
    {kappa : ℝ} :
    ∃ epsStar : ℝ, 0 < epsStar ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
        ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
          ∀ A : ℝ, ∃ r δ C : ℝ, 0 < r ∧ 0 < δ ∧ 0 < C ∧
            ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ᶠ i in atTop,
              ∀ s ∈ Icc (-(X.depth i / 2)) 0, ∀ z : (X.term i).M,
                (X.term i).S.scalar s z ≤ A →
                Icc (s - δ) s ⊆ (X.interval i).carrier ∧
                ∀ y v, DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric s) z y ≤ r →
                  v ∈ Icc (s - δ) s →
                  (X.term i).S.scalar v y ≤ C ∧
                    Real.sqrt (Noncollapsing.FlowMetricBall.rmNormSq (X.term i).S v y) ≤ C := by
  obtain ⟨epsStar, c, K, hepsStar, hc, hK, hprop⟩ :=
    canonical_neighborhood_local_propagation.{u}
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi A
  let L0 := 1 + max A (6 * Phi 0)
  have hPhi0 : 0 < Phi 0 := hPhi.pos 0
  have hL0 : 0 < L0 := by dsimp [L0]; linarith [le_max_right A (6 * Phi 0)]
  refine ⟨c / Real.sqrt L0, c / L0, max (4 * L0) (K * (L0 + 1)),
    div_pos hc (Real.sqrt_pos.mpr hL0), div_pos hc hL0,
    lt_max_of_lt_left (mul_pos (by norm_num) hL0), ?_⟩
  intro X
  filter_upwards [hprop eps heps hle sigma hsigma Phi hPhi X,
    X.scale_tendsto.eventually (eventually_ge_atTop (1 : ℝ)),
    X.pinching_error_eventually hPhi (L0 := L0) (by norm_num : (0 : ℝ) < 1)]
    with i hlocal hscale herror
  intro s hs z hz
  let L := 1 + |(X.term i).S.scalar s z|
  have hL : 0 < L := by dsimp [L]; positivity
  have hscarrier : s ∈ (X.interval i).carrier := by
    rw [X.carrier_eq i]
    exact ⟨by linarith [X.depth_pos i, hs.1], hs.2⟩
  have hlow : -6 * Phi 0 ≤ (X.term i).S.scalar s z := by
    have hb := neg_six_mul_phi_zero_le_scalar (hPhi.rescale (X.scale_pos i))
      (X.pinching i) (by simp [ThreeSpace]) hscarrier z
    have hres : DifferentialGeometry.Analysis.rescalePinchingFunction (X.scale i) Phi 0 = (X.scale i)⁻¹ * Phi 0 := by
      simp only [DifferentialGeometry.Analysis.rescalePinchingFunction, mul_zero]
    rw [hres] at hb
    have hinv : (X.scale i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hscale
    nlinarith
  have hLle : L ≤ L0 := by
    have habs : |(X.term i).S.scalar s z| ≤ max A (6 * Phi 0) :=
      abs_le.mpr ⟨by linarith [le_max_right A (6 * Phi 0)],
        hz.trans (le_max_left A (6 * Phi 0))⟩
    dsimp [L, L0]
    linarith
  have hδle : c / L0 ≤ c / L := div_le_div_of_nonneg_left hc.le hL hLle
  have hrle : c / Real.sqrt L0 ≤ c / Real.sqrt L :=
    div_le_div_of_nonneg_left hc.le (Real.sqrt_pos.mpr hL) (Real.sqrt_le_sqrt hLle)
  have hsubset : Icc (s - c / L0) s ⊆ Icc (s - c / L) s :=
    Icc_subset_Icc (by linarith) le_rfl
  obtain ⟨hcarrier, hbound⟩ := hlocal s hs z
  refine ⟨hsubset.trans hcarrier, ?_⟩
  intro y v hd hv
  let : PreconnectedSpace (X.term i).M := (X.connected i).toPreconnectedSpace
  have hfin := DifferentialGeometry.riemannianEDistOf_ne_top (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
    ((X.term i).S.metric s) z y
  have hball : y ∈ riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      ((X.term i).S.metric s) z (c / Real.sqrt L) :=
    (ENNReal.le_ofReal_iff_toReal_le hfin (div_pos hc (Real.sqrt_pos.mpr hL)).le).mpr
      (by simpa only [DifferentialGeometry.Geometry.Neck.metricDistance] using hd.trans hrle)
  have hb := hbound y v ⟨hball, hsubset hv⟩
  have herr : (Phi (4 * X.scale i * L) + Phi 0) / X.scale i < 1 :=
    herror L ⟨by dsimp [L]; linarith [abs_nonneg ((X.term i).S.scalar s z)], hLle⟩
  refine ⟨hb.2.1.trans ((by linarith : 4 * L ≤ 4 * L0).trans (le_max_left _ _)), ?_⟩
  exact hb.2.2.trans ((mul_le_mul_of_nonneg_left (by linarith) hK.le).trans (le_max_right _ _))

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
end

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem exists_eventually_curvDerivNorm_le_of_terminal_scalar_le
    {kappa : ℝ} :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
        ∀ A : ℝ, ∀ m : ℕ, ∃ C : ℝ,
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ᶠ i in atTop,
            ∀ y : (X.term i).M, (X.term i).S.scalar 0 y ≤ A →
              CurvatureOperator.Derivatives.curvDerivNorm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) m ((X.term i).S.metric 0) y ≤ C := by
  obtain ⟨epsStar, hepsStar, hprop⟩ := exists_uniform_recentered_backward_curvature_bound
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi A m
  obtain ⟨r, delta, K, hr, hdelta, hK, hbound⟩ := hprop eps heps hle sigma hsigma Phi hPhi A
  refine ⟨shiLocalUniformBound (Module.finrank ℝ ThreeSpace) m (K * (delta / 2))
    (Real.exp (-((Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * K * delta / 2)) *
      (r / 4) * Real.sqrt K) * K / Real.sqrt (delta / 4) ^ m, fun X => ?_⟩
  filter_upwards [hbound X, X.depth_tendsto.eventually_ge_atTop delta]
    with i hi hdepth
  intro y hy
  obtain ⟨hcarrier, hcurv⟩ := hi 0 ⟨by linarith [X.depth_pos i], le_rfl⟩ y hy
  simp only [zero_sub] at hcarrier hcurv
  have hregular : Ioo (-delta) 0 ⊆ (X.interval i).regular := by
    rw [X.regular_eq i]
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  have hcomplete : RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      ((X.term i).S.metric (-(delta / 2))) :=
    ⟨X.complete i _ (hcarrier ⟨by linarith, by linarith⟩)⟩
  have hrm : ∀ t ∈ Icc (-delta) 0, ∀ z ∈
      riemannianClosedBallOf ((X.term i).S.metric 0) y r,
      CurvatureOperator.Derivatives.curvDerivNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0 ((X.term i).S.metric t) z ≤ K ^ 2 := by
    intro t ht z hz
    have hd : DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric 0) y z ≤ r :=
      ENNReal.toReal_le_of_le_ofReal hr.le hz
    exact (Real.sqrt_le_iff.mp (hcurv z t hd ht).2).2
  exact curvDerivNorm_le_on_terminal_ball_of_curvature_bound (X.term i).S (X.term i).isSolution
    (by simp [ThreeSpace]) hdelta hr hK hcarrier hregular hcomplete y hrm m 0
    ⟨by linarith, le_rfl⟩ y (by
      change riemannianEDistOf ((X.term i).S.metric 0) y y ≤ ENNReal.ofReal (r / 2)
      rw [riemannianEDistOf_self]
      exact bot_le)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

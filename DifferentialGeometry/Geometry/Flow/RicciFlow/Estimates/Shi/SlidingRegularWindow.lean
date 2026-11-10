module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.CompleteGlobal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Trace

@[expose] public section

noncomputable section
open Filter
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

section Flow

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]

omit [I.Boundaryless] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]
  [BoundarylessManifold I M] in
private theorem curvature_normSq_timeRestrict
    {D D' : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (k : ℕ) (t : ℝ) (x : M) :
    nablaKRm04NormSqIntrinsic (I := I) (S.timeRestrict D') k t x =
      nablaKRm04NormSqIntrinsic (I := I) S k t x := by
  simp only [nablaKRm04NormSqIntrinsic, nablaKRm_eq_iterCov, SolutionOn.timeRestrict]

theorem shi_bound_on_sliding_regular_window
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b tau K R t : ℝ} (hab : a < b) (htau : 0 < tau) (hK : 0 < K) (hR : 0 < R)
    (hslab : Set.Icc a b ⊆ D.carrier) (hreg : Set.Ioo a b ⊆ D.regular)
    (ht : t ∈ Set.Ioo (a + tau) b) (p : M)
    (hball : IsCompact {y : M | riemannianEDistOf (I := I)
      (S.base.metric (t - tau)) p y ≤ ENNReal.ofReal (R / Real.sqrt K)})
    (hcurv : ∀ s ∈ Set.Icc (t - tau) t, ∀ y : M,
      riemannianEDistOf (I := I) (S.base.metric (t - tau)) p y ≤
        ENNReal.ofReal (R / Real.sqrt K) →
      nablaKRm04NormSqIntrinsic (I := I) S 0 s y ≤ K ^ 2) :
    ∀ m : ℕ, ∀ x : M,
      riemannianEDistOf (I := I) (S.base.metric (t - tau)) p x ≤
        ENNReal.ofReal (R / (2 * Real.sqrt K)) →
      Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S m t x) ≤
        shiLocalUniformBound (Module.finrank ℝ E) m (K * tau) R * K / Real.sqrt tau ^ m := by
  let Sco := S.timeRestrict (RealTimeInterval.closedOpen a b hab)
  have hSco : IsSolutionOn Sco := isSolutionOn_timeRestrict hS
    (fun s hs => hslab ⟨hs.1, hs.2.le⟩) hreg
  let F := timeShiftSolution (I := I) Sco (t - tau)
  have hF : IsSolutionOn F := isSolutionOn_timeShiftSolution hSco (t - tau)
  have hleft : a - (t - tau) < 0 := by linarith [ht.1]
  have hright : tau < b - (t - tau) := by linarith [ht.2]
  have h0 : (0 : ℝ) ∈
      (RealTimeInterval.closedOpen (a - (t - tau)) (b - (t - tau))
        (sub_lt_sub_right hab (t - tau))).carrier := ⟨hleft.le, htau.trans hright⟩
  have hmetric : F.base.metric 0 = S.base.metric (t - tau) := by
    change S.base.metric (0 + (t - tau)) = _
    rw [zero_add]
  have hnorm (k : ℕ) (s : ℝ) (x : M) :
      nablaKRm04NormSqIntrinsic (I := I) F k s x =
        nablaKRm04NormSqIntrinsic (I := I) S k (s + (t - tau)) x := by
    dsimp only [F]
    rw [nablaKRm04NormSqIntrinsic_timeShiftSolution, curvature_normSq_timeRestrict]
  have hball' : IsCompact {y : M | riemannianEDistOf (I := I) (F.base.metric 0) p y ≤
      ENNReal.ofReal (R / Real.sqrt K)} := by simpa only [hmetric] using hball
  have hcurv' : ∀ s ∈ Set.Icc (0 : ℝ) tau, ∀ y : M,
      riemannianEDistOf (I := I) (F.base.metric 0) p y ≤
        ENNReal.ofReal (R / Real.sqrt K) →
      nablaKRm04NormSqIntrinsic (I := I) F 0 s y ≤ K ^ 2 := by
    intro s hs y hy
    rw [hnorm]
    exact hcurv _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ y (hmetric ▸ hy)
  intro m x hx
  have hh := (shi_local_all_orders_curvature_scale_of_solution_uniform F hF p
    hleft hK htau hright hR h0 hball' hcurv' m tau ⟨htau, le_rfl⟩ x
      (by simpa only [hmetric] using hx)).2
  simpa only [hnorm, show tau + (t - tau) = t by ring] using hh

end Flow

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

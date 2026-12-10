module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Span
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.FlowBall.Functional

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Perelman

noncomputable section

open _root_.Bundle MeasureTheory Set
open scoped _root_.Manifold ContDiff ENNReal
open DifferentialGeometry.Geometry.Comparison.Volume

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Entropy

universe u uE uH

variable {M : Type u}
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [T3Space M] [SigmaCompactSpace M] [ConnectedSpace M] [CompactSpace M]
variable [I.Boundaryless] [BoundarylessManifold I M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem noncollapse_span
    [T2Space (TangentBundle I M)]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (hDim : Module.finrank Real E = 3)
    {a₀ a b rho : Real} (ha₀a : a₀ < a) (hab : a ≤ b)
    (hreg : Set.Icc a₀ b ⊆ D.regular) (hrho : 0 < rho) :
    ∃ kappa : Real, 0 < kappa ∧
      ∀ (t : Analysis.TimeInterval.RealTimeInterval.FlowTime D), (t : Real) ∈ Set.Icc a b →
        ∀ B : Noncollapsing.FlowMetricBall S t, B.radius ≤ rho → B.IsRmControlled →
          B.IsKappaNoncollapsed kappa := by
  classical
  let tauMax : Real := rho ^ 2 + (b - a) + 1
  obtain ⟨L, hL⟩ := w_span (I := I) (M := M) S hS hDim
    (tauMax := tauMax) ha₀a hab hreg
  let kappa : Real :=
    Real.exp (L - collapseWConst (Module.finrank Real E) - 1)
  have hkappa : 0 < kappa := by
    exact Real.exp_pos _
  refine ⟨kappa, hkappa, ?_⟩
  intro t ht B hBrho hB
  refine ⟨hkappa, ?_⟩
  obtain ⟨B', w, _hnest, hB'radius, _hB'curv, _hnorm,
      hw, hwpos, hwmass, hwupper⟩ :=
    exists_sel_w_bound (I := I) (M := M) B hB
      (δ := 1) (hδ := by norm_num)
  have hB'rho : B'.radius ≤ rho := hB'radius.trans hBrho
  have hB'sq : B'.radius ^ 2 ≤ rho ^ 2 :=
    (sq_le_sq₀ B'.radius_pos.le hrho.le).2 hB'rho
  have htheta : 0 < B'.radius ^ 2 := sq_pos_of_pos B'.radius_pos
  have hbudget : B'.radius ^ 2 + ((t : Real) - a) < tauMax := by
    dsimp only [tauMax]
    linarith [hB'sq, ht.2]
  have hwsq : ContMDiff I 𝓘(Real) ∞ (fun x : M => w x * w x) := by
    change ContMDiff I 𝓘(Real) ∞ (w * w)
    exact hw.mul hw
  have hwsq_pos : ∀ x : M, 0 < w x * w x := by
    intro x
    exact mul_pos (hwpos x) (hwpos x)
  have hwsq_mass :
      (∫ x, w x * w x
        ∂(riemannianVolumeMeasure (I := I) (M := M)
          (S.metric (t : Real)))) = 1 := by
    simpa only [pow_two, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using hwmass
  have hwlower :
      L ≤ flowW (I := I) (M := M) S (t : Real) (B'.radius ^ 2)
        (fun x => w x * w x) :=
    hL (t : Real) ht htheta hbudget hwsq hwsq_pos hwsq_mass
  have hwupper' :
      flowW (I := I) (M := M) S (t : Real) (B'.radius ^ 2)
          (fun x => w x * w x) ≤
        collapseWConst (Module.finrank Real E) +
          Real.log (B.volume.toReal /
            B.radius ^ Module.finrank Real E) + 1 := by
    have hscalar : S.scalar (t : Real) =
        fun x => metricScalarAt (I := I) (M := M) (S.metric (t : Real)) x := by
      funext x
      rfl
    unfold flowW
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric, hscalar] using hwupper
  have hlog :
      L - collapseWConst (Module.finrank Real E) - 1 ≤
        Real.log (B.volume.toReal / B.radius ^ Module.finrank Real E) := by
    linarith [hwlower.trans hwupper']
  have hBvol : 0 < B.volume.toReal := by
    simpa only [Noncollapsing.FlowMetricBall.volume, Noncollapsing.FlowMetricBall.set, Noncollapsing.FlowMetricBall.setAt,
      Analysis.Integration.Measure.Family.volumeMeasureOn_eq_metric, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using
        edist_vol_pos (I := I) (M := M)
          (S.metric t) B.center B.radius_pos
  have hratio :
      0 < B.volume.toReal / B.radius ^ Module.finrank Real E :=
    div_pos hBvol (pow_pos B.radius_pos _)
  have hkappa_ratio :
      kappa ≤ B.volume.toReal / B.radius ^ Module.finrank Real E := by
    dsimp only [kappa]
    rw [← Real.exp_log hratio]
    exact Real.exp_le_exp.mpr hlog
  have hkappa_real :
      kappa * B.radius ^ Module.finrank Real E ≤ B.volume.toReal :=
    (le_div_iff₀ (pow_pos B.radius_pos _)).1 hkappa_ratio
  calc
    ENNReal.ofReal kappa *
          ENNReal.ofReal B.radius ^ Module.finrank Real E =
        ENNReal.ofReal
          (kappa * B.radius ^ Module.finrank Real E) := by
      rw [ENNReal.ofReal_mul hkappa.le,
        ENNReal.ofReal_pow B.radius_pos.le]
    _ ≤ ENNReal.ofReal B.volume.toReal :=
      ENNReal.ofReal_le_ofReal hkappa_real
    _ ≤ B.volume := ENNReal.ofReal_toReal_le

end

end DifferentialGeometry.RicciFlow.Perelman

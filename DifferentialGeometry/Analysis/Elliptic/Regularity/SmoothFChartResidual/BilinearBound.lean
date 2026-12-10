module

public import DifferentialGeometry.Analysis.Elliptic.MetricExtension
public import DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear.H1Compl
public import DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.BilinearH1ComplResidual
public import DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.BilinearH1ComplResidualMemW1p
public import DifferentialGeometry.Analysis.Elliptic.Regularity.GradInner.CLM.ChartFormula
public import DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothFChartResidual.BilinearBoundChartPushedPartialDeriv
public import DifferentialGeometry.Analysis.Sobolev.Chart.SmoothDensity.SmoothMul
public import DifferentialGeometry.Analysis.Sobolev.Chart.SmoothDensity.StrictCutoff
public import DifferentialGeometry.Analysis.Sobolev.Chart.SmoothDensity.StrictCutoffPushforwardBound
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.SmoothDifferentialOperator
public import DifferentialGeometry.Analysis.Sobolev.Manifold.Morrey.HigherOrder

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothFChartResidual




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

section SmoothRepPieces

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

open DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear.H1Compl
open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Chart
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity
open DifferentialGeometry.Analysis.Elliptic.Regularity.GradInner.CLM.ChartFormula
open DifferentialGeometry.Analysis.Sobolev.Chart

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

noncomputable def etaTimesV (α : M) (v : M → ℝ) : M → ℝ :=
  fun x => chartStrictCutoff (I := I) (M := M) α x * v x

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma etaTimesV_apply (α : M) (v : M → ℝ) (x : M) :
    etaTimesV (I := I) (M := M) α v x =
      chartStrictCutoff (I := I) (M := M) α x * v x := rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma etaTimesV_smooth (α : M) {v : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (etaTimesV (I := I) (M := M) α v) := by
  unfold etaTimesV
  exact (chartStrictCutoff_contMDiff (I := I) (M := M) α).mul hv

noncomputable def etaTimesVScalar
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) :
    SmoothScalar g where
  toFun := etaTimesV (I := I) (M := M) α v.toFun
  smooth := etaTimesV_smooth (I := I) (M := M) α v.smooth

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
@[simp] lemma etaTimesVScalar_toFun (g : SmoothRiemannianMetric I M)
    (α : M) (v : SmoothScalar g) :
    (etaTimesVScalar (I := I) (M := M) g α v).toFun =
      etaTimesV (I := I) (M := M) α v.toFun := rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma tsupport_etaTimesV_subset (α : M) (v : M → ℝ) :
    tsupport (etaTimesV (I := I) (M := M) α v) ⊆ (chartAt H α).source := by
  have h_support_subset : Function.support (etaTimesV (I := I) (M := M) α v) ⊆
      Function.support (chartStrictCutoff (I := I) (M := M) α) := by
    intro x hx
    by_contra hxnot
    apply hx
    change chartStrictCutoff (I := I) (M := M) α x * v x = 0
    have h0 : chartStrictCutoff (I := I) (M := M) α x = 0 := by
      simpa [Function.mem_support, not_not] using hxnot
    rw [h0]; ring
  have h_tsupp_subset : tsupport (etaTimesV (I := I) (M := M) α v) ⊆
      tsupport (chartStrictCutoff (I := I) (M := M) α) :=
    closure_minimal (h_support_subset.trans (subset_tsupport _))
      (isClosed_tsupport _)
  exact h_tsupp_subset.trans (chartStrictCutoff_tsupport_subset (I := I) (M := M) α)

omit [NeZero (Module.finrank ℝ E)] in
private lemma smoothRep_apply (g : SmoothRiemannianMetric I M) (α : M)
    (v : SmoothScalar g) (x : M) :
    DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualSmoothRep (I := I) (M := M) g α v x =
      -((2 : ℝ) * g.inner x (gradFun (I := I) g
          (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x)
        (gradFun (I := I) g v.toFun x)) -
      (LaplacianDomain.Multiplication.laplacianOfChartPOU (I := I) (M := M) g α : M → ℝ) x * v.toFun x := rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma smoothRep_eq_zero_off_tsupport_chartAtlasPOU
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) {x : M}
    (hx : x ∉ tsupport ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)) :
    DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualSmoothRep (I := I) (M := M) g α v x = 0 := by
  classical
  have h_open : IsOpen
      (tsupport ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ))ᶜ :=
    (isClosed_tsupport _).isOpen_compl
  have h_ev : ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) =ᶠ[𝓝 x]
      (fun _ : M => (0 : ℝ)) := by
    filter_upwards [h_open.mem_nhds hx] with y hy
    by_contra hne
    exact hy (subset_tsupport _ hne)
  have h_grad_zero : gradFun (I := I) g
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x = 0 :=
    gradFun_eq_zero_of_eventuallyEq_zero (I := I) g h_ev
  have h_lap_zero : (LaplacianDomain.Multiplication.laplacianOfChartPOU (I := I) (M := M) g α : M → ℝ) x = 0 := by
    rw [LaplacianDomain.Multiplication.laplacianOfChartPOU_apply]
    rw [Δ_g_def]
    have h_grad_ev : ∀ᶠ y in 𝓝 x,
        (DifferentialGeometry.Geometry.Operator.gradG (I := I) g (chartAtlasPOU I M α : C^∞⟮I,
          M; ℝ⟯) :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) y =
        (0 : TangentSpace I y) := by
      filter_upwards [h_open.mem_nhds hx] with y hy
      have h_y_ev : ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) =ᶠ[𝓝 y]
          (fun _ : M => (0 : ℝ)) := by
        filter_upwards [h_open.mem_nhds hy] with z hz
        by_contra hne
        exact hz (subset_tsupport _ hne)
      have h_g := gradFun_eq_zero_of_eventuallyEq_zero (I := I) g h_y_ev
      rw [DifferentialGeometry.Geometry.Operator.grad_g_apply]
      exact h_g
    exact DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.divergence_g_zero_of_eventuallyEq_zero
      (I := I) g _ h_grad_ev
  rw [smoothRep_apply, h_grad_zero, h_lap_zero]
  simp

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma gradFun_eq_gradFun_etaTimesV_of_eventuallyOne
    (g : SmoothRiemannianMetric I M) (α : M) {v : M → ℝ} {x : M}
    (h_one : chartStrictCutoff (I := I) (M := M) α =ᶠ[𝓝 x]
      (fun _ : M => (1 : ℝ))) :
    gradFun (I := I) g (etaTimesV (I := I) (M := M) α v) x =
      gradFun (I := I) g v x := by
  have h_eq : etaTimesV (I := I) (M := M) α v =ᶠ[𝓝 x] v := by
    filter_upwards [h_one] with y hy
    change chartStrictCutoff (I := I) (M := M) α y * v y = v y
    rw [hy]; ring
  have h_mfderiv : mfderiv I 𝓘(ℝ, ℝ) (etaTimesV (I := I) (M := M) α v) x =
      mfderiv I 𝓘(ℝ, ℝ) v x := Filter.EventuallyEq.mfderiv_eq h_eq
  unfold gradFun
  rw [h_mfderiv]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma etaTimesV_eq_of_eventuallyOne
    (α : M) {v : M → ℝ} {x : M}
    (h_one : chartStrictCutoff (I := I) (M := M) α =ᶠ[𝓝 x]
      (fun _ : M => (1 : ℝ))) :
    etaTimesV (I := I) (M := M) α v x = v x := by
  have h_self : chartStrictCutoff (I := I) (M := M) α x = 1 := h_one.self_of_nhds
  change chartStrictCutoff (I := I) (M := M) α x * v x = v x
  rw [h_self]; ring

omit [NeZero (Module.finrank ℝ E)] in
private lemma smoothRep_eq_etaTimesV
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) (x : M) :
    DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualSmoothRep (I := I) (M := M) g α v x =
    -((2 : ℝ) * g.inner x
        (gradFun (I := I) g
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)
        (gradFun (I := I) g
          (etaTimesV (I := I) (M := M) α v.toFun) x)) -
    (LaplacianDomain.Multiplication.laplacianOfChartPOU (I := I) (M := M) g α : M → ℝ) x *
      etaTimesV (I := I) (M := M) α v.toFun x := by
  classical
  by_cases hx_support : x ∈ tsupport ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)
  · have h_one : chartStrictCutoff (I := I) (M := M) α =ᶠ[𝓝 x]
        (fun _ : M => (1 : ℝ)) :=
      (chartStrictCutoff_eventually_one_nhdsSet_tsupport_chartAtlasPOU
        (I := I) (M := M) α).filter_mono (nhds_le_nhdsSet hx_support)
    have h_grad := gradFun_eq_gradFun_etaTimesV_of_eventuallyOne
      (I := I) (M := M) g α h_one (v := v.toFun)
    have h_eta_v : etaTimesV (I := I) (M := M) α v.toFun x = v.toFun x :=
      etaTimesV_eq_of_eventuallyOne (I := I) (M := M) α h_one
    rw [smoothRep_apply, ← h_grad, ← h_eta_v]
  · have hLHS : DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualSmoothRep (I := I) (M := M) g α v x = 0 :=
      smoothRep_eq_zero_off_tsupport_chartAtlasPOU
        (I := I) (M := M) g α v hx_support
    rw [hLHS]
    have h_open : IsOpen
        (tsupport ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ))ᶜ :=
      (isClosed_tsupport _).isOpen_compl
    have h_ev : ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) =ᶠ[𝓝 x]
        (fun _ : M => (0 : ℝ)) := by
      filter_upwards [h_open.mem_nhds hx_support] with y hy
      by_contra hne
      exact hy (subset_tsupport _ hne)
    have h_grad_zero : gradFun (I := I) g
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x = 0 :=
      gradFun_eq_zero_of_eventuallyEq_zero (I := I) g h_ev
    have h_lap_zero : (LaplacianDomain.Multiplication.laplacianOfChartPOU (I := I) (M := M) g α : M → ℝ) x = 0 := by
      rw [LaplacianDomain.Multiplication.laplacianOfChartPOU_apply, Δ_g_def]
      have h_grad_ev : ∀ᶠ y in 𝓝 x,
          (DifferentialGeometry.Geometry.Operator.gradG (I := I) g
            (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) y =
          (0 : TangentSpace I y) := by
        filter_upwards [h_open.mem_nhds hx_support] with y hy
        have h_y_ev : ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) =ᶠ[𝓝 y]
            (fun _ : M => (0 : ℝ)) := by
          filter_upwards [h_open.mem_nhds hy] with z hz
          by_contra hne
          exact hz (subset_tsupport _ hne)
        rw [DifferentialGeometry.Geometry.Operator.grad_g_apply]
        exact gradFun_eq_zero_of_eventuallyEq_zero (I := I) g h_y_ev
      exact DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.divergence_g_zero_of_eventuallyEq_zero
        (I := I) g _ h_grad_ev
    rw [h_grad_zero, h_lap_zero]
    simp

noncomputable def gradInnerPiece
    (g : SmoothRiemannianMetric I M) (α : M) (v : M → ℝ) : M → ℝ :=
  fun x => (2 : ℝ) * g.inner x
      (gradFun (I := I) g ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)
      (gradFun (I := I) g (etaTimesV (I := I) (M := M) α v) x)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma gradInnerPiece_apply (g : SmoothRiemannianMetric I M) (α : M)
    (v : M → ℝ) (x : M) :
    gradInnerPiece (I := I) (M := M) g α v x =
      (2 : ℝ) * g.inner x
        (gradFun (I := I) g ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)
        (gradFun (I := I) g (etaTimesV (I := I) (M := M) α v) x) := rfl

noncomputable def lapPiece
    (g : SmoothRiemannianMetric I M) (α : M) (v : M → ℝ) : M → ℝ :=
  fun x => (LaplacianDomain.Multiplication.laplacianOfChartPOU (I := I) (M := M) g α : M → ℝ) x *
    etaTimesV (I := I) (M := M) α v x

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma lapPiece_apply (g : SmoothRiemannianMetric I M) (α : M)
    (v : M → ℝ) (x : M) :
    lapPiece (I := I) (M := M) g α v x =
      (LaplacianDomain.Multiplication.laplacianOfChartPOU (I := I) (M := M) g α : M → ℝ) x *
        etaTimesV (I := I) (M := M) α v x := rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma smoothRep_eq_pieces
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) :
    DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualSmoothRep (I := I) (M := M) g α v =
      fun x => -gradInnerPiece (I := I) (M := M) g α v.toFun x -
        lapPiece (I := I) (M := M) g α v.toFun x := by
  funext x
  rw [smoothRep_eq_etaTimesV (I := I) (M := M) g α v x]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma gradInnerPiece_smooth (g : SmoothRiemannianMetric I M) (α : M)
    (v : SmoothScalar g) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞
      (gradInnerPiece (I := I) (M := M) g α v.toFun) := by
  unfold gradInnerPiece
  have hα_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) :=
    (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯).contMDiff
  have hetaV_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (etaTimesV (I := I) (M := M) α v.toFun) :=
    etaTimesV_smooth (I := I) (M := M) α v.smooth
  let rhoMap : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨(chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯), hα_smooth⟩
  let etaVMap : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨etaTimesV (I := I) (M := M) α v.toFun, hetaV_smooth⟩
  have h_inner : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x : M => g.inner x
        (gradFun (I := I) g
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)
        (gradFun (I := I) g
          (etaTimesV (I := I) (M := M) α v.toFun) x)) := by
    have h := DifferentialGeometry.Geometry.Operator.contMDiff_g_inner_of_smooth_sections
      (I := I) (M := M) g
      (DifferentialGeometry.Geometry.Operator.gradG (I := I) g rhoMap)
      (DifferentialGeometry.Geometry.Operator.gradG (I := I) g etaVMap)
    refine h.congr (fun x => ?_)
    rw [DifferentialGeometry.Geometry.Operator.grad_g_apply,
      DifferentialGeometry.Geometry.Operator.grad_g_apply]
    congr 1
  exact (contMDiff_const : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun _ : M => (2 : ℝ))).mul h_inner

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma lapPiece_smooth (g : SmoothRiemannianMetric I M) (α : M)
    (v : SmoothScalar g) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞
      (lapPiece (I := I) (M := M) g α v.toFun) := by
  unfold lapPiece
  exact (LaplacianDomain.Multiplication.laplacianOfChartPOU (I := I) (M := M) g α).contMDiff.mul
    (etaTimesV_smooth (I := I) (M := M) α v.smooth)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma tsupport_gradInnerPiece_subset
    (g : SmoothRiemannianMetric I M) (α : M) (v : M → ℝ) :
    tsupport (gradInnerPiece (I := I) (M := M) g α v) ⊆
      tsupport ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) := by
  classical
  have h_support_subset : Function.support (gradInnerPiece (I := I) (M := M) g α v) ⊆
      tsupport ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) := by
    intro x hx
    by_contra hxoff
    apply hx
    have h_open : IsOpen
        (tsupport ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ))ᶜ :=
      (isClosed_tsupport _).isOpen_compl
    have h_ev : ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) =ᶠ[𝓝 x]
        (fun _ : M => (0 : ℝ)) := by
      filter_upwards [h_open.mem_nhds hxoff] with y hy
      by_contra hne
      exact hy (subset_tsupport _ hne)
    have h_grad_zero : gradFun (I := I) g
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x = 0 :=
      gradFun_eq_zero_of_eventuallyEq_zero (I := I) g h_ev
    change gradInnerPiece (I := I) (M := M) g α v x = 0
    rw [gradInnerPiece_apply, h_grad_zero]
    simp
  exact closure_minimal h_support_subset (isClosed_tsupport _)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma tsupport_gradInnerPiece_subset_source
    (g : SmoothRiemannianMetric I M) (α : M) (v : M → ℝ) :
    tsupport (gradInnerPiece (I := I) (M := M) g α v) ⊆ (chartAt H α).source :=
  (tsupport_gradInnerPiece_subset (I := I) (M := M) g α v).trans
    (chartAtlasPOU_isSubordinate I M α)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma tsupport_lapPiece_subset
    (g : SmoothRiemannianMetric I M) (α : M) (v : M → ℝ) :
    tsupport (lapPiece (I := I) (M := M) g α v) ⊆
      tsupport (etaTimesV (I := I) (M := M) α v) := by
  classical
  have h_support_subset : Function.support (lapPiece (I := I) (M := M) g α v) ⊆
      Function.support (etaTimesV (I := I) (M := M) α v) := by
    intro x hx
    by_contra hxoff
    apply hx
    have h0 : etaTimesV (I := I) (M := M) α v x = 0 := by
      simpa [Function.mem_support, not_not] using hxoff
    change lapPiece (I := I) (M := M) g α v x = 0
    rw [lapPiece_apply, h0]; ring
  exact closure_minimal (h_support_subset.trans (subset_tsupport _))
    (isClosed_tsupport _)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma tsupport_lapPiece_subset_source
    (g : SmoothRiemannianMetric I M) (α : M) (v : M → ℝ) :
    tsupport (lapPiece (I := I) (M := M) g α v) ⊆ (chartAt H α).source :=
  (tsupport_lapPiece_subset (I := I) (M := M) g α v).trans
    (tsupport_etaTimesV_subset (I := I) (M := M) α v)

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartPushedRaw_gradInnerPiece_eq_rhs
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) {y : EuclN}
    (hy : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (gradInnerPiece (I := I) (M := M) g α v.toFun) y =
      (2 : ℝ) * chartFormulaRhsSmooth (I := I) (M := M) g α
        (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
        (etaTimesVScalar (I := I) (M := M) g α v).toFun y := by
  classical
  rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α
    (gradInnerPiece (I := I) (M := M) g α v.toFun) hy]
  rw [gradInnerPiece_apply]
  rw [etaTimesVScalar_toFun]
  have h_inner_eq :
      g.inner ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
        (gradFun (I := I) g
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
        (gradFun (I := I) g
          (etaTimesV (I := I) (M := M) α v.toFun)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) =
      chartFormulaRhsSmooth (I := I) (M := M) g α
        (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
        (etaTimesV (I := I) (M := M) α v.toFun) y := by
    have :=
      GradInner.CLM.chartPushedRaw_gradInnerSmooth_pointwise
      (I := I) (M := M) g α (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
      (etaTimesVScalar (I := I) (M := M) g α v) hy
    simpa using this
  rw [h_inner_eq]

omit [NeZero (Module.finrank ℝ E)] in
lemma chartPushedRaw_lapPiece_factor
    (g : SmoothRiemannianMetric I M) (α : M) (v : M → ℝ)
    {b : M → ℝ}
    (hb_one : ∀ x ∈ tsupport ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
      b x = 1)
    {y : EuclN} (hy : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (lapPiece (I := I) (M := M) g α v) y =
      Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α
          (fun x => b x *
            (LaplacianDomain.Multiplication.laplacianOfChartPOU (I := I) (M := M) g α : M → ℝ) x) y *
        Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (etaTimesV (I := I) (M := M) α v) y := by
  classical
  set x : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hx_def
  have hLHS : Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
      (lapPiece (I := I) (M := M) g α v) y =
      lapPiece (I := I) (M := M) g α v x := by
    rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α
      (lapPiece (I := I) (M := M) g α v) hy]
  have hRHS_smooth : Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α
      (fun x => b x * (LaplacianDomain.Multiplication.laplacianOfChartPOU (I := I) (M := M) g α : M → ℝ) x) y =
      b x * (LaplacianDomain.Multiplication.laplacianOfChartPOU (I := I) (M := M) g α : M → ℝ) x := by
    have h_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
      rw [Integration.Measure.Chart.chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy; exact hy
    classical
    change (if (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target then
        b ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
          (LaplacianDomain.Multiplication.laplacianOfChartPOU (I := I) (M := M) g α : M → ℝ)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
      else 0) = b x * (LaplacianDomain.Multiplication.laplacianOfChartPOU (I := I) (M := M) g α : M → ℝ) x
    rw [ite_eq_left h_target]
  have hRHS_etav : Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
      (etaTimesV (I := I) (M := M) α v) y =
      etaTimesV (I := I) (M := M) α v x := by
    rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α
      (etaTimesV (I := I) (M := M) α v) hy]
  rw [hLHS, hRHS_smooth, hRHS_etav]
  by_cases h_lap_zero : (LaplacianDomain.Multiplication.laplacianOfChartPOU (I := I) (M := M) g α : M → ℝ) x = 0
  · rw [lapPiece_apply, h_lap_zero]; ring
  · have h_support_Δρα : Function.support
        ((LaplacianDomain.Multiplication.laplacianOfChartPOU (I := I) (M := M) g α : M → ℝ)) ⊆
        tsupport ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) := by
      intro z hz
      by_contra hz_off
      apply hz
      have h_open : IsOpen
          (tsupport ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ))ᶜ :=
        (isClosed_tsupport _).isOpen_compl
      have h_ev : ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) =ᶠ[𝓝 z]
          (fun _ : M => (0 : ℝ)) := by
        filter_upwards [h_open.mem_nhds hz_off] with w hw
        by_contra hne
        exact hw (subset_tsupport _ hne)
      rw [LaplacianDomain.Multiplication.laplacianOfChartPOU_apply, Δ_g_def]
      have h_grad_ev : ∀ᶠ w in 𝓝 z,
          (DifferentialGeometry.Geometry.Operator.gradG (I := I) g
            (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) w =
          (0 : TangentSpace I w) := by
        filter_upwards [h_open.mem_nhds hz_off] with w hw
        have h_w_ev : ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) =ᶠ[𝓝 w]
            (fun _ : M => (0 : ℝ)) := by
          filter_upwards [h_open.mem_nhds hw] with u hu
          by_contra hne
          exact hu (subset_tsupport _ hne)
        rw [DifferentialGeometry.Geometry.Operator.grad_g_apply]
        exact gradFun_eq_zero_of_eventuallyEq_zero (I := I) g h_w_ev
      exact DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.divergence_g_zero_of_eventuallyEq_zero
        (I := I) g _ h_grad_ev
    have hx_support : x ∈ Function.support
        ((LaplacianDomain.Multiplication.laplacianOfChartPOU (I := I) (M := M) g α : M → ℝ)) := h_lap_zero
    have hx_tsupp : x ∈ tsupport ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) :=
      h_support_Δρα hx_support
    have h_bx : b x = 1 := hb_one x hx_tsupp
    rw [lapPiece_apply, h_bx]
    ring

end SmoothRepPieces

section GradInnerCoeffExtension

open DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

open DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear.H1Compl
open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Chart
open DifferentialGeometry.Analysis.Elliptic.Regularity.GradInner.CLM.ChartFormula
open DifferentialGeometry.Analysis.Sobolev.Chart

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

noncomputable def gradInnerCoefficient
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) : M → ℝ :=
  fun x : M =>
    chartStrictCutoff (I := I) (M := M) α x *
      gradChartCoeff (I := I) g α
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) i x

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma gradInnerCoefI_M_apply
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) (x : M) :
    gradInnerCoefficient (I := I) (M := M) g α i x =
      chartStrictCutoff (I := I) (M := M) α x *
        gradChartCoeff (I := I) g α
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) i x := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma gradInnerCoefI_M_eq_zero_of_cutoff_zero
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) {x : M}
    (hx : chartStrictCutoff (I := I) (M := M) α x = 0) :
    gradInnerCoefficient (I := I) (M := M) g α i x = 0 := by
  unfold gradInnerCoefficient
  rw [hx]; ring

omit [NeZero (Module.finrank ℝ E)] in
lemma gradInnerCoefI_M_smooth
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (gradInnerCoefficient (I := I) (M := M) g α i) := by
  classical
  intro x₀
  by_cases hx_source : x₀ ∈ (chartAt H α).source
  · have h_chart_source_open : IsOpen ((chartAt H α).source) :=
      (chartAt H α).open_source
    have h_cut_smooth : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (chartStrictCutoff (I := I) (M := M) α) x₀ :=
      (chartStrictCutoff_contMDiff (I := I) (M := M) α).contMDiffAt
    have hbase : x₀ ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
      rw [trivializationAt_baseSet_eq_chartAt_source]; exact hx_source
    have h_base_open : IsOpen ((trivializationAt E (TangentSpace I) α).baseSet) := by
      rw [trivializationAt_baseSet_eq_chartAt_source]; exact h_chart_source_open
    have hα_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) :=
      (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯).contMDiff
    have h_coeff_on : ContMDiffOn I 𝓘(ℝ) ∞
        (gradChartCoeff (I := I) g α
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) i)
        (trivializationAt E (TangentSpace I) α).baseSet := by
      unfold gradChartCoeff
      refine contMDiffOn_finsetSum (fun j _ => ?_)
      refine ContMDiffOn.mul ?_ ?_
      · exact chartInvGramMatrix_entry_contMDiffOn (I := I) g α i j
      · have h_extChartOn_M : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I α)
            (chartAt H α).source :=
          contMDiffOn_extChartAt (I := I) (x := α)
        have h_extChartOn : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I α)
            (trivializationAt E (TangentSpace I) α).baseSet := by
          have h_eq : (trivializationAt E (TangentSpace I) α).baseSet =
              (chartAt H α).source := by
            rw [trivializationAt_baseSet_eq_chartAt_source]
          rw [h_eq]; exact h_extChartOn_M
        have h_scalar_target : ContDiffOn ℝ ∞
            (scalarOnE (I := I) α
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ))
            (extChartAt I α).target :=
          DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE_contDiffOn
            (I := I) α hα_smooth
        have h_target_open : IsOpen ((extChartAt I α).target) :=
          isOpen_extChartAt_target (I := I) α
        have h_partial_E_on : ContDiffOn ℝ ∞
            (fun y : E => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
              (scalarOnE (I := I) α
                ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y)
            (extChartAt I α).target := by
          unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
          have h_fderiv_smooth :
              ContDiffOn ℝ ∞ (fun y : E => fderiv ℝ
                (scalarOnE (I := I) α
                  ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y)
                (extChartAt I α).target := by
            have h_le : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
              rw [show ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = ((⊤ : ℕ∞) : WithTop ℕ∞) from by simp]
            exact h_scalar_target.fderiv_of_isOpen h_target_open h_le
          exact h_fderiv_smooth.clm_apply contDiffOn_const
        have h_partial_M_E : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞
            (fun y : E => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
              (scalarOnE (I := I) α
                ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y)
            (extChartAt I α).target :=
          (contMDiffOn_iff_contDiffOn).mpr h_partial_E_on
        have h_maps : Set.MapsTo (extChartAt I α)
            (trivializationAt E (TangentSpace I) α).baseSet
            (extChartAt I α).target := by
          intro x hx
          have hsrc : x ∈ (chartAt H α).source := by
            rw [trivializationAt_baseSet_eq_chartAt_source] at hx; exact hx
          have h_ext_source : x ∈ (extChartAt I α).source := by
            rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hsrc
          exact (extChartAt I α).map_source h_ext_source
        exact h_partial_M_E.comp h_extChartOn h_maps
    exact h_cut_smooth.mul ((h_coeff_on x₀ hbase).contMDiffAt
      (h_base_open.mem_nhds hbase))
  · have hx_compl : x₀ ∈ ((chartAt H α).source)ᶜ := hx_source
    have h_ev_zero : ∀ᶠ x in 𝓝 x₀,
        chartStrictCutoff (I := I) (M := M) α x = 0 := by
      have h_ev_nhdsSet :=
        chartStrictCutoff_eventually_zero_nhdsSet_compl_source (I := I) (M := M) α
      exact h_ev_nhdsSet.filter_mono (nhds_le_nhdsSet hx_compl)
    have h_ev_zero_coef : ∀ᶠ x in 𝓝 x₀,
        gradInnerCoefficient (I := I) (M := M) g α i x = 0 := by
      filter_upwards [h_ev_zero] with x hx
      exact gradInnerCoefI_M_eq_zero_of_cutoff_zero (I := I) (M := M) g α i hx
    have h_const : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun _ : M => (0 : ℝ)) x₀ :=
      contMDiffAt_const
    exact h_const.congr_of_eventuallyEq h_ev_zero_coef

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma tsupport_gradInnerCoefI_M_subset
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) :
    tsupport (gradInnerCoefficient (I := I) (M := M) g α i) ⊆ (chartAt H α).source := by
  classical
  have h_support_subset : Function.support (gradInnerCoefficient (I := I) (M := M) g α i) ⊆
      Function.support (chartStrictCutoff (I := I) (M := M) α) := by
    intro x hx
    by_contra hxoff
    apply hx
    have h0 : chartStrictCutoff (I := I) (M := M) α x = 0 := by
      simpa [Function.mem_support, not_not] using hxoff
    exact gradInnerCoefI_M_eq_zero_of_cutoff_zero (I := I) (M := M) g α i h0
  have h_tsupp_subset : tsupport (gradInnerCoefficient (I := I) (M := M) g α i) ⊆
      tsupport (chartStrictCutoff (I := I) (M := M) α) :=
    closure_minimal (h_support_subset.trans (subset_tsupport _))
      (isClosed_tsupport _)
  exact h_tsupp_subset.trans (chartStrictCutoff_tsupport_subset (I := I) (M := M) α)

noncomputable def Λgrad
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α
    (gradInnerCoefficient (I := I) (M := M) g α i)

omit [NeZero (Module.finrank ℝ E)] in
lemma Λgrad_contDiff
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) :
    ContDiff ℝ (⊤ : ℕ∞) (Λgrad (I := I) (M := M) g α i) := by
  unfold Λgrad
  exact Sobolev.Manifold.Algebra.contDiff_smoothExtension (I := I) (M := M) α
    (gradInnerCoefI_M_smooth (I := I) (M := M) g α i)
    (tsupport_gradInnerCoefI_M_subset (I := I) (M := M) g α i)

end GradInnerCoeffExtension

section BilinearBound

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

open DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear.H1Compl
open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Chart
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity
open DifferentialGeometry.Analysis.Elliptic.Regularity.GradInner.CLM.ChartFormula
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private lemma wkpNorm_chartPushedRaw_lapPiece_le_etaTimesV
    (g : SmoothRiemannianMetric I M) (α : M) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : SmoothScalar g,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 2
        (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) ≤
      ENNReal.ofReal C *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 2
          (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
            (etaTimesV (I := I) (M := M) α v.toFun))
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  obtain ⟨b, hb_smooth, _, hb_one_on_tsupp, hb_support⟩ :=
    Sobolev.Manifold.Algebra.exists_chart_cutoff (I := I) (M := M) α
  set bΔρα : M → ℝ := fun x : M =>
    b x * (LaplacianDomain.Multiplication.laplacianOfChartPOU (I := I) (M := M) g α : M → ℝ) x with hbΔρα_def
  have hbΔρα_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ bΔρα :=
    hb_smooth.mul (LaplacianDomain.Multiplication.laplacianOfChartPOU (I := I) (M := M) g α).contMDiff
  have hbΔρα_support : tsupport bΔρα ⊆ (chartAt H α).source := by
    have h_eq : bΔρα = (fun x : M => b x •
      (LaplacianDomain.Multiplication.laplacianOfChartPOU (I := I) (M := M) g α : M → ℝ) x) := by
      funext x; rfl
    rw [h_eq]
    exact (tsupport_smul_subset_left (f := b)
      (g := ((LaplacianDomain.Multiplication.laplacianOfChartPOU (I := I) (M := M) g α : C^∞⟮I, M; ℝ⟯) : M → ℝ))).trans
      hb_support
  obtain ⟨C, hC_nn, hC_bound⟩ :=
    Sobolev.Manifold.Algebra.smoothExtension_iteratedFDeriv_bound (I := I) (M := M) α
      hbΔρα_smooth hbΔρα_support 1
  set Λ : EuclN → ℝ := Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α bΔρα with hΛ_def
  have hΛ_smooth : ContDiff ℝ (⊤ : ℕ∞) Λ :=
    Sobolev.Manifold.Algebra.contDiff_smoothExtension (I := I) (M := M) α hbΔρα_smooth hbΔρα_support
  have hΛ_bound : ∀ j ≤ 1, ∀ y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
      ‖iteratedFDeriv ℝ j Λ y‖ ≤ C := fun j hj y _ => hC_bound j hj y
  obtain ⟨K, hK_pos, hK_bound⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_smul_smooth_bounded_le
      (d := Module.finrank ℝ E) 1 (p := 2) (by norm_num)
      (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α)
      hΛ_smooth hC_nn hΛ_bound
  refine ⟨K, hK_pos, ?_⟩
  intro v
  have h_factor : (fun y : EuclN => Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (lapPiece (I := I) (M := M) g α v.toFun) y) =ᵐ[
        volume.restrict (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)]
      fun y : EuclN => Λ y * Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (etaTimesV (I := I) (M := M) α v.toFun) y := by
    refine (MeasureTheory.ae_restrict_iff'
      (Integration.Measure.Chart.chartTargetEuclid_measurableSet (I := I) (M := M) α)).mpr ?_
    refine Filter.Eventually.of_forall (fun y hy => ?_)
    exact chartPushedRaw_lapPiece_factor (I := I) (M := M) g α v.toFun
      hb_one_on_tsupp hy
  have h_norm_eq :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 2
        (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) =
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 2
        (fun y : EuclN => Λ y * Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (etaTimesV (I := I) (M := M) α v.toFun) y)
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_congr_ae
      (d := Module.finrank ℝ E) (by norm_num)
      (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α) h_factor
  rw [h_norm_eq]
  have hH_W12 : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 1 2
      (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (etaTimesV (I := I) (M := M) α v.toFun))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    have h_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞
        (etaTimesV (I := I) (M := M) α v.toFun) :=
      etaTimesV_smooth (I := I) (M := M) α v.smooth
    have h_support : tsupport (etaTimesV (I := I) (M := M) α v.toFun) ⊆
        (chartAt H α).source :=
      tsupport_etaTimesV_subset (I := I) (M := M) α v.toFun
    have h_w1p : DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
        (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (etaTimesV (I := I) (M := M) α v.toFun))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
      memW1p_chartPushedRaw_of_contMDiff_tsupport
        (I := I) (M := M) (α := α) h_smooth h_support 2
    exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p).mpr h_w1p
  exact hK_bound hH_W12

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma Λgrad_apply_of_mem
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) {y : EuclN}
    (hy : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    Λgrad (I := I) (M := M) g α i y =
      gradInnerCoefficient (I := I) (M := M) g α i
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  unfold Λgrad
  have h_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
    rw [Integration.Measure.Chart.chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy; exact hy
  classical
  change (if (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target then
      gradInnerCoefficient (I := I) (M := M) g α i
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
    else 0) = _
  rw [ite_eq_left h_target]

omit [NeZero (Module.finrank ℝ E)] in
private lemma Λgrad_iteratedFDeriv_bound
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ 1, ∀ y : EuclN,
      ‖iteratedFDeriv ℝ j (Λgrad (I := I) (M := M) g α i) y‖ ≤ C := by
  unfold Λgrad
  exact Sobolev.Manifold.Algebra.smoothExtension_iteratedFDeriv_bound (I := I) (M := M) α
    (gradInnerCoefI_M_smooth (I := I) (M := M) g α i)
    (tsupport_gradInnerCoefI_M_subset (I := I) (M := M) g α i) 1

omit [NeZero (Module.finrank ℝ E)] in
lemma chartPushedRaw_gradInnerPiece_eq_sum
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) {y : EuclN}
    (hy : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (gradInnerPiece (I := I) (M := M) g α v.toFun) y =
      (2 : ℝ) * ∑ i : Fin (Module.finrank ℝ E),
        Λgrad (I := I) (M := M) g α i y *
          partialDerivOnEuclid (I := I) (M := M) α i
            (etaTimesV (I := I) (M := M) α v.toFun) y := by
  classical
  rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α
    (gradInnerPiece (I := I) (M := M) g α v.toFun) hy]
  set x : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hx_def
  rw [gradInnerPiece_apply]
  have h_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
    rw [Integration.Measure.Chart.chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy; exact hy
  have hx_source : x ∈ (chartAt H α).source := by
    have hsrc : x ∈ (extChartAt I α).source := (extChartAt I α).map_target h_target
    rwa [extChartAt_source_eq_chartAt_source (I := I)] at hsrc
  have hx_base : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source]; exact hx_source
  have hx_int : extChartAt I α x ∈ interior (extChartAt I α).target := by
    have h_φx : extChartAt I α x = (toEuclidean (E := E)).symm y := by
      rw [hx_def]; exact (extChartAt I α).right_inv h_target
    rw [h_φx]
    exact extChartAt_target_subset_interior_of_boundaryless (I := I) α h_target
  have hηv_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (etaTimesV (I := I) (M := M) α v.toFun) :=
    etaTimesV_smooth (I := I) (M := M) α v.smooth
  have hα_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) :=
    (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯).contMDiff
  have hgradFun_decomp : gradFun (I := I) g
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x =
      ∑ i : Fin (Module.finrank ℝ E),
        gradChartCoeff (I := I) g α
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) i x •
          DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x := by
    have hα_mdiff : MDifferentiableAt I 𝓘(ℝ, ℝ)
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x :=
      hα_smooth.mdifferentiableAt (by simp)
    have h := gradChartLocal_eq_gradFun (I := I) g (α := α)
      hα_mdiff hx_base hx_int
    rw [← h]; rfl
  have h_mfderiv_apply : ∀ i : Fin (Module.finrank ℝ E),
      mfderiv I 𝓘(ℝ, ℝ) (etaTimesV (I := I) (M := M) α v.toFun) x
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
        (scalarOnE (I := I) α (etaTimesV (I := I) (M := M) α v.toFun))
        (extChartAt I α x) := fun i =>
    mfderiv_chartBasisVecFiber (I := I) (α := α) hηv_smooth hx_source hx_int i
  have h_inner_eq :
      g.inner x (gradFun (I := I) g
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)
          (gradFun (I := I) g (etaTimesV (I := I) (M := M) α v.toFun) x) =
      mfderiv I 𝓘(ℝ, ℝ) (etaTimesV (I := I) (M := M) α v.toFun) x
        (gradFun (I := I) g
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) := by
    rw [g.symm x _ _]
    exact inner_gradFun (I := I) g
      (etaTimesV (I := I) (M := M) α v.toFun) x _
  rw [h_inner_eq, hgradFun_decomp]
  set L : TangentSpace I x →L[ℝ] ℝ :=
    mfderiv I 𝓘(ℝ, ℝ) (etaTimesV (I := I) (M := M) α v.toFun) x with hL_def
  have h_mfderiv_sum : L
      (∑ i : Fin (Module.finrank ℝ E),
        gradChartCoeff (I := I) g α
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) i x •
          DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) =
      ∑ i : Fin (Module.finrank ℝ E),
        gradChartCoeff (I := I) g α
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) i x *
          L (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) := by
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [map_smul, smul_eq_mul]
  have h_LHS_eq : (2 : ℝ) * L
      (∑ i : Fin (Module.finrank ℝ E),
        gradChartCoeff (I := I) g α
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) i x •
          DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) =
    (2 : ℝ) * ∑ i : Fin (Module.finrank ℝ E),
        gradChartCoeff (I := I) g α
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) i x *
          L (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) := by
    rw [h_mfderiv_sum]
  have h_mfderiv_apply_L : ∀ i : Fin (Module.finrank ℝ E),
      L (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
        (scalarOnE (I := I) α (etaTimesV (I := I) (M := M) α v.toFun))
        (extChartAt I α x) := by
    intro i
    rw [hL_def]
    exact h_mfderiv_apply i
  change (2 : ℝ) * L _ = _
  rw [h_LHS_eq]
  simp_rw [h_mfderiv_apply_L]
  have hΛ_apply : ∀ i : Fin (Module.finrank ℝ E),
      Λgrad (I := I) (M := M) g α i y =
        chartStrictCutoff (I := I) (M := M) α x *
          gradChartCoeff (I := I) g α
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) i x := by
    intro i
    rw [Λgrad_apply_of_mem (I := I) (M := M) g α i hy]
    rfl
  have h_partialDerivOnEuclid_apply : ∀ i : Fin (Module.finrank ℝ E),
      partialDerivOnEuclid (I := I) (M := M) α i
          (etaTimesV (I := I) (M := M) α v.toFun) y =
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
          (scalarOnE (I := I) α
            (etaTimesV (I := I) (M := M) α v.toFun))
          (extChartAt I α x) := by
    intro i
    have hφx_eq : extChartAt I α x = (toEuclidean (E := E)).symm y := by
      rw [hx_def]; exact (extChartAt I α).right_inv h_target
    rw [hφx_eq]; rfl
  simp_rw [hΛ_apply, h_partialDerivOnEuclid_apply]
  have h_sum_eq :
      ∑ i : Fin (Module.finrank ℝ E),
        gradChartCoeff (I := I) g α
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) i x *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
            (scalarOnE (I := I) α
              (etaTimesV (I := I) (M := M) α v.toFun))
            (extChartAt I α x) =
      ∑ i : Fin (Module.finrank ℝ E),
        (chartStrictCutoff (I := I) (M := M) α x *
          gradChartCoeff (I := I) g α
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) i x) *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
            (scalarOnE (I := I) α
              (etaTimesV (I := I) (M := M) α v.toFun))
            (extChartAt I α x) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h_grad_zero : gradChartCoeff (I := I) g α
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) i x = 0
    · rw [h_grad_zero]; ring
    · have hx_support : x ∈ tsupport ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) := by
        by_contra hx_off
        apply h_grad_zero
        have h_open : IsOpen
            (tsupport ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ))ᶜ :=
          (isClosed_tsupport _).isOpen_compl
        have h_ev : ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) =ᶠ[𝓝 x]
            (fun _ : M => (0 : ℝ)) := by
          filter_upwards [h_open.mem_nhds hx_off] with z hz
          by_contra hne
          exact hz (subset_tsupport _ hne)
        unfold gradChartCoeff
        refine Finset.sum_eq_zero (fun j _ => ?_)
        have h_scalar_ev : scalarOnE (I := I) α
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) =ᶠ[𝓝 (extChartAt I α x)]
            (fun _ : E => (0 : ℝ)) := by
          have h_target_open : IsOpen ((extChartAt I α).target) :=
            isOpen_extChartAt_target (I := I) α
          have h_open_target : (extChartAt I α).target ∈ 𝓝 (extChartAt I α x) := by
            have h_ext_source : x ∈ (extChartAt I α).source := by
              rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hx_source
            exact h_target_open.mem_nhds ((extChartAt I α).map_source h_ext_source)
          have h_symm_cont : ContinuousAt (extChartAt I α).symm (extChartAt I α x) := by
            have h_continuousOn := continuousOn_extChartAt_symm (I := I) α
            have h_target_mem : extChartAt I α x ∈ (extChartAt I α).target := by
              have h_ext_source : x ∈ (extChartAt I α).source := by
                rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hx_source
              exact (extChartAt I α).map_source h_ext_source
            exact (h_continuousOn _ h_target_mem).continuousAt h_open_target
          have h_left_inv : ∀ᶠ z in 𝓝 (extChartAt I α x),
              (extChartAt I α) ((extChartAt I α).symm z) = z := by
            filter_upwards [h_open_target] with z hz
            exact (extChartAt I α).right_inv hz
          have h_symm_x : (extChartAt I α).symm (extChartAt I α x) = x := by
            have h_ext_source : x ∈ (extChartAt I α).source := by
              rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hx_source
            exact (extChartAt I α).left_inv h_ext_source
          have h_ev_through_symm : ∀ᶠ z in 𝓝 (extChartAt I α x),
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)
                ((extChartAt I α).symm z) = 0 := by
            have h_pre : (extChartAt I α).symm ⁻¹' {x : M | ((chartAtlasPOU I M α
                : C^∞⟮I, M; ℝ⟯) : M → ℝ) x = 0} ∈ 𝓝 (extChartAt I α x) := by
              have h_set_open : {x : M | ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x = 0}
                  ∈ 𝓝 x := h_ev
              exact h_symm_cont.preimage_mem_nhds (by rwa [h_symm_x])
            filter_upwards [h_pre] with z hz using hz
          filter_upwards [h_ev_through_symm] with z hz using hz
        have h_partial_zero :
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (scalarOnE (I := I) α
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ))
              (extChartAt I α x) = 0 := by
          unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
          rw [Filter.EventuallyEq.fderiv_eq h_scalar_ev]
          simp
        rw [h_partial_zero]; ring
      have h_cut : chartStrictCutoff (I := I) (M := M) α x = 1 :=
        chartStrictCutoff_eq_one_on_tsupport_chartAtlasPOU (I := I) (M := M) α hx_support
      rw [h_cut]; ring
  rw [h_sum_eq]

section HeadlineAssembly

omit [NeZero (Module.finrank ℝ E)] in
lemma smoothFChartResidual_ae_eq_chartPushedRaw_smoothRep
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) :
    DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.smoothFChartResidual
        (I := I) (M := M) g α v =ᵐ[
        (volume : Measure EuclN).restrict
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)]
      Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (DiffChart.ResidualRegularity.fHLeibnizResidualSmoothRep (I := I) (M := M) g α v) := by
  classical
  unfold
    DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.smoothFChartResidual
  unfold DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fChartResidual
  have h_lp_ae :=
    fHLeibnizResidualLp_smoothToH1Compl_coeFn_ae
    (I := I) (M := M) g α v
  have h_fChart_ae := chartPushedRawLpFromLp_coeFn (I := I) (M := M) g α
    (DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualLp
      (I := I) (M := M) g α (smoothToH1Compl (I := I) (M := M) g v))
  have h_lp_meas : Measurable
      ((DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualLp
          (I := I) (M := M) g α (smoothToH1Compl (I := I) (M := M) g v) :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) :=
    (Lp.stronglyMeasurable _).measurable
  have h_rep_meas : Measurable (DiffChart.ResidualRegularity.fHLeibnizResidualSmoothRep (I := I) (M := M) g α v) :=
    (DiffChart.ResidualRegularity.fHLeibnizResidualSmoothRep_contMDiff (I := I) (M := M) g α v).continuous.measurable
  have h_smoothRep_eq_fHRep :
      Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualSmoothRep
        (I := I) (M := M) g α v = DiffChart.ResidualRegularity.fHLeibnizResidualSmoothRep (I := I) (M := M) g α v := by
    funext x
    rfl
  rw [h_smoothRep_eq_fHRep] at h_lp_ae
  have h_chartPushed_lp_ae :=
    DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Chart.chartPushedRaw_aeEq_of_aeEq
      (I := I) (M := M) g α h_lp_meas h_rep_meas h_lp_ae
  have h_fChart_smooth_ae :
      ((chartPushedRawLpFromLp (I := I) (M := M) g α
          (DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualLp
            (I := I) (M := M) g α (smoothToH1Compl (I := I) (M := M) g v)) :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) =ᵐ[
          (chartPulledWeightedMeasure (I := I) g α).restrict
            (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)]
        Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (DiffChart.ResidualRegularity.fHLeibnizResidualSmoothRep (I := I) (M := M) g α v) :=
    h_fChart_ae.trans h_chartPushed_lp_ae
  have h_vol_abs_weighted : (volume : Measure EuclN).restrict
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) ≪
      (chartPulledWeightedMeasure (I := I) g α).restrict
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    intro A hA
    have h_chartTarget_meas : MeasurableSet
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
      (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
    unfold chartPulledWeightedMeasure at hA
    rw [show ((volume : Measure EuclN).withDensity
        (fun y => ENNReal.ofReal (densityOnEuclid (I := I) g α y))).restrict
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) =
        ((volume : Measure EuclN).restrict
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)).withDensity
          (fun y => ENNReal.ofReal (densityOnEuclid (I := I) g α y))
      from MeasureTheory.restrict_withDensity h_chartTarget_meas _] at hA
    rw [MeasureTheory.withDensity_apply_eq_zero'
      (μ := (volume : Measure EuclN).restrict
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
      (f := fun y : EuclN => ENNReal.ofReal (densityOnEuclid (I := I) g α y))
      (ENNReal.measurable_ofReal.comp_aemeasurable
        ((ChartBilinear.densityOnEuclid_continuousOn (I := I) g α).aemeasurable h_chartTarget_meas))]
      at hA
    rw [Measure.restrict_apply' h_chartTarget_meas]
    rw [Measure.restrict_apply' h_chartTarget_meas] at hA
    refine MeasureTheory.measure_mono_null ?_ hA
    intro y ⟨hy_A, hy_chart⟩
    refine ⟨⟨?_, hy_A⟩, hy_chart⟩
    have h_pos : 0 < densityOnEuclid (I := I) g α y :=
      densityOnEuclid_pos (I := I) g α hy_chart
    exact (ENNReal.ofReal_pos.mpr h_pos).ne'
  exact h_vol_abs_weighted.ae_le h_fChart_smooth_ae

omit [NeZero (Module.finrank ℝ E)] in
private lemma memWkp_chartPushedRaw_smoothRep
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 1 2
      (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (DiffChart.ResidualRegularity.fHLeibnizResidualSmoothRep (I := I) (M := M) g α v))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  have h_w1p :=
    memW1p_chartPushedRaw_of_contMDiff_tsupport
      (I := I) (M := M) (f := DiffChart.ResidualRegularity.fHLeibnizResidualSmoothRep (I := I) (M := M) g α v) (α := α)
      (DiffChart.ResidualRegularity.fHLeibnizResidualSmoothRep_contMDiff (I := I) (M := M) g α v)
      (DiffChart.ResidualRegularity.fHLeibnizResidualSmoothRep_tsupport_subset (I := I) (M := M) g α v) 2
  exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p).mpr h_w1p

omit [NeZero (Module.finrank ℝ E)] in
lemma chartPushedRaw_smoothRep_eq
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) (y : EuclN) :
    Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (DiffChart.ResidualRegularity.fHLeibnizResidualSmoothRep (I := I) (M := M) g α v) y =
      -Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (gradInnerPiece (I := I) (M := M) g α v.toFun) y -
        Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun) y := by
  classical
  by_cases hy : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α
  · rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy,
        Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy,
        Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy]
    rw [smoothRep_eq_pieces (I := I) (M := M) g α v]
  · rw [Integration.Measure.Chart.chartPushedRaw_apply_of_notMem (I := I) (M := M) α _ hy,
        Integration.Measure.Chart.chartPushedRaw_apply_of_notMem (I := I) (M := M) α _ hy,
        Integration.Measure.Chart.chartPushedRaw_apply_of_notMem (I := I) (M := M) α _ hy]
    ring

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma memWkp_chartPushedRaw_etaTimesV
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 2 2
      (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (etaTimesV (I := I) (M := M) α v.toFun))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  have hηv_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (etaTimesV (I := I) (M := M) α v.toFun) :=
    etaTimesV_smooth (I := I) (M := M) α v.smooth
  have hηv_support : tsupport (etaTimesV (I := I) (M := M) α v.toFun) ⊆
      (chartAt H α).source :=
    tsupport_etaTimesV_subset (I := I) (M := M) α v.toFun
  have hCP_smooth : ContDiff ℝ ∞
      (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (etaTimesV (I := I) (M := M) α v.toFun)) :=
    chartPushedRaw_contDiff (I := I) (M := M) hηv_smooth hηv_support
  have hCP_compact : HasCompactSupport
      (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (etaTimesV (I := I) (M := M) α v.toFun)) :=
    hasCompactSupport_chartPushedRaw_of_tsupport_subset_source (I := I) (M := M) hηv_support
  have hCP_tsupp : tsupport (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (etaTimesV (I := I) (M := M) α v.toFun)) ⊆
      Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α :=
    tsupport_chartPushedRaw_subset_chartTargetEuclid (I := I) (M := M) hηv_support
  exact DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_of_smooth_compactSupport
    (d := Module.finrank ℝ E)
    (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α)
    (by exact hCP_smooth) hCP_compact hCP_tsupp (by norm_num : (1 : ℝ≥0∞) ≤ 2) 2

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma memWkp_partialDerivOnEuclid_etaTimesV
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g)
    (i : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 1 2
      (partialDerivOnEuclid (I := I) (M := M) α i
        (etaTimesV (I := I) (M := M) α v.toFun))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  have hηv_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (etaTimesV (I := I) (M := M) α v.toFun) :=
    etaTimesV_smooth (I := I) (M := M) α v.smooth
  have hηv_support : tsupport (etaTimesV (I := I) (M := M) α v.toFun) ⊆
      (chartAt H α).source :=
    tsupport_etaTimesV_subset (I := I) (M := M) α v.toFun
  have h_chartPushed_W22 := memWkp_chartPushedRaw_etaTimesV (I := I) (M := M) g α v
  have h_chosen_mem :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 1 2
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) 2 i
          (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
            (etaTimesV (I := I) (M := M) α v.toFun))
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.chosenWeakPartial_mem
      h_chartPushed_W22 i
  have h_ae := partialDerivOnEuclid_ae_eq_chosenWeakPartial
    (I := I) (M := M) (α := α) (i := i) hηv_smooth hηv_support
    (p := (2 : ℝ≥0∞)) (by norm_num)
  exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_congr_ae
    (d := Module.finrank ℝ E) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α) h_ae).mpr h_chosen_mem

lemma wkpNorm_chartPushedRaw_etaTimesV_le
    (g : SmoothRiemannianMetric I M) (α : M) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : SmoothScalar g,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 2 2
        (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (etaTimesV (I := I) (M := M) α v.toFun))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) ≤
      ENNReal.ofReal C * wkpNormChart (I := I) (M := M) 2 2
        (fun x : M => v.toFun x) := by
  classical
  obtain ⟨C, hC_pos, hC_bound⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Chart.wkpNorm_chartPushedRaw_strictCutoff_mul_le
      (I := I) (M := M) g α 2 (p := 2) (by norm_num) (by norm_num)
  refine ⟨C, hC_pos, ?_⟩
  intro v
  have h_v_MemWkpChart : MemWkpChart (I := I) (M := M) 2 2 v.toFun :=
    Sobolev.Manifold.Morrey.memWkpChart_of_contMDiff_k (I := I) (M := M) (by norm_num) 2 v.smooth
  have h_funext : etaTimesV (I := I) (M := M) α v.toFun =
      fun x : M => chartStrictCutoff (I := I) (M := M) α x * v.toFun x := by
    funext x; rfl
  rw [h_funext]
  exact hC_bound h_v_MemWkpChart

private lemma wkpNorm_partialDerivOnEuclid_etaTimesV_le
    (g : SmoothRiemannianMetric I M) (α : M) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : SmoothScalar g,
      ∀ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 2
          (partialDerivOnEuclid (I := I) (M := M) α i
            (etaTimesV (I := I) (M := M) α v.toFun))
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) ≤
        ENNReal.ofReal C * wkpNormChart (I := I) (M := M) 2 2
          (fun x : M => v.toFun x) := by
  classical
  have h_per_i_partial : ∀ i : Fin (Module.finrank ℝ E), ∃ C_p : ℝ, 0 < C_p ∧
      ∀ {u : M → ℝ}, ContMDiff I 𝓘(ℝ, ℝ) ∞ u → tsupport u ⊆ (chartAt H α).source →
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 2
          (partialDerivOnEuclid (I := I) (M := M) α i u)
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) ≤
        ENNReal.ofReal C_p *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) 2 2
            (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α u)
            (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := fun i =>
    wkpNorm_partialDerivOnEuclid_le_wkpNorm_chartPushedRaw_succ
      (I := I) (M := M) α i 1 (p := 2) (by norm_num)
  let Cp : Fin (Module.finrank ℝ E) → ℝ := fun i => (h_per_i_partial i).choose
  have hCp_pos : ∀ i, 0 < Cp i := fun i => (h_per_i_partial i).choose_spec.1
  have hCp_bound : ∀ i : Fin (Module.finrank ℝ E),
      ∀ {u : M → ℝ}, ContMDiff I 𝓘(ℝ, ℝ) ∞ u → tsupport u ⊆ (chartAt H α).source →
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 2
          (partialDerivOnEuclid (I := I) (M := M) α i u)
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) ≤
        ENNReal.ofReal (Cp i) *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) 2 2
            (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α u)
            (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := fun i =>
    (h_per_i_partial i).choose_spec.2
  obtain ⟨C_strict, hC_strict_pos, hC_strict_bound⟩ :=
    wkpNorm_chartPushedRaw_etaTimesV_le (I := I) (M := M) g α
  by_cases h_fin_zero : Module.finrank ℝ E = 0
  · exact absurd h_fin_zero (NeZero.ne _)
  have h_fin_pos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero h_fin_zero
  have h_nonempty : Nonempty (Fin (Module.finrank ℝ E)) := ⟨⟨0, h_fin_pos⟩⟩
  set Cmax : ℝ := Finset.univ.sup' (Finset.univ_nonempty (α := Fin _)) Cp
  have hCmax_ge : ∀ i, Cp i ≤ Cmax := fun i => Finset.le_sup' Cp (Finset.mem_univ i)
  have hCmax_pos : 0 < Cmax :=
    lt_of_lt_of_le (hCp_pos h_nonempty.some) (hCmax_ge h_nonempty.some)
  set C_total : ℝ := Cmax * C_strict with hC_total_def
  have hC_total_pos : 0 < C_total := mul_pos hCmax_pos hC_strict_pos
  refine ⟨C_total, hC_total_pos, ?_⟩
  intro v i
  have hηv_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (etaTimesV (I := I) (M := M) α v.toFun) :=
    etaTimesV_smooth (I := I) (M := M) α v.smooth
  have hηv_support : tsupport (etaTimesV (I := I) (M := M) α v.toFun) ⊆
      (chartAt H α).source :=
    tsupport_etaTimesV_subset (I := I) (M := M) α v.toFun
  have h_partial_bound := hCp_bound i hηv_smooth hηv_support
  have h_strict_bound := hC_strict_bound v
  calc DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 2
        (partialDerivOnEuclid (I := I) (M := M) α i
          (etaTimesV (I := I) (M := M) α v.toFun))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
      ≤ ENNReal.ofReal (Cp i) *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) 2 2
            (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
              (etaTimesV (I := I) (M := M) α v.toFun))
            (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := h_partial_bound
    _ ≤ ENNReal.ofReal (Cp i) *
            (ENNReal.ofReal C_strict * wkpNormChart (I := I) (M := M) 2 2 v.toFun) := by
            exact mul_le_mul_of_nonneg_left h_strict_bound (zero_le)
    _ = ENNReal.ofReal (Cp i * C_strict) *
            wkpNormChart (I := I) (M := M) 2 2 v.toFun := by
            rw [← mul_assoc, ENNReal.ofReal_mul (hCp_pos i).le]
    _ ≤ ENNReal.ofReal C_total *
            wkpNormChart (I := I) (M := M) 2 2 v.toFun := by
            refine mul_le_mul_of_nonneg_right ?_ (zero_le)
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hC_total_def]
            exact mul_le_mul_of_nonneg_right (hCmax_ge i) hC_strict_pos.le

private lemma wkpNorm_chartPushedRaw_gradInnerPiece_le
    (g : SmoothRiemannianMetric I M) (α : M) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : SmoothScalar g,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 2
        (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (gradInnerPiece (I := I) (M := M) g α v.toFun))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) ≤
      ENNReal.ofReal C * wkpNormChart (I := I) (M := M) 2 2
        (fun x : M => v.toFun x) := by
  classical
  have h_per_i : ∀ i : Fin (Module.finrank ℝ E), ∃ C_i : ℝ, 0 ≤ C_i ∧
      ∀ l ≤ 1, ∀ x : EuclN,
        ‖iteratedFDeriv ℝ l (Λgrad (I := I) (M := M) g α i) x‖ ≤ C_i := by
    intro i
    exact Sobolev.Manifold.Algebra.smoothExtension_iteratedFDeriv_bound
      (I := I) (M := M) α
      (gradInnerCoefI_M_smooth (I := I) (M := M) g α i)
      (tsupport_gradInnerCoefI_M_subset (I := I) (M := M) g α i) 1
  choose CΛ hCΛ_nn hCΛ_bound using h_per_i
  obtain ⟨C, hC_pos, hC⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_smoothCoefficient_differentialOperator_le
      (d := Module.finrank ℝ E) (p := 2) (by norm_num)
      (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α) 1 1
      (L := fun u x => ∑ i : Fin (Module.finrank ℝ E),
        Λgrad (I := I) (M := M) g α i x *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial
            (d := Module.finrank ℝ E) 2 1 (fun _ : Fin 1 => i) u
            (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) x)
      (fun _ : Fin (Module.finrank ℝ E) => 1) (fun _ => by omega)
      (fun i : Fin (Module.finrank ℝ E) => Λgrad (I := I) (M := M) g α i)
      (fun i => Λgrad_contDiff (I := I) (M := M) g α i)
      (A := CΛ) (fun i => hCΛ_nn i) (fun i l hl x _ => hCΛ_bound i l hl x)
      (fun i : Fin (Module.finrank ℝ E) => fun _ : Fin 1 => i)
      (fun _ _ _ => rfl)
  obtain ⟨C_strict, hC_strict_pos, hC_strict_bound⟩ :=
    wkpNorm_chartPushedRaw_etaTimesV_le (I := I) (M := M) g α
  refine ⟨(2 * C + 1) * C_strict, by positivity, ?_⟩
  intro v
  set U : EuclN → ℝ := Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
    (etaTimesV (I := I) (M := M) α v.toFun) with hU_def
  have hU_mem : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 2 2 U
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    memWkp_chartPushedRaw_etaTimesV (I := I) (M := M) g α v
  obtain ⟨hS_mem, hS_bound⟩ := hC U hU_mem
  have hpartial_ae : ∀ i : Fin (Module.finrank ℝ E),
      partialDerivOnEuclid (I := I) (M := M) α i
        (etaTimesV (I := I) (M := M) α v.toFun) =ᵐ[
          volume.restrict (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)]
        DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) 2 i U
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    intro i
    exact partialDerivOnEuclid_ae_eq_chosenWeakPartial (I := I) (M := M) i
      (etaTimesV_smooth (I := I) (M := M) α v.smooth)
      (tsupport_etaTimesV_subset (I := I) (M := M) α v.toFun) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hsum_ae : (fun y : EuclN =>
        ∑ i : Fin (Module.finrank ℝ E),
          Λgrad (I := I) (M := M) g α i y *
            partialDerivOnEuclid (I := I) (M := M) α i
              (etaTimesV (I := I) (M := M) α v.toFun) y) =ᵐ[
        volume.restrict (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)]
      (fun y : EuclN =>
        ∑ i : Fin (Module.finrank ℝ E),
          Λgrad (I := I) (M := M) g α i y *
            DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
              (d := Module.finrank ℝ E) 2 i U
              (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) y) := by
    filter_upwards [Filter.eventually_all.2 hpartial_ae] with y hy
    exact Finset.sum_congr rfl (fun i _ => by rw [hy i])
  have h_eq : Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (gradInnerPiece (I := I) (M := M) g α v.toFun) =ᵐ[
        volume.restrict (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)]
      (fun y : EuclN => (2 : ℝ) *
        ∑ i : Fin (Module.finrank ℝ E),
          Λgrad (I := I) (M := M) g α i y *
            DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
              (d := Module.finrank ℝ E) 2 i U
              (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) y) := by
    have hpoint : Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (gradInnerPiece (I := I) (M := M) g α v.toFun) =ᵐ[
          volume.restrict (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)]
        (fun y : EuclN => (2 : ℝ) *
          ∑ i : Fin (Module.finrank ℝ E),
            Λgrad (I := I) (M := M) g α i y *
              partialDerivOnEuclid (I := I) (M := M) α i
                (etaTimesV (I := I) (M := M) α v.toFun) y) := by
      refine (MeasureTheory.ae_restrict_iff'
        (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet).mpr ?_
      exact Filter.Eventually.of_forall (fun y hy =>
        chartPushedRaw_gradInnerPiece_eq_sum (I := I) (M := M) g α v hy)
    filter_upwards [hpoint, hsum_ae] with y h1 h2
    rw [h1, h2]
  have h_norm : DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
      (d := Module.finrank ℝ E) 1 2
      (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (gradInnerPiece (I := I) (M := M) g α v.toFun))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) ≤
      ENNReal.ofReal (2 * C + 1) *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 2 2 U
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_congr_ae
      (d := Module.finrank ℝ E) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α) h_eq]
    change DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
      (d := Module.finrank ℝ E) 1 2
      (fun x : EuclN => (2 : ℝ) *
        ∑ i : Fin (Module.finrank ℝ E),
          Λgrad (I := I) (M := M) g α i x *
            DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial
              (d := Module.finrank ℝ E) 2 1 (fun _ : Fin 1 => i) U
              (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) x)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) ≤
      ENNReal.ofReal (2 * C + 1) *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 2 2 U
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
    have hmul := DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_const_smul
      (d := Module.finrank ℝ E) (k := 1) (p := 2) (by norm_num)
      (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α) hS_mem 2
    rw [hmul]
    have hnorm_two : ‖(2 : ℝ)‖ₑ = ENNReal.ofReal 2 :=
      Real.eNorm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    rw [hnorm_two]
    calc
      ENNReal.ofReal 2 *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) 1 2
            (fun x => ∑ i : Fin (Module.finrank ℝ E),
              Λgrad (I := I) (M := M) g α i x *
                DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial
                  (d := Module.finrank ℝ E) 2 1 (fun _ : Fin 1 => i) U
                  (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) x)
            (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal 2 *
              (ENNReal.ofReal C *
                DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
                  (d := Module.finrank ℝ E) 2 2 U
                  (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) :=
            mul_le_mul_of_nonneg_left hS_bound bot_le
      _ = ENNReal.ofReal (2 * C) *
            DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
              (d := Module.finrank ℝ E) 2 2 U
              (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ ENNReal.ofReal (2 * C + 1) *
            DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
              (d := Module.finrank ℝ E) 2 2 U
              (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
            refine mul_le_mul_of_nonneg_right ?_ bot_le
            exact ENNReal.ofReal_le_ofReal (by linarith)
  calc
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 2
        (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (gradInnerPiece (I := I) (M := M) g α v.toFun))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
      ≤ ENNReal.ofReal (2 * C + 1) *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) 2 2 U
            (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := h_norm
    _ ≤ ENNReal.ofReal (2 * C + 1) *
          (ENNReal.ofReal C_strict * wkpNormChart (I := I) (M := M) 2 2 v.toFun) :=
        mul_le_mul_of_nonneg_left (hC_strict_bound v) bot_le
    _ = ENNReal.ofReal ((2 * C + 1) * C_strict) *
          wkpNormChart (I := I) (M := M) 2 2 v.toFun := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

private lemma wkpNorm_chartPushedRaw_lapPiece_le
    (g : SmoothRiemannianMetric I M) (α : M) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : SmoothScalar g,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 2
        (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) ≤
      ENNReal.ofReal C * wkpNormChart (I := I) (M := M) 2 2
        (fun x : M => v.toFun x) := by
  classical
  obtain ⟨b, hb_smooth, _, hb_one_on_tsupp, hb_support⟩ :=
    Sobolev.Manifold.Algebra.exists_chart_cutoff (I := I) (M := M) α
  set bΔρα : M → ℝ := fun x : M =>
    b x * (LaplacianDomain.Multiplication.laplacianOfChartPOU (I := I) (M := M) g α : M → ℝ) x with hbΔρα_def
  have hbΔρα_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ bΔρα :=
    hb_smooth.mul (LaplacianDomain.Multiplication.laplacianOfChartPOU (I := I) (M := M) g α).contMDiff
  have hbΔρα_support : tsupport bΔρα ⊆ (chartAt H α).source := by
    have h_eq : bΔρα = (fun x : M => b x •
      (LaplacianDomain.Multiplication.laplacianOfChartPOU (I := I) (M := M) g α : M → ℝ) x) := by
      funext x; rfl
    rw [h_eq]
    exact (tsupport_smul_subset_left (f := b)
      (g := ((LaplacianDomain.Multiplication.laplacianOfChartPOU (I := I) (M := M) g α : C^∞⟮I, M; ℝ⟯) : M → ℝ))).trans
      hb_support
  obtain ⟨CΛ, hCΛ_nn, hCΛ_bound⟩ :=
    Sobolev.Manifold.Algebra.smoothExtension_iteratedFDeriv_bound
      (I := I) (M := M) α hbΔρα_smooth hbΔρα_support 1
  set Λ : EuclN → ℝ := Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α bΔρα with hΛ_def
  have hΛ_smooth : ContDiff ℝ (⊤ : ℕ∞) Λ :=
    Sobolev.Manifold.Algebra.contDiff_smoothExtension (I := I) (M := M) α hbΔρα_smooth hbΔρα_support
  obtain ⟨C, hC_pos, hC⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_smoothCoefficient_differentialOperator_le
      (d := Module.finrank ℝ E) (p := 2) (by norm_num)
      (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α) 1 1
      (L := fun u x => ∑ _ : Unit,
        Λ x * DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial
          (d := Module.finrank ℝ E) 2 0 (fun i : Fin 0 => i.elim0) u
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) x)
      (fun _ : Unit => 0) (fun _ => Nat.zero_le 1)
      (fun _ : Unit => Λ) (fun _ => hΛ_smooth)
      (A := fun _ => CΛ) (fun _ => hCΛ_nn)
      (fun _ l hl x _ => hCΛ_bound l hl x)
      (fun _ : Unit => fun i : Fin 0 => i.elim0)
      (fun _ _ _ => rfl)
  obtain ⟨C_strict, hC_strict_pos, hC_strict_bound⟩ :=
    wkpNorm_chartPushedRaw_etaTimesV_le (I := I) (M := M) g α
  refine ⟨C * C_strict, mul_pos hC_pos hC_strict_pos, ?_⟩
  intro v
  set U : EuclN → ℝ := Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
    (etaTimesV (I := I) (M := M) α v.toFun) with hU_def
  have hU_mem : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 2 2 U
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    memWkp_chartPushedRaw_etaTimesV (I := I) (M := M) g α v
  obtain ⟨hS_mem, hS_bound⟩ := hC U hU_mem
  have h_factor : Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (lapPiece (I := I) (M := M) g α v.toFun) =ᵐ[
        volume.restrict (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)]
      (fun y : EuclN => Λ y * U y) := by
    refine (MeasureTheory.ae_restrict_iff'
      (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet).mpr ?_
    exact Filter.Eventually.of_forall (fun y hy =>
      chartPushedRaw_lapPiece_factor (I := I) (M := M) g α v.toFun
        hb_one_on_tsupp hy)
  have h_norm : DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
      (d := Module.finrank ℝ E) 1 2
      (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (lapPiece (I := I) (M := M) g α v.toFun))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) ≤
      ENNReal.ofReal C *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 2 2 U
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_congr_ae
      (d := Module.finrank ℝ E) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α) h_factor]
    simpa using hS_bound
  calc
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 2
        (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
      ≤ ENNReal.ofReal C *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) 2 2 U
            (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := h_norm
    _ ≤ ENNReal.ofReal C *
          (ENNReal.ofReal C_strict * wkpNormChart (I := I) (M := M) 2 2 v.toFun) :=
        mul_le_mul_of_nonneg_left (hC_strict_bound v) bot_le
    _ = ENNReal.ofReal (C * C_strict) *
          wkpNormChart (I := I) (M := M) 2 2 v.toFun := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC_pos.le]

theorem wkpNorm_smoothFChartResidual_le_wkpNormChart
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (α : M) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : SmoothScalar g,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 2
        (smoothFChartResidual
          (I := I) (M := M) g α v)
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
      ≤ ENNReal.ofReal C * wkpNormChart (I := I) (M := M) 2 2 v.toFun := by
  classical
  obtain ⟨C_grad, hC_grad_pos, hC_grad_bound⟩ :=
    wkpNorm_chartPushedRaw_gradInnerPiece_le (I := I) (M := M) g α
  obtain ⟨C_lap, hC_lap_pos, hC_lap_bound⟩ :=
    wkpNorm_chartPushedRaw_lapPiece_le (I := I) (M := M) g α
  refine ⟨C_grad + C_lap, by linarith, ?_⟩
  intro v
  have h_ae := smoothFChartResidual_ae_eq_chartPushedRaw_smoothRep
    (I := I) (M := M) g α v
  rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_congr_ae
        (d := Module.finrank ℝ E) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α) h_ae]
  have h_ptwise : Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (DiffChart.ResidualRegularity.fHLeibnizResidualSmoothRep (I := I) (M := M) g α v) =
      fun y => -Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (gradInnerPiece (I := I) (M := M) g α v.toFun) y -
        Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun) y := by
    funext y
    exact chartPushedRaw_smoothRep_eq (I := I) (M := M) g α v y
  rw [h_ptwise]
  have hP_grad : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 1 2
      (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (gradInnerPiece (I := I) (M := M) g α v.toFun))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    have h_w1p :=
      memW1p_chartPushedRaw_of_contMDiff_tsupport
        (I := I) (M := M)
        (f := gradInnerPiece (I := I) (M := M) g α v.toFun) (α := α)
        (gradInnerPiece_smooth (I := I) (M := M) g α v)
        (tsupport_gradInnerPiece_subset_source (I := I) (M := M) g α v.toFun) 2
    exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p).mpr h_w1p
  have hP_lap : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 1 2
      (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (lapPiece (I := I) (M := M) g α v.toFun))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    have h_w1p :=
      memW1p_chartPushedRaw_of_contMDiff_tsupport
        (I := I) (M := M)
        (f := lapPiece (I := I) (M := M) g α v.toFun) (α := α)
        (lapPiece_smooth (I := I) (M := M) g α v)
        (tsupport_lapPiece_subset_source (I := I) (M := M) g α v.toFun) 2
    exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p).mpr h_w1p
  have h_rewrite : (fun y : EuclN => -Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (gradInnerPiece (I := I) (M := M) g α v.toFun) y -
        Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun) y) =
      (fun y => (-1 : ℝ) * Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (gradInnerPiece (I := I) (M := M) g α v.toFun) y +
        ((-1 : ℝ) * Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun) y)) := by
    funext y; ring
  rw [h_rewrite]
  have hP_negA : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 1 2
      (fun y => (-1 : ℝ) * Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (gradInnerPiece (I := I) (M := M) g α v.toFun) y)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.const_smul
      (d := Module.finrank ℝ E) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α) hP_grad (-1 : ℝ)
  have hP_negB : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 1 2
      (fun y => (-1 : ℝ) * Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (lapPiece (I := I) (M := M) g α v.toFun) y)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.const_smul
      (d := Module.finrank ℝ E) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α) hP_lap (-1 : ℝ)
  have h_triangle :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_add_le
      (d := Module.finrank ℝ E) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α) hP_negA hP_negB
  refine le_trans h_triangle ?_
  have h_neg_norm_grad :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 2
        (fun y => (-1 : ℝ) * Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (gradInnerPiece (I := I) (M := M) g α v.toFun) y)
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) =
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 2
        (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (gradInnerPiece (I := I) (M := M) g α v.toFun))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_const_smul
        (d := Module.finrank ℝ E) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α) hP_grad (-1 : ℝ)]
    have : ‖(-1 : ℝ)‖ₑ = 1 := by
      rw [Real.eNorm_eq_ofReal_abs]
      simp
    rw [this, one_mul]
  have h_neg_norm_lap :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 2
        (fun y => (-1 : ℝ) * Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun) y)
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) =
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 2
        (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_const_smul
        (d := Module.finrank ℝ E) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α) hP_lap (-1 : ℝ)]
    have : ‖(-1 : ℝ)‖ₑ = 1 := by
      rw [Real.eNorm_eq_ofReal_abs]
      simp
    rw [this, one_mul]
  rw [h_neg_norm_grad, h_neg_norm_lap]
  calc DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 2
        (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (gradInnerPiece (I := I) (M := M) g α v.toFun))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) +
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 2
        (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
      ≤ ENNReal.ofReal C_grad * wkpNormChart (I := I) (M := M) 2 2 v.toFun +
        ENNReal.ofReal C_lap * wkpNormChart (I := I) (M := M) 2 2 v.toFun := by
            exact add_le_add (hC_grad_bound v) (hC_lap_bound v)
    _ = (ENNReal.ofReal C_grad + ENNReal.ofReal C_lap) *
        wkpNormChart (I := I) (M := M) 2 2 v.toFun := by
            rw [add_mul]
    _ = ENNReal.ofReal (C_grad + C_lap) *
        wkpNormChart (I := I) (M := M) 2 2 v.toFun := by
            rw [ENNReal.ofReal_add hC_grad_pos.le hC_lap_pos.le]

end HeadlineAssembly

end BilinearBound




end DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothFChartResidual

end

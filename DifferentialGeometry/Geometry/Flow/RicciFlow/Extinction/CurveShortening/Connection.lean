module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.Connection
import all DifferentialGeometry.Geometry.Flow.CurveShortening.Connection
public import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Commute
public import DifferentialGeometry.Geometry.Connection.Coordinates.ChristoffelCurvature
public import DifferentialGeometry.Geometry.Connection.Coordinates.ChristoffelVariation
public import DifferentialGeometry.Geometry.Curvature.Coordinates.ChartRiemannTensor
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
public import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Diagonal
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Christoffel.CorrectionAtBasepoint
public import DifferentialGeometry.Geometry.Curvature.Coordinates.ChristoffelContraction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Connection.DifferenceTimeDerivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Basic
public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.MetricFamilySmoothOn

open DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap

@[expose] public section

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]


variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace CurveMap

end CurveMap

variable [SigmaCompactSpace M] [T2Space M]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem hasDerivWithinAt_of_metric_pairings
    (g : SmoothRiemannianMetric I M) (p : M) (V : ℝ → TangentSpace I p)
    (Z : TangentSpace I p) {J : Set ℝ} {t : ℝ}
    (h : ∀ w : TangentSpace I p,
      HasDerivWithinAt (fun r => g.inner p (V r) w) (g.inner p Z w) J t) :
    HasDerivWithinAt V Z J t := by
  classical
  let : FiniteDimensional ℝ (TangentSpace I p) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  let b := Module.finBasis ℝ (TangentSpace I p)
  have hrec (w : TangentSpace I p) :
      (∑ i, g.inner p w (DifferentialGeometry.Geometry.Metric.metricSharp g p (b.coord i)) • b i) = w := by
    simp only [DifferentialGeometry.Geometry.Metric.inner_metricSharp_right]
    exact b.sum_repr w
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ)
    (fun i _ => (h (DifferentialGeometry.Geometry.Metric.metricSharp g p (b.coord i))).smul_const (b i))
  simpa only [hrec] using hsum

variable [hBoundary : I.Boundaryless]
include hBoundary

omit [SigmaCompactSpace M] in
private theorem hasDerivWithinAt_spatialConnection {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}
    (B : RicciBackground (I := I) (M := M) D a b) (t : ℝ) (ht : t ∈ Icc a b)
    (p : M) (A V : TangentSpace I p) :
    HasDerivWithinAt
      (fun r => B.family.connection r (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) p ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt Real p V)) p A)
      (connectionVariationSpeed (show DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M) from B.family)
        t p V A) (Icc a b) t := by
  let S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M) := B.family
  let delta : ℝ → TangentSpace I p := fun r =>
    CovariantDerivative.difference (leviCivitaConnection (S.metric r))
      (leviCivitaConnection (S.metric 0)) p V A
  let Z := connectionVariationSpeed S t p V A
  have hvec : HasDerivWithinAt delta Z (Icc a b) t :=
    hasDerivWithinAt_of_metric_pairings (S.metric 0) p delta Z
      (fun w => hasDerivWithinAt_connectionDifference_pairing S B.equation
        (B.regular.trans D.regular_subset) (B.regular ht) p V A w)
  let fixed := B.family.connection 0 (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) p ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt Real p V)) p A
  have hdelta (r : ℝ) : delta r =
      B.family.connection r (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) p ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt Real p V)) p A - fixed := by
    have h := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_apply
      (S.metric r) (S.metric 0)
      (DifferentialGeometry.Geometry.Connection.mdifferentiableAt_tangentConstInChart_self (I := I) p V) A
    simpa only [DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference,
      TensorNabla.tangentConstInChart_self_continuousLinearMapAt, delta, fixed, S, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection] using h
  have hsum := hvec.add_const fixed
  have hf : (fun r => delta r + fixed) =
      (fun r => B.family.connection r (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) p ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt Real p V)) p A) := by
    funext r
    rw [hdelta, sub_add_cancel]
  rw [hf] at hsum
  exact hsum

omit [SigmaCompactSpace M] in
private theorem connectionVariation_eq_nativeSpeed {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}
    (B : RicciBackground (I := I) (M := M) D a b) (t : ℝ) (ht : t ∈ Icc a b)
    (p : M) (A V : TangentSpace I p) :
    DifferentialGeometry.Geometry.Flow.CurveShortening.connectionVariation B.family (Icc a b) t p A V =
      connectionVariationSpeed (show DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M) from B.family)
        t p V A :=
  (hasDerivWithinAt_spatialConnection B t ht p A V).derivWithin
    ((uniqueDiffOn_Icc B.lt) t ht)

omit [SigmaCompactSpace M] hBoundary in
private theorem nablaRicci_eq_metricNablaRic
    (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : ℝ) (p : M)
    (A V Z : TangentSpace I p) :
    DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci G t p A V Z = metricNablaRic (G.metric t) p (vec3 A V Z) := by
  change metricNablaRic (G.metric t) p (Fin.cons A (vec2 V Z)) = _
  congr 1
  funext i
  fin_cases i <;> rfl

omit [SigmaCompactSpace M] hBoundary in
private theorem nablaRicci_last_two_symm
    (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : ℝ) (p : M)
    (A V Z : TangentSpace I p) : DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci G t p A V Z = DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci G t p A Z V := by
  simpa only [nablaRicci_eq_metricNablaRic] using
    metricNablaRic_last_two_symm (G.metric t) p A V Z

omit [SigmaCompactSpace M] in
theorem rfs_csf_connection
    {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}
    (B : RicciBackground (I := I) (M := M) D a b) (t : ℝ) (ht : t ∈ Icc a b)
    (p : M) (A V Z : TangentSpace I p) :
    (B.family.metric t).inner p (DifferentialGeometry.Geometry.Flow.CurveShortening.connectionVariation B.family (Icc a b) t p A V) Z =
      -DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci B.family t p A V Z - DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci B.family t p V A Z +
        DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci B.family t p Z A V := by
  rw [connectionVariation_eq_nativeSpeed B t ht p A V]
  have hpair :
      (B.family.metric t).inner p
        (connectionVariationSpeed (show DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M) from B.family)
          t p V A) Z =
      -DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci B.family t p V A Z - DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci B.family t p A V Z +
        DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci B.family t p Z V A := by
    simp only [nablaRicci_eq_metricNablaRic]
    exact DifferentialGeometry.Geometry.Metric.inner_metricSharp (B.family.metric t) p
      (koszulRicciCovector
        (DifferentialGeometry.RicciFlow.nablaRicci
          (show DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M) from B.family) t p) V A) Z
  rw [hpair, nablaRicci_last_two_symm B.family t p Z V A]
  ring

omit [SigmaCompactSpace M] in
theorem connectionVariation_tensor {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}
    (B : RicciBackground (I := I) (M := M) D a b) (t : ℝ) (ht : t ∈ Icc a b)
    (p : M) :
    (∀ A V, DifferentialGeometry.Geometry.Flow.CurveShortening.connectionVariation B.family (Icc a b) t p A V =
      DifferentialGeometry.Geometry.Flow.CurveShortening.connectionVariation B.family (Icc a b) t p V A) ∧
    (∀ A A' V, DifferentialGeometry.Geometry.Flow.CurveShortening.connectionVariation B.family (Icc a b) t p (A + A') V =
      DifferentialGeometry.Geometry.Flow.CurveShortening.connectionVariation B.family (Icc a b) t p A V +
      DifferentialGeometry.Geometry.Flow.CurveShortening.connectionVariation B.family (Icc a b) t p A' V) ∧
    (∀ (r : ℝ) A V, DifferentialGeometry.Geometry.Flow.CurveShortening.connectionVariation B.family (Icc a b) t p (r • A) V =
      r • DifferentialGeometry.Geometry.Flow.CurveShortening.connectionVariation B.family (Icc a b) t p A V) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A V
    apply DifferentialGeometry.Geometry.Metric.metricFlatLinear_injective (B.family.metric t) p
    ext Z
    change (B.family.metric t).inner p (DifferentialGeometry.Geometry.Flow.CurveShortening.connectionVariation B.family (Icc a b) t p A V) Z =
      (B.family.metric t).inner p (DifferentialGeometry.Geometry.Flow.CurveShortening.connectionVariation B.family (Icc a b) t p V A) Z
    rw [rfs_csf_connection B t ht p A V Z, rfs_csf_connection B t ht p V A Z,
      nablaRicci_last_two_symm B.family t p Z V A]
    ring
  · intro A A' V
    unfold DifferentialGeometry.Geometry.Flow.CurveShortening.connectionVariation
    simp only [map_add]
    exact derivWithin_fun_add
      (hasDerivWithinAt_spatialConnection B t ht p A V).differentiableWithinAt
      (hasDerivWithinAt_spatialConnection B t ht p A' V).differentiableWithinAt
  · intro r A V
    unfold DifferentialGeometry.Geometry.Flow.CurveShortening.connectionVariation
    simp only [map_smul]
    exact derivWithin_fun_const_smul r
      (hasDerivWithinAt_spatialConnection B t ht p A V).differentiableWithinAt


omit [SigmaCompactSpace M] in
lemma chartGramOnE_metricFamily_differentiableAt
    {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}
    (B : RicciBackground (I := I) (M := M) D a b)
    (α : M) (γ : ℝ → M) {t : ℝ} (ht : t ∈ D.regular) (hγt : γ t = α)
    (i j : Fin (Module.finrank ℝ E)) :
    DifferentiableAt ℝ
      (fun q : ℝ × E => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (B.family.metric q.1) α i j q.2)
      (t, chartCurve (I := I) α γ t) := by
  classical
  have hsrc : α ∈ (extChartAt I α).source := by
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)]
    exact mem_chart_source H α
  have hUt : chartCurve (I := I) α γ t ∈ (extChartAt I α).target := by
    rw [ParallelTransport.chartCurve_def, hγt]
    exact (extChartAt I α).map_source hsrc
  have hinv : (extChartAt I α).symm (chartCurve (I := I) α γ t) = α := by
    rw [ParallelTransport.chartCurve_def, hγt]
    exact (extChartAt I α).left_inv hsrc
  let e := trivializationAt E (TangentSpace I) α
  let b := DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E
  have hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞) (e.localFrame b) e.baseSet :=
    e.isLocalFrameOn_localFrame_baseSet I (∞ : WithTop ℕ∞) b
  have hcompOn := B.smooth.frameCompSmooth (e.localFrame b) hframe i j
  have hbase : α ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) α
  have hcompAt : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (∞ : WithTop ℕ∞)
      (fun q : ℝ × M =>
        (B.family.metric q.1).inner q.2 (e.localFrame b i q.2) (e.localFrame b j q.2))
      (t, α) :=
    hcompOn.contMDiffAt
      (prod_mem_nhds (D.regular_isOpen.mem_nhds ht) (e.open_baseSet.mem_nhds hbase))
  have hsymm : ContMDiffAt 𝓘(ℝ, E) I (∞ : WithTop ℕ∞)
      (extChartAt I α).symm (chartCurve (I := I) α γ t) :=
    (contMDiffOn_extChartAt_symm (I := I) (n := (∞ : WithTop ℕ∞)) α).contMDiffAt
      ((isOpen_extChartAt_target (I := I) α).mem_nhds hUt)
  have hmap : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod I) (∞ : WithTop ℕ∞)
      (fun q : ℝ × E => (q.1, (extChartAt I α).symm q.2))
      (t, chartCurve (I := I) α γ t) :=
    contMDiffAt_fst.prodMk (hsymm.comp (t, chartCurve (I := I) α γ t) contMDiffAt_snd)
  have hjoint0 := hcompAt.comp_of_eq hmap (by simp only [hinv])
  have hjoint : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) (∞ : WithTop ℕ∞)
      (fun q : ℝ × E =>
        (B.family.metric q.1).inner ((extChartAt I α).symm q.2)
          (e.localFrame b i ((extChartAt I α).symm q.2))
          (e.localFrame b j ((extChartAt I α).symm q.2)))
      (t, chartCurve (I := I) α γ t) := by
    change ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) (∞ : WithTop ℕ∞)
      ((fun q : ℝ × M =>
        (B.family.metric q.1).inner q.2 (e.localFrame b i q.2) (e.localFrame b j q.2)) ∘
        fun q : ℝ × E => (q.1, (extChartAt I α).symm q.2))
      (t, chartCurve (I := I) α γ t)
    exact hjoint0
  have htarget : ∀ᶠ q : ℝ × E in 𝓝 (t, chartCurve (I := I) α γ t),
      q.2 ∈ (extChartAt I α).target :=
    (continuous_snd.tendsto (t, chartCurve (I := I) α γ t)).eventually
      ((isOpen_extChartAt_target (I := I) α).mem_nhds hUt)
  have heq :
      (fun q : ℝ × E =>
        (B.family.metric q.1).inner ((extChartAt I α).symm q.2)
          (e.localFrame b i ((extChartAt I α).symm q.2))
          (e.localFrame b j ((extChartAt I α).symm q.2))) =ᶠ[𝓝 (t, chartCurve (I := I) α γ t)]
      (fun q : ℝ × E => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (B.family.metric q.1) α i j q.2) := by
    filter_upwards [htarget] with q hq
    have hxsrc : (extChartAt I α).symm q.2 ∈ (extChartAt I α).source :=
      (extChartAt I α).map_target hq
    have hxbase : (extChartAt I α).symm q.2 ∈ e.baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      rw [← DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)]
      exact hxsrc
    rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply,
      e.localFrame_apply_of_mem_baseSet b hxbase,
      e.localFrame_apply_of_mem_baseSet b hxbase]
    simp only [e, b, Bundle.Trivialization.basisAt, Module.Basis.map_apply,
      Trivialization.linearEquivAt_symm_apply, DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber,
      Trivialization.symmL_apply _ hxbase]
  have hcd : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun q : ℝ × E => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (B.family.metric q.1) α i j q.2)
      (t, chartCurve (I := I) α γ t) := by
    rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hjoint.congr_of_eventuallyEq heq.symm
  exact hcd.differentiableAt (by simp)


omit [SigmaCompactSpace M] in
theorem hasDerivWithinAt_moving_inner {D : Analysis.TimeInterval.RealTimeInterval} {a b s u : ℝ}
    (B : RicciBackground (I := I) (M := M) D a b)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (hc : c.SmoothOn (I := I) (Icc s u))
    (V W : c.Field (I := I)) (hV : V.SmoothOn (I := I) (Icc s u))
    (hW : W.SmoothOn (I := I) (Icc s u)) (x t : ℝ) (ht : t ∈ Icc s u) :
    HasDerivWithinAt (fun r => (B.family.metric r).inner (c.lift x r) (V x r) (W x r))
      (-2 * B.family.ricciAt t (c.lift x t) (vec2 (V x t) (W x t)) +
        ((B.family.metric t).inner (c.lift x t)
          (c.Dt B.family.metric (Icc s u) V x t) (W x t) +
        (B.family.metric t).inner (c.lift x t) (V x t)
          (c.Dt B.family.metric (Icc s u) W x t)))
      (Icc s u) t := by
  classical
  set J : Set ℝ := Icc s u with hJ
  have htJ : t ∈ J := ht
  have huniq : UniqueDiffWithinAt ℝ J t := (uniqueDiffOn_Icc hsu) t htJ
  have hreg : t ∈ D.regular := B.regular (hwindow ht)
  have hsub : J ⊆ D.carrier := fun r hr => D.regular_subset (B.regular (hwindow hr))
  set γ : ℝ → M := fun r => c.lift x r with hγ
  set α : M := c.lift x t with hα
  set Vx : (r : ℝ) → TangentSpace I (γ r) := fun r => V x r with hVx
  set Wx : (r : ℝ) → TangentSpace I (γ r) := fun r => W x r with hWx
  set e := trivializationAt E (TangentSpace I) α with he
  set U : ℝ → E := chartCurve (I := I) α γ with hU
  set Vrep : ℝ → E := chartRepAtBase (I := I) α γ Vx with hVrep
  set Wrep : ℝ → E := chartRepAtBase (I := I) α γ Wx with hWrep
  set Q : ℝ × ℝ → ℝ := fun p => ∑ i : Fin (Module.finrank ℝ E),
      ∑ j : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (B.family.metric p.1) α i j (U p.2) *
        chartCoord (E := E) i (Vrep p.2) * chartCoord (E := E) j (Wrep p.2) with hQ
  have hbase : γ t ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) α
  have hγsm : ContMDiffWithinAt 𝓘(ℝ, ℝ) I ∞ γ J t :=
    DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.time_slice_contMDiffWithinAt (I := I) c J hc x t htJ
  have hVsm : ContMDiffWithinAt 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r : ℝ => (TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ r) (Vx r) :
        TangentBundle I M)) J t := by
    have h0 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) I.tangent ∞
        (fun p : ℝ × ℝ => (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (c.lift p.1 p.2) (V p.1 p.2) : TangentBundle I M)) (univ ×ˢ J) (x, t) :=
      (show (V.SmoothOn (I := I) J) from hV) (x, t) ⟨mem_univ x, htJ⟩
    refine h0.comp t ?_ ?_
    · rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact contMDiffWithinAt_const.prodMk contMDiffWithinAt_id
    · intro r hr; exact ⟨mem_univ x, hr⟩
  have hWsm : ContMDiffWithinAt 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r : ℝ => (TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ r) (Wx r) :
        TangentBundle I M)) J t := by
    have h0 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) I.tangent ∞
        (fun p : ℝ × ℝ => (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (c.lift p.1 p.2) (W p.1 p.2) : TangentBundle I M)) (univ ×ˢ J) (x, t) :=
      (show (W.SmoothOn (I := I) J) from hW) (x, t) ⟨mem_univ x, htJ⟩
    refine h0.comp t ?_ ?_
    · rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact contMDiffWithinAt_const.prodMk contMDiffWithinAt_id
    · intro r hr; exact ⟨mem_univ x, hr⟩
  have hUdiff : DifferentiableWithinAt ℝ U J t := by
    have hsm : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ U J t := by
      have hφ : ContMDiffWithinAt I 𝓘(ℝ, E) ∞ (extChartAt I α) univ (γ t) :=
        (contMDiffAt_extChartAt (I := I) (x := α) (n := (∞ : WithTop ℕ∞))).contMDiffWithinAt
      exact hφ.comp t hγsm (fun r _ => mem_univ (γ r))
    exact (contMDiffWithinAt_iff_contDiffWithinAt.mp hsm).differentiableWithinAt (by norm_num)
  have hVdiff : DifferentiableWithinAt ℝ Vrep J t :=
    ParallelTransport.Derivative.chartRepAtBase_differentiableWithinAt (I := I) (γ := γ) (V := Vx) (J := J) (t := t) hVsm
  have hWdiff : DifferentiableWithinAt ℝ Wrep J t :=
    ParallelTransport.Derivative.chartRepAtBase_differentiableWithinAt (I := I) (γ := γ) (V := Wx) (J := J) (t := t) hWsm
  have hsrc : α ∈ (extChartAt I α).source := by
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)]
    exact mem_chart_source H α
  have hUt : U t ∈ (extChartAt I α).target := by
    simpa only [hU, ParallelTransport.chartCurve_def] using (extChartAt I α).map_source hsrc
  have hmem : U t ∈ interior (extChartAt I α).target :=
    DifferentialGeometry.Geometry.Operator.extChartAt_target_subset_interior_of_boundaryless
      (I := I) α hUt
  have hVsymm : e.symmL ℝ (γ t) (Vrep t) = Vx t := by
    have h := e.symmL_continuousLinearMapAt (R := ℝ) hbase (Vx t)
    simpa only [hVrep, chartRepAtBase_apply] using h
  have hWsymm : e.symmL ℝ (γ t) (Wrep t) = Wx t := by
    have h := e.symmL_continuousLinearMapAt (R := ℝ) hbase (Wx t)
    simpa only [hWrep, chartRepAtBase_apply] using h
  have hUhas : HasDerivWithinAt U (derivWithin U J t) J t := hUdiff.hasDerivWithinAt
  have hVhas : HasDerivWithinAt Vrep (derivWithin Vrep J t) J t := hVdiff.hasDerivWithinAt
  have hWhas : HasDerivWithinAt Wrep (derivWithin Wrep J t) J t := hWdiff.hasDerivWithinAt
  have h2nd0 := DifferentialGeometry.Geometry.Connection.ParallelTransport.chartGramAlongCurve_hasDerivWithinAt_covariant (I := I)
    (B.family.metric t) α γ Vrep Wrep
    (uPrime := derivWithin U J) (Vprime := derivWithin Vrep J) (Wprime := derivWithin Wrep J)
    hUhas hmem hVhas hWhas
  set A : E := derivWithin Vrep J t + chartChristoffelContraction (I := I) (B.family.metric t)
    α (derivWithin U J t) (Vrep t) (U t) with hA
  set Bv : E := derivWithin Wrep J t + chartChristoffelContraction (I := I) (B.family.metric t)
    α (derivWithin U J t) (Wrep t) (U t) with hBv
  have hsum1 : (∑ l : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (B.family.metric t) α l j (U t) *
          chartCoord (E := E) l A * chartCoord (E := E) j (Wrep t)) =
      (B.family.metric t).inner (γ t) (e.symmL ℝ (γ t) A) (e.symmL ℝ (γ t) (Wrep t)) :=
    chartGramOnE_sum_eq_inner (I := I) (B.family.metric t) α γ hbase A (Wrep t)
  have hsum2 : (∑ i : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (B.family.metric t) α i l (U t) *
          chartCoord (E := E) i (Vrep t) * chartCoord (E := E) l Bv) =
      (B.family.metric t).inner (γ t) (e.symmL ℝ (γ t) (Vrep t)) (e.symmL ℝ (γ t) Bv) :=
    chartGramOnE_sum_eq_inner (I := I) (B.family.metric t) α γ hbase (Vrep t) Bv
  have hbridgeV : e.symmL ℝ (γ t) A = c.Dt B.family.metric J V x t :=
    DifferentialGeometry.Geometry.Flow.CurveShortening.Dt_eq_symmL_chart (c := c) (g := B.family.metric) (J := J) (V := V) (x := x) (t := t)
  have hbridgeW : e.symmL ℝ (γ t) Bv = c.Dt B.family.metric J W x t :=
    DifferentialGeometry.Geometry.Flow.CurveShortening.Dt_eq_symmL_chart (c := c) (g := B.family.metric) (J := J) (V := W) (x := x) (t := t)
  have h2nd : HasDerivWithinAt (fun s : ℝ => Q (t, s))
      ((B.family.metric t).inner (c.lift x t) (c.Dt B.family.metric J V x t) (W x t) +
        (B.family.metric t).inner (c.lift x t) (V x t) (c.Dt B.family.metric J W x t)) J t := by
    have hfun : (fun s : ℝ => chartGramAlongCurve (I := I) (B.family.metric t) α γ Vrep Wrep s) =
        (fun s : ℝ => Q (t, s)) := by
      funext s
      simp only [hQ, ParallelTransport.chartGramAlongCurve_def, hU]
    rw [hfun] at h2nd0
    refine h2nd0.congr_deriv ?_
    rw [hsum1, hsum2, hWsymm, hVsymm]
    rw [← hbridgeV, ← hbridgeW]
  have h1st : HasDerivWithinAt (fun r : ℝ => Q (r, t))
      (-2 * B.family.ricciAt t α (vec2 (Vx t) (Wx t))) J t := by
    have hm : HasDerivWithinAt (fun s : ℝ => (B.family.metric s).inner α (Vx t) (Wx t))
        (-2 * B.family.ricciAt t α (vec2 (Vx t) (Wx t))) D.carrier t :=
      metric_derivWithin_eq_neg_two_ricci (I := I) (D := D)
        (show DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M) from B.family) B.equation
        (⟨t, hreg⟩ : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
        α (Vx t) (Wx t)
    refine (hm.mono hsub).congr_of_eventuallyEq ?_ ?_
    · filter_upwards with r
      simp only [hQ]
      rw [chartGramOnE_sum_eq_inner (I := I) (B.family.metric r) α γ (t := t) hbase (Vrep t) (Wrep t),
        hVsymm, hWsymm]
    · simp only [hQ]
      rw [chartGramOnE_sum_eq_inner (I := I) (B.family.metric t) α γ (t := t) hbase (Vrep t) (Wrep t),
        hVsymm, hWsymm]
  have hchart2 : ∀ i j : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ
        (fun q : ℝ × E => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (B.family.metric q.1) α i j q.2) (t, U t) :=
    fun i j => chartGramOnE_metricFamily_differentiableAt (I := I) B α γ hreg rfl i j
  have hUpair : DifferentiableWithinAt ℝ (fun p : ℝ × ℝ => U p.2) (J ×ˢ J) (t, t) :=
    DifferentiableWithinAt.comp (x := (t, t)) (g := U) (f := fun p : ℝ × ℝ => p.2)
      (s := J ×ˢ J) (t := J) hUdiff (differentiableWithinAt_snd (p := (t, t)))
      (fun y hy => hy.2)
  have hVpair : DifferentiableWithinAt ℝ (fun p : ℝ × ℝ => Vrep p.2) (J ×ˢ J) (t, t) :=
    DifferentiableWithinAt.comp (x := (t, t)) (g := Vrep) (f := fun p : ℝ × ℝ => p.2)
      (s := J ×ˢ J) (t := J) hVdiff (differentiableWithinAt_snd (p := (t, t)))
      (fun y hy => hy.2)
  have hWpair : DifferentiableWithinAt ℝ (fun p : ℝ × ℝ => Wrep p.2) (J ×ˢ J) (t, t) :=
    DifferentiableWithinAt.comp (x := (t, t)) (g := Wrep) (f := fun p : ℝ × ℝ => p.2)
      (s := J ×ˢ J) (t := J) hWdiff (differentiableWithinAt_snd (p := (t, t)))
      (fun y hy => hy.2)
  have hinner2 : DifferentiableWithinAt ℝ (fun p : ℝ × ℝ => (p.1, U p.2)) (J ×ˢ J) (t, t) :=
    (differentiableWithinAt_fst (p := (t, t))).prodMk hUpair
  have hQdiff : DifferentiableWithinAt ℝ Q (J ×ˢ J) (t, t) := by
    simp only [hQ]
    refine DifferentiableWithinAt.fun_sum
      (fun i _ => DifferentiableWithinAt.fun_sum (fun j _ => ?_))
    have hG : DifferentiableWithinAt ℝ (fun p : ℝ × ℝ =>
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (B.family.metric p.1) α i j (U p.2)) (J ×ˢ J) (t, t) :=
      (HasFDerivWithinAt.comp (x := (t, t)) (f := fun p : ℝ × ℝ => (p.1, U p.2))
        (s := J ×ˢ J) (t := univ)
        (hchart2 i j).hasFDerivAt.hasFDerivWithinAt hinner2.hasFDerivWithinAt
        (fun y _ => mem_univ _)).differentiableWithinAt
    exact (hG.mul (chartCoord_comp_differentiableWithinAt i hVpair)).mul
      (chartCoord_comp_differentiableWithinAt j hWpair)
  have hdiag := DifferentialGeometry.Analysis.hasDerivWithinAt_diag (F := Q) (F' := fderivWithin ℝ Q (J ×ˢ J) (t, t))
    hQdiff.hasFDerivWithinAt h1st h2nd htJ huniq
  have hEq : (fun r : ℝ => (B.family.metric r).inner (γ r) (Vx r) (Wx r)) =ᶠ[𝓝[J] t]
      (fun r : ℝ => Q (r, r)) := by
    have hcont : ContinuousWithinAt γ J t := hγsm.continuousWithinAt
    filter_upwards [hcont.preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds hbase)] with r hr
    simp only [hQ]
    have hVs : e.symmL ℝ (γ r) (Vrep r) = Vx r := by
      have h := e.symmL_continuousLinearMapAt (R := ℝ) hr (Vx r)
      simpa only [hVrep, chartRepAtBase_apply] using h
    have hWs : e.symmL ℝ (γ r) (Wrep r) = Wx r := by
      have h := e.symmL_continuousLinearMapAt (R := ℝ) hr (Wx r)
      simpa only [hWrep, chartRepAtBase_apply] using h
    have hsrcr : γ r ∈ (extChartAt I α).source := by
      rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)]
      rwa [TangentBundle.trivializationAt_baseSet] at hr
    rw [← hVs, ← hWs,
      ParallelTransport.inner_eq_chartGramOnE_bilinear_on_baseSet (I := I) (B.family.metric r) α (Vrep r) (Wrep r)]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def,
      show (extChartAt I α).symm (U r) = γ r from by
        rw [hU, ParallelTransport.chartCurve_def]
        exact (extChartAt I α).left_inv hsrcr]
  have hcons := hdiag.congr_of_eventuallyEq hEq (hEq.eq_of_nhdsWithin htJ)
  simpa only [hJ, hα, hγ, hVx, hWx] using hcons

omit [SigmaCompactSpace M] in
theorem moving_inner_derivative {D : Analysis.TimeInterval.RealTimeInterval} {a b s u : ℝ}
    (B : RicciBackground (I := I) (M := M) D a b)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (hc : c.SmoothOn (I := I) (Icc s u))
    (V W : c.Field (I := I)) (hV : V.SmoothOn (I := I) (Icc s u))
    (hW : W.SmoothOn (I := I) (Icc s u)) (x t : ℝ) (ht : t ∈ Icc s u) :
    derivWithin (fun r => (B.family.metric r).inner (c.lift x r) (V x r) (W x r))
      (Icc s u) t =
      (B.family.metric t).inner (c.lift x t) (c.Dt B.family.metric (Icc s u) V x t) (W x t) +
      (B.family.metric t).inner (c.lift x t) (V x t) (c.Dt B.family.metric (Icc s u) W x t) -
      2 * B.family.ricciAt t (c.lift x t) (vec2 (V x t) (W x t)) := by
  have h := (hasDerivWithinAt_moving_inner B hsu hwindow c hc V W hV hW x t ht).derivWithin
    ((uniqueDiffOn_Icc hsu) t ht)
  rw [h]
  ring

omit [SigmaCompactSpace M] hBoundary in
theorem hasDerivWithinAt_chartChristoffel_metricFamily_fixed
    {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ} (B : RicciBackground (I := I) (M := M) D a b)
    (β : M) (i j k : Fin (Module.finrank ℝ E)) {J : Set ℝ} {t : ℝ}
    (hJreg : J ⊆ D.regular) (hJ : UniqueDiffOn ℝ J) (ht : t ∈ J)
    {y : E} (hy : y ∈ interior (extChartAt I β).target) :
    HasDerivWithinAt (fun r => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric r) β i j k y)
      (derivWithin (fun r => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric r) β i j k y) J t) J t := by
  have hcd : ContDiffOn ℝ ∞
      (fun p : ℝ × E => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric p.1) β i j k p.2)
      (J ×ˢ interior (extChartAt I β).target) :=
    DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn.chartChristoffelOnE_contDiffOn (I := I) B.smooth hJreg hJ β i j k
  have hmem : (t, y) ∈ J ×ˢ interior (extChartAt I β).target := ⟨ht, hy⟩
  have hdiff : DifferentiableWithinAt ℝ
      (fun p : ℝ × E => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric p.1) β i j k p.2)
      (J ×ˢ interior (extChartAt I β).target) (t, y) :=
    (hcd.differentiableOn (by simp)) (t, y) hmem
  have hG := hdiff.hasFDerivWithinAt
  have hcurve : HasDerivWithinAt (fun r : ℝ => (r, y)) ((1 : ℝ), (0 : E)) J t :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t y)).hasDerivWithinAt
  have hcomp := hG.comp_hasDerivWithinAt t hcurve (fun r hr => (⟨hr, hy⟩ :
    (r, y) ∈ J ×ˢ interior (extChartAt I β).target))
  have huniq : UniqueDiffWithinAt ℝ J t := hJ t ht
  have hcomp' : HasDerivWithinAt
      (fun r : ℝ => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric r) β i j k y)
      (fderivWithin ℝ
        (fun p : ℝ × E => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric p.1) β i j k p.2)
        (J ×ˢ interior (extChartAt I β).target) (t, y) ((1 : ℝ), (0 : E))) J t := by
    simpa only [Function.comp_def, Prod.fst, Prod.snd] using hcomp
  rw [hcomp'.derivWithin huniq]
  exact hcomp'

omit [SigmaCompactSpace M] hBoundary in
theorem hasDerivWithinAt_chartChristoffel_metricFamily_comp
    {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ} (B : RicciBackground (I := I) (M := M) D a b)
    (β : M) (i j k : Fin (Module.finrank ℝ E)) {J : Set ℝ} {t : ℝ}
    (hJreg : J ⊆ D.regular) (hJ : UniqueDiffOn ℝ J) (ht : t ∈ J)
    (R : ℝ → E) (R' : E) (hR : HasDerivWithinAt R R' J t)
    (hRint : R t ∈ interior (extChartAt I β).target)
    (hRmem : ∀ r ∈ J, R r ∈ interior (extChartAt I β).target) :
    HasDerivWithinAt (fun r => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric r) β i j k (R r))
      (derivWithin (fun r => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric r) β i j k (R t)) J t
        + fderiv ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric t) β i j k) (R t) R') J t := by
  have hcd : ContDiffOn ℝ ∞
      (fun p : ℝ × E => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric p.1) β i j k p.2)
      (J ×ˢ interior (extChartAt I β).target) :=
    DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn.chartChristoffelOnE_contDiffOn (I := I) B.smooth hJreg hJ β i j k
  have hmem : (t, R t) ∈ J ×ˢ interior (extChartAt I β).target := ⟨ht, hRint⟩
  have hdiff : DifferentiableWithinAt ℝ
      (fun p : ℝ × E => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric p.1) β i j k p.2)
      (J ×ˢ interior (extChartAt I β).target) (t, R t) :=
    (hcd.differentiableOn (by simp)) (t, R t) hmem
  have hG := hdiff.hasFDerivWithinAt
  have huniq : UniqueDiffWithinAt ℝ J t := hJ t ht
  have hcurve : HasDerivWithinAt (fun r : ℝ => (r, R r)) ((1 : ℝ), R') J t :=
    ((hasDerivAt_id t).hasDerivWithinAt).prodMk hR
  have hcomp := hG.comp_hasDerivWithinAt t hcurve (fun r hr => (⟨hr, hRmem r hr⟩ :
    (r, R r) ∈ J ×ˢ interior (extChartAt I β).target))
  have hcomp' : HasDerivWithinAt (fun r => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric r) β i j k (R r))
      (fderivWithin ℝ
        (fun p : ℝ × E => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric p.1) β i j k p.2)
        (J ×ˢ interior (extChartAt I β).target) (t, R t) ((1 : ℝ), R')) J t := by
    simpa only [Function.comp_def, Prod.fst, Prod.snd] using hcomp
  have hf1 : HasDerivWithinAt (fun r : ℝ => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric r) β i j k (R t))
      (fderivWithin ℝ
        (fun p : ℝ × E => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric p.1) β i j k p.2)
        (J ×ˢ interior (extChartAt I β).target) (t, R t) ((1 : ℝ), (0 : E))) J t := by
    have hc2 : HasDerivWithinAt (fun r : ℝ => (r, R t)) ((1 : ℝ), (0 : E)) J t :=
      ((hasDerivAt_id t).hasDerivWithinAt).prodMk
        (hasDerivWithinAt_const (c := R t) (s := J) (x := t))
    have h := hG.comp_hasDerivWithinAt t hc2 (fun r hr => (⟨hr, hRint⟩ :
      (r, R t) ∈ J ×ˢ interior (extChartAt I β).target))
    simpa only [Function.comp_def, Prod.fst, Prod.snd] using h
  have hknown1 : HasDerivWithinAt
      (fun r : ℝ => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric r) β i j k (R t))
      (derivWithin (fun r => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric r) β i j k (R t)) J t) J t :=
    hasDerivWithinAt_chartChristoffel_metricFamily_fixed B β i j k hJreg hJ ht hRint
  have hF1 : fderivWithin ℝ
        (fun p : ℝ × E => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric p.1) β i j k p.2)
        (J ×ˢ interior (extChartAt I β).target) (t, R t) ((1 : ℝ), (0 : E))
      = derivWithin (fun r => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric r) β i j k (R t)) J t :=
    (hf1.derivWithin huniq).symm.trans (hknown1.derivWithin huniq)
  have hslice : HasFDerivAt (fun y : E => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric t) β i j k y)
      (fderiv ℝ (fun y : E => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric t) β i j k y) (R t)) (R t) := by
    have hy_target : R t ∈ (extChartAt I β).target := interior_subset hRint
    have hcd2 : ContDiffOn ℝ ∞ (ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric t) β i j k)
        (interior (extChartAt I β).target) :=
      chartChristoffel_contDiffOn_interior (I := I) (B.family.metric t) β i j k
    exact ((hcd2.contDiffAt (isOpen_interior.mem_nhds hRint)).differentiableAt (by simp)).hasFDerivAt
  have hK : {s : ℝ | R t + s • R' ∈ interior (extChartAt I β).target} ∈ 𝓝 (0 : ℝ) := by
    have hcont : ContinuousAt (fun s : ℝ => R t + s • R') 0 := by fun_prop
    have h0 : R t + (0 : ℝ) • R' = R t := by simp
    rw [show (0 : ℝ) = 0 from rfl]
    refine hcont.eventually (isOpen_interior.mem_nhds ?_)
    simpa using hRint
  have hc3 : HasDerivWithinAt (fun s : ℝ => R t + s • R') R' {s : ℝ | R t + s • R' ∈ interior (extChartAt I β).target} 0 := by
    have h0 : (fun s : ℝ => R t + s • R') 0 = R t := by simp
    have hder : HasDerivAt (fun s : ℝ => R t + s • R') R' 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const R').const_add (R t)
    exact hder.hasDerivWithinAt
  have hcurve2 : HasDerivWithinAt (fun s : ℝ => (t, R t + s • R')) ((0 : ℝ), R')
      {s : ℝ | R t + s • R' ∈ interior (extChartAt I β).target} 0 :=
    (hasDerivWithinAt_const (c := t) (s := {s : ℝ | R t + s • R' ∈ interior (extChartAt I β).target})
      (x := (0 : ℝ))).prodMk hc3
  have h0c : (fun s : ℝ => (t, R t + s • R')) 0 = (t, R t) := by simp
  have hj2 := (h0c.symm ▸ hG).comp_hasDerivWithinAt (x := (0 : ℝ)) hcurve2
    (fun s hs => show (t, R t + s • R') ∈ J ×ˢ interior (extChartAt I β).target from ⟨ht, hs⟩)
  have hf2 : HasDerivWithinAt (fun s : ℝ => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric t) β i j k (R t + s • R'))
      ((fderivWithin ℝ
        (fun p : ℝ × E => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric p.1) β i j k p.2)
        (J ×ˢ interior (extChartAt I β).target) (t, R t)) ((0 : ℝ), R'))
      {s : ℝ | R t + s • R' ∈ interior (extChartAt I β).target} 0 := by
    simpa only [Function.comp_def, Prod.fst, Prod.snd, zero_smul, add_zero] using hj2
  have hc30 : (fun s : ℝ => R t + s • R') 0 = R t := by simp
  have hknown2 : HasDerivWithinAt (fun s : ℝ => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric t) β i j k (R t + s • R'))
      (fderiv ℝ (fun y : E => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric t) β i j k y) (R t) R')
      {s : ℝ | R t + s • R' ∈ interior (extChartAt I β).target} 0 := by
    have h := (hc30.symm ▸ hslice).comp_hasDerivWithinAt (x := (0 : ℝ)) hc3
    simpa only [Function.comp_def, zero_smul, add_zero] using h
  have hKopen : IsOpen {s : ℝ | R t + s • R' ∈ interior (extChartAt I β).target} :=
    isOpen_interior.preimage (by fun_prop)
  have hKmem : (0 : ℝ) ∈ {s : ℝ | R t + s • R' ∈ interior (extChartAt I β).target} := by
    simpa using hRint
  have huniqK : UniqueDiffWithinAt ℝ {s : ℝ | R t + s • R' ∈ interior (extChartAt I β).target} 0 :=
    hKopen.uniqueDiffWithinAt hKmem
  have hF2 : (fderivWithin ℝ
        (fun p : ℝ × E => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric p.1) β i j k p.2)
        (J ×ˢ interior (extChartAt I β).target) (t, R t)) ((0 : ℝ), R')
      = fderiv ℝ (fun y : E => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric t) β i j k y) (R t) R' :=
    (hf2.derivWithin huniqK).symm.trans (hknown2.derivWithin huniqK)
  have hval : (fderivWithin ℝ
        (fun p : ℝ × E => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric p.1) β i j k p.2)
        (J ×ˢ interior (extChartAt I β).target) (t, R t)) ((1 : ℝ), R')
      = derivWithin (fun r => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric r) β i j k (R t)) J t
        + fderiv ℝ (fun y : E => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric t) β i j k y) (R t) R' := by
    have hsplit : ((1 : ℝ), R') = ((1 : ℝ), (0 : E)) + ((0 : ℝ), R') := by simp
    rw [hsplit, map_add, hF1, hF2]
  rw [hval] at hcomp'
  exact hcomp'



omit [SigmaCompactSpace M] hBoundary in
theorem hasDerivWithinAt_chartChristoffelContraction_metricFamily
    {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ} (B : RicciBackground (I := I) (M := M) D a b)
    (β : M) {J : Set ℝ} {t : ℝ} (hJreg : J ⊆ D.regular) (hJ : UniqueDiffOn ℝ J) (ht : t ∈ J)
    (P Q R : ℝ → E) (P' Q' R' : E)
    (hP : HasDerivWithinAt P P' J t) (hQ : HasDerivWithinAt Q Q' J t)
    (hR : HasDerivWithinAt R R' J t)
    (hRint : R t ∈ interior (extChartAt I β).target)
    (hRmem : ∀ r ∈ J, R r ∈ interior (extChartAt I β).target) :
    HasDerivWithinAt
      (fun r => chartChristoffelContraction (I := I) (B.family.metric r) β (P r) (Q r) (R r))
      (∑ k : Fin (Module.finrank ℝ E),
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          ((derivWithin (fun r => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric r) β i j k (R t)) J t
              + fderiv ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric t) β i j k) (R t) R')
              * chartCoord (E := E) i (P t) * chartCoord (E := E) j (Q t)
            + ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric t) β i j k (R t)
              * chartCoord (E := E) i P' * chartCoord (E := E) j (Q t)
            + ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric t) β i j k (R t)
              * chartCoord (E := E) i (P t) * chartCoord (E := E) j Q')) •
          DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k) J t := by
  classical
  have hfun : (fun r => chartChristoffelContraction (I := I) (B.family.metric r) β (P r) (Q r) (R r))
      = fun r => ∑ k : Fin (Module.finrank ℝ E),
          (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric r) β i j k (R r)
              * chartCoord (E := E) i (P r) * chartCoord (E := E) j (Q r)) •
            DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k := by
    funext r
    rw [chartChristoffelContraction_def]
  rw [hfun]
  refine HasDerivWithinAt.fun_sum (u := Finset.univ) (fun k _ => ?_)
  refine HasDerivWithinAt.smul_const ?_ _
  refine HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ => ?_)
  refine HasDerivWithinAt.fun_sum (u := Finset.univ) (fun j _ => ?_)
  have hG := hasDerivWithinAt_chartChristoffel_metricFamily_comp B β i j k hJreg hJ ht R R'
    hR hRint hRmem
  have hPi := hasDerivWithinAt_chartCoord_comp hP i
  have hQj := hasDerivWithinAt_chartCoord_comp hQ j
  have hprod := (hG.mul hPi).mul hQj
  refine hprod.congr_deriv ?_
  simp only [Pi.mul_apply]
  ring

omit [SigmaCompactSpace M] in
private theorem trivToE_connection_apply_chart
    {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}
    (B : RicciBackground (I := I) (M := M) D a b)
    (β : M) (r : ℝ) (A W : TangentSpace I β) :
    trivToE (I := I) β β (B.family.connection r (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) β ((trivializationAt E (TangentSpace I) β).continuousLinearMapAt Real β W)) β A) =
      ∑ k, (∑ i, ∑ j,
        ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric r) β i j k (extChartAt I β β)
        * chartCoord (E := E) i (trivToE (I := I) β β A)
        * chartCoord (E := E) j (trivToE (I := I) β β W))
      • DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k := by
  classical
  set σ : (p : M) → TangentSpace I p := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) β ((trivializationAt E (TangentSpace I) β).continuousLinearMapAt Real β W) with hσ
  have hbase : β ∈ (trivializationAt E (TangentSpace I) β).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) β
  have hgood : β ∈ chartLeviCivitaGoodSet (I := I) β := by
    rw [mem_chartLeviCivitaGoodSet_iff_mem_extChartAt_source (I := I) β β]
    exact mem_extChartAt_source (I := I) β
  have hmd : MDiffAt (T% σ) β := by
    rw [hσ]
    exact DifferentialGeometry.Geometry.Connection.mdifferentiableAt_tangentConstInChart_self (I := I) β W
  have hrep : chartESectionRepr (I := I) β σ β = (trivToE (I := I) β β) W := by
    rw [chartE_section_repr_eq_trivToE, hσ, TensorNabla.tangentConstInChart_self_continuousLinearMapAt]
  have hconst : ∀ y ∈ (extChartAt I β).target,
      chartESectionRepr (I := I) β σ ((extChartAt I β).symm y) = (trivToE (I := I) β β) W := by
    intro y hy
    rw [chartE_section_repr_eq_trivToE, hσ, TensorNabla.tangentConstInChart_apply]
    exact TensorNabla.tangentFieldModelInChart_tangentConstInChart_apply_of_mem
      (I := I) β hy ((trivToE (I := I) β β) W)
  have hfderiv : fderiv ℝ (chartESectionRepr (I := I) β σ ∘ ((extChartAt I β).symm : E → M))
      (((extChartAt I β) : M → E) β) ((trivToE (I := I) β β) A) = 0 := by
    have hy₀ : ((extChartAt I β) : M → E) β ∈ (extChartAt I β).target :=
      (extChartAt I β).map_source (mem_extChartAt_source (I := I) β)
    have hev : (chartESectionRepr (I := I) β σ ∘ ((extChartAt I β).symm : E → M))
        =ᶠ[𝓝 (((extChartAt I β) : M → E) β)] Function.const E ((trivToE (I := I) β β) W) := by
      filter_upwards [(isOpen_extChartAt_target (I := I) β).mem_nhds hy₀] with y hy
      exact hconst y hy
    rw [Filter.EventuallyEq.fderiv_eq hev, fderiv_const]
    simp
  have hconn : B.family.connection r = leviCivitaConnection (I := I) (B.family.metric r) :=
    rfl
  rw [hconn,
    leviCivitaConnection_chart_apply (I := I) (B.family.metric r) β hgood hmd A,
    chartLeviCivita_apply (I := I) (B.family.metric r) β σ hgood A,
    (trivializationAt E (TangentSpace (I)) (β)).continuousLinearMapAt_symmL (R := ℝ) hbase]
  rw [hfderiv, zero_add, hrep,
    christoffelCorrection_basepoint_apply (I := I) (B.family.metric r) β ((trivToE (I := I) β β) W) A]
  calc (∑ i, ∑ j, ∑ k,
        (((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
              ((tangentSpaceModelContinuousLinearEquiv (I := I) β) A)) i *
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
              ((trivToE (I := I) β β) W)) j *
          ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric r) β i j k (extChartAt I β β)) •
        DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k)
      = ∑ i, ∑ j, ∑ k,
        (ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric r) β i j k (extChartAt I β β) *
          chartCoord (E := E) i (trivToE (I := I) β β A) *
          chartCoord (E := E) j (trivToE (I := I) β β W)) •
        DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
            Finset.sum_congr rfl (fun k _ => ?_)))
          rw [chartCoord_def, chartCoord_def]
          simp only [trivToE_basepoint]
          congr 1
          ring
    _ = ∑ k, ∑ i, ∑ j,
        (ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric r) β i j k (extChartAt I β β) *
          chartCoord (E := E) i (trivToE (I := I) β β A) *
          chartCoord (E := E) j (trivToE (I := I) β β W)) •
        DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k := by
          rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm)]
          exact Finset.sum_comm
    _ = ∑ k, (∑ i, ∑ j,
        ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric r) β i j k (extChartAt I β β) *
          chartCoord (E := E) i (trivToE (I := I) β β A) *
          chartCoord (E := E) j (trivToE (I := I) β β W)) •
        DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          simp only [Finset.sum_smul]

omit [SigmaCompactSpace M] in
theorem trivToE_connectionVariation
    {D : Analysis.TimeInterval.RealTimeInterval} {a b s u : ℝ}
    (B : RicciBackground (I := I) (M := M) D a b)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (β : M) (t : ℝ) (ht : t ∈ Icc s u) (A W : TangentSpace I β) :
    trivToE (I := I) β β (DifferentialGeometry.Geometry.Flow.CurveShortening.connectionVariation B.family (Icc s u) t β A W) =
      ∑ k, (∑ i, ∑ j,
        (derivWithin (fun r => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric r) β i j k
          (extChartAt I β β)) (Icc s u) t)
        * chartCoord (E := E) i (trivToE (I := I) β β A)
        * chartCoord (E := E) j (trivToE (I := I) β β W))
      • DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k := by
  classical
  have huniq : UniqueDiffWithinAt ℝ (Icc s u) t := (uniqueDiffOn_Icc hsu) t ht
  have hbase : β ∈ (trivializationAt E (TangentSpace I) β).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) β
  have hy₀int : ((extChartAt I β) : M → E) β ∈ interior (extChartAt I β).target :=
    DifferentialGeometry.Geometry.Operator.extChartAt_target_subset_interior_of_boundaryless
      (I := I) β ((extChartAt I β).map_source (mem_extChartAt_source (I := I) β))
  have hterm (i j k : Fin (Module.finrank ℝ E)) :
      HasDerivWithinAt
        (fun r => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric r) β i j k (extChartAt I β β))
        (derivWithin (fun r => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric r) β i j k
          (extChartAt I β β)) (Icc s u) t) (Icc s u) t := by
    have hcont : ContDiffOn ℝ ∞
        (fun p : ℝ × E => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric p.1) β i j k p.2)
        (Icc s u ×ˢ interior (extChartAt I β).target) :=
      DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn.chartChristoffelOnE_contDiffOn (I := I) (D := D)
        (g_fam := B.family.metric) B.smooth (J := Icc s u)
        (fun r hr => B.regular (hwindow hr)) (uniqueDiffOn_Icc hsu) β i j k
    have hdiff : DifferentiableWithinAt ℝ
        (fun p : ℝ × E => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric p.1) β i j k p.2)
        (Icc s u ×ˢ interior (extChartAt I β).target)
        (t, ((extChartAt I β) : M → E) β) :=
      (hcont.differentiableOn (by simp)) _ ⟨ht, hy₀int⟩
    have hφ : HasDerivWithinAt (fun r : ℝ => (r, ((extChartAt I β) : M → E) β))
        (1, 0) (Icc s u) t :=
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t ((extChartAt I β : M → E) β))).hasDerivWithinAt
    have hcomp := hdiff.hasFDerivWithinAt.comp_hasDerivWithinAt t hφ
      (fun r hr => (show (r, ((extChartAt I β) : M → E) β) ∈
        Icc s u ×ˢ interior (extChartAt I β).target from ⟨hr, hy₀int⟩))
    exact hcomp.congr_deriv (hcomp.derivWithin huniq).symm
  have hsum : HasDerivWithinAt
      (fun r => ∑ k, (∑ i, ∑ j,
        ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric r) β i j k (extChartAt I β β)
        * chartCoord (E := E) i (trivToE (I := I) β β A)
        * chartCoord (E := E) j (trivToE (I := I) β β W))
        • DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k)
      (∑ k, (∑ i, ∑ j,
        (derivWithin (fun r => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric r) β i j k
          (extChartAt I β β)) (Icc s u) t)
        * chartCoord (E := E) i (trivToE (I := I) β β A)
        * chartCoord (E := E) j (trivToE (I := I) β β W))
        • DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k) (Icc s u) t := by
    refine HasDerivWithinAt.fun_sum (u := Finset.univ) (fun k _ => ?_)
    refine (HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ =>
      HasDerivWithinAt.fun_sum (u := Finset.univ) (fun j _ => ?_))).smul_const _
    exact ((hterm i j k).mul_const _).mul_const _
  have hhas : HasDerivWithinAt
      (fun r => trivFromE (I := I) β β (∑ k, (∑ i, ∑ j,
        ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric r) β i j k (extChartAt I β β)
        * chartCoord (E := E) i (trivToE (I := I) β β A)
        * chartCoord (E := E) j (trivToE (I := I) β β W))
        • DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k))
      (trivFromE (I := I) β β (∑ k, (∑ i, ∑ j,
        (derivWithin (fun r => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric r) β i j k
          (extChartAt I β β)) (Icc s u) t)
        * chartCoord (E := E) i (trivToE (I := I) β β A)
        * chartCoord (E := E) j (trivToE (I := I) β β W))
        • DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k)) (Icc s u) t :=
    (trivFromE (I := I) β β).hasFDerivAt.comp_hasDerivWithinAt t hsum
  have hpoint (r : ℝ) : B.family.connection r (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) β ((trivializationAt E (TangentSpace I) β).continuousLinearMapAt Real β W)) β A
      = trivFromE (I := I) β β (∑ k, (∑ i, ∑ j,
        ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric r) β i j k (extChartAt I β β)
        * chartCoord (E := E) i (trivToE (I := I) β β A)
        * chartCoord (E := E) j (trivToE (I := I) β β W))
        • DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k) := by
    rw [← (trivializationAt E (TangentSpace (I)) (β)).symmL_continuousLinearMapAt (R := ℝ) hbase
      (B.family.connection r (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) β ((trivializationAt E (TangentSpace I) β).continuousLinearMapAt Real β W)) β A)]
    exact congrArg (trivFromE (I := I) β β)
      (trivToE_connection_apply_chart B β r A W)
  have hderiv : HasDerivWithinAt
      (fun r => B.family.connection r (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) β ((trivializationAt E (TangentSpace I) β).continuousLinearMapAt Real β W)) β A)
      (trivFromE (I := I) β β (∑ k, (∑ i, ∑ j,
        (derivWithin (fun r => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric r) β i j k
          (extChartAt I β β)) (Icc s u) t)
        * chartCoord (E := E) i (trivToE (I := I) β β A)
        * chartCoord (E := E) j (trivToE (I := I) β β W))
        • DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k)) (Icc s u) t :=
    hhas.congr (fun r _ => hpoint r) (hpoint t)
  rw [DifferentialGeometry.Geometry.Flow.CurveShortening.connectionVariation, hderiv.derivWithin huniq, (trivializationAt E (TangentSpace (I)) (β)).continuousLinearMapAt_symmL (R := ℝ) hbase]

omit [SigmaCompactSpace M] in
theorem trivToE_connectionVariation_curveMap
    {D : Analysis.TimeInterval.RealTimeInterval} {a b s u : ℝ}
    (B : RicciBackground (I := I) (M := M) D a b)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (x t : ℝ) (ht : t ∈ Icc s u)
    (A W : TangentSpace I (c.lift x t)) :
    (trivializationAt E (TangentSpace I) (c.lift x t)).continuousLinearMapAt ℝ (c.lift x t)
        (DifferentialGeometry.Geometry.Flow.CurveShortening.connectionVariation B.family (Icc s u) t (c.lift x t) A W) =
      ∑ k, (∑ i, ∑ j,
        (derivWithin (fun r => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric r) (c.lift x t) i j k
          (extChartAt I (c.lift x t) (c.lift x t))) (Icc s u) t)
        * chartCoord (E := E) i
            ((trivializationAt E (TangentSpace I) (c.lift x t)).continuousLinearMapAt ℝ (c.lift x t) A)
        * chartCoord (E := E) j
            ((trivializationAt E (TangentSpace I) (c.lift x t)).continuousLinearMapAt ℝ (c.lift x t) W))
      • DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k :=
  trivToE_connectionVariation (I := I) (M := M) B hsu hwindow (c.lift x t) t ht A W

omit [SigmaCompactSpace M] in
theorem pullback_commutator {D : Analysis.TimeInterval.RealTimeInterval} {a b s u : ℝ}
    (B : RicciBackground (I := I) (M := M) D a b)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (hc : c.SmoothOn (I := I) (Icc s u))
    (V : c.Field (I := I)) (hV : V.SmoothOn (I := I) (Icc s u))
    (x t : ℝ) (ht : t ∈ Icc s u) :
    c.Dt B.family.metric (Icc s u) (c.Dx B.family.metric V) x t -
      c.Dx B.family.metric (c.Dt B.family.metric (Icc s u) V) x t =
    DifferentialGeometry.Geometry.Flow.CurveShortening.riemannVector B.family t (c.lift x t) (c.velocity (Icc s u) x t) (c.X x t) (V x t) +
      DifferentialGeometry.Geometry.Flow.CurveShortening.connectionVariation B.family (Icc s u) t (c.lift x t) (c.X x t) (V x t) := by
  classical
  set J : Set ℝ := Icc s u with hJ
  have htJ : t ∈ J := ht
  have huniqJ : UniqueDiffOn ℝ J := by rw [hJ]; exact uniqueDiffOn_Icc hsu
  have huniqJt : UniqueDiffWithinAt ℝ J t := huniqJ t htJ
  have hcl : t ∈ closure (interior J) := by
    rw [hJ, closure_interior_Icc (ne_of_lt hsu)]; exact ht
  have hJreg : J ⊆ D.regular := fun r hr => B.regular (hwindow (hJ ▸ hr))
  let β : M := c.lift x t
  let Φ : ℝ × ℝ → E := fun p => extChartAt I β (c.lift p.1 p.2)
  let Z : ℝ × ℝ → E := fun p => trivToE (I := I) β (c.lift p.1 p.2) (V p.1 p.2)
  have hΦsmooth : ∀ᶠ z in 𝓝[univ ×ˢ J] (x, t), ContDiffWithinAt ℝ 2 Φ (univ ×ˢ J) z := by
    have hct : ContinuousWithinAt (fun p : ℝ × ℝ => c.lift p.1 p.2) (univ ×ˢ J) (x, t) :=
      (hc (x, t) ⟨mem_univ x, htJ⟩).continuousWithinAt
    have hsrc : (fun p : ℝ × ℝ => c.lift p.1 p.2) ⁻¹' (chartAt H β).source
        ∈ 𝓝[univ ×ˢ J] (x, t) :=
      hct.preimage_mem_nhdsWithin ((chartAt H β).open_source.mem_nhds (mem_chart_source H β))
    filter_upwards [hsrc, self_mem_nhdsWithin] with z hz hzS
    have hz2 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) I ∞
        (fun p : ℝ × ℝ => c.lift p.1 p.2) (univ ×ˢ J) z := hc z hzS
    have hext : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I β) (c.lift z.1 z.2) :=
      contMDiffAt_extChartAt' (I := I) (n := ∞) (x := β) hz
    exact contMDiffWithinAt_iff_contDiffWithinAt.mp
      ((hext.comp_contMDiffWithinAt z hz2).of_le (by decide))
  have hZsmooth : ∀ᶠ z in 𝓝[univ ×ˢ J] (x, t), ContDiffWithinAt ℝ 2 Z (univ ×ˢ J) z := by
    have h := DifferentialGeometry.Geometry.Flow.CurveShortening.chartRep_field_contDiffWithinAt (I := I) (M := M) c J hc V hV x t htJ
    filter_upwards [h] with z hz
    exact hz.of_le (WithTop.coe_le_coe.mpr le_top)
  have hgood_self : β ∈ chartLeviCivitaGoodSet (I := I) β :=
    self_mem_chartLeviCivitaGoodSet (I := I) β
  have hDxChart : (fun r : ℝ => trivToE (I := I) β (c.lift x r) ((c.Dx B.family.metric V) x r))
      =ᶠ[𝓝[J] t]
      (fun r : ℝ => deriv (fun y : ℝ => Z (y, r)) x
        + chartChristoffelContraction (I := I) (B.family.metric r) β
            (deriv (fun y : ℝ => Φ (y, r)) x) (Z (x, r)) (Φ (x, r))) := by
    have ht' : ContMDiffWithinAt 𝓘(ℝ, ℝ) I ∞ (fun r : ℝ => c.lift x r) J t :=
      c.time_slice_contMDiffWithinAt (I := I) J hc x t htJ
    have hgood_ev : (fun r : ℝ => c.lift x r) ⁻¹'
        (chartLeviCivitaGoodSet (I := I) β) ∈ 𝓝[J] t :=
      ht'.continuousWithinAt.preimage_mem_nhdsWithin
        ((chartLeviCivitaGoodSet_isOpen (I := I) β).mem_nhds hgood_self)
    filter_upwards [hgood_ev, self_mem_nhdsWithin] with r hgood_r hrJ
    have hV_r : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E))
        (fun y : ℝ => (⟨c.lift y r, V y r⟩ : TotalSpace E (TangentSpace I))) univ x :=
      (DifferentialGeometry.Geometry.Flow.CurveShortening.Field.space_slice_contMDiffWithinAt (I := I) c J V hV x r hrJ).mdifferentiableWithinAt
        (by norm_num)
    have hγ_r : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun y : ℝ => c.lift y r) x :=
      (contMDiffWithinAt_univ.mp
        (c.space_slice_contMDiffWithinAt (I := I) J hc x r hrJ)).mdifferentiableAt (by norm_num)
    exact DifferentialGeometry.Geometry.Flow.CurveShortening.trivToE_Dx_eq_chart (I := I) (M := M) B.family.metric c V β x r hgood_r hγ_r hV_r
  have hDtChart : (fun u : ℝ => trivToE (I := I) β (c.lift u t)
        ((c.Dt B.family.metric J V) u t))
      =ᶠ[𝓝 x]
      (fun u : ℝ => derivWithin (fun r : ℝ => Z (u, r)) J t
        + chartChristoffelContraction (I := I) (B.family.metric t) β
            (derivWithin (fun r : ℝ => Φ (u, r)) J t) (Z (u, t)) (Φ (u, t))) := by
    have hcont : ContinuousAt (fun u : ℝ => c.lift u t) x :=
      (contMDiffWithinAt_univ.mp
        (c.space_slice_contMDiffWithinAt (I := I) J hc x t htJ)).continuousAt
    have hgood_ev : (fun u : ℝ => c.lift u t) ⁻¹'
        (chartLeviCivitaGoodSet (I := I) β) ∈ 𝓝 x :=
      hcont.preimage_mem_nhds ((chartLeviCivitaGoodSet_isOpen (I := I) β).mem_nhds hgood_self)
    filter_upwards [hgood_ev] with u hgood_u
    have hVtot_u : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E))
        (fun r : ℝ => (⟨c.lift u r, V u r⟩ : TotalSpace E (TangentSpace I))) J t :=
      (DifferentialGeometry.Geometry.Flow.CurveShortening.Field.time_slice_contMDiffWithinAt (I := I) c J V hV u t htJ).mdifferentiableWithinAt
        (by norm_num)
    have hγ_u : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I (fun r : ℝ => c.lift u r) J t :=
      (c.time_slice_contMDiffWithinAt (I := I) J hc u t htJ).mdifferentiableWithinAt (by norm_num)
    exact DifferentialGeometry.Geometry.Flow.CurveShortening.trivToE_Dt_eq_chart (I := I) (M := M)
      B.family.metric c V J β u t huniqJt hgood_u hγ_u hVtot_u
  have hA1 : HasDerivWithinAt (fun r : ℝ => deriv (fun y : ℝ => Z (y, r)) x)
      (deriv (fun u : ℝ => derivWithin (fun r : ℝ => Z (u, r)) J t) x) J t :=
    DifferentialGeometry.Analysis.hasDerivWithinAt_fderiv_slice_fst_comm (F := Z) (x := x) (t := t) (J := J)
      huniqJ htJ hcl hZsmooth
  have hPc : HasDerivWithinAt (fun r : ℝ => deriv (fun y : ℝ => Φ (y, r)) x)
      (deriv (fun u : ℝ => derivWithin (fun r : ℝ => Φ (u, r)) J t) x) J t :=
    DifferentialGeometry.Analysis.hasDerivWithinAt_fderiv_slice_fst_comm (F := Φ) (x := x) (t := t) (J := J)
      huniqJ htJ hcl hΦsmooth
  have hQc : HasDerivWithinAt (fun r : ℝ => Z (x, r))
      (derivWithin (fun r : ℝ => Z (x, r)) J t) J t := by
    have hdiff : DifferentiableWithinAt ℝ (fun r : ℝ => Z (x, r)) J t :=
      ParallelTransport.Derivative.chartRepAtBase_differentiableWithinAt (I := I) (γ := fun r : ℝ => c.lift x r)
        (V := fun r : ℝ => V x r) (J := J) (t := t)
        (DifferentialGeometry.Geometry.Flow.CurveShortening.Field.time_slice_contMDiffWithinAt (I := I) c J V hV x t htJ)
    exact hdiff.hasFDerivWithinAt.hasDerivWithinAt
  have hRcd : ContDiffWithinAt ℝ 2 (fun r : ℝ => Φ (x, r)) J t := by
    have hsrc : (fun r : ℝ => c.lift x r) ⁻¹' (chartAt H β).source ∈ 𝓝[J] t :=
      (c.time_slice_contMDiffWithinAt (I := I) J hc x t htJ).continuousWithinAt.preimage_mem_nhdsWithin
        ((chartAt H β).open_source.mem_nhds (mem_chart_source H β))
    have hext : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I β) (c.lift x t) :=
      contMDiffAt_extChartAt' (I := I) (n := ∞) (x := β) (mem_chart_source H β)
    have hcomp := hext.comp_contMDiffWithinAt t (c.time_slice_contMDiffWithinAt (I := I) J hc x t htJ)
    exact contMDiffWithinAt_iff_contDiffWithinAt.mp (hcomp.of_le (by decide))
  have hRc : HasDerivWithinAt (fun r : ℝ => Φ (x, r))
      (derivWithin (fun r : ℝ => Φ (x, r)) J t) J t :=
    (hRcd.differentiableWithinAt (by norm_num)).hasFDerivWithinAt.hasDerivWithinAt
  have hRint : Φ (x, t) ∈ interior (extChartAt I β).target :=
    chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hgood_self
  have hjoint : ∀ i j k : Fin (Module.finrank ℝ E), ContDiffWithinAt ℝ 2
      (fun p : ℝ × E => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric p.1) β i j k p.2)
      (J ×ˢ interior (extChartAt I β).target) (t, Φ (x, t)) := by
    intro i j k
    have hcd := DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn.chartChristoffelOnE_contDiffOn (I := I) (D := D)
      (g_fam := B.family.metric) B.smooth hJreg huniqJ β i j k
    exact (hcd.contDiffWithinAt ⟨htJ, hRint⟩).of_le (by decide)
  set A2' : E := chartChristoffelContraction (I := I) (B.family.metric t) β
          (deriv (fun u : ℝ => derivWithin (fun r : ℝ => Φ (u, r)) J t) x) (Z (x, t)) (Φ (x, t))
        + chartChristoffelContraction (I := I) (B.family.metric t) β
          (deriv (fun y : ℝ => Φ (y, t)) x) (derivWithin (fun r : ℝ => Z (x, r)) J t) (Φ (x, t))
        + fderiv ℝ (chartChristoffelContraction (I := I) (B.family.metric t) β
            (deriv (fun y : ℝ => Φ (y, t)) x) (Z (x, t))) (Φ (x, t))
          (derivWithin (fun r : ℝ => Φ (x, r)) J t)
        + ∑ k : Fin (Module.finrank ℝ E),
            (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
              (derivWithin (fun r : ℝ => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric r) β
                  i j k (Φ (x, t))) J t)
                * chartCoord (E := E) i (deriv (fun y : ℝ => Φ (y, t)) x)
                * chartCoord (E := E) j (Z (x, t)))
            • DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k with hA2'def
  have hA2 : HasDerivWithinAt
      (fun r : ℝ => chartChristoffelContraction (I := I) (B.family.metric r) β
        (deriv (fun y : ℝ => Φ (y, r)) x) (Z (x, r)) (Φ (x, r))) A2' J t := by
    rw [hA2'def]
    exact hasDerivWithinAt_chartChristoffelContraction
      B.family.metric β _ _ _ _ _ _ huniqJ htJ hRint hPc hQc hRc hjoint
  have hA2d : derivWithin (fun r : ℝ => chartChristoffelContraction (I := I) (B.family.metric r) β
        (deriv (fun y : ℝ => Φ (y, r)) x) (Z (x, r)) (Φ (x, r))) J t = A2' :=
    hA2.derivWithin huniqJt
  have hDxChart_self : trivToE (I := I) β (c.lift x t) ((c.Dx B.family.metric V) x t)
      = deriv (fun y : ℝ => Z (y, t)) x
        + chartChristoffelContraction (I := I) (B.family.metric t) β
            (deriv (fun y : ℝ => Φ (y, t)) x) (Z (x, t)) (Φ (x, t)) :=
    hDxChart.self_of_nhdsWithin htJ
  have hLt : trivToE (I := I) β β (c.Dt B.family.metric J (c.Dx B.family.metric V) x t)
      = (deriv (fun u : ℝ => derivWithin (fun r : ℝ => Z (u, r)) J t) x + A2')
        + chartChristoffelContraction (I := I) (B.family.metric t) β
            (derivWithin (fun r : ℝ => Φ (x, r)) J t)
            (deriv (fun y : ℝ => Z (y, t)) x
              + chartChristoffelContraction (I := I) (B.family.metric t) β
                  (deriv (fun y : ℝ => Φ (y, t)) x) (Z (x, t)) (Φ (x, t)))
            (Φ (x, t)) := by
    have hbase_β : β ∈ (trivializationAt E (TangentSpace I) β).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) β
    have hrep : chartRepAtBase (I := I) β (fun r : ℝ => c.lift x r)
        (fun r : ℝ => (c.Dx B.family.metric V) x r)
        = fun r : ℝ => trivToE (I := I) β (c.lift x r) ((c.Dx B.family.metric V) x r) := rfl
    have hcurve : chartCurve (I := I) β (fun r : ℝ => c.lift x r)
        = fun r : ℝ => Φ (x, r) := rfl
    rw [DifferentialGeometry.Geometry.Flow.CurveShortening.Dt_eq_symmL_chart (c := c) (g := B.family.metric) (J := J)
      (V := c.Dx B.family.metric V) (x := x) (t := t)]
    rw [(trivializationAt E (TangentSpace I) β).continuousLinearMapAt_symmL (R := ℝ) hbase_β]
    rw [hrep, hcurve]
    have hsum : HasDerivWithinAt
        (fun r : ℝ => deriv (fun y : ℝ => Z (y, r)) x
          + chartChristoffelContraction (I := I) (B.family.metric r) β
              (deriv (fun y : ℝ => Φ (y, r)) x) (Z (x, r)) (Φ (x, r)))
        (deriv (fun u : ℝ => derivWithin (fun r : ℝ => Z (u, r)) J t) x + A2') J t :=
      hA1.add hA2
    rw [Filter.EventuallyEq.derivWithin_eq hDxChart hDxChart_self, hsum.derivWithin huniqJt]
    dsimp only
    rw [hDxChart_self]
  let W1 : ℝ → E := fun u : ℝ => derivWithin (fun r : ℝ => Z (u, r)) J t
  let Uc : ℝ → E := fun u : ℝ => derivWithin (fun r : ℝ => Φ (u, r)) J t
  let Yc : ℝ → E := fun u : ℝ => Z (u, t)
  let Sc : ℝ → E := fun u : ℝ => Φ (u, t)
  let W2 : ℝ → E := fun u : ℝ => chartChristoffelContraction (I := I) (B.family.metric t) β
    (Uc u) (Yc u) (Sc u)
  have hΦself : Φ (x, t) = extChartAt I β β := rfl
  have hW1eq : W1 = fun u : ℝ => derivWithin (fun r : ℝ => Z (u, r)) J t := rfl
  have hUceq : Uc = fun u : ℝ => derivWithin (fun r : ℝ => Φ (u, r)) J t := rfl
  have hYceq : Yc = fun u : ℝ => Z (u, t) := rfl
  have hSceq : Sc = fun u : ℝ => Φ (u, t) := rfl
  have hW2eq : W2 = fun u : ℝ => chartChristoffelContraction (I := I) (B.family.metric t) β
      (derivWithin (fun r : ℝ => Φ (u, r)) J t) (Z (u, t)) (Φ (u, t)) := rfl
  have hW1d : HasDerivAt W1 (deriv W1 x) x := by
    have h := DifferentialGeometry.Analysis.hasDerivAt_derivWithin_slice (F := Z) x t huniqJ htJ hcl hZsmooth
    exact h.congr_deriv (DifferentialGeometry.Geometry.Comparison.Variation.Coordinates.mixed_partialFderivWithin_comm
      Z x t huniqJ htJ hcl hZsmooth)
  have hUcd : HasDerivAt Uc (deriv Uc x) x := by
    have h := DifferentialGeometry.Analysis.hasDerivAt_derivWithin_slice (F := Φ) x t huniqJ htJ hcl hΦsmooth
    exact h.congr_deriv (DifferentialGeometry.Geometry.Comparison.Variation.Coordinates.mixed_partialFderivWithin_comm
      Φ x t huniqJ htJ hcl hΦsmooth)
  have hZmem : (x, t) ∈ (univ : Set ℝ) ×ˢ J := ⟨mem_univ x, htJ⟩
  have hmapst : Set.MapsTo (fun u : ℝ => (u, t)) univ ((univ : Set ℝ) ×ˢ J) :=
    fun u _ => ⟨mem_univ u, htJ⟩
  have hsliceY : ContDiffWithinAt ℝ 2 Yc univ x := by
    have hz : ContDiffWithinAt ℝ 2 (fun u : ℝ => (u, t)) univ x := by fun_prop
    have h := (hZsmooth.self_of_nhdsWithin hZmem).comp x hz hmapst
    simpa only [Function.comp_def, Yc] using h
  have hsliceS : ContDiffWithinAt ℝ 2 Sc univ x := by
    have hz : ContDiffWithinAt ℝ 2 (fun u : ℝ => (u, t)) univ x := by fun_prop
    have h := (hΦsmooth.self_of_nhdsWithin hZmem).comp x hz hmapst
    simpa only [Function.comp_def, Sc] using h
  have hYcd : HasDerivAt Yc (deriv Yc x) x :=
    (((hsliceY.differentiableWithinAt (by norm_num)).differentiableAt Filter.univ_mem).hasDerivAt)
  have hScd : HasDerivAt Sc (deriv Sc x) x :=
    (((hsliceS.differentiableWithinAt (by norm_num)).differentiableAt Filter.univ_mem).hasDerivAt)
  set W2' : E := ∑ k : Fin (Module.finrank ℝ E),
      (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ((fderiv ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric t) β i j k) (Sc x) (deriv Sc x)) *
            chartCoord (E := E) i (Uc x) * chartCoord (E := E) j (Yc x)
          + ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric t) β i j k (Sc x) *
            chartCoord (E := E) i (deriv Uc x) * chartCoord (E := E) j (Yc x)
          + ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric t) β i j k (Sc x) *
            chartCoord (E := E) i (Uc x) * chartCoord (E := E) j (deriv Yc x))) •
        DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k with hW2'def
  have hW2d : HasDerivAt W2 W2' x := by
    rw [hW2'def]
    exact DifferentialGeometry.Geometry.Comparison.Variation.Coordinates.hasDerivAt_chartChristoffelContraction
      (I := I) (B.family.metric t) β hUcd hYcd hScd
      (fun i j k => ((chartChristoffel_contDiffOn_interior (I := I) (B.family.metric t) β i j k).contDiffAt
        (isOpen_interior.mem_nhds hRint)).differentiableAt (by norm_num))
  have hLx : trivToE (I := I) β β (c.Dx B.family.metric (c.Dt B.family.metric J V) x t)
      = (deriv W1 x + W2')
        + chartChristoffelContraction (I := I) (B.family.metric t) β
            (deriv Sc x) (W1 x + W2 x) (Sc x) := by
    have hbase_β : β ∈ (trivializationAt E (TangentSpace I) β).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) β
    change trivToE (I := I) β β (covDerivAlong (I := I) (B.family.metric t)
      (fun u : ℝ => c.lift u t) (fun u : ℝ => (c.Dt B.family.metric J V) u t) x) = _
    rw [covDerivAlong_def, (trivializationAt E (TangentSpace I) β).continuousLinearMapAt_symmL
      (R := ℝ) hbase_β]
    rw [ParallelTransport.chartCovDerivAlong_def]
    have hcurve : chartCurve (I := I) (c.lift x t) (fun u : ℝ => c.lift u t) = Sc := rfl
    have hWu : (fun u : ℝ => chartRepAt (I := I) (fun u : ℝ => c.lift u t)
          (fun u : ℝ => (c.Dt B.family.metric J V) u t) x u) =ᶠ[𝓝 x] (W1 + W2) := by
      filter_upwards [hDtChart] with u hu
      exact hu
    have hWu_self : chartRepAt (I := I) (fun u : ℝ => c.lift u t)
        (fun u : ℝ => (c.Dt B.family.metric J V) u t) x x = W1 x + W2 x :=
      hWu.self_of_nhds
    rw [hcurve, Filter.EventuallyEq.deriv_eq hWu, hWu_self, (hW1d.add hW2d).deriv]
  have hγx : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun u : ℝ => c.lift u t) x :=
    (contMDiffWithinAt_univ.mp
      (c.space_slice_contMDiffWithinAt (I := I) J hc x t htJ)).mdifferentiableAt (by norm_num)
  have hXcoord : trivToE (I := I) β β (c.X x t) = deriv Sc x := by
    have h := DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
      hγx β (mem_chart_source H β)
    rw [fderiv_apply_one_eq_deriv] at h
    exact h
  have hVcoord : trivToE (I := I) β β (V x t) = Yc x := rfl
  have hvelCoord : trivToE (I := I) β β (c.velocity J x t) = Uc x := by
    have hγc : ContinuousWithinAt (fun r : ℝ => c.lift x r) J t :=
      (c.time_slice_contMDiffWithinAt (I := I) J hc x t htJ).continuousWithinAt
    have hγJ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I (fun r : ℝ => c.lift x r) J t :=
      (c.time_slice_contMDiffWithinAt (I := I) J hc x t htJ).mdifferentiableWithinAt (by norm_num)
    have h := DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.chartCoord_mfderivWithin_along_curve_eq_fderivWithin
      (I := I) (γ := fun r : ℝ => c.lift x r) (J := J) (t₀ := t) (α := β) hγJ hγc
      (by rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]; exact huniqJt)
      (mem_chart_source H β)
    exact h
  have hRv : trivToE (I := I) β β (DifferentialGeometry.Geometry.Flow.CurveShortening.connectionVariation B.family J t β (c.X x t) (V x t))
      = ∑ k : Fin (Module.finrank ℝ E),
          (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            (derivWithin (fun r : ℝ => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric r) β i j k
                (Sc x)) J t)
              * chartCoord (E := E) i (deriv Sc x) * chartCoord (E := E) j (Yc x))
          • DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k := by
    rw [hJ, trivToE_connectionVariation (I := I) (M := M) B hsu hwindow β t ht (c.X x t) (V x t),
      hXcoord]
  have hRt : trivToE (I := I) β β
        (DifferentialGeometry.Geometry.Flow.CurveShortening.riemannVector B.family t β (c.velocity J x t) (c.X x t) (V x t))
      = DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) β
          (chartRiemannCLM (I := I) (B.family.metric t) β
            ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) β).symm (Uc x))
            ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) β).symm (deriv Sc x))
            ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) β).symm (Yc x))) := by
    have hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
        (leviCivitaConnection (I := I) (B.family.metric t)) ∞ :=
      leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) (B.family.metric t)
    have hvec : DifferentialGeometry.Geometry.Flow.CurveShortening.riemannVector B.family t β (c.velocity J x t) (c.X x t) (V x t)
        = riemannOp (leviCivitaConnection (I := I) (B.family.metric t)) β
            (c.velocity J x t) (c.X x t) (V x t) := by
      change connectionRiemannCurvatureField (B.family.connection t)
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) β ((trivializationAt E (TangentSpace I) β).continuousLinearMapAt Real β (c.velocity J x t)))
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) β ((trivializationAt E (TangentSpace I) β).continuousLinearMapAt Real β (c.X x t)))
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) β ((trivializationAt E (TangentSpace I) β).continuousLinearMapAt Real β (V x t))) β = _
      exact connectionRiemannCurvatureField_tangentConst_eq_riemannOp (I := I)
        (cov := leviCivitaConnection (I := I) (B.family.metric t)) hcov β (c.velocity J x t) (c.X x t) (V x t)
    have hbasis := DifferentialGeometry.Geometry.Connection.chartRiemannBasisIdentity_LeviCivita
      (I := I) (B.family.metric t) β
    have hclm := DifferentialGeometry.Geometry.Connection.riemannOp_eq_chartRiemannCLM_apply_of_basis_identity
      (I := I) (B.family.metric t) β hbasis
    have hvelT : c.velocity J x t = (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) β).symm (Uc x) := by
      apply (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) β).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv_apply, ← trivToE_basepoint (I := I) β]
      exact hvelCoord
    have hXT : c.X x t = (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) β).symm (deriv Sc x) := by
      apply (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) β).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv_apply, ← trivToE_basepoint (I := I) β]
      exact hXcoord
    have hVT : V x t = (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) β).symm (Yc x) := by
      apply (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) β).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv_apply, ← trivToE_basepoint (I := I) β]
    rw [hvec, hclm, hvelT, hXT, hVT, trivToE_basepoint,
      DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv_apply]
  have hRint' : Sc x ∈ interior (extChartAt I β).target := hRint
  have hcurv := DifferentialGeometry.Geometry.Comparison.Variation.Coordinates.curvPart_eq_chartRiemannCLM
    (I := I) (B.family.metric t) β (Uc x) (deriv Sc x) (Yc x)
  have hfd1 := DifferentialGeometry.Geometry.Curvature.chartChristoffelContraction_fderiv_apply
    (I := I) (B.family.metric t) β (Sc x) hRint' (deriv Sc x) (Yc x) (Uc x)
  have hScself : Sc x = extChartAt I β β := rfl
  have hA2short : A2' =
      chartChristoffelContraction (I := I) (B.family.metric t) β
        (deriv Uc x) (Yc x) (Sc x)
      + chartChristoffelContraction (I := I) (B.family.metric t) β
        (deriv Sc x) (W1 x) (Sc x)
      + fderiv ℝ (chartChristoffelContraction (I := I) (B.family.metric t) β
          (deriv Sc x) (Yc x)) (Sc x) (Uc x)
      + ∑ k : Fin (Module.finrank ℝ E),
          (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            (derivWithin (fun r : ℝ => ChartBridge.Christoffel.chartChristoffel (I := I) (B.family.metric r) β
                i j k (Sc x)) J t)
              * chartCoord (E := E) i (deriv Sc x) * chartCoord (E := E) j (Yc x))
          • DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k := hA2'def
  have hLtshort : trivToE (I := I) β β (c.Dt B.family.metric J (c.Dx B.family.metric V) x t)
      = (deriv W1 x + A2')
        + chartChristoffelContraction (I := I) (B.family.metric t) β
            (Uc x) (deriv Yc x +
              chartChristoffelContraction (I := I) (B.family.metric t) β
                (deriv Sc x) (Yc x) (Sc x)) (Sc x) := hLt
  have hkey : trivToE (I := I) β β (c.Dt B.family.metric J (c.Dx B.family.metric V) x t)
      = trivToE (I := I) β β (c.Dx B.family.metric (c.Dt B.family.metric J V) x t)
        + trivToE (I := I) β β (DifferentialGeometry.Geometry.Flow.CurveShortening.riemannVector B.family t β (c.velocity J x t) (c.X x t) (V x t))
        + trivToE (I := I) β β (DifferentialGeometry.Geometry.Flow.CurveShortening.connectionVariation B.family J t β (c.X x t) (V x t)) := by
    rw [hLtshort, hLx, hRt, hRv, ← hcurv, hA2short, hW2'def, hfd1]
    rw [ParallelTransport.contraction_add_right, ParallelTransport.contraction_add_right]
    simp only [W2, hScself, chartChristoffelContraction_def,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, add_smul, sub_smul]
    abel_nf
  have hbase_β : β ∈ (trivializationAt E (TangentSpace I) β).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) β
  have hfinal : trivToE (I := I) β β
        (c.Dt B.family.metric J (c.Dx B.family.metric V) x t -
          c.Dx B.family.metric (c.Dt B.family.metric J V) x t)
      = trivToE (I := I) β β
          (DifferentialGeometry.Geometry.Flow.CurveShortening.riemannVector B.family t β (c.velocity J x t) (c.X x t) (V x t) +
            DifferentialGeometry.Geometry.Flow.CurveShortening.connectionVariation B.family J t β (c.X x t) (V x t)) := by
    rw [map_sub, map_add, hkey]
    abel
  have hgoal := congrArg ((trivializationAt E (TangentSpace I) β).symmL ℝ β) hfinal
  simp only [map_sub, map_add,
    (trivializationAt E (TangentSpace I) β).symmL_continuousLinearMapAt (R := ℝ) hbase_β] at hgoal
  exact hgoal

namespace CurveMap

end CurveMap

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]
variable [hBoundary : I.Boundaryless] {D : Analysis.TimeInterval.RealTimeInterval} {a b s u : ℝ}
include hBoundary

omit [SigmaCompactSpace M] in
theorem connectionVariation_congr_set
    (B : RicciBackground (I := I) (M := M) D a b)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (t : ℝ) (ht : t ∈ Icc s u) (p : M) (A V : TangentSpace I p) :
    DifferentialGeometry.Geometry.Flow.CurveShortening.connectionVariation B.family (Icc s u) t p A V =
      DifferentialGeometry.Geometry.Flow.CurveShortening.connectionVariation B.family (Icc a b) t p A V := by
  have hderiv : derivWithin
      (fun r : ℝ => B.family.connection r (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) p ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt Real p V)) p A)
      (Icc s u) t = derivWithin
      (fun r : ℝ => B.family.connection r (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) p ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt Real p V)) p A)
      (Icc a b) t := by
    rw [(hasDerivWithinAt_spatialConnection B t (hwindow ht) p A V).mono hwindow |>.derivWithin
        (uniqueDiffOn_Icc hsu t ht),
      (hasDerivWithinAt_spatialConnection B t (hwindow ht) p A V).derivWithin
        (uniqueDiffOn_Icc B.lt t (hwindow ht))]
  unfold DifferentialGeometry.Geometry.Flow.CurveShortening.connectionVariation
  rw [hderiv]

omit [SigmaCompactSpace M] in
theorem rfs_csf_connection_of_subset
    (B : RicciBackground (I := I) (M := M) D a b)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (t : ℝ) (ht : t ∈ Icc s u) (p : M) (A V Z : TangentSpace I p) :
    (B.family.metric t).inner p (DifferentialGeometry.Geometry.Flow.CurveShortening.connectionVariation B.family (Icc s u) t p A V) Z =
      -DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci B.family t p A V Z - DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci B.family t p V A Z +
        DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci B.family t p Z A V := by
  rw [connectionVariation_congr_set B hsu hwindow t ht p A V]
  exact rfs_csf_connection B t (hwindow ht) p A V Z

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

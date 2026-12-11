module

public import DifferentialGeometry.Analysis.Calculus.Compactness.SmoothMap
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.Defs
public import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition
public import DifferentialGeometry.Geometry.Exponential.NormalBall.Chart

public section

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart


open Filter _root_.Topology
open scoped _root_.Manifold ContDiff _root_.Bundle

variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

omit [CompleteSpace E] in
theorem exists_chart_metric_limit_subsequence
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd)
    (c : ∀ k : Nat, (X.obj k).M)
    {U : Set E} (hU : IsOpen U)
    (hsub : ∀ k,
      U ⊆ Metric.ball (0 : E)
        (d.ratio * hd.mu (hd.dist k (c k) (X.obj k).basepoint))) :
    ∃ (phi : Nat → Nat)
        (gInf : E → (E →L[Real] E →L[Real] Real)),
      StrictMono phi ∧
      ContDiffOn Real (⊤ : ℕ∞) gInf U ∧
      Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U
        (fun k => d.chartMetric (phi k) (c (phi k))) gInf ∧
      ∀ z ∈ U, ∀ v : E,
        (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf z v v ∧
          gInf z v v ≤ 2 * ‖v‖ ^ 2 := by
  apply Analysis.Calculus.Compactness.exists_smooth_bilinear_form_limit_subsequence_on hU (fun k => d.chartMetric k (c k))
  · intro k
    let : TopologicalSpace (X.obj k).M := (X.obj k).topology
    let : ChartedSpace H (X.obj k).M := (X.obj k).charted
    let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    let : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    have hrad :
        U ⊆ Metric.ball (0 : E) (d.chart k (c k)).radius := by
      simpa only [d.radius_eq k (c k)] using hsub k
    simpa only [BoundedGeometryNormalChartData.chartMetric] using
      (d.chart k (c k)).metric_cont_diff_on (X.obj k).metric hU
        ((d.chart k (c k)).smooth_to.mono hrad)
  · intro p K hK hKU
    refine ⟨d.metricC p, ?_⟩
    intro k z hz
    let : TopologicalSpace (X.obj k).M := (X.obj k).topology
    let : ChartedSpace H (X.obj k).M := (X.obj k).charted
    let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    let : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    have hrad :
        U ⊆ Metric.ball (0 : E) (d.chart k (c k)).radius := by
      simpa only [d.radius_eq k (c k)] using hsub k
    simpa only [BoundedGeometryNormalChartData.chartMetric] using
      d.metric_deriv k p (c k) z (hrad (hKU hz))
  · intro k z hz v
    let : TopologicalSpace (X.obj k).M := (X.obj k).topology
    let : ChartedSpace H (X.obj k).M := (X.obj k).charted
    let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    let : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    have hrad :
        U ⊆ Metric.ball (0 : E) (d.chart k (c k)).radius := by
      simpa only [d.radius_eq k (c k)] using hsub k
    simpa only [BoundedGeometryNormalChartData.chartMetric] using
      d.metric_equiv k (c k) z (hrad hz) v

omit [CompleteSpace E] in
theorem exists_finite_chart_metric_limit_subsequence
    {ι : Type*} [Fintype ι]
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd)
    (c : ι → ∀ k : Nat, (X.obj k).M)
    {U : Set E} (hU : IsOpen U)
    (hsub : ∀ k i,
      U ⊆ Metric.ball (0 : E)
        (d.ratio * hd.mu (hd.dist k (c i k) (X.obj k).basepoint))) :
    ∃ (phi : Nat → Nat)
        (gInf : E → (ι → (E →L[Real] E →L[Real] Real))),
      StrictMono phi ∧
      ContDiffOn Real (⊤ : ℕ∞) gInf U ∧
      Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U
        (fun k z i ↦ d.chartMetric (phi k) (c i (phi k)) z) gInf ∧
      ∀ z ∈ U, ∀ i v,
        (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf z i v v ∧
          gInf z i v v ≤ 2 * ‖v‖ ^ 2 := by
  classical
  let gLocal : Nat → E → (ι → (E →L[Real] E →L[Real] Real)) :=
    fun k z i ↦ d.chartMetric k (c i k) z
  have hsmoothComp : ∀ k i,
      ContDiffOn Real (⊤ : ℕ∞) (fun z ↦ gLocal k z i) U := by
    intro k i
    let : TopologicalSpace (X.obj k).M := (X.obj k).topology
    let : ChartedSpace H (X.obj k).M := (X.obj k).charted
    let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    let : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    have hrad :
        U ⊆ Metric.ball (0 : E) (d.chart k (c i k)).radius := by
      simpa only [d.radius_eq k (c i k)] using hsub k i
    simpa only [gLocal, BoundedGeometryNormalChartData.chartMetric] using
      (d.chart k (c i k)).metric_cont_diff_on (X.obj k).metric hU
        ((d.chart k (c i k)).smooth_to.mono hrad)
  have hstep : ∀ i (τ : Nat → Nat), StrictMono τ →
      ∃ (σ : Nat → Nat) (gInf : E → (E →L[Real] E →L[Real] Real)),
        StrictMono σ ∧
        Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U
          (fun n z => gLocal (τ (σ n)) z i) gInf ∧
        ContDiffOn Real (⊤ : ℕ∞) gInf U ∧
        ∀ z ∈ U, ∀ v : E,
          (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf z v v ∧
            gInf z v v ≤ 2 * ‖v‖ ^ 2 := by
    intro i τ _
    obtain ⟨σ, gInf, hσ, hgInf, hconv, hbounds⟩ :=
      Analysis.Calculus.Compactness.exists_smooth_bilinear_form_limit_subsequence_on hU
        (fun n z => gLocal (τ n) z i)
        (fun n => hsmoothComp (τ n) i)
        (fun r K _hK hKU => ⟨d.metricC r, fun n x hx => by
          let : TopologicalSpace (X.obj (τ n)).M := (X.obj (τ n)).topology
          let : ChartedSpace H (X.obj (τ n)).M := (X.obj (τ n)).charted
          let : IsManifold I ∞ (X.obj (τ n)).M := (X.obj (τ n)).smooth
          let : T2Space (TangentBundle I (X.obj (τ n)).M) :=
            (X.obj (τ n)).t2TangentBundle
          have hrad :
              U ⊆ Metric.ball (0 : E)
                (d.chart (τ n) (c i (τ n))).radius := by
            simpa only [d.radius_eq (τ n) (c i (τ n))] using hsub (τ n) i
          simpa only [gLocal, BoundedGeometryNormalChartData.chartMetric] using
            d.metric_deriv (τ n) r (c i (τ n)) x (hrad (hKU hx))⟩)
        (1 / 2) 2
        (fun n z hz v => by
          let : TopologicalSpace (X.obj (τ n)).M := (X.obj (τ n)).topology
          let : ChartedSpace H (X.obj (τ n)).M := (X.obj (τ n)).charted
          let : IsManifold I ∞ (X.obj (τ n)).M := (X.obj (τ n)).smooth
          let : T2Space (TangentBundle I (X.obj (τ n)).M) :=
            (X.obj (τ n)).t2TangentBundle
          have hrad :
              U ⊆ Metric.ball (0 : E)
                (d.chart (τ n) (c i (τ n))).radius := by
            simpa only [d.radius_eq (τ n) (c i (τ n))] using hsub (τ n) i
          simpa only [gLocal, BoundedGeometryNormalChartData.chartMetric] using
            d.metric_equiv (τ n) (c i (τ n)) z (hrad hz) v)
    exact ⟨σ, gInf, hσ, hconv, hgInf, hbounds⟩
  obtain ⟨ψ, hψ, hconv⟩ := Analysis.Calculus.MapConvergence.exists_cInf_finite (fun _ : ι => U)
    (fun i k z => gLocal k z i)
    (fun i f => ContDiffOn Real (⊤ : ℕ∞) f U ∧
      ∀ z ∈ U, ∀ v : E,
        (1 / 2 : Real) * ‖v‖ ^ 2 ≤ f z v v ∧ f z v v ≤ 2 * ‖v‖ ^ 2)
    hstep
  let gInf : E → (ι → (E →L[Real] E →L[Real] Real)) :=
    fun z i => Classical.choose (hconv i) z
  have hginf (i : ι) :
      Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U (fun n z => gLocal (ψ n) z i) (fun z => gInf z i) ∧
      ContDiffOn Real (⊤ : ℕ∞) (fun z => gInf z i) U ∧
      ∀ z ∈ U, ∀ v : E,
        (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf z i v v ∧
          gInf z i v v ≤ 2 * ‖v‖ ^ 2 :=
    Classical.choose_spec (hconv i)
  have hginf_smooth : ContDiffOn Real (⊤ : ℕ∞) gInf U :=
    contDiffOn_pi.mpr fun i => (hginf i).2.1
  have hconv_all : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U
      (fun n z i => gLocal (ψ n) z i) gInf :=
    Analysis.Calculus.MapConvergence.mapCInfConvergence_pi hU (fun i => (hginf i).1)
      (fun i n => hsmoothComp (ψ n) i) (fun i => (hginf i).2.1)
  refine ⟨ψ, gInf, hψ, hginf_smooth, ?_, ?_⟩
  · simpa only [gLocal] using hconv_all
  · intro z hz i v
    exact (hginf i).2.2 z hz v



end DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart

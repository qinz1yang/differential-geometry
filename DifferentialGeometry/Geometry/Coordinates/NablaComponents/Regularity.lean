module

public import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
public import DifferentialGeometry.Geometry.Connection.Coordinates.CovariantDerivativeRealization
public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.WithinSmoothness
public import DifferentialGeometry.Geometry.Operator.CovariantTensor

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Coordinates

open _root_.Bundle Manifold Set DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated
open scoped Manifold _root_.Topology ContDiff BigOperators

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Coordinates.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

omit [T2Space M] [I.Boundaryless] in
private lemma local_frame_eq_chart
    (α : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (i : Fin (Module.finrank Real E)) :
    (trivializationAt E (TangentSpace I) α).localFrame (Analysis.Multilinear.Coordinates.chartModelBasis E) i x =
      chartBasisVecFiber (I := I) α i x := by
  rw [(trivializationAt E (TangentSpace I) α).localFrame_apply_of_mem_baseSet
    (Analysis.Multilinear.Coordinates.chartModelBasis E) hx]
  rw [Bundle.Trivialization.basisAt, Module.Basis.map_apply]
  change ((trivializationAt E (TangentSpace I) α).linearEquivAt Real x hx).symm
      (Analysis.Multilinear.Coordinates.chartModelBasis E i) =
    (trivializationAt E (TangentSpace I) α).symmL Real x (Analysis.Multilinear.Coordinates.chartModelBasis E i)
  rw [(trivializationAt E (TangentSpace I) α).symmL_apply hx]
  rfl

private lemma local_chr_eq_chart
    (g : SmoothRiemannianMetric I M) (α : M)
    {x : M} (hx : x ∈ chartLeviCivitaGoodSet (I := I) α)
    (i j k : Fin (Module.finrank Real E)) :
    let e := trivializationAt E (TangentSpace I) α
    let frame := e.localFrame (Analysis.Multilinear.Coordinates.chartModelBasis E)
    let hframe := e.isLocalFrameOn_localFrame_baseSet I (1 : WithTop ℕ∞)
      (Analysis.Multilinear.Coordinates.chartModelBasis E)
    Connection.christoffelSymbolInFrame (metricCov (I := I) g) frame hframe x i j k =
      ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k (extChartAt I α x) := by
  dsimp
  let e := trivializationAt E (TangentSpace I) α
  let frame := e.localFrame (Analysis.Multilinear.Coordinates.chartModelBasis E)
  let hframe := e.isLocalFrameOn_localFrame_baseSet I (1 : WithTop ℕ∞)
    (Analysis.Multilinear.Coordinates.chartModelBasis E)
  have hxbase : x ∈ e.baseSet := by
    simpa only [e] using chartLeviCivitaGoodSet_mem_baseSet (I := I) hx
  have hcov :
      (metricCov (I := I) g) (frame j) x (frame i x) =
        ∑ l : Fin (Module.finrank Real E),
          ChartBridge.Christoffel.chartChristoffel (I := I) g α i j l (extChartAt I α x) •
            frame l x := by
    have hframe_diff :=
      (hframe.contMDiffAt e.open_baseSet hxbase j).mdifferentiableAt (by simp)
    have hchart_diff :=
      chartBasisVec_alpha_mdifferentiableAt (I := I) α j hx
    have hev :
        (fun y : M => frame j y) =ᶠ[𝓝 x]
          (fun y : M => chartBasisVecFiber (I := I) α j y) := by
      filter_upwards [e.open_baseSet.mem_nhds hxbase] with y hy
      exact local_frame_eq_chart (I := I) α hy j
    have hcov_congr :
        (metricCov (I := I) g).toFun (frame j) x =
          (leviCivitaConnection (I := I) g).toFun
            (fun y : M => chartBasisVecFiber (I := I) α j y) x := by
      change
        (leviCivitaConnection (I := I) g).toFun (frame j) x =
          (leviCivitaConnection (I := I) g).toFun
            (fun y : M => chartBasisVecFiber (I := I) α j y) x
      exact
        (leviCivitaConnection (I := I) g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
          hframe_diff hchart_diff Filter.univ_mem hev
    calc
      (metricCov (I := I) g) (frame j) x (frame i x) =
          (leviCivitaConnection (I := I) g).toFun
            (fun y : M => chartBasisVecFiber (I := I) α j y) x
            (frame i x) :=
        congrArg (fun L => L (frame i x)) hcov_congr
      _ = (leviCivitaConnection (I := I) g).toFun
            (fun y : M => chartBasisVecFiber (I := I) α j y) x
            (chartBasisVecFiber (I := I) α i x) := by
        have hi : frame i x = chartBasisVecFiber (I := I) α i x := by
          simpa only [frame, e] using local_frame_eq_chart (I := I) α hxbase i
        rw [hi]
      _ = ∑ l : Fin (Module.finrank Real E),
            ChartBridge.Christoffel.chartChristoffel (I := I) g α i j l (extChartAt I α x) •
              chartBasisVecFiber (I := I) α l x :=
        leviCivitaConnection_chartBasisVec_alpha_basis_apply (I := I) g α i j hx
      _ = ∑ l : Fin (Module.finrank Real E),
            ChartBridge.Christoffel.chartChristoffel (I := I) g α i j l (extChartAt I α x) •
              frame l x := by
        refine Finset.sum_congr rfl fun l _ => ?_
        have hl : frame l x = chartBasisVecFiber (I := I) α l x := by
          simpa only [frame, e] using local_frame_eq_chart (I := I) α hxbase l
        rw [hl]
  have hcoeff (l : Fin (Module.finrank Real E)) :
      hframe.coeff k x (frame l x) = if l = k then 1 else 0 := by
    rw [hframe.coeff_apply_of_mem hxbase]
    change
      ((hframe.toBasisAt hxbase).repr
        (e.localFrame (Analysis.Multilinear.Coordinates.chartModelBasis E) l x)) k =
          if l = k then 1 else 0
    rw [← hframe.toBasisAt_coe hxbase l]
    rw [(hframe.toBasisAt hxbase).repr_self]
    simp [Finsupp.single_apply]
  change Connection.christoffelSymbolInFrame (metricCov (I := I) g) frame hframe x i j k =
    ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k (extChartAt I α x)
  rw [Connection.christoffelSymbolInFrame_eval, hcov, map_sum]
  simp only [map_smul, hcoeff]
  simp

theorem contMDiffWithinAt_metricNabla_chartComponents
    {s : ℕ}
    (g : Real → SmoothRiemannianMetric I M)
    (A : Real → TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    {J : Set Real}
    (x₀ : M)
    (hgram : ∀ i j : Fin (Module.finrank Real E),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hA : ∀ (L : Fin s → Fin (Module.finrank Real E)) {t : Real}, t ∈ J →
      ContMDiffWithinAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M =>
          A p.1 p.2
            (fun a : Fin s => chartBasisVecFiber (I := I) x₀ (L a) p.2))
        (J ×ˢ (Set.univ : Set M)) (t, x₀))
    (K : Fin (s + 1) → Fin (Module.finrank Real E))
    {t : Real} (ht : t ∈ J) :
    ContMDiffWithinAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M =>
        metricNabla0S (I := I) (g p.1) (A p.1) p.2
          (fun a : Fin (s + 1) =>
            chartBasisVecFiber (I := I) x₀ (K a) p.2))
      (J ×ˢ (Set.univ : Set M)) (t, x₀) := by
  classical
  have hprod_open_nhds {S U : Set M} (hS : IsOpen S) (hx : x₀ ∈ S) (_hSU : S ⊆ U)
      (J : Set Real) (t : Real) :
      J ×ˢ S ∈ 𝓝[J ×ˢ U] ((t, x₀) : Real × M) := by
    rw [mem_nhdsWithin_prod_iff]
    exact ⟨J, self_mem_nhdsWithin, S,
      mem_nhdsWithin_of_mem_nhds (hS.mem_nhds hx),
      fun p hp => hp⟩
  let e := trivializationAt E (TangentSpace I) x₀
  let frame := e.localFrame (Analysis.Multilinear.Coordinates.chartModelBasis E)
  let hframeInf := e.isLocalFrameOn_localFrame_baseSet I (∞ : WithTop ℕ∞)
    (Analysis.Multilinear.Coordinates.chartModelBasis E)
  let hframe₁ := e.isLocalFrameOn_localFrame_baseSet I (1 : WithTop ℕ∞)
    (Analysis.Multilinear.Coordinates.chartModelBasis E)
  let chr : Real → M → Fin (Module.finrank Real E) →
      Fin (Module.finrank Real E) → Fin (Module.finrank Real E) → Real :=
    fun r y => Connection.christoffelSymbolInFrame (metricCov (I := I) (g r))
      frame hframe₁ y
  have hxbase : x₀ ∈ e.baseSet := by
    simp [e]
  have hG := DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.chartGramFamilySmoothWithinOn_of_contMDiffOn (I := I) g x₀ hgram
  have hchr : ∀ i j l : Fin (Module.finrank Real E),
      ContMDiffWithinAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => chr p.1 p.2 i j l)
        (J ×ˢ e.baseSet) (t, x₀) := by
    intro i j l
    have hchart := DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.chartChristoffel_comp_extChartAt_contMDiffWithinAt (I := I) g x₀ hG i j l ht
      (mem_chart_source H x₀)
    have hchart' :
        ContMDiffWithinAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
          (fun p : Real × M =>
            ChartBridge.Christoffel.chartChristoffel (I := I) (g p.1) x₀ i j l
              (extChartAt I x₀ p.2))
          (J ×ˢ e.baseSet) (t, x₀) := by
      simpa only [e, trivializationAt_baseSet_eq_chartAt_source] using hchart
    have hgood :
        J ×ˢ chartLeviCivitaGoodSet (I := I) x₀ ∈
          𝓝[J ×ˢ e.baseSet] ((t, x₀) : Real × M) := by
      apply hprod_open_nhds
        (chartLeviCivitaGoodSet_isOpen (I := I) x₀)
        (self_mem_chartLeviCivitaGoodSet (I := I) x₀)
      · intro y hy
        simpa [e] using chartLeviCivitaGoodSet_mem_baseSet (I := I) hy
    have heq :
        (fun p : Real × M => chr p.1 p.2 i j l) =ᶠ[
          𝓝[J ×ˢ e.baseSet] ((t, x₀) : Real × M)]
        (fun p : Real × M =>
          ChartBridge.Christoffel.chartChristoffel (I := I) (g p.1) x₀ i j l
            (extChartAt I x₀ p.2)) := by
      filter_upwards [hgood] with p hp
      change Connection.christoffelSymbolInFrame (metricCov (I := I) (g p.1)) frame hframe₁
          p.2 i j l =
        ChartBridge.Christoffel.chartChristoffel (I := I) (g p.1) x₀ i j l (extChartAt I x₀ p.2)
      simpa only [frame, hframe₁] using
        (local_chr_eq_chart (I := I) (g p.1) x₀ hp.2 i j l)
    exact hchart'.congr_of_eventuallyEq heq
      (heq.self_of_nhdsWithin ⟨ht, hxbase⟩)
  have hbase : ∀ L : Fin s → Fin (Module.finrank Real E),
      ContMDiffWithinAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => frameComp0S (I := I) (A p.1) frame p.2 L)
        (J ×ˢ e.baseSet) (t, x₀) := by
    intro L
    have hA' := (hA L ht).mono
      (Set.prod_mono (Set.Subset.refl J) (Set.subset_univ e.baseSet))
    apply hA'.congr
    · intro p hp
      simp only [frameComp0S]
      congr 1
      funext a
      exact local_frame_eq_chart (I := I) x₀ hp.2 (L a)
    · simp only [frameComp0S]
      congr 1
      funext a
      exact local_frame_eq_chart (I := I) x₀ hxbase (L a)
  have hext := contMDiffWithinAt_partial_mvfderiv_apply (I := I) e.open_baseSet ht hxbase
    (hF := hbase (Fin.tail K))
    (hX := hframeInf.contMDiffAt e.open_baseSet hxbase (K 0))
  have hsum :
      ContMDiffWithinAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M =>
          ∑ q : Fin s, ∑ l : Fin (Module.finrank Real E),
            chr p.1 p.2 (K 0) (Fin.tail K q) l *
              frameComp0S (I := I) (A p.1) frame p.2
                (Function.update (Fin.tail K) q l))
        (J ×ˢ e.baseSet) (t, x₀) := by
    refine ContMDiffWithinAt.sum fun q _ =>
      ContMDiffWithinAt.sum fun l _ => ?_
    exact (hchr (K 0) (Fin.tail K q) l).mul
      (hbase (Function.update (Fin.tail K) q l))
  have hstep := hext.sub hsum
  have hcov :
      ContMDiffWithinAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M =>
          covDerivStepComp
            (frameDirectionalDerivatives (I := I) frame
              (fun y : M => frameComp0S (I := I) (A p.1) frame y) p.2)
            (chr p.1 p.2)
            (frameComp0S (I := I) (A p.1) frame p.2) K)
        (J ×ˢ e.baseSet) (t, x₀) := by
    simpa only [covDerivStepComp, frameDirectionalDerivatives] using hstep
  have hintrinsic :
      ContMDiffWithinAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M =>
          metricNabla0S (I := I) (g p.1) (A p.1) p.2
            (fun a : Fin (s + 1) =>
              chartBasisVecFiber (I := I) x₀ (K a) p.2))
        (J ×ˢ e.baseSet) (t, x₀) := by
    apply hcov.congr
    · intro p hp
      have hbridge := covDerivStepComp_frameComp_eq
        (I := I) (metricCov (I := I) (g p.1)) (A p.1)
        (metricNabla0S (I := I) (g p.1) (A p.1))
        (totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H) (I := I)
          (M := M) s (metricCov (I := I) (g p.1)) (A p.1) _)
        frame hframe₁ e.open_baseSet hp.2 K
      calc
        metricNabla0S (I := I) (g p.1) (A p.1) p.2
            (fun a => chartBasisVecFiber (I := I) x₀ (K a) p.2) =
            metricNabla0S (I := I) (g p.1) (A p.1) p.2
              (frameTuple (I := I) frame p.2 K) := by
          congr 1
          funext a
          exact (local_frame_eq_chart (I := I) x₀ hp.2 (K a)).symm
        _ = covDerivStepComp
            (frameDirectionalDerivatives (I := I) frame
              (fun y : M => frameComp0S (I := I) (A p.1) frame y) p.2)
            (chr p.1 p.2)
            (frameComp0S (I := I) (A p.1) frame p.2) K := by
          simpa only [chr] using hbridge.symm
    · have hbridge := covDerivStepComp_frameComp_eq
        (I := I) (metricCov (I := I) (g t)) (A t)
        (metricNabla0S (I := I) (g t) (A t))
        (totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H) (I := I)
          (M := M) s (metricCov (I := I) (g t)) (A t) _)
        frame hframe₁ e.open_baseSet hxbase K
      calc
        metricNabla0S (I := I) (g t) (A t) x₀
            (fun a => chartBasisVecFiber (I := I) x₀ (K a) x₀) =
            metricNabla0S (I := I) (g t) (A t) x₀
              (frameTuple (I := I) frame x₀ K) := by
          congr 1
          funext a
          exact (local_frame_eq_chart (I := I) x₀ hxbase (K a)).symm
        _ = covDerivStepComp
            (frameDirectionalDerivatives (I := I) frame
              (fun y : M => frameComp0S (I := I) (A t) frame y) x₀)
            (chr t x₀)
            (frameComp0S (I := I) (A t) frame x₀) K := by
          simpa only [chr] using hbridge.symm
  exact hintrinsic.mono_of_mem_nhdsWithin
    (hprod_open_nhds e.open_baseSet hxbase (Set.subset_univ e.baseSet) J t)
end DifferentialGeometry.Geometry.Coordinates

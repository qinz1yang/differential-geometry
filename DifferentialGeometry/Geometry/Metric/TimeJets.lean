import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
import DifferentialGeometry.Geometry.TensorField.Evaluation
import DifferentialGeometry.Geometry.TensorField.Defs
import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Basis
import DifferentialGeometry.Geometry.Coordinates.Frame.Chart
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Set.Prod

noncomputable section

open Bundle Filter Set DifferentialGeometry
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.Geometry.Metric

namespace TimeJets

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem derivWithin_time_eq_fderivWithin
    {f : ℝ × E → F} {J : Set ℝ} {V : Set E}
    (hJ : UniqueDiffOn ℝ J) (hf : ContDiffOn ℝ ∞ f (J ×ˢ V))
    {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ V) :
    derivWithin (fun s => f (s, x)) J t =
      fderivWithin ℝ f (J ×ˢ V) (t, x) (1, 0) := by
  have hd := (hf.differentiableOn (by simp) (t, x) ⟨ht, hx⟩).hasFDerivWithinAt
  have hparam : HasDerivWithinAt (fun s : ℝ => (s, x)) (1, 0) J t :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)).hasDerivWithinAt
  have hmaps : MapsTo (fun s : ℝ => (s, x)) J (J ×ˢ V) := fun _ hs => ⟨hs, hx⟩
  exact (hd.comp_hasDerivWithinAt t hparam hmaps).derivWithin (hJ t ht)

private theorem contDiffOn_iteratedDerivWithin_time
    {f : ℝ × E → F} {J : Set ℝ} {V : Set E}
    (hJ : UniqueDiffOn ℝ J) (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f (J ×ˢ V)) (k : ℕ) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × E => iteratedDerivWithin k (fun s => f (s, q.2)) J q.1)
      (J ×ˢ V) := by
  induction k with
  | zero => simpa only [iteratedDerivWithin_zero] using hf
  | succ k hk =>
    have hd := (hk.fderivWithin (hJ.prod hV.uniqueDiffOn) (m := ∞) (by simp)).clm_apply
      (contDiffOn_const (c := (1, (0 : E))))
    apply hd.congr
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    rw [iteratedDerivWithin_succ]
    exact derivWithin_time_eq_fderivWithin hJ hk ht hx

end TimeJets

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E]
  {g : ℝ → SmoothRiemannianMetric I M} {c b : ℝ}

omit [I.Boundaryless] in
private theorem metricTensorField_contDiffOn_time
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (⟨q.2, (g q.1).inner q.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc c b ×ˢ (univ : Set M)))
    (_hcb : c < b) (x : M) :
    ContDiffOn ℝ ∞ (fun t => metricTensorField (g t) x) (Icc c b) := by
  classical
  let V := (extChartAt I x).target
  have hxV : extChartAt I x x ∈ V :=
    (extChartAt I x).map_source (mem_extChartAt_source x)
  have hgram := chartGramOnE_joint_contDiffOn (I := I) g (Icc c b) hg x
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) x
  let basis := chartBasisFamily (I := I) x hx
  have hc (slots : Fin 2 → Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ ∞
        (fun t => component0S (I := I) basis
          (metricTensorField (g t) x) slots)
        (Icc c b) := by
    have hm := (hgram (slots 0) (slots 1)).comp
      (contDiffOn_id.prodMk contDiffOn_const) (fun _ ht => ⟨ht, hxV⟩)
    apply hm.congr
    intro t _ht
    simp only [Function.comp_def, id_eq, component0S_apply, metricTensorField_apply,
      basis, chartBasisFamily_apply, chartGramOnE, chartGramMatrix_apply]
    erw [(extChartAt I x).left_inv (mem_extChartAt_source x)]
  have hsum : ContDiffOn ℝ ∞
      (fun t => ∑ slots, component0S (I := I) basis
        (metricTensorField (g t) x) slots •
        tensor0SBasis (I := I) basis 2 slots) (Icc c b) :=
    ContDiffOn.sum fun slots _ => (hc slots).smul_const _
  simpa only [← tensor0SBasis_repr, Module.Basis.sum_repr] using hsum

omit [I.Boundaryless] in
private theorem metric_timeJet_eval
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (⟨q.2, (g q.1).inner q.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc c b ×ˢ (univ : Set M)))
    (hcb : c < b) (q : ℕ) {t : ℝ} (ht : t ∈ Icc c b) (x : M)
    (v : Fin 2 → TangentSpace I x) :
    iteratedDerivWithin q (fun s => (g s).inner x (v 0) (v 1)) (Icc c b) t =
      (iteratedDerivWithin q (fun s => metricTensorField (g s) x) (Icc c b) t) v := by
  have hq : (q : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hh := (tensor0SEvalCLM (I := I) v).iteratedFDerivWithin_comp_left
    (metricTensorField_contDiffOn_time hg hcb x t ht)
    (uniqueDiffOn_Icc hcb) ht hq
  have he := congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin q => ℝ) ℝ =>
    A (fun _ => 1)) hh
  exact he

omit [I.Boundaryless] in
private theorem exists_field_of_chart_components
    (T : (x : M) →
      Bundle.continuousMultilinearMap ℝ 2 E (TangentSpace I) x)
    (hT : ∀ p : M, ∀ slots : Fin 2 → Fin (Module.finrank ℝ E),
      ContMDiffAt I 𝓘(ℝ) ∞
        (fun x => T x (fun k => chartBasisVecFiber (I := I) p (slots k) x)) p) :
    ∃ B : Tensor0SField (I := I) (M := M) (n := ∞) 2,
      ∀ x, B x = T x := by
  let := tensor0SBundleTopology (𝕜 := ℝ) (I := I) (M := M) 2
  refine ⟨⟨T, ?_⟩, fun _ => rfl⟩
  let basis := chartModelBasis E
  refine (contMDiff_multilinearSection_iff_coord (TangentSpace I) ∞ basis T).mpr ?_
  intro slots p
  refine (hT p slots).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  let e := trivializationAt E (TangentSpace I) p
  have hrepr := continuousMultilinearMap_basis_repr (𝕜 := ℝ) basis 2
    ((trivializationAt (Tensor0SModel 2 ℝ E)
      (Bundle.continuousMultilinearMap ℝ 2 E (TangentSpace I)) p)
        ⟨x, T x⟩).2 slots
  refine hrepr.trans ?_
  change (tensor0SSpaceFiberContinuousLinearEquiv (I := I) (M := M) 2 x (T x)).compContinuousLinearMap
    (fun _ : Fin 2 => e.symmL ℝ x) (fun k => basis (slots k)) = _
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  exact tensor0SSpaceFiberContinuousLinearEquiv_apply_apply (I := I) 2 x (T x)
    (fun k => chartBasisVecFiber (I := I) p (slots k) x)

private theorem exists_metric_timeJet_field
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (⟨q.2, (g q.1).inner q.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc c b ×ˢ (univ : Set M)))
    (hcb : c < b) (q : ℕ) {t : ℝ} (ht : t ∈ Icc c b) :
    ∃ B : Tensor0SField (I := I) (M := M) (n := ∞) 2,
      ∀ x, B x = iteratedDerivWithin q
        (fun s => metricTensorField (g s) x) (Icc c b) t := by
  let T := fun x => iteratedDerivWithin q
    (fun s => metricTensorField (g s) x) (Icc c b) t
  apply exists_field_of_chart_components T
  intro p slots
  let V := (extChartAt I p).target
  have hV : IsOpen V := isOpen_extChartAt_target p
  have hpV : extChartAt I p p ∈ V :=
    (extChartAt I p).map_source (mem_extChartAt_source p)
  have hgram := chartGramOnE_joint_contDiffOn (I := I) g (Icc c b) hg p
  have hjet := TimeJets.contDiffOn_iteratedDerivWithin_time
    (uniqueDiffOn_Icc hcb) hV (hgram (slots 0) (slots 1)) q
  have hmaps : MapsTo (fun y : E => (t, y)) V (Icc c b ×ˢ V) := fun _ hy => ⟨ht, hy⟩
  have hcoord : ContDiffOn ℝ ∞ (fun y => iteratedDerivWithin q
      (fun s => chartGramOnE (I := I) (g s) p (slots 0) (slots 1) y)
      (Icc c b) t) V :=
    hjet.comp (f := fun y : E => (t, y)) (contDiffOn_const.prodMk contDiffOn_id) hmaps
  have hlocal : ContMDiffAt I 𝓘(ℝ) ∞ (fun x : M => iteratedDerivWithin q
      (fun s => chartGramOnE (I := I) (g s) p (slots 0) (slots 1)
        (extChartAt I p x)) (Icc c b) t) p :=
    (hcoord.contDiffAt (hV.mem_nhds hpV)).contMDiffAt.comp p
      (contMDiffAt_extChartAt (I := I) (x := p))
  refine hlocal.congr_of_eventuallyEq ?_
  let e := trivializationAt E (TangentSpace I) p
  have hp : p ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) p
  filter_upwards [e.open_baseSet.mem_nhds hp] with x hx
  change (iteratedDerivWithin q (fun s => metricTensorField (g s) x) (Icc c b) t)
    (fun k => chartBasisVecFiber (I := I) p (slots k) x) = _
  rw [← metric_timeJet_eval hg hcb q ht x
    (fun k => chartBasisVecFiber (I := I) p (slots k) x)]
  have hxs : x ∈ (extChartAt I p).source := by
    simpa only [e, trivializationAt_baseSet_eq_chartAt_source, extChartAt_source_eq_chartAt_source]
      using hx
  apply congrArg (fun f : ℝ → ℝ => iteratedDerivWithin q f (Icc c b) t)
  funext s
  simp only [chartGramOnE, chartGramMatrix_apply, (extChartAt I p).left_inv hxs]

private theorem exists_time_derivative_fields
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (⟨q.2, (g q.1).inner q.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc c b ×ˢ (univ : Set M)))
    (hcb : c < b) :
    ∃ B : ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2,
      (∀ t, B 0 t = metricTensorField (g t)) ∧
      ∀ q t, t ∈ Icc c b → ∀ x,
        B q t x = iteratedDerivWithin q
          (fun s => metricTensorField (g s) x) (Icc c b) t ∧
        HasDerivWithinAt (fun s => B q s x) (B (q + 1) t x) (Icc c b) t := by
  classical
  choose C hC using fun q (t : Icc c b) =>
    exists_metric_timeJet_field hg hcb (q + 1) t.property
  let B : ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2 := fun q t =>
    match q with
    | 0 => metricTensorField (g t)
    | q + 1 => if ht : t ∈ Icc c b then C q ⟨t, ht⟩ else 0
  have hB (q : ℕ) (t : ℝ) (ht : t ∈ Icc c b) (x : M) :
      B q t x = iteratedDerivWithin q
        (fun s => metricTensorField (g s) x) (Icc c b) t := by
    cases q with
    | zero => simp only [B, iteratedDerivWithin_zero]
    | succ q => simpa only [B, dite_eq_left ht] using hC q ⟨t, ht⟩ x
  refine ⟨B, fun _ => rfl, ?_⟩
  intro q t ht x
  refine ⟨hB q t ht x, ?_⟩
  have hq : (q : WithTop ℕ∞) < ∞ := WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top q)
  have hf := metricTensorField_contDiffOn_time hg hcb x
  have hd := (hf.differentiableOn_iteratedDerivWithin hq
    (uniqueDiffOn_Icc hcb) t ht).hasDerivWithinAt
  rw [← iteratedDerivWithin_succ] at hd
  exact (hd.congr_deriv (hB (q + 1) t ht x).symm).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs => hB q s hs x) (hB q t ht x)

theorem exists_metric_time_jet_fields
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (⟨q.2, (g q.1).inner q.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc c b ×ˢ (univ : Set M)))
    (hcb : c < b) :
    ∃ B : ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2,
      (∀ t, B 0 t = metricTensorField (g t)) ∧
      ∀ q t, t ∈ Icc c b → ∀ x,
        B q t x = iteratedDerivWithin q
          (fun s => metricTensorField (g s) x) (Icc c b) t ∧
        HasDerivWithinAt (fun s => B q s x) (B (q + 1) t x) (Icc c b) t :=
  exists_time_derivative_fields hg hcb

end DifferentialGeometry.Geometry.Metric

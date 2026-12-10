module

public import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.Metric
public import DifferentialGeometry.Geometry.Curvature.Naturality.OpenSubtype
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Restriction
public import DifferentialGeometry.Geometry.Connection.CovariantDerivativeRestriction
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter TopologicalSpace DifferentialGeometry.Geometry.Connection.TensorNabla
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem finiteJetR_cov_tangentConst (G : SmoothRiemannianMetric I M) (U : Opens M)
    [T2Space U] (x : U) (v : E) (w : TangentSpace I x) :
    (leviCivitaConnection (G.restrictOpen U)
        (tangentConstInChart (𝕜 := ℝ) (I := I) x v) x) w =
      (leviCivitaConnection G (tangentConstInChart (𝕜 := ℝ) (I := I) (x : M) v)
        (x : M)) w := by
  let e := trivializationAt E (TangentSpace I : M → Type _) (x : M)
  have hx : (x : M) ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) (x : M)
  have hsec : ∀ _ : Unit, CMDiff[e.baseSet] ∞
      (T% (tangentConstInChart (𝕜 := ℝ) (I := I) (x : M) v : (p : M) → TangentSpace I p)) :=
    fun _ => tangentConstInChart_contMDiffOn_baseSet (𝕜 := ℝ) (I := I) (M := M) (n := ∞)
      (x : M) v
  obtain ⟨Y, hY⟩ := exists_contMDiffSection_eqOn_nhd (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) hsec e.open_baseSet hx
  have hYM : ∀ᶠ p in 𝓝 (x : M), Y () p =
      tangentConstInChart (𝕜 := ℝ) (I := I) (x : M) v p := hY.mono fun p hp => hp ()
  have hM : leviCivitaConnection G (tangentConstInChart (𝕜 := ℝ) (I := I) (x : M) v)
      (x : M) = leviCivitaConnection G (fun p : M => Y () p) (x : M) := by
    refine (leviCivitaConnection G).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ?_ ?_ Filter.univ_mem (hYM.mono fun p hp => hp.symm)
    · exact ((hsec ()).contMDiffAt (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
    · exact ((Y ()).contMDiff (x : M)).mdifferentiableAt (by simp)
  have hUeq : ∀ᶠ p in 𝓝 x, tangentConstInChart (𝕜 := ℝ) (I := I) x v p =
      restrictOpenTangentField (I := I) U (fun y : M => Y () y) p := by
    have hnb : {p : U | (p : M) ∈ (chartAt H (x : M)).source ∧ Y () (p : M) =
        tangentConstInChart (𝕜 := ℝ) (I := I) (x : M) v (p : M)} ∈ 𝓝 x :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        (inter_mem ((chartAt H (x : M)).open_source.mem_nhds (mem_chart_source H (x : M))) hYM)
    filter_upwards [hnb] with p hp
    rw [restrictOpenTangentField_apply, hp.2]
    have hsrc : p ∈ (chartAt H x).source := by
      rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
      exact hp.1
    simp only [tangentConstInChart_apply]
    rw [TangentBundle.symmL_trivializationAt_eq_core hsrc,
      TangentBundle.symmL_trivializationAt_eq_core hp.1,
      tangentCoordChange_opens (I := I) x p p hp.1]
    rfl
  have hU : leviCivitaConnection (G.restrictOpen U)
      (tangentConstInChart (𝕜 := ℝ) (I := I) x v) x =
      leviCivitaConnection (G.restrictOpen U)
        (restrictOpenTangentField (I := I) U (fun y : M => Y () y)) x := by
    refine (leviCivitaConnection (G.restrictOpen U)).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ?_ ?_ Filter.univ_mem hUeq
    · exact ((tangentConstInChart_contMDiffOn_baseSet (𝕜 := ℝ) (I := I) (M := U) (n := ∞)
        x v).contMDiffAt ((trivializationAt E (TangentSpace I : U → Type _) x).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt E (TangentSpace I) x))).mdifferentiableAt (by simp)
    · exact ((restrictOpenTangentSection U (Y ())).contMDiff x).mdifferentiableAt (by simp)
  rw [hU, hM]
  exact metricCov_restrictOpen_globalSection G U (Y ()) x w

omit [CompleteSpace E] [T2Space M] in
theorem tensor0SModelInChart_openSubtype_eq {s : ℕ} (U : Opens M) (A : (x : M) → Tensor0SSpace s I x)
    (x : U) {y : E} (hy : y ∈ (extChartAt I x).target) :
    tensor0SModelInChart (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := U) s x
        (fun z : U => Tensor0SSpace.ofModel (I := I) (x := z)
          (Tensor0SSpace.toModel (A (z : M)))) y =
      tensor0SModelInChart (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) s (x : M) A y := by
  have hsrc := (extChartAt I x).map_target hy
  rw [extChartAt_source, TopologicalSpace.Opens.chartAt_eq,
    OpenPartialHomeomorph.subtypeRestr_source] at hsrc
  have hval : (((extChartAt I x).symm y : U) : M) = (extChartAt I (x : M)).symm y := by
    have hyt : I.symm y ∈ (chartAt H x).target := by
      rw [extChartAt_target] at hy
      exact hy.1
    rw [TopologicalSpace.Opens.chartAt_eq] at hyt
    have h := (chartAt H (x : M)).subtypeRestr_symm_apply ⟨x⟩ hyt
    simp only [extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.coe_trans_symm,
      ModelWithCorners.toPartialEquiv_coe_symm, OpenPartialHomeomorph.coe_toPartialEquiv_symm,
      Function.comp_apply, TopologicalSpace.Opens.chartAt_eq] at h ⊢
    exact h
  unfold tensor0SModelInChart
  rw [tensor0SModelAt_opens s x ((extChartAt I x).symm y) hsrc]
  rw [hval]

theorem metricCovariantDerivative_restrictOpen (G : SmoothRiemannianMetric I M) (U : Opens M)
    [T2Space U] {s : ℕ} (A : (x : M) → Tensor0SSpace s I x) (x : U) :
    metricCovariantDerivative (G.restrictOpen U) s
        (fun z : U => Tensor0SSpace.ofModel (I := I) (x := z)
          (Tensor0SSpace.toModel (A (z : M)))) x =
      Tensor0SSpace.ofModel (I := I) (x := x)
        (Tensor0SSpace.toModel (metricCovariantDerivative G s A (x : M))) := by
  have hU : ∀ (x : U) (v w : E),
      (metricCov (G.restrictOpen U) (tangentConstInChart (𝕜 := ℝ) (I := I) x v) x) w =
        (metricCov G (tangentConstInChart (𝕜 := ℝ) (I := I) (x : M) v) (x : M)) w := by
    intro x v w
    exact finiteJetR_cov_tangentConst G U x v w
  have h := totalCovDerivTensor0S_restrictOpen_of_tangentConst (cov := metricCov G)
    (covU := metricCov (G.restrictOpen U)) hU s A x
  simpa only [metricCovariantDerivative, metricCov, totalCovDerivTensor0S] using h

theorem iteratedMetricCovariantDerivative_restrictOpen (G : SmoothRiemannianMetric I M)
    (U : Opens M) [T2Space U] {s : ℕ} (A : (x : M) → Tensor0SSpace s I x) (k : ℕ) (x : U) :
    iteratedMetricCovariantDerivative (G.restrictOpen U) s
        (fun z : U => Tensor0SSpace.ofModel (I := I) (x := z)
          (Tensor0SSpace.toModel (A (z : M)))) k x =
      Tensor0SSpace.ofModel (I := I) (x := x)
        (Tensor0SSpace.toModel (iteratedMetricCovariantDerivative G s A k (x : M))) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
      have hfun : iteratedMetricCovariantDerivative (G.restrictOpen U) s
          (fun z : U => Tensor0SSpace.ofModel (I := I) (x := z)
            (Tensor0SSpace.toModel (A (z : M)))) k =
          fun z : U => Tensor0SSpace.ofModel (I := I) (x := z)
            (Tensor0SSpace.toModel (iteratedMetricCovariantDerivative G s A k (z : M))) :=
        funext ih
      change metricCovariantDerivative (G.restrictOpen U) (s + k)
          (iteratedMetricCovariantDerivative (G.restrictOpen U) s _ k) x = _
      rw [hfun, metricCovariantDerivative_restrictOpen]
      rfl

theorem tensor0SFiberNorm_iteratedMetricCovariantDerivative_restrictOpen
    (G : SmoothRiemannianMetric I M) (U : Opens M) [T2Space U] {s : ℕ}
    (A : (x : M) → Tensor0SSpace s I x) (k : ℕ) (x : U) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SFiberNorm (G.restrictOpen U) x (s + k)
        (iteratedMetricCovariantDerivative (G.restrictOpen U) s
          (fun z : U => Tensor0SSpace.ofModel (I := I) (x := z)
            (Tensor0SSpace.toModel (A (z : M)))) k x) =
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SFiberNorm G (x : M) (s + k) (iteratedMetricCovariantDerivative G s A k (x : M)) := by
  rw [iteratedMetricCovariantDerivative_restrictOpen]
  unfold DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SFiberNorm
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.normSq0S_restrictOpen_apply]
  rfl

end DifferentialGeometry.Geometry.Connection

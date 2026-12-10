module

public import DifferentialGeometry.Geometry.Metric.DeTurck.Trace
public import DifferentialGeometry.Geometry.Connection.ConnectionDifference.Smoothness
public import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

public section

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff Matrix

namespace DifferentialGeometry
namespace Geometry.Metric.DeTurck


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
theorem connectionDifference_contMDiffOn_local (g g' : SmoothRiemannianMetric I M)
    {U : Set M} (hU : IsOpen U) {σ τ : Π x : M, TangentSpace I x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (T% σ) U)
    (hτ : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (T% τ) U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M =>
        (⟨x, ConnectionDifference.connectionDifference (I := I) g g' x (σ x) (τ x)⟩ :
          TotalSpace E (TangentSpace I))) U :=
  CovariantDerivative.difference_contMDiffOn_local
    (E := E) (H := H) (I := I) (M := M) (F := E)
    (V := fun x : M => TangentSpace I x)
    (cov := leviCivitaConnection (I := I) g) (cov' := leviCivitaConnection (I := I) g')
    (leviCivitaConnection_contMDiffCovariantDerivative (I := I) g)
    (leviCivitaConnection_contMDiffCovariantDerivative (I := I) g') hU hσ hτ

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
private lemma connectionDifference_chartBasis_contMDiffOn (g g' : SmoothRiemannianMetric I M)
    (α : M) (j k : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M =>
        (⟨x, ConnectionDifference.connectionDifference (I := I) g g' x
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x)
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x)⟩ :
          TotalSpace E (TangentSpace I)))
      (chartAt H α).source := by
  have hopen : IsOpen ((chartAt H α).source) := (chartAt H α).open_source
  have hbase : (trivializationAt E (TangentSpace I) α).baseSet = (chartAt H α).source :=
    trivializationAt_baseSet_eq_chartAt_source α
  have hframe : ∀ i : Fin (Module.finrank ℝ E),
      ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
        (T% (fun x : M => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x))
        (chartAt H α).source := by
    intro i
    have h := DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVec_contMDiffOn (I := I) α i
    rw [hbase] at h
    exact h
  exact connectionDifference_contMDiffOn_local (I := I) g g' hopen (hframe j) (hframe k)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma chartInvGramMatrix_entry_contMDiffOn_source
    (g : SmoothRiemannianMetric I M) (α : M)
    (j k : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun x : M => chartInvGramMatrix (I := I) g α x j k)
      (chartAt H α).source := by
  have h := chartInvGramMatrix_entry_contMDiffOn (I := I) g α j k
  rwa [trivializationAt_baseSet_eq_chartAt_source] at h

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
theorem deTurckChartLocal_contMDiffOn (g g' : SmoothRiemannianMetric I M) (α : M) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E x (deTurckChartLocal (I := I) g g' α x))
      (chartAt H α).source := by
  classical
  have hcoeff : ∀ j k : Fin (Module.finrank ℝ E),
      ContMDiffOn I 𝓘(ℝ) ∞
        (fun x : M => chartInvGramMatrix (I := I) g α x j k)
        (chartAt H α).source :=
    fun j k => chartInvGramMatrix_entry_contMDiffOn_source (I := I) g α j k
  have hterm : ∀ j k : Fin (Module.finrank ℝ E),
      ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
        (fun x : M =>
          (⟨x, ConnectionDifference.connectionDifference (I := I) g g' x
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x)
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x)⟩ :
            TotalSpace E (TangentSpace I)))
        (chartAt H α).source :=
    fun j k => connectionDifference_chartBasis_contMDiffOn (I := I) g g' α j k
  have hsmul : ∀ j k : Fin (Module.finrank ℝ E),
      ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
        (fun x : M => TotalSpace.mk' E x
          (chartInvGramMatrix (I := I) g α x j k •
            ConnectionDifference.connectionDifference (I := I) g g' x
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x)
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x)))
        (chartAt H α).source :=
    fun j k => (hcoeff j k).smul_section (hterm j k)
  have hinner : ∀ j : Fin (Module.finrank ℝ E),
      ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
        (fun x : M => TotalSpace.mk' E x
          (∑ k : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) g α x j k •
              ConnectionDifference.connectionDifference (I := I) g g' x
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x)
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x)))
        (chartAt H α).source :=
    fun j => ContMDiffOn.sum_section (fun k _ => hsmul j k)
  have houter : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E x
        (∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) g α x j k •
              ConnectionDifference.connectionDifference (I := I) g g' x
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x)
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x)))
      (chartAt H α).source :=
    ContMDiffOn.sum_section (fun j _ => hinner j)
  refine houter.congr (fun x _hx => ?_)
  rw [deTurckChartLocal_def]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
theorem deTurckFun_contMDiff_total (g g' : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E x (deTurckFun (I := I) g g' x)) := by
  intro x
  have hx_source : x ∈ (chartAt H x).source := mem_chart_source H x
  have hsrc_open : IsOpen ((chartAt H x).source) := (chartAt H x).open_source
  have hsmooth_local : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y : M => TotalSpace.mk' E y (deTurckChartLocal (I := I) g g' x y))
      (chartAt H x).source :=
    deTurckChartLocal_contMDiffOn (I := I) g g' x
  have hsmooth_local2 : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y : M => TotalSpace.mk' E y (deTurckFun (I := I) g g' y))
      (chartAt H x).source := by
    refine hsmooth_local.congr (fun y hy => ?_)
    have h := deTurckChartLocal_eq_deTurckFun_of_mem_source (I := I) g g' x hy
    change TotalSpace.mk' E y (deTurckFun (I := I) g g' y) =
      TotalSpace.mk' E y (deTurckChartLocal (I := I) g g' x y)
    rw [h]
  exact (hsmooth_local2 x hx_source).contMDiffAt (hsrc_open.mem_nhds hx_source)

end Geometry.Metric.DeTurck
end DifferentialGeometry

namespace DifferentialGeometry.Geometry.Metric.DeTurck

open _root_.Bundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.ConnectionDifference
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] in
theorem contMDiff_inner_connectionDifferenceCovDeriv
    (g0 g1 g_bg : SmoothRiemannianMetric I M)
    {V0 V1 V2 V3 : (x : M) → TangentSpace I x}
    (h0 : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% V0))
    (h1 : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% V1))
    (h2 : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% V2))
    (h3 : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% V3)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x : M => g0.inner x
        (((leviCivitaConnection (I := I) g1)
            (fun b => connectionDifference (I := I) g1 g_bg b (V2 b) (V3 b)) x (V1 x))
          - connectionDifference (I := I) g1 g_bg x
              ((leviCivitaConnection (I := I) g1) (fun b => V2 b) x (V1 x)) (V3 x)
          - connectionDifference (I := I) g1 g_bg x (V2 x)
              ((leviCivitaConnection (I := I) g1) (fun b => V3 b) x (V1 x)))
        (V0 x)) := by
  classical
  have hD : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E b
        (connectionDifference (I := I) g1 g_bg b (V2 b) (V3 b))) := by
    rw [← contMDiffOn_univ]
    exact CovariantDerivative.difference_contMDiffOn_local
      (E := E) (H := H) (I := I) (M := M) (F := E)
      (V := fun x : M => TangentSpace I x)
      (cov := leviCivitaConnection (I := I) g1) (cov' := leviCivitaConnection (I := I) g_bg)
      (leviCivitaConnection_contMDiffCovariantDerivative (I := I) g1)
      (leviCivitaConnection_contMDiffCovariantDerivative (I := I) g_bg) isOpen_univ h2.contMDiffOn h3.contMDiffOn
  have hA : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E x
        ((leviCivitaConnection (I := I) g1)
          (fun b => connectionDifference (I := I) g1 g_bg b (V2 b) (V3 b)) x (V1 x))) := by
    have hcovD : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun x : M => TotalSpace.mk' (E →L[ℝ] E) x
          ((leviCivitaConnection (I := I) g1)
            (fun b => connectionDifference (I := I) g1 g_bg b (V2 b) (V3 b)) x)) := by
      rw [← contMDiffOn_univ]
      exact (leviCivitaConnection_contMDiffCovariantDerivative (I := I) g1).contMDiffOn (U := Set.univ)
        isOpen_univ (by simpa using hD.contMDiffOn)
    exact ContMDiff.clm_bundle_apply (b := id) hcovD h1
  have hLV2 : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E) x
        ((leviCivitaConnection (I := I) g1) (fun b => V2 b) x)) := by
    rw [← contMDiffOn_univ]
    exact (leviCivitaConnection_contMDiffCovariantDerivative (I := I) g1).contMDiffOn (U := Set.univ)
      isOpen_univ (by simpa using h2.contMDiffOn)
  have hLV2V1 : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E x
        ((leviCivitaConnection (I := I) g1) (fun b => V2 b) x (V1 x))) :=
    ContMDiff.clm_bundle_apply (b := id) hLV2 h1
  have hB : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E x
        (connectionDifference (I := I) g1 g_bg x
          ((leviCivitaConnection (I := I) g1) (fun b => V2 b) x (V1 x)) (V3 x))) := by
    rw [← contMDiffOn_univ]
    exact CovariantDerivative.difference_contMDiffOn_local
      (E := E) (H := H) (I := I) (M := M) (F := E)
      (V := fun x : M => TangentSpace I x)
      (cov := leviCivitaConnection (I := I) g1) (cov' := leviCivitaConnection (I := I) g_bg)
      (leviCivitaConnection_contMDiffCovariantDerivative (I := I) g1)
      (leviCivitaConnection_contMDiffCovariantDerivative (I := I) g_bg) isOpen_univ (by simpa using hLV2V1.contMDiffOn) h3.contMDiffOn
  have hLV3 : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E) x
        ((leviCivitaConnection (I := I) g1) (fun b => V3 b) x)) := by
    rw [← contMDiffOn_univ]
    exact (leviCivitaConnection_contMDiffCovariantDerivative (I := I) g1).contMDiffOn (U := Set.univ)
      isOpen_univ (by simpa using h3.contMDiffOn)
  have hLV3V1 : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E x
        ((leviCivitaConnection (I := I) g1) (fun b => V3 b) x (V1 x))) :=
    ContMDiff.clm_bundle_apply (b := id) hLV3 h1
  have hC : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E x
        (connectionDifference (I := I) g1 g_bg x (V2 x)
          ((leviCivitaConnection (I := I) g1) (fun b => V3 b) x (V1 x)))) := by
    rw [← contMDiffOn_univ]
    exact CovariantDerivative.difference_contMDiffOn_local
      (E := E) (H := H) (I := I) (M := M) (F := E)
      (V := fun x : M => TangentSpace I x)
      (cov := leviCivitaConnection (I := I) g1) (cov' := leviCivitaConnection (I := I) g_bg)
      (leviCivitaConnection_contMDiffCovariantDerivative (I := I) g1)
      (leviCivitaConnection_contMDiffCovariantDerivative (I := I) g_bg) isOpen_univ h2.contMDiffOn (by simpa using hLV3V1.contMDiffOn)
  have hsum : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E x
        ((leviCivitaConnection (I := I) g1)
            (fun b => connectionDifference (I := I) g1 g_bg b (V2 b) (V3 b)) x (V1 x)
          - connectionDifference (I := I) g1 g_bg x
              ((leviCivitaConnection (I := I) g1) (fun b => V2 b) x (V1 x)) (V3 x)
          - connectionDifference (I := I) g1 g_bg x (V2 x)
              ((leviCivitaConnection (I := I) g1) (fun b => V3 b) x (V1 x)))) :=
    (hA.sub_section hB).sub_section hC
  have hinner := contMDiff_g_inner_of_smooth_sections (I := I) (M := M) g0
    ⟨fun x : M => (leviCivitaConnection (I := I) g1)
        (fun b => connectionDifference (I := I) g1 g_bg b (V2 b) (V3 b)) x (V1 x)
      - connectionDifference (I := I) g1 g_bg x
          ((leviCivitaConnection (I := I) g1) (fun b => V2 b) x (V1 x)) (V3 x)
      - connectionDifference (I := I) g1 g_bg x (V2 x)
          ((leviCivitaConnection (I := I) g1) (fun b => V3 b) x (V1 x)), hsum⟩
    ⟨V0, h0⟩
  simpa using hinner

end DifferentialGeometry.Geometry.Metric.DeTurck

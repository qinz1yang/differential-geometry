module

public import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.WithinTower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.TimeJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ClosedWindowMetricFields
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniformTimeJetConvergence
public import DifferentialGeometry.Geometry.Metric.Coordinates.OpenRestriction
public import DifferentialGeometry.Geometry.Metric.OpenRestrictionVolume
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Neighborhoods

public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

section

open DifferentialGeometry.Geometry.Coordinates.Frame
open _root_.Bundle Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem ambient_time_jet_chart_eq_local
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    {D : Analysis.TimeInterval.RealTimeInterval} (T : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := U)) (hT : IsSolutionOn T D)
    {b t : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b) (ht : t ≤ b)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hmetric : ∀ s, T.metric s = (g s).restrictOpen (I := I) U)
    (B : ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (hBzero : ∀ s, B 0 s = metricTensorField (g s))
    (hB : ∀ q s, s ≤ b → ∀ x : M,
      HasDerivWithinAt (fun u => B q u x) (B (q + 1) s x) (Iic b) s)
    (p x : U) (hx : (x : M) ∈ (chartAt H (p : M)).source) (q : ℕ)
    (slots : Fin 2 → Fin (Module.finrank ℝ E)) :
    B q t (x : M) (fun j => chartBasisVecFiber (I := I) (p : M) (slots j) (x : M)) =
      (iteratedDerivWithin q (fun s => metricTensorField (T.metric s) x) (Iic b) t)
        (fun j => chartBasisVecFiber (I := I) p (slots j) x) := by
  obtain ⟨C, hCzero, hC⟩ := Evolution.Metric.exists_ancient_ordinary_metric_time_jets T hT hcarrier hregular
  let vM : Fin 2 → TangentSpace I (x : M) :=
    fun j => chartBasisVecFiber (I := I) (p : M) (slots j) (x : M)
  let vU : Fin 2 → TangentSpace I x := fun j => chartBasisVecFiber (I := I) p (slots j) x
  let f (q : ℕ) (s : ℝ) := B q s (x : M) vM
  let h (q : ℕ) (s : ℝ) := C q s x vU
  have hf (q : ℕ) (s : ℝ) (hs : s ∈ Iic b) :
      HasDerivWithinAt (f q) (f (q + 1) s) (Iic b) s :=
    (tensor0SEvalCLM (I := I) (x := (x : M)) vM).hasFDerivAt.comp_hasDerivWithinAt s
      (hB q s hs (x : M))
  have hh (q : ℕ) (s : ℝ) (hs : s ∈ Iic b) :
      HasDerivWithinAt (h q) (h (q + 1) s) (Iic b) s :=
    (tensor0SEvalCLM (I := I) (x := x) vU).hasFDerivAt.comp_hasDerivWithinAt s
      (hC q s hs x).2
  have hzero (s : ℝ) (_hs : s ∈ Iic b) : f 0 s = h 0 s := by
    change B 0 s (x : M) vM = C 0 s x vU
    calc
      _ = (g s).inner (x : M) (vM 0) (vM 1) := by rw [hBzero, metricTensorField_apply]
      _ = (T.metric s).inner x (vU 0) (vU 1) := by
        rw [hmetric, SmoothRiemannianMetric.restrictOpen_inner]
        dsimp only [vM, vU]
        rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartBasisVecFiber_open U p x hx, DifferentialGeometry.Geometry.Metric.Coordinates.chartBasisVecFiber_open U p x hx]
      _ = C 0 s x vU := by rw [hCzero, metricTensorField_apply]
  have heq : f q t = h q t :=
    (DifferentialGeometry.Analysis.derivWithin_tower_eq f h
      (fun q t ht => ((hf q t ht).derivWithin (uniqueDiffOn_Iic b t ht)).symm)
      (fun q t ht => ((hh q t ht).derivWithin (uniqueDiffOn_Iic b t ht)).symm)
      hzero q) ht
  change B q t (x : M) vM = C q t x vU at heq
  rw [(hC q t ht x).1] at heq
  exact heq

private theorem ambient_time_jet_chart_eq_local_on_closedWindow
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    {D : Analysis.TimeInterval.RealTimeInterval} (T : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := U)) (hT : IsSolutionOn T D)
    {a c b t : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (ht : t ∈ Icc c b)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hmetric : ∀ s, T.metric s = (g s).restrictOpen (I := I) U)
    (B : ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (hBzero : ∀ s, B 0 s = metricTensorField (g s))
    (hB : ∀ q s, s ∈ Icc c b → ∀ x : M,
      HasDerivWithinAt (fun u => B q u x) (B (q + 1) s x) (Icc c b) s)
    (p x : U) (hx : (x : M) ∈ (chartAt H (p : M)).source) (q : ℕ)
    (slots : Fin 2 → Fin (Module.finrank ℝ E)) :
    B q t (x : M) (fun j => chartBasisVecFiber (I := I) (p : M) (slots j) (x : M)) =
      (iteratedDerivWithin q (fun s => metricTensorField (T.metric s) x) (Icc c b) t)
        (fun j => chartBasisVecFiber (I := I) p (slots j) x) := by
  obtain ⟨C, hCzero, hC⟩ := CanonicalNeighborhood.exists_closedWindow_metric_time_fields T hT hac hcb hslab hregular
  let vM : Fin 2 → TangentSpace I (x : M) :=
    fun j => chartBasisVecFiber (I := I) (p : M) (slots j) (x : M)
  let vU : Fin 2 → TangentSpace I x := fun j => chartBasisVecFiber (I := I) p (slots j) x
  let f (q : ℕ) (s : ℝ) := B q s (x : M) vM
  let h (q : ℕ) (s : ℝ) := C q s x vU
  have hf (q : ℕ) (s : ℝ) (hs : s ∈ Icc c b) :
      HasDerivWithinAt (f q) (f (q + 1) s) (Icc c b) s :=
    (tensor0SEvalCLM (I := I) (x := (x : M)) vM).hasFDerivAt.comp_hasDerivWithinAt s
      (hB q s hs (x : M))
  have hh (q : ℕ) (s : ℝ) (hs : s ∈ Icc c b) :
      HasDerivWithinAt (h q) (h (q + 1) s) (Icc c b) s :=
    (tensor0SEvalCLM (I := I) (x := x) vU).hasFDerivAt.comp_hasDerivWithinAt s
      (hC q s hs x).2
  have hzero (s : ℝ) (_hs : s ∈ Icc c b) : f 0 s = h 0 s := by
    change B 0 s (x : M) vM = C 0 s x vU
    calc
      _ = (g s).inner (x : M) (vM 0) (vM 1) := by rw [hBzero, metricTensorField_apply]
      _ = (T.metric s).inner x (vU 0) (vU 1) := by
        rw [hmetric, SmoothRiemannianMetric.restrictOpen_inner]
        dsimp only [vM, vU]
        rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartBasisVecFiber_open U p x hx, DifferentialGeometry.Geometry.Metric.Coordinates.chartBasisVecFiber_open U p x hx]
      _ = C 0 s x vU := by rw [hCzero, metricTensorField_apply]
  have heq : f q t = h q t :=
    (DifferentialGeometry.Analysis.derivWithin_tower_eq f h
      (fun q t ht => ((hf q t ht).derivWithin (uniqueDiffOn_Icc hcb t ht)).symm)
      (fun q t ht => ((hh q t ht).derivWithin (uniqueDiffOn_Icc hcb t ht)).symm)
      hzero q) ht
  change B q t (x : M) vM = C q t x vU at heq
  rw [(hC q t ht x).1] at heq
  exact heq

end

section

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions

open _root_.Bundle Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Coordinates.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

omit [BoundarylessManifold I M] in
private theorem uniform_metric_time_jets_on_compact_closedWindow
    {D : ℕ → Analysis.TimeInterval.RealTimeInterval} {D₀ : Analysis.TimeInterval.RealTimeInterval}
    (S : (n : ℕ) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : ∀ n, IsSolutionOn (S n) (D n))
    (S₀ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS₀ : IsSolutionOn S₀ D₀)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : ∀ n, Icc a b ⊆ (D n).carrier) (hregular : ∀ n, Ioo a b ⊆ (D n).regular)
    (hslab₀ : Icc a b ⊆ D₀.carrier) (hregular₀ : Ioo a b ⊆ D₀.regular)
    {J : Set ℝ} (hJ : IsCompact J) (hJb : J ⊆ Icc c b) (p : M)
    {U : Set E} (hU : IsOpen U) (hUt : U ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : Fin (Module.finrank ℝ E), ∀ K : Set E, IsCompact K → K ⊆ U →
      ∀ r : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
        ‖iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) ((S n).metric t) p i j) y -
          iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S₀.metric t) p i j) y‖ ≤ ε)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (r q : ℕ)
    (slots : Fin 2 → Fin (Module.finrank ℝ E)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ r (fun z =>
          (iteratedDerivWithin q
            (fun s => metricTensorField ((S n).metric s) ((extChartAt I p).symm z)) (Icc c b) t)
            (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm z))) y -
        iteratedFDeriv ℝ r (fun z =>
          (iteratedDerivWithin q
            (fun s => metricTensorField (S₀.metric s) ((extChartAt I p).symm z)) (Icc c b) t)
            (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm z))) y‖ ≤ ε := by
  let D' := Analysis.TimeInterval.RealTimeInterval.closed a b (hac.trans hcb).le
  exact uniform_ordinary_metric_jets_on_compact_time_of_closed_interval
    (fun n => (S n))
    (fun n => isSolutionOn_timeRestrict (D' := D') (hS n) (hslab n) (hregular n))
    S₀ (isSolutionOn_timeRestrict (D' := D') hS₀ hslab₀ hregular₀)
    hac hcb rfl Subset.rfl hJ hJb p hU hUt hgram hK hKU r q slots

end

section

open DifferentialGeometry.Geometry.Coordinates.Frame
open _root_.Bundle Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
private theorem ambient_time_jet_eq_in_restricted_chart
    (V : TopologicalSpace.Opens M) [SigmaCompactSpace V]
    {D : Analysis.TimeInterval.RealTimeInterval} (T : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := V)) (hT : IsSolutionOn T D)
    {b t : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b) (ht : t ≤ b)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hmetric : ∀ s, T.metric s = (g s).restrictOpen (I := I) V)
    (B : ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (hBzero : ∀ s, B 0 s = metricTensorField (g s))
    (hB : ∀ q s, s ≤ b → ∀ x : M,
      HasDerivWithinAt (fun u => B q u x) (B (q + 1) s x) (Iic b) s)
    (p : V) {y : E} (hy : y ∈ (extChartAt I p).target) (q : ℕ)
    (slots : Fin 2 → Fin (Module.finrank ℝ E)) :
    B q t ((extChartAt I (p : M)).symm y)
      (fun j => chartBasisVecFiber (I := I) (p : M) (slots j) ((extChartAt I (p : M)).symm y)) =
    (iteratedDerivWithin q
      (fun s => metricTensorField (T.metric s) ((extChartAt I p).symm y)) (Iic b) t)
      (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm y)) := by
  let x : V := (extChartAt I p).symm y
  have hx : (x : M) ∈ (chartAt H (p : M)).source := by
    have hz := (extChartAt I p).map_target hy
    rw [extChartAt_source_eq_chartAt_source (I := I), TopologicalSpace.Opens.chartAt_eq,
      OpenPartialHomeomorph.subtypeRestr_source] at hz
    exact hz
  have hh := ambient_time_jet_chart_eq_local V T hT hcarrier hregular ht g hmetric B hBzero hB
    p x hx q slots
  have hval := Geometry.Metric.extChartAt_subtype_symm_eq V p hy
  have heq := congrArg (fun z : M => B q t z
    (fun j => chartBasisVecFiber (I := I) (p : M) (slots j) z)) hval
  exact heq.symm.trans hh

theorem local_extensions_uniform_mixed_coordinate_jets
    (V : TopologicalSpace.Opens M) [SigmaCompactSpace V]
    {D : Analysis.TimeInterval.RealTimeInterval} (T : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := V))
    (hT : ∀ n, IsSolutionOn (T n) D)
    (L : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hL : IsSolutionOn L D)
    {b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (G : ℕ → ℝ → SmoothRiemannianMetric I M)
    (hmetric : ∀ n s, (T n).metric s = (G n s).restrictOpen (I := I) V)
    (B : ℕ → ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (C : ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (hBzero : ∀ n s, B n 0 s = metricTensorField (G n s))
    (hCzero : ∀ s, C 0 s = metricTensorField (L.metric s))
    (hB : ∀ n q s, s ≤ b → ∀ x : M,
      HasDerivWithinAt (fun u => B n q u x) (B n (q + 1) s x) (Iic b) s)
    (hC : ∀ q s, s ≤ b → ∀ x : M,
      HasDerivWithinAt (fun u => C q u x) (C (q + 1) s x) (Iic b) s)
    {J : Set ℝ} (hJ : IsCompact J) (hJb : J ⊆ Iic b) (p : V)
    {U : Set E} (hU : IsOpen U) (hUt : U ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : Fin (Module.finrank ℝ E), ∀ K : Set E, IsCompact K → K ⊆ U →
      ∀ r : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
        ‖iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (G n t) (p : M) i j) y -
          iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (L.metric t) (p : M) i j) y‖ ≤ ε)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (r q : ℕ)
    (slots : Fin 2 → Fin (Module.finrank ℝ E)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ r (fun z => B n q t ((extChartAt I (p : M)).symm z)
          (fun j => chartBasisVecFiber (I := I) (p : M) (slots j) ((extChartAt I (p : M)).symm z))) y -
        iteratedFDeriv ℝ r (fun z => C q t ((extChartAt I (p : M)).symm z)
          (fun j => chartBasisVecFiber (I := I) (p : M) (slots j) ((extChartAt I (p : M)).symm z))) y‖ ≤ ε := by
  let L₀ := solutionOnRestrictOpen (I := I) L V
  have hL₀ : IsSolutionOn L₀ D := isSolutionOn_restrictOpen L hL V
  have hgramEq (g : SmoothRiemannianMetric I M) (m : ℕ)
      (i' j' : Fin (Module.finrank ℝ E)) {y : E} (hy : y ∈ U) :
      iteratedFDeriv ℝ m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g.restrictOpen (I := I) V) p i' j') y =
        iteratedFDeriv ℝ m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g (p : M) i' j') y := by
    have hh : DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g.restrictOpen (I := I) V) p i' j' =ᶠ[𝓝 y]
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g (p : M) i' j' :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hy)
        (fun z hz => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_restrictOpen_on_target g V p (hUt hz) i' j')
    exact (hh.iteratedFDeriv ℝ m).self_of_nhds
  have hlocalGram (i j : Fin (Module.finrank ℝ E)) (Q : Set E) (hQ : IsCompact Q)
      (hQU : Q ⊆ U) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ Q,
        ‖iteratedFDeriv ℝ m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) ((T n).metric t) p i j) y -
          iteratedFDeriv ℝ m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (L₀.metric t) p i j) y‖ ≤ ε := by
    obtain ⟨N, hN⟩ := hgram i j Q hQ hQU m ε hε
    refine ⟨N, fun n hn t ht y hy => ?_⟩
    rw [hmetric n t]
    change ‖iteratedFDeriv ℝ m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) ((G n t).restrictOpen (I := I) V) p i j) y -
      iteratedFDeriv ℝ m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) ((L.metric t).restrictOpen (I := I) V) p i j) y‖ ≤ ε
    rw [hgramEq (G n t) m i j (hQU hy), hgramEq (L.metric t) m i j (hQU hy)]
    exact hN n hn t ht y hy
  let coords (A : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) (n := ∞) 2) (z : E) : ℝ :=
    A ((extChartAt I (p : M)).symm z)
      (fun j => chartBasisVecFiber (I := I) (p : M) (slots j) ((extChartAt I (p : M)).symm z))
  let actual (R : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := V)) (s : ℝ) (z : E) : ℝ :=
    (iteratedDerivWithin q
      (fun t => metricTensorField (R.metric t) ((extChartAt I p).symm z)) (Iic b) s)
      (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm z))
  have hjetEq (R : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := V)) (hR : IsSolutionOn R D)
      (g : ℝ → SmoothRiemannianMetric I M)
      (hg : ∀ s, R.metric s = (g s).restrictOpen (I := I) V)
      (A : ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) (n := ∞) 2)
      (hA₀ : ∀ s, A 0 s = metricTensorField (g s))
      (hA : ∀ k s, s ≤ b → ∀ x : M,
        HasDerivWithinAt (fun u => A k u x) (A (k + 1) s x) (Iic b) s)
      {s : ℝ} (hs : s ≤ b) {y : E} (hy : y ∈ U) :
      iteratedFDeriv ℝ r (coords (A q s)) y = iteratedFDeriv ℝ r (actual R s) y := by
    have hh : coords (A q s) =ᶠ[𝓝 y] actual R s :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hy) (fun z hz =>
        ambient_time_jet_eq_in_restricted_chart V R hR hcarrier hregular hs g hg A hA₀ hA
          p (hUt hz) q slots)
    exact (hh.iteratedFDeriv ℝ r).self_of_nhds
  intro ε hε
  obtain ⟨N, hN⟩ := uniform_ordinary_metric_jets_on_compact_time T hT L₀ hL₀
    hcarrier hregular hJ hJb p hU hUt hlocalGram hK hKU r q slots ε hε
  refine ⟨N, fun n hn t ht y hy => ?_⟩
  change ‖iteratedFDeriv ℝ r (coords (B n q t)) y - iteratedFDeriv ℝ r (coords (C q t)) y‖ ≤ ε
  rw [hjetEq (T n) (hT n) (G n) (hmetric n) (B n) (hBzero n) (hB n) (hJb ht) (hKU hy),
    hjetEq L₀ hL₀ L.metric (fun _ => rfl) C hCzero hC (hJb ht) (hKU hy)]
  exact hN n hn t ht y hy

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
private theorem ambient_time_jet_eq_in_restricted_chart_on_closedWindow
    (V : TopologicalSpace.Opens M) [SigmaCompactSpace V]
    {D : Analysis.TimeInterval.RealTimeInterval} (T : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := V)) (hT : IsSolutionOn T D)
    {a c b t : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (ht : t ∈ Icc c b)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hmetric : ∀ s, T.metric s = (g s).restrictOpen (I := I) V)
    (B : ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (hBzero : ∀ s, B 0 s = metricTensorField (g s))
    (hB : ∀ q s, s ∈ Icc c b → ∀ x : M,
      HasDerivWithinAt (fun u => B q u x) (B (q + 1) s x) (Icc c b) s)
    (p : V) {y : E} (hy : y ∈ (extChartAt I p).target) (q : ℕ)
    (slots : Fin 2 → Fin (Module.finrank ℝ E)) :
    B q t ((extChartAt I (p : M)).symm y)
      (fun j => chartBasisVecFiber (I := I) (p : M) (slots j) ((extChartAt I (p : M)).symm y)) =
    (iteratedDerivWithin q
      (fun s => metricTensorField (T.metric s) ((extChartAt I p).symm y)) (Icc c b) t)
      (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm y)) := by
  let x : V := (extChartAt I p).symm y
  have hx : (x : M) ∈ (chartAt H (p : M)).source := by
    have hz := (extChartAt I p).map_target hy
    rw [extChartAt_source_eq_chartAt_source (I := I), TopologicalSpace.Opens.chartAt_eq,
      OpenPartialHomeomorph.subtypeRestr_source] at hz
    exact hz
  have hh := ambient_time_jet_chart_eq_local_on_closedWindow V T hT hac hcb hslab hregular ht g hmetric B hBzero hB
    p x hx q slots
  have hval := Geometry.Metric.extChartAt_subtype_symm_eq V p hy
  have heq := congrArg (fun z : M => B q t z
    (fun j => chartBasisVecFiber (I := I) (p : M) (slots j) z)) hval
  exact heq.symm.trans hh

theorem local_extensions_uniform_mixed_coordinate_jets_on_closedWindow
    (V : TopologicalSpace.Opens M) [SigmaCompactSpace V]
    {D : ℕ → Analysis.TimeInterval.RealTimeInterval} {D₀ : Analysis.TimeInterval.RealTimeInterval}
    (T : (n : ℕ) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := V))
    (hT : ∀ n, IsSolutionOn (T n) (D n))
    (L : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hL : IsSolutionOn L D₀)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : ∀ n, Icc a b ⊆ (D n).carrier) (hregular : ∀ n, Ioo a b ⊆ (D n).regular)
    (hslab₀ : Icc a b ⊆ D₀.carrier) (hregular₀ : Ioo a b ⊆ D₀.regular)
    (G : ℕ → ℝ → SmoothRiemannianMetric I M)
    (hmetric : ∀ n s, (T n).metric s = (G n s).restrictOpen (I := I) V)
    (B : ℕ → ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (C : ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (hBzero : ∀ n s, B n 0 s = metricTensorField (G n s))
    (hCzero : ∀ s, C 0 s = metricTensorField (L.metric s))
    (hB : ∀ n q s, s ∈ Icc c b → ∀ x : M,
      HasDerivWithinAt (fun u => B n q u x) (B n (q + 1) s x) (Icc c b) s)
    (hC : ∀ q s, s ∈ Icc c b → ∀ x : M,
      HasDerivWithinAt (fun u => C q u x) (C (q + 1) s x) (Icc c b) s)
    {J : Set ℝ} (hJ : IsCompact J) (hJb : J ⊆ Icc c b) (p : V)
    {U : Set E} (hU : IsOpen U) (hUt : U ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : Fin (Module.finrank ℝ E), ∀ K : Set E, IsCompact K → K ⊆ U →
      ∀ r : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
        ‖iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (G n t) (p : M) i j) y -
          iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (L.metric t) (p : M) i j) y‖ ≤ ε)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (r q : ℕ)
    (slots : Fin 2 → Fin (Module.finrank ℝ E)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ r (fun z => B n q t ((extChartAt I (p : M)).symm z)
          (fun j => chartBasisVecFiber (I := I) (p : M) (slots j) ((extChartAt I (p : M)).symm z))) y -
        iteratedFDeriv ℝ r (fun z => C q t ((extChartAt I (p : M)).symm z)
          (fun j => chartBasisVecFiber (I := I) (p : M) (slots j) ((extChartAt I (p : M)).symm z))) y‖ ≤ ε := by
  let L₀ := solutionOnRestrictOpen (I := I) L V
  have hL₀ : IsSolutionOn L₀ D₀ := isSolutionOn_restrictOpen L hL V
  have hgramEq (g : SmoothRiemannianMetric I M) (m : ℕ)
      (i' j' : Fin (Module.finrank ℝ E)) {y : E} (hy : y ∈ U) :
      iteratedFDeriv ℝ m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g.restrictOpen (I := I) V) p i' j') y =
        iteratedFDeriv ℝ m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g (p : M) i' j') y := by
    have hh : DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g.restrictOpen (I := I) V) p i' j' =ᶠ[𝓝 y]
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g (p : M) i' j' :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hy)
        (fun z hz => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_restrictOpen_on_target g V p (hUt hz) i' j')
    exact (hh.iteratedFDeriv ℝ m).self_of_nhds
  have hlocalGram (i j : Fin (Module.finrank ℝ E)) (Q : Set E) (hQ : IsCompact Q)
      (hQU : Q ⊆ U) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ Q,
        ‖iteratedFDeriv ℝ m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) ((T n).metric t) p i j) y -
          iteratedFDeriv ℝ m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (L₀.metric t) p i j) y‖ ≤ ε := by
    obtain ⟨N, hN⟩ := hgram i j Q hQ hQU m ε hε
    refine ⟨N, fun n hn t ht y hy => ?_⟩
    rw [hmetric n t]
    change ‖iteratedFDeriv ℝ m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) ((G n t).restrictOpen (I := I) V) p i j) y -
      iteratedFDeriv ℝ m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) ((L.metric t).restrictOpen (I := I) V) p i j) y‖ ≤ ε
    rw [hgramEq (G n t) m i j (hQU hy), hgramEq (L.metric t) m i j (hQU hy)]
    exact hN n hn t ht y hy
  let coords (A : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) (n := ∞) 2) (z : E) : ℝ :=
    A ((extChartAt I (p : M)).symm z)
      (fun j => chartBasisVecFiber (I := I) (p : M) (slots j) ((extChartAt I (p : M)).symm z))
  let actual (R : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := V)) (s : ℝ) (z : E) : ℝ :=
    (iteratedDerivWithin q
      (fun t => metricTensorField (R.metric t) ((extChartAt I p).symm z)) (Icc c b) s)
      (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm z))
  have hjetEq {D' : Analysis.TimeInterval.RealTimeInterval} (R : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := V))
      (hR : IsSolutionOn R D') (hcarR : Icc a b ⊆ D'.carrier) (hregR : Ioo a b ⊆ D'.regular)
      (g : ℝ → SmoothRiemannianMetric I M)
      (hg : ∀ s, R.metric s = (g s).restrictOpen (I := I) V)
      (A : ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) (n := ∞) 2)
      (hA₀ : ∀ s, A 0 s = metricTensorField (g s))
      (hA : ∀ k s, s ∈ Icc c b → ∀ x : M,
        HasDerivWithinAt (fun u => A k u x) (A (k + 1) s x) (Icc c b) s)
      {s : ℝ} (hs : s ∈ Icc c b) {y : E} (hy : y ∈ U) :
      iteratedFDeriv ℝ r (coords (A q s)) y = iteratedFDeriv ℝ r (actual R s) y := by
    have hh : coords (A q s) =ᶠ[𝓝 y] actual R s :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hy) (fun z hz =>
        ambient_time_jet_eq_in_restricted_chart_on_closedWindow V R hR hac hcb hcarR hregR hs g hg A hA₀ hA
          p (hUt hz) q slots)
    exact (hh.iteratedFDeriv ℝ r).self_of_nhds
  intro ε hε
  obtain ⟨N, hN⟩ := uniform_metric_time_jets_on_compact_closedWindow T hT L₀ hL₀
    hac hcb hslab hregular hslab₀ hregular₀ hJ hJb p hU hUt hlocalGram hK hKU r q slots ε hε
  refine ⟨N, fun n hn t ht y hy => ?_⟩
  change ‖iteratedFDeriv ℝ r (coords (B n q t)) y - iteratedFDeriv ℝ r (coords (C q t)) y‖ ≤ ε
  rw [hjetEq (T n) (hT n) (hslab n) (hregular n) (G n) (hmetric n) (B n) (hBzero n) (hB n) (hJb ht) (hKU hy),
    hjetEq L₀ hL₀ hslab₀ hregular₀ L.metric (fun _ => rfl) C hCzero hC (hJb ht) (hKU hy)]
  exact hN n hn t ht y hy

end

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

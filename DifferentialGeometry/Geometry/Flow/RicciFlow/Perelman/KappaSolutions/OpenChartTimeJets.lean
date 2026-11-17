module

public import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.WithinTower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.TimeJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ClosedWindowMetricFields
public import DifferentialGeometry.Geometry.Metric.Coordinates.OpenRestriction
public import DifferentialGeometry.Geometry.Metric.OpenRestrictionVolume
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Tensor.Coordinates
open _root_.Bundle Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

section Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

end Charts

section Time

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem ambient_time_jet_chart_eq_local
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    {D : RealTimeInterval} (T : SolutionOn (I := I) (M := U) D) (hT : IsSolutionOn T)
    {b t : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b) (ht : t ≤ b)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hmetric : ∀ s, T.base.metric s = (g s).restrictOpen (I := I) U)
    (B : ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (hBzero : ∀ s, B 0 s = metricTensorField (g s))
    (hB : ∀ q s, s ≤ b → ∀ x : M,
      HasDerivWithinAt (fun u => B q u x) (B (q + 1) s x) (Iic b) s)
    (p x : U) (hx : (x : M) ∈ (chartAt H (p : M)).source) (q : ℕ)
    (slots : Fin 2 → Fin (Module.finrank ℝ E)) :
    B q t (x : M) (fun j => chartBasisVecFiber (I := I) (p : M) (slots j) (x : M)) =
      (iteratedDerivWithin q (fun s => metricTensorField (T.base.metric s) x) (Iic b) t)
        (fun j => chartBasisVecFiber (I := I) p (slots j) x) := by
  obtain ⟨C, hCzero, hC⟩ := exists_ancient_ordinary_metric_time_jets T hT hcarrier hregular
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
      _ = (T.base.metric s).inner x (vU 0) (vU 1) := by
        rw [hmetric, SmoothRiemannianMetric.restrictOpen_inner]
        dsimp only [vM, vU]
        rw [chartBasisVecFiber_open U p x hx, chartBasisVecFiber_open U p x hx]
      _ = C 0 s x vU := by rw [hCzero, metricTensorField_apply]
  have heq : f q t = h q t :=
    (DifferentialGeometry.Analysis.derivWithin_tower_eq f h
      (fun q t ht => ((hf q t ht).derivWithin (uniqueDiffOn_Iic b t ht)).symm)
      (fun q t ht => ((hh q t ht).derivWithin (uniqueDiffOn_Iic b t ht)).symm)
      hzero q) ht
  change B q t (x : M) vM = C q t x vU at heq
  rw [(hC q t ht x).1] at heq
  exact heq

theorem ambient_time_jet_chart_eq_local_on_closedWindow
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    {D : RealTimeInterval} (T : SolutionOn (I := I) (M := U) D) (hT : IsSolutionOn T)
    {a c b t : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (ht : t ∈ Icc c b)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hmetric : ∀ s, T.base.metric s = (g s).restrictOpen (I := I) U)
    (B : ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (hBzero : ∀ s, B 0 s = metricTensorField (g s))
    (hB : ∀ q s, s ∈ Icc c b → ∀ x : M,
      HasDerivWithinAt (fun u => B q u x) (B (q + 1) s x) (Icc c b) s)
    (p x : U) (hx : (x : M) ∈ (chartAt H (p : M)).source) (q : ℕ)
    (slots : Fin 2 → Fin (Module.finrank ℝ E)) :
    B q t (x : M) (fun j => chartBasisVecFiber (I := I) (p : M) (slots j) (x : M)) =
      (iteratedDerivWithin q (fun s => metricTensorField (T.base.metric s) x) (Icc c b) t)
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
      _ = (T.base.metric s).inner x (vU 0) (vU 1) := by
        rw [hmetric, SmoothRiemannianMetric.restrictOpen_inner]
        dsimp only [vM, vU]
        rw [chartBasisVecFiber_open U p x hx, chartBasisVecFiber_open U p x hx]
      _ = C 0 s x vU := by rw [hCzero, metricTensorField_apply]
  have heq : f q t = h q t :=
    (DifferentialGeometry.Analysis.derivWithin_tower_eq f h
      (fun q t ht => ((hf q t ht).derivWithin (uniqueDiffOn_Icc hcb t ht)).symm)
      (fun q t ht => ((hh q t ht).derivWithin (uniqueDiffOn_Icc hcb t ht)).symm)
      hzero q) ht
  change B q t (x : M) vM = C q t x vU at heq
  rw [(hC q t ht x).1] at heq
  exact heq

end Time
end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

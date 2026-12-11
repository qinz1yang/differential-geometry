module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.IntrinsicTimeJetConvergence
public import DifferentialGeometry.Geometry.Metric.Construction.TensorBumpTimeJets
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.Locality
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.OpenTensorJets
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessComparisonConstruction

@[expose] public section

section

set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open _root_.Bundle Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

private local instance openMetricJetsC2 : IsManifold I 2 M :=
  IsManifold.of_le (n := ∞) (by decide)

theorem exists_metric_time_jets_extension_on_compact
    (U : TopologicalSpace.Opens M) {D : Analysis.TimeInterval.RealTimeInterval}
    (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := U)) (hS : ∀ n, IsSolutionOn (S n) D)
    (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hG : IsSolutionOn G D)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hcarrier : D.carrier = Icc a b) (hregular : Ioo a b ⊆ D.regular)
    (R : SmoothRiemannianMetric I U)
    (hconv : ∀ K : Set U, IsCompact K → ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b,
        metricDerivNormSupOn K r ((S n).metric t)
          ((G.metric t).restrictOpen U) R < epsilon)
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ B : ℕ → ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2,
    ∃ C : ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2,
      (∀ n t x, ∀ hx : x ∈ K, ∀ v : Fin 2 → TangentSpace I x,
        B n 0 t x v = ((S n).metric t).inner ⟨x, hKU hx⟩ (v 0) (v 1)) ∧
      (∀ t, C 0 t = DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (G.metric t)) ∧
      (∀ n q t, t ∈ Icc c b → ∀ x : M,
        HasDerivWithinAt (fun s => B n q s x) (B n (q + 1) t x) (Icc c b) t) ∧
      (∀ q t, t ∈ Icc c b → ∀ x : M,
        HasDerivWithinAt (fun s => C q s x) (C (q + 1) t x) (Icc c b) t) ∧
      ∀ r q : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ,
        ∀ n ≥ N, ∀ t ∈ Icc c b, ∀ x ∈ K,
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith r (B n q t - C q t)
            (G.metric t) (G.metric t) x ≤ epsilon := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I U.isOpen)
  obtain ⟨C, hCzero, hC⟩ := Evolution.Metric.exists_ordinary_metric_time_jets_on_closed_interval G hG
    hac hcb hcarrier hregular
  choose A hAzero hA using fun n => Evolution.Metric.exists_ordinary_metric_time_jets_on_closed_interval
    (S n) (hS n) hac hcb hcarrier hregular
  obtain ⟨chi, hchi, _hcompact, hone, hsupp, _hrange⟩ :=
    DifferentialGeometry.Analysis.exists_mfd_bump (I := I) hK U.isOpen hKU
  choose B hBvalue _hBout hBderiv using fun n => Geometry.Metric.exists_tensor_bump_time_tower U 2 (A n)
    chi hchi hsupp (Icc c b) (fun q t ht x => (hA n q t ht x).2)
  let L := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.solutionOnRestrictOpen G U
  have hL : IsSolutionOn L D := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.isSolutionOn_restrictOpen G hG U
  let C' : ℕ → ℝ → Tensor0SField (I := I) (M := U) (n := ∞) 2 :=
    fun q t => restrictOpen0S (I := I) 2 (V := U) (C q t)
  have hC'zero (t : ℝ) : C' 0 t = DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (L.metric t) := by
    ext x v
    change C 0 t (x : M) v = _
    rw [hCzero]
    rfl
  have hC'deriv (q : ℕ) (t : ℝ) (ht : t ∈ Icc c b) (x : U) :
      HasDerivWithinAt (fun s => C' q s x) (C' (q + 1) t x) (Icc c b) t := by
    let basis := Module.finBasis ℝ (TangentSpace I x)
    apply DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0S_hasDerivWithinAt_of_components basis
    intro slots
    exact (tensor0SEvalCLM (I := I) (x := (x : M))
      (fun j => basis (slots j))).hasFDerivAt.comp_hasDerivWithinAt t (hC q t ht (x : M)).2
  have hK' : IsCompact ((Subtype.val : U → M) ⁻¹' K) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK
      (fun x hx => ⟨⟨x, hKU hx⟩, rfl⟩)
  refine ⟨B, C, ?_, hCzero, hBderiv, fun q t ht x => (hC q t ht x).2, ?_⟩
  · intro n t x hx v
    have hchi1 : chi x = 1 := hone.self_of_nhdsSet hx
    rw [hBvalue n 0 t x (hKU hx) v, hchi1, one_mul, hAzero]
    rfl
  · intro r q epsilon hepsilon
    obtain ⟨N, hN⟩ := KappaSolutions.metric_time_jet_errors_uniform_on_compacts_of_closed_interval
      S hS L hL hac hcb hcarrier hregular R hconv A C' hAzero hC'zero
      (fun n q t ht x => (hA n q t ht x).2) hC'deriv hK' r q epsilon hepsilon
    refine ⟨N, fun n hn t ht x hx => ?_⟩
    let xU : U := ⟨x, hKU hx⟩
    have heq : ∀ᶠ y in 𝓝 xU,
        restrictOpen0S (I := I) 2 (V := U) (B n q t - C q t) y = (A n q t - C' q t) y := by
      have hcM : ∀ᶠ y in 𝓝 x, chi y = 1 := hone.filter_mono (nhds_le_nhdsSet hx)
      have hc : ∀ᶠ y : U in 𝓝 xU, chi (y : M) = 1 :=
        (continuous_subtype_val.tendsto xU).eventually hcM
      filter_upwards [hc] with y hy
      apply ContinuousMultilinearMap.ext
      intro v
      change B n q t (y : M) v - C q t (y : M) v = A n q t y v - C q t (y : M) v
      rw [hBvalue n q t (y : M) y.property v, hy, one_mul]
    have hnorm := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.tensor02CovDerivNormWith_eq_of_eventuallyEq
      ((G.metric t).restrictOpen U) ((G.metric t).restrictOpen U)
      (restrictOpen0S (I := I) 2 (V := U) (B n q t - C q t)) (A n q t - C' q t) r xU heq
    rw [Geometry.Metric.Convergence.tensor02CovDerivNormWith_restrictOpen0S] at hnorm
    rw [hnorm]
    exact hN n hn t ht xU hx
end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end

end

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open _root_.Bundle Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Geometry.Metric.Convergence DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N] [BoundarylessManifold I N]
  {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace ThreeSpace (M n)]
  [∀ n, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (M n)]

theorem eventually_metricComparisonOn_of_local_flow_convergence
    (U : TopologicalSpace.Opens N) {D : Analysis.TimeInterval.RealTimeInterval}
    (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := U)) (hS : ∀ n, IsSolutionOn (S n) D)
    (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := N)) (hG : IsSolutionOn G D)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hcarrier : D.carrier = Icc a b) (hregular : Ioo a b ⊆ D.regular)
    (R : SmoothRiemannianMetric I U)
    (hconv : ∀ K : Set U, IsCompact K → ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b,
        metricDerivNormSupOn K r ((S n).metric t)
          ((G.metric t).restrictOpen U) R < epsilon)
    (g : ∀ n, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (M n)) (F : ∀ n, N → M n)
    (hpair : ∀ n t, ∀ x : U, ∀ v w : TangentSpace I x,
      ((S n).metric t).inner x v w =
        (g n t).inner (F n x) (mfderiv I DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F n) (x : N) v) (mfderiv I DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F n) (x : N) w))
    {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) (hJsub : J ⊆ Icc c b)
    {K : Set N} (hK : IsCompact K) (hKU : K ⊆ U)
    (order : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᶠ n in atTop, Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn G.metric (g n) (F n)
      K J order epsilon) := by
  obtain ⟨B, C, hBzero, hCzero, hB, hC, hbound⟩ :=
    exists_metric_time_jets_extension_on_compact U S hS G hG hac hcb hcarrier hregular
      R hconv hK hKU
  have hclose : ∀ᶠ n in atTop, ∀ p q : Fin (order + 1), ∀ t ∈ Icc c b, ∀ x ∈ K,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (p : ℕ) (B n (q : ℕ) t - C (q : ℕ) t)
        (G.metric t) (G.metric t) x ≤ epsilon := by
    rw [Filter.eventually_all]
    intro p
    rw [Filter.eventually_all]
    intro q
    exact eventually_atTop.mpr (hbound p q epsilon hepsilon)
  filter_upwards [hclose] with n hn
  refine ⟨DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.metricComparisonOnOfGenuineTimeTowers G.metric (g n) (F n) K J
    hJ order epsilon (B n) C ?_ ?_ ?_ ?_ ?_⟩
  · intro t x hx v
    exact (hBzero n t x hx v).trans (hpair n t ⟨x, hKU hx⟩ (v 0) (v 1))
  · intro t x v
    rw [hCzero, DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField_apply]
  · intro q t ht x _hx
    exact (hB n q t (hJsub ht) x).mono hJsub
  · intro q t ht x _hx
    exact (hC q t (hJsub ht) x).mono hJsub
  · intro p q hpq t ht x hx
    exact hn ⟨p, by omega⟩ ⟨q, by omega⟩ t (hJsub ht) x hx
end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

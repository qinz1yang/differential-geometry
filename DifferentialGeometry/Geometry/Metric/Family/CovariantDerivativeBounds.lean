module

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.ParametricComponents
public import DifferentialGeometry.Geometry.Metric.Family.ConnectionRegularity
public import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
public import DifferentialGeometry.Geometry.Metric.Family.Regularity.Pair
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Components
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

public section

noncomputable section

open Set Filter Bundle Manifold
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Coordinates
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open scoped Manifold ContDiff BigOperators Topology

namespace DifferentialGeometry.Geometry.Metric.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

private theorem tensor_iterCov_components_contMDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (hJ : UniqueDiffOn ℝ J)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => Coordinates.chartGramMatrix (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    {r : ℕ} (A : TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) ∞ r)
    (x₀ : M) (k : ℕ) (n : Fin (r + k) → CoordinateIdx (𝕜 := ℝ) E) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => iterCov (g p.1) r A k p.2
        (frameTuple (coordinateFrameAt (I := I) x₀) p.2 n))
      (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := by
  have hsub : chartLeviCivitaGoodSet (I := I) x₀ ⊆ coordinateFrameSet (I := I) x₀ :=
    fun _ hx => chartLeviCivitaGoodSet_mem_baseSet hx
  have hbase : ∀ n : Fin r → CoordinateIdx (𝕜 := ℝ) E,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => frameComp0S A (coordinateFrameAt (I := I) x₀) p.2 n)
        (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := by
    intro n p hp
    have hx : p.2 ∈ coordinateFrameSet (I := I) x₀ :=
      chartLeviCivitaGoodSet_mem_baseSet hp.2
    have he := DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.contMDiffAt_section_apply
      (T := fun y : M => A y) (A.contMDiff p.2)
      (fun a : Fin r => coordinateFrameAt (I := I) x₀ (n a))
      (fun a => (coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffAt
        (coordinateFrameSet_open (I := I) x₀) hx (n a))
    exact (he.comp p contMDiffAt_snd).contMDiffWithinAt
  have hc := Metric.Convergence.iterCovComp_joint_contMDiffOn J (chartLeviCivitaGoodSet (I := I) x₀)
    (chartLeviCivitaGoodSet_isOpen (I := I) x₀) (coordinateFrameAt (I := I) x₀)
    (fun i => ((coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffOn i).mono hsub)
    (fun t x => Connection.christoffelSymbolInFrame (leviCivitaConnection (g t))
      (coordinateFrameAt (I := I) x₀) (coordinateFrameAt_isLocalFrame_one (I := I) x₀) x)
    (fun _ => frameComp0S A (coordinateFrameAt (I := I) x₀))
    (fun i j l => _root_.DifferentialGeometry.Geometry.Metric.connectionComponents_contMDiffOn g J hgram hJ x₀ i j l)
    hbase k n
  apply hc.congr
  intro p hp
  exact (Metric.Convergence.iterCovComp_eq_iterCov (g p.1) A (coordinateFrameAt (I := I) x₀)
    (coordinateFrameAt_isLocalFrame_one (I := I) x₀) (coordinateFrameSet_open (I := I) x₀)
    k (hsub hp.2) n).symm

private theorem tensor_iterCov_normSq_contMDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (hJ : UniqueDiffOn ℝ J)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => Coordinates.chartGramMatrix (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    {r : ℕ} (A : TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) ∞ r) (k : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => normSq0S (g p.1) p.2 (r + k)
        (iterCov (g p.1) r A k p.2))
      (J ×ˢ (univ : Set M)) := by
  classical
  intro p hp
  let u := chartLeviCivitaGoodSet (I := I) p.2
  let frame := coordinateFrameAt (I := I) p.2
  let inv := fun q : ℝ × M => fun i j : CoordinateIdx (𝕜 := ℝ) E =>
    MetricCompatibility.inverseMetricFlatModelInChartComponent (g q.1) p.2 i j (extChartAt I p.2 q.2)
  let comp := fun q : ℝ × M => fun n : Fin (r + k) → CoordinateIdx (𝕜 := ℝ) E =>
    iterCov (g q.1) r A k q.2
      (frameTuple frame q.2 n)
  have hs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => ∑ ns : Fin (r + k) → CoordinateIdx (𝕜 := ℝ) E,
        ∑ ms : Fin (r + k) → CoordinateIdx (𝕜 := ℝ) E,
          (∏ i : Fin (r + k), inv q (ns i) (ms i)) * comp q ns * comp q ms) (J ×ˢ u) := by
    intro q hq
    refine ContMDiffWithinAt.sum fun ns _ => ContMDiffWithinAt.sum fun ms _ => ?_
    exact ((ContMDiffWithinAt.prod fun i _ =>
      _root_.DifferentialGeometry.Geometry.Metric.inverseComponents_contMDiffOn g J hgram p.2 (ns i) (ms i) q hq).mul
        (tensor_iterCov_components_contMDiffOn g J hJ hgram A p.2 k ns q hq)).mul
        (tensor_iterCov_components_contMDiffOn g J hJ hgram A p.2 k ms q hq)
  have hn : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => normSq0S (g q.1) q.2 (r + k)
        (iterCov (g q.1) r A k q.2)) (J ×ˢ u) := by
    apply hs.congr
    intro q hq
    have hx := chartLeviCivitaGoodSet_mem_baseSet hq.2
    rw [normSq0S_eq_coord (g q.1) q.2 (r + k) (coordinateFrameAtBasis (I := I) p.2 hx)
      (inv q) (MetricCompatibility.gInvBasisAt (g q.1) p.2 hx)]
    have hb (slots : Fin (r + k) → CoordinateIdx (𝕜 := ℝ) E) :
        (fun j => coordinateFrameAtBasis (I := I) p.2 hx (slots j)) = frameTuple frame q.2 slots := by
      funext j
      exact coordinateFrameAt_basis_apply (I := I) p.2 hx (slots j)
    simp only [coordInner0S, tensor0SComponent_apply, hb]
    rfl
  have hx : p.2 ∈ u := self_mem_chartLeviCivitaGoodSet (I := I) p.2
  apply (hn p ⟨hp.1, hx⟩).mono_of_mem_nhdsWithin
  have hu : {q : ℝ × M | q.2 ∈ u} ∈ 𝓝 p :=
    ((chartLeviCivitaGoodSet_isOpen (I := I) p.2).preimage continuous_snd).mem_nhds hx
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hu] with q hq hqu
  exact ⟨hq.1, hqu⟩

theorem contMDiffOn_normSq_iterCov
    {D : Analysis.TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn (I := I) (M := M) D g)
    {r : ℕ} (A : TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) ∞ r) (k : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M =>
        normSq0S (g p.1) p.2 (r + k) (iterCov (g p.1) r A k p.2))
      (D.regular ×ˢ (univ : Set M)) := by
  have hmetric : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (D.regular ×ˢ (Set.univ : Set M)) := by
    intro p hp
    exact (hg.metricCLMSmoothAt (D.regular_isOpen.mem_nhds hp.1)).contMDiffWithinAt
  have hgram := chartGramMatrix_joint_contMDiffOn g D.regular hmetric
  exact tensor_iterCov_normSq_contMDiffOn g D.regular D.regular_isOpen.uniqueDiffOn hgram A k

theorem exists_pos_bound_iterCov_on_compact_time
    {D : Analysis.TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn (I := I) (M := M) D g)
    {r : ℕ} (A : TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) ∞ r) (k : ℕ)
    {K : Set ℝ} {L : Set M} (hK : IsCompact K) (hL : IsCompact L)
    (hKreg : K ⊆ D.regular) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ K, ∀ x ∈ L,
      Real.sqrt (normSq0S (g t) x (r + k)
        (iterCov (g t) r A k x)) ≤ C := by
  have hn := contMDiffOn_normSq_iterCov hg A k
  have hc := hn.continuousOn.sqrt.mono (prod_mono hKreg (subset_univ L))
  obtain ⟨C, hC⟩ := (hK.prod hL).exists_bound_of_continuousOn hc
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro t ht x hx
  have hh := hC (t, x) ⟨ht, hx⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hh
  exact hh.trans (le_max_right _ _)

theorem exists_pos_bound_iterCov_scalar_on_compact
    {D : Analysis.TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn (I := I) (M := M) D g)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (k : ℕ)
    {K : Set ℝ} {L : Set M} (hK : IsCompact K) (hL : IsCompact L)
    (hKreg : K ⊆ D.regular) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ K, ∀ x ∈ L,
      Real.sqrt (normSq0S (g t) x (0 + k)
        (iterCov (g t) 0 (TensorField.Coordinates.Field.Tensor0SField.fromScalarField ∞ f hf) k x)) ≤ C :=
  exists_pos_bound_iterCov_on_compact_time hg (TensorField.Coordinates.Field.Tensor0SField.fromScalarField ∞ f hf) k hK hL hKreg

end DifferentialGeometry.Geometry.Metric.Family

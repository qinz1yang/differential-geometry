module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic.Cases
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Basic
public import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Inner.Defs
public import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Inner.ChartTensorInner
public import DifferentialGeometry.Analysis.InnerProductSpace.UniformQuadraticForm
public import DifferentialGeometry.Analysis.Integration.L2.CompactSupport
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Metric.InverseGram

@[expose] public section

noncomputable section

open Set

namespace DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.InnerBounds



variable {X V : Type*}
  [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Finite ι]

theorem continuousOn_quadratic_form_of_coefficients
    (b : Module.Basis ι ℝ V) (B : X → V →L[ℝ] V →L[ℝ] ℝ) {S : Set X}
    (h : ∀ i j, ContinuousOn (fun x => B x (b i) (b j)) S) :
    ContinuousOn (fun p : X × V => B p.1 p.2 p.2) (S ×ˢ univ) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have key : ∀ (x : X) (c d : ι → ℝ),
      B x (∑ i, c i • b i) (∑ j, d j • b j) =
        ∑ i, ∑ j, c i * d j * B x (b i) (b j) := by
    intro x c d
    have h1 : B x (∑ i, c i • b i) = ∑ i, c i • B x (b i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul]
    have h2 : ∀ i, B x (b i) (∑ j, d j • b j) = ∑ j, d j • B x (b i) (b j) := fun i => by
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul]
    rw [h1, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_apply, h2 i, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, smul_eq_mul]
  have hexp : ∀ (x : X) (v : V),
      B x v v = ∑ i, ∑ j, (b.coord i v) * (b.coord j v) * B x (b i) (b j) := by
    intro x v
    have hv : (∑ i, b.coord i v • b i) = v := b.sum_repr v
    calc B x v v
        = B x (∑ i, b.coord i v • b i) (∑ j, b.coord j v • b j) := by rw [hv]
      _ = ∑ i, ∑ j, (b.coord i v) * (b.coord j v) * B x (b i) (b j) := key x _ _
  have hcoord : ∀ i, Continuous (fun v : V => b.coord i v) := fun i =>
    (b.coord i).continuous_of_finiteDimensional
  have hsum : ContinuousOn
      (fun p : X × V => ∑ i, ∑ j,
        (b.coord i p.2) * (b.coord j p.2) * B p.1 (b i) (b j)) (S ×ˢ univ) := by
    refine continuousOn_finsetSum _ ?_
    intro i _
    refine continuousOn_finsetSum _ ?_
    intro j _
    have h1 : ContinuousOn (fun p : X × V => b.coord i p.2) (S ×ˢ univ) :=
      (hcoord i).comp_continuousOn continuous_snd.continuousOn
    have h2 : ContinuousOn (fun p : X × V => b.coord j p.2) (S ×ˢ univ) :=
      (hcoord j).comp_continuousOn continuous_snd.continuousOn
    have h3 : ContinuousOn (fun p : X × V => B p.1 (b i) (b j)) (S ×ˢ univ) :=
      (h i j).comp continuousOn_fst (fun p hp => hp.1)
    exact (h1.mul h2).mul h3
  exact hsum.congr fun p _ => hexp p.1 p.2

theorem continuous_quadratic_form_of_coefficients
    (b : Module.Basis ι ℝ V) (B : X → V →L[ℝ] V →L[ℝ] ℝ)
    (h : ∀ i j, Continuous (fun x => B x (b i) (b j))) :
    Continuous (fun p : X × V => B p.1 p.2 p.2) := by
  have h' := continuousOn_quadratic_form_of_coefficients b B (S := univ)
    (fun i j => (h i j).continuousOn)
  simpa using h'



end DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.InnerBounds

end

noncomputable section

open Bundle Set IsManifold ContinuousLinearMap
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.InnerBounds




open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.TensorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


section JointCont

variable [NeZero (Module.finrank ℝ E)]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartTensorInnerPointwise_rs_model_quadratic_continuousOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ContinuousOn
      (fun bT : M × TensorRSModel r s ℝ E =>
          ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M)
            g r s α bT.1 bT.2 bT.2)
      ((trivializationAt E (TangentSpace I) α).baseSet ×ˢ Set.univ) := by
  classical
  let ι := Fin (Module.finrank ℝ (TensorRSModel r s ℝ E))
  let basis : Module.Basis ι ℝ (TensorRSModel r s ℝ E) :=
    Module.finBasis ℝ (TensorRSModel r s ℝ E)
  set baseSet : Set M := (trivializationAt E (TangentSpace I) α).baseSet with hbaseSet_def
  let B : M → TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E →L[ℝ] ℝ := fun b =>
    LinearMap.toContinuousLinearMap
      { toFun := fun T₀ =>
          LinearMap.toContinuousLinearMap
            { toFun := fun T₁ =>
                ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b T₀ T₁
              map_add' := fun T₁ T₁' =>
                ChartTensor.Inner.chartTensorInnerPointwise_rs_model_add_right
                  (I := I) (M := M) g r s α b T₀ T₁ T₁'
              map_smul' := fun c T₁ =>
                ChartTensor.Inner.chartTensorInnerPointwise_rs_model_smul_right
                  (I := I) (M := M) g r s α b c T₀ T₁ }
        map_add' := fun T₀ T₀' => by
          ext T₁
          exact ChartTensor.Inner.chartTensorInnerPointwise_rs_model_add_left
            (I := I) (M := M) g r s α b T₀ T₀' T₁
        map_smul' := fun c T₀ => by
          ext T₁
          exact ChartTensor.Inner.chartTensorInnerPointwise_rs_model_smul_left
            (I := I) (M := M) g r s α b c T₀ T₁ }
  have hB : ∀ i j : ι, ContinuousOn (fun x : M => B x (basis i) (basis j)) baseSet := by
    intro i j
    exact (ChartTensor.Inner.chartTensorInnerPointwise_rs_model_contMDiffOn
      (I := I) (M := M) g r s α (basis i) (basis j)).continuousOn
  have h := DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.InnerBounds.continuousOn_quadratic_form_of_coefficients
    basis B (S := baseSet) hB
  simpa [B, baseSet] using h

end JointCont




end DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.InnerBounds

end

open DifferentialGeometry.Geometry.Metric.PointwiseInner
  (tensorInnerPointwise
    tensorInnerPointwise_eq_zero_iff
    tensorInnerPointwise_nonneg)

noncomputable section

open Bundle Set IsManifold ContinuousLinearMap Metric
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.InnerBounds




open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.InnerBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section TwistInvertible

noncomputable def chartRSTwistInv
    (α : M) (b : M) (r s : ℕ) (T : TensorRSModel r s ℝ E) :
    TensorRSModel r s ℝ E :=
  (ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin s => chartTrivializationLinearMapSymm (I := I) (M := M) α b)).comp <|
    T.comp
      ((ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b)))

@[simp]
lemma chartRSTwistInv_apply
    (α b : M) (r s : ℕ) (T : TensorRSModel r s ℝ E)
    (α' : Tensor0SModel r ℝ E) :
    chartRSTwistInv (I := I) (M := M) α b r s T α' =
      (T (α'.compContinuousLinearMap
            (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α
              b))).compContinuousLinearMap
        (fun _ : Fin s => chartTrivializationLinearMapSymm (I := I) (M := M) α b) := by
  rfl

lemma chartRSTwistInv_eq_congrLinearEquiv_symm
    (α b : M) (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (r s : ℕ) (T : TensorRSModel r s ℝ E) :
    chartRSTwistInv (I := I) (M := M) α b r s T =
      (TensorRSModel.congrLinearEquiv
        (ChartTensor.Inner.chartTransitionLinearEquiv (I := I) (M := M) α hb) r s).symm T := by
  refine ContinuousLinearMap.ext ?_
  intro α'
  rw [chartRSTwistInv_apply]
  have hL : ((ChartTensor.Inner.chartTransitionLinearEquiv (I := I) (M := M) α hb : E ≃L[ℝ] E) :
      E →L[ℝ] E) = chartTrivializationLinearMap (I := I) (M := M) α b := by
    ext v
    rfl
  have hL' : (((ChartTensor.Inner.chartTransitionLinearEquiv (I := I) (M := M) α hb).symm : E ≃L[ℝ] E) :
      E →L[ℝ] E) = chartTrivializationLinearMapSymm (I := I) (M := M) α b := by
    ext v
    rfl
  rw [TensorRSModel.congrLinearEquiv]
  rw [ContinuousLinearEquiv.arrowCongr_symm]
  rw [ContinuousLinearEquiv.arrowCongr_apply]
  simp only [ContinuousLinearEquiv.continuousMultilinearMapCongrLeft_symm,
    ContinuousLinearEquiv.continuousMultilinearMapCongrLeft_apply,
    ContinuousLinearEquiv.symm_symm, hL, hL']

lemma chartRSTwistInv_chartRSTwist
    (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (r s : ℕ) (T : TensorRSModel r s ℝ E) :
    chartRSTwistInv (I := I) (M := M) α b r s
        (ChartTensor.Inner.chartRSTwist (I := I) (M := M) α b r s T) = T := by
  rw [chartRSTwistInv_eq_congrLinearEquiv_symm (I := I) (M := M) α b hb r s,
    ChartTensor.Inner.chartRSTwist_eq_congrLinearEquiv (I := I) (M := M) α b hb r s]
  exact ContinuousLinearEquiv.symm_apply_apply _ _

lemma chartRSTwist_chartRSTwistInv
    (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (r s : ℕ) (T : TensorRSModel r s ℝ E) :
    ChartTensor.Inner.chartRSTwist (I := I) (M := M) α b r s
        (chartRSTwistInv (I := I) (M := M) α b r s T) = T := by
  rw [ChartTensor.Inner.chartRSTwist_eq_congrLinearEquiv (I := I) (M := M) α b hb r s,
    chartRSTwistInv_eq_congrLinearEquiv_symm (I := I) (M := M) α b hb r s]
  exact ContinuousLinearEquiv.apply_symm_apply _ _

lemma chartRSTwist_injective
    (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (r s : ℕ) :
    Function.Injective
      (ChartTensor.Inner.chartRSTwist (I := I) (M := M) α b r s) := by
  intro T₀ T₁ h
  rw [ChartTensor.Inner.chartRSTwist_eq_congrLinearEquiv (I := I) (M := M) α b hb r s] at h
  exact (TensorRSModel.congrLinearEquiv
    (ChartTensor.Inner.chartTransitionLinearEquiv (I := I) (M := M) α hb) r s).injective h

lemma chartRSTwist_ne_zero
    (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (r s : ℕ) {T : TensorRSModel r s ℝ E} (hT : T ≠ 0) :
    ChartTensor.Inner.chartRSTwist (I := I) (M := M) α b r s T ≠ 0 := by
  intro hzero
  have hzero' : TensorRSModel.congrLinearEquiv
      (ChartTensor.Inner.chartTransitionLinearEquiv (I := I) (M := M) α hb) r s T = 0 := by
    rw [← ChartTensor.Inner.chartRSTwist_eq_congrLinearEquiv (I := I) (M := M) α b hb r s]
    exact hzero
  exact hT ((TensorRSModel.congrLinearEquiv
    (ChartTensor.Inner.chartTransitionLinearEquiv (I := I) (M := M) α hb) r s).injective (by
      simpa using hzero'))

end TwistInvertible

section Positivity

lemma chartTensorInnerPointwise_rs_model_pos_of_ne_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    {T : TensorRSModel r s ℝ E} (hT : T ≠ 0) :
    0 < ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b T T := by
  classical
  rw [ChartTensor.Inner.chartTensorInnerPointwise_rs_model_eq_tensorInnerPointwise
      (I := I) (M := M) g r s α hb T T]
  have hTwist_ne : ChartTensor.Inner.chartRSTwist (I := I) (M := M) α b r s T ≠ 0 :=
    chartRSTwist_ne_zero (I := I) (M := M) α hb r s hT
  set Q : ℝ :=
    tensorInnerPointwise (I := I) (M := M) g r s b
      (ChartTensor.Inner.chartRSTwist (I := I) (M := M) α b r s T)
      (ChartTensor.Inner.chartRSTwist (I := I) (M := M) α b r s T)
  have hQ_nn : 0 ≤ Q :=
    tensorInnerPointwise_nonneg (I := I) (M := M) g r s b _
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have := (tensorInnerPointwise_eq_zero_iff (I := I) (M := M) g r s b
      (ChartTensor.Inner.chartRSTwist (I := I) (M := M) α b r s T)).mp hQ0
    exact hTwist_ne this
  exact lt_of_le_of_ne hQ_nn (Ne.symm hQ_ne)

end Positivity

section Compactness

variable [CompactSpace M]

lemma pouTsupport_isCompact
    [T2Space M] [SigmaCompactSpace M] (α : M) :
    IsCompact (tsupport (fun x : M =>
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) :=
  (isClosed_tsupport _).isCompact

omit [CompactSpace M] in
lemma pouTsupport_subset_baseSet
    [T2Space M] [SigmaCompactSpace M] (α : M) :
    tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ⊆
      (trivializationAt E (TangentSpace I) α).baseSet := by
  intro x hx
  rw [DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_baseSet_eq_chartAt_source]
  exact (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I M) α hx

end Compactness

noncomputable def chartTensorInnerPointwiseRsModelForm
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α b : M) :
    TensorRSModel r s ℝ E →ₗ[ℝ] TensorRSModel r s ℝ E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun T U => ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b T U)
    (fun T T' U => ChartTensor.Inner.chartTensorInnerPointwise_rs_model_add_left
      (I := I) (M := M) g r s α b T T' U)
    (fun c T U => ChartTensor.Inner.chartTensorInnerPointwise_rs_model_smul_left
      (I := I) (M := M) g r s α b c T U)
    (fun T U U' => ChartTensor.Inner.chartTensorInnerPointwise_rs_model_add_right
      (I := I) (M := M) g r s α b T U U')
    (fun c T U => ChartTensor.Inner.chartTensorInnerPointwise_rs_model_smul_right
      (I := I) (M := M) g r s α b c T U)

@[simp]
lemma chartTensorInnerPointwiseRsModelForm_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α b : M)
    (T U : TensorRSModel r s ℝ E) :
    chartTensorInnerPointwiseRsModelForm (I := I) (M := M) g r s α b T U =
      ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b T U := rfl

section LowerBound

variable [NeZero (Module.finrank ℝ E)]
variable [T2Space M] [CompactSpace M]

omit [T2Space M] [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_chartTensorInnerPointwise_rs_model_lower_bound_on_compact
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {K_M : Set M} (hK_M_compact : IsCompact K_M)
    (hK_M_sub_baseSet :
      K_M ⊆ (trivializationAt E (TangentSpace I) α).baseSet) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ b : M, b ∈ K_M →
        ∀ T : TensorRSModel r s ℝ E, ‖T‖ = 1 →
          ε ≤ ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M)
            g r s α b T T := by
  classical
  let Q : M → TensorRSModel r s ℝ E →ₗ[ℝ] TensorRSModel r s ℝ E →ₗ[ℝ] ℝ :=
    fun b => chartTensorInnerPointwiseRsModelForm (I := I) (M := M) g r s α b
  have hQ : ContinuousOn (fun p : M × TensorRSModel r s ℝ E => Q p.1 p.2 p.2)
      (K_M ×ˢ (Set.univ : Set (TensorRSModel r s ℝ E))) := by
    refine (chartTensorInnerPointwise_rs_model_quadratic_continuousOn
      (I := I) (M := M) g r s α).mono ?_
    intro p hp
    exact ⟨hK_M_sub_baseSet hp.1, Set.mem_univ _⟩
  have hpos : ∀ b ∈ K_M, ∀ T : TensorRSModel r s ℝ E, T ≠ 0 → 0 < Q b T T := by
    intro b hb T hT
    exact chartTensorInnerPointwise_rs_model_pos_of_ne_zero
      (I := I) (M := M) g r s α (hK_M_sub_baseSet hb) hT
  obtain ⟨ε, _C, hε, _hC, hbounds⟩ :=
    DifferentialGeometry.Analysis.exists_uniform_quadratic_form_bounds_of_compact
      (X := M) (V := TensorRSModel r s ℝ E) (K := K_M) hK_M_compact hQ hpos
  refine ⟨ε, hε, ?_⟩
  intro b hb T hT
  simpa [Q, hT] using (hbounds b hb T).1

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_chartTensorInnerPointwise_rs_model_lower_bound_on_pouTsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ b : M, b ∈ tsupport (fun x : M =>
          ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ∀ T : TensorRSModel r s ℝ E, ‖T‖ = 1 →
          ε ≤ ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M)
            g r s α b T T :=
  exists_chartTensorInnerPointwise_rs_model_lower_bound_on_compact
    (I := I) (M := M) g r s α
    (pouTsupport_isCompact (I := I) (M := M) α)
    (pouTsupport_subset_baseSet (I := I) (M := M) α)

end LowerBound




end DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.InnerBounds

end

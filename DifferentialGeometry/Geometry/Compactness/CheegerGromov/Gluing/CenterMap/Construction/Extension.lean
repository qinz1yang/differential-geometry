module

public import DifferentialGeometry.Analysis.Calculus.Inverse.MovingImplicit
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.Average.Basic
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.NormalCoordinates.InverseDistance
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.Smoothness

@[expose] public section

open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.CenterMap.Construction


open Set _root_.Bundle _root_.Manifold
open scoped _root_.Topology _root_.Manifold ContDiff
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Exponential.DiagonalExponential

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [ConnectedSpace M] [T3Space M]

noncomputable def centerConfigurationOn
    (g : SmoothRiemannianMetric I M) (p : M) {ι : Type} [Fintype ι]
    (join : M -> M -> Real -> M) (r : Real)
    (V : Set ((ι -> Real) × (ι -> E)))
    (h : forall params, params ∈ V ->
      CenterOfMass.CenterOfMassConditions (I := I) g params.1
        (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i))
        join p r) :
    ((ι -> Real) × (ι -> E)) -> M :=
  CenterOfMass.Average.centerAverageOn (I := I) g V (fun params => params.1)
    (fun params i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i))
    join (fun _ => p) (fun _ => r) (fun _ => p) h

noncomputable def chartCenterOn
    (g : SmoothRiemannianMetric I M) (p : M) {ι : Type} [Fintype ι]
    (join : M -> M -> Real -> M) (r : Real)
    (V : Set ((ι -> Real) × (ι -> E)))
    (h : forall params, params ∈ V ->
      CenterOfMass.CenterOfMassConditions (I := I) g params.1
        (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i))
        join p r)
    (params : (ι -> Real) × (ι -> E)) : E :=
  NormalCoordinates.normalChartAt (I := I) g p (centerConfigurationOn (I := I) g p join r V h params)

theorem centerConfigurationOn_eq
    (g : SmoothRiemannianMetric I M) (p : M) {ι : Type} [Fintype ι]
    (join : M -> M -> Real -> M) (r : Real)
    {V : Set ((ι -> Real) × (ι -> E))}
    (h : forall params, params ∈ V ->
      CenterOfMass.CenterOfMassConditions (I := I) g params.1
        (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i))
        join p r)
    {params : (ι -> Real) × (ι -> E)} (hparams : params ∈ V) :
    centerConfigurationOn (I := I) g p join r V h params =
      CenterOfMass.centerOfMass (I := I) g params.1
        (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i))
        join p r (h params hparams) := by
  exact CenterOfMass.Average.centerAverage.on_eq (I := I) (g := g)
    (μ := fun q : (ι -> Real) × (ι -> E) => q.1)
    (points := fun q i => (NormalCoordinates.normalChartAt (I := I) g p).symm (q.2 i))
    (join := join) (p := fun _ => p) (r := fun _ => r) (qstar := fun _ => p)
    h hparams

section SmoothDomain

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem centerOfMass_normalChartCenterOfMassEquationWithBranch_eq_zero
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {ι : Type} [Fintype ι] (mu : ι -> Real) (xi : ι -> E)
    (join : M -> M -> Real -> M) (r : Real)
    (h : CenterOfMass.CenterOfMassConditions (I := I) g mu
      (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))
      join p r)
    (hcenter : CenterOfMass.centerOfMass (I := I) g mu
      (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))
      join p r h ∈ (NormalCoordinates.normalChartAt (I := I) g p).source)
    (hdiff :
      letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
        ⟨g.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
        ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
      letI : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
      ∀ i : ι, MDifferentiableAt I 𝓘(Real, Real)
        (CenterOfMass.halfSqDist
          ((NormalCoordinates.normalChartAt (I := I) g p).symm (xi i)))
        (CenterOfMass.centerOfMass (I := I) g mu
          (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
          join p r h))
    (hsrc :
      letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
        ⟨g.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
        ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
      letI : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
      ∀ i : ι, (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i) ∈
        (NormalCoordinates.normalChartAt (I := I) g
          (CenterOfMass.centerOfMass (I := I) g mu
            (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
            join p r h)).source)
    (hsmall :
      letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
        ⟨g.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
        ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
      letI : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
      ∀ i : ι,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i) ≠
          CenterOfMass.centerOfMass (I := I) g mu
            (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
            join p r h ->
        Real.sqrt
          (g.inner
            (CenterOfMass.centerOfMass (I := I) g mu
              (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
              join p r h)
            (NormalCoordinates.normalChartAt (I := I) g
              (CenterOfMass.centerOfMass (I := I) g mu
                (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
                join p r h)
              ((NormalCoordinates.normalChartAt (I := I) g p).symm (xi i)) : E)
            (NormalCoordinates.normalChartAt (I := I) g
              (CenterOfMass.centerOfMass (I := I) g mu
                (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
                join p r h)
              ((NormalCoordinates.normalChartAt (I := I) g p).symm (xi i)) : E)) <
          CenterOfMass.centerOfMass.equationRadius (I := I) h)
    (hread : ∀ i,
      (CenterOfMass.centerOfMass (I := I) g mu
          (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
          join p r h,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i)) ∈ B.coordinateDomain)
    (hreal : ∀ i,
      Real.sqrt
        (g.inner
          (CenterOfMass.centerOfMass (I := I) g mu
            (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
            join p r h)
          (B.inv
            (CenterOfMass.centerOfMass (I := I) g mu
                (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
                join p r h,
              (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))).snd
          (B.inv
            (CenterOfMass.centerOfMass (I := I) g mu
                (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
                join p r h,
              (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))).snd) <
        Exponential.expDiffeoRadius (I := I) g hEnorm
          (CenterOfMass.centerOfMass (I := I) g mu
            (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
            join p r h)) :
    CenterOfMass.normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B
      (NormalCoordinates.normalChartAt (I := I) g p
        (CenterOfMass.centerOfMass (I := I) g mu
          (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))
          join p r h))
      (mu, xi) = 0 := by
  let c := CenterOfMass.centerOfMass (I := I) g mu
    (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))
    join p r h
  obtain ⟨i₀, _⟩ := h.μ_pos
  have hbase : c ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    with_unfolding_all exact (hread i₀).2
  have hpt (i : ι) :
      B.inv (c, (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i)) =
        (⟨c, (show TangentSpace I c from
          (NormalCoordinates.normalChartAt (I := I) g c
            ((NormalCoordinates.normalChartAt (I := I) g p).symm (xi i)) : E))⟩ :
          TangentBundle I M) := by
    exact B.inv_eq_normal_lt (hread i).1 (hreal i)
  have hbook := CenterOfMass.centerOfMass.expInv_equation_of_lt (I := I) h hdiff hsrc hsmall
  have hcoordinates := (CenterOfMass.weighted_diagonalInverseCoordinates_sum_eq_zero_iff (I := I) g hEnorm p B mu c
    (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))
    hbase hpt).2 hbook
  have hdecode : (NormalCoordinates.normalChartAt (I := I) g p).symm
      (NormalCoordinates.normalChartAt (I := I) g p c) = c :=
    (NormalCoordinates.normalChartAt (I := I) g p).left_inv hcenter
  unfold CenterOfMass.normalChartCenterOfMassEquationWithBranch
  rw [hdecode]
  exact hcoordinates

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem centerOfMass_normalChartCenterOfMassEquationStandard_eq_zero
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) {ι : Type} [Fintype ι] (mu : ι -> Real) (xi : ι -> E)
    (join : M -> M -> Real -> M) (r : Real)
    (h : CenterOfMass.CenterOfMassConditions (I := I) g mu
      (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))
      join p r)
    (hcenter : CenterOfMass.centerOfMass (I := I) g mu
      (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))
      join p r h ∈ (NormalCoordinates.normalChartAt (I := I) g p).source)
    (hdiff :
      letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
        ⟨g.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
        ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
      letI : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
      ∀ i : ι, MDifferentiableAt I 𝓘(Real, Real)
        (CenterOfMass.halfSqDist
          ((NormalCoordinates.normalChartAt (I := I) g p).symm (xi i)))
        (CenterOfMass.centerOfMass (I := I) g mu
          (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
          join p r h))
    (hsrc :
      letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
        ⟨g.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
        ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
      letI : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
      ∀ i : ι, (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i) ∈
        (NormalCoordinates.normalChartAt (I := I) g
          (CenterOfMass.centerOfMass (I := I) g mu
            (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
            join p r h)).source)
    (hsmall :
      letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
        ⟨g.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
        ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
      letI : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
      ∀ i : ι,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i) ≠
          CenterOfMass.centerOfMass (I := I) g mu
            (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
            join p r h ->
        Real.sqrt
          (g.inner
            (CenterOfMass.centerOfMass (I := I) g mu
              (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
              join p r h)
            (NormalCoordinates.normalChartAt (I := I) g
              (CenterOfMass.centerOfMass (I := I) g mu
                (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
                join p r h)
              ((NormalCoordinates.normalChartAt (I := I) g p).symm (xi i)) : E)
            (NormalCoordinates.normalChartAt (I := I) g
              (CenterOfMass.centerOfMass (I := I) g mu
                (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
                join p r h)
              ((NormalCoordinates.normalChartAt (I := I) g p).symm (xi i)) : E)) <
          CenterOfMass.centerOfMass.equationRadius (I := I) h)
    (hbase : CenterOfMass.centerOfMass (I := I) g mu
      (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))
      join p r h ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (hproj : ∀ i,
      (diagExpInv (I := I) g hEnorm p
        (CenterOfMass.centerOfMass (I := I) g mu
            (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
            join p r h,
          (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))).proj =
        CenterOfMass.centerOfMass (I := I) g mu
          (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
          join p r h)
    (hintr : ∀ i,
      Exponential.Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm
        (CenterOfMass.centerOfMass (I := I) g mu
          (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
          join p r h)
        (diagExpInv (I := I) g hEnorm p
          (CenterOfMass.centerOfMass (I := I) g mu
              (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
              join p r h,
            (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))).snd =
          (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))
    (hreal : ∀ i,
      Real.sqrt
        (g.inner
          (CenterOfMass.centerOfMass (I := I) g mu
            (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
            join p r h)
          (diagExpInv (I := I) g hEnorm p
            (CenterOfMass.centerOfMass (I := I) g mu
                (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
                join p r h,
              (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))).snd
          (diagExpInv (I := I) g hEnorm p
            (CenterOfMass.centerOfMass (I := I) g mu
                (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
                join p r h,
              (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))).snd) <
        Exponential.expDiffeoRadius (I := I) g hEnorm
          (CenterOfMass.centerOfMass (I := I) g mu
            (fun j => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi j))
            join p r h)) :
    CenterOfMass.normalChartCenterOfMassEquationStandard (I := I) g hEnorm p
      (NormalCoordinates.normalChartAt (I := I) g p
        (CenterOfMass.centerOfMass (I := I) g mu
          (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))
          join p r h))
      (mu, xi) = 0 := by
  let c := CenterOfMass.centerOfMass (I := I) g mu
    (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))
    join p r h
  have hbook := CenterOfMass.centerOfMass.expInv_equation_of_lt (I := I) h hdiff hsrc hsmall
  have hpt (i : ι) := CenterOfMass.diagInv_eq_normal_lt (I := I) g hEnorm p c
    ((NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))
    (hproj i) (hintr i) (hreal i)
  have hcoordinates := (CenterOfMass.weighted_trivialized_diagExpInv_sum_eq_zero_iff (I := I) g hEnorm p mu c
    (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (xi i))
    hbase hpt).2 hbook
  have hdecode : (NormalCoordinates.normalChartAt (I := I) g p).symm
      (NormalCoordinates.normalChartAt (I := I) g p c) = c :=
    (NormalCoordinates.normalChartAt (I := I) g p).left_inv hcenter
  unfold CenterOfMass.normalChartCenterOfMassEquationStandard
  rw [hdecode]
  exact hcoordinates

omit [T3Space M] in
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [ConnectedSpace M] in
theorem exists_center_of_mass_equation_extension_with_branch
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (D : DiagonalInverseBranch (I := I) g hEnorm p)
    {ι : Type} [Fintype ι]
    {A B : Set ((ι -> Real) × (ι -> E))} (hA : IsCompact A) (hAB : A ⊆ B)
    (c : ((ι -> Real) × (ι -> E)) -> E) (hc : ContinuousOn c B)
    (hzero : ∀ params ∈ B,
      CenterOfMass.normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p D (c params) params = 0)
    (hjoint : ∀ params ∈ A, ContDiffAt Real 1
      (fun w : E × ((ι -> Real) × (ι -> E)) =>
        CenterOfMass.normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p D w.1 w.2) (c params, params))
    (hinv : ∀ params ∈ A, ∃ L : E ≃L[Real] E,
      HasFDerivAt
        (fun z : E => CenterOfMass.normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p D z params)
        (L : E →L[Real] E) (c params)) :
    ∃ (T : Set (E × ((ι -> Real) × (ι -> E))))
        (V : Set ((ι -> Real) × (ι -> E)))
        (z : ((ι -> Real) × (ι -> E)) -> E),
      IsOpen T ∧ IsOpen V ∧
      (∀ params ∈ A, (c params, params) ∈ T) ∧
      Set.InjOn
        (fun w : E × ((ι -> Real) × (ι -> E)) =>
          (CenterOfMass.normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p D w.1 w.2, w.2)) T ∧
      A ⊆ V ∧ ContinuousOn z V ∧
      (∀ params ∈ V, CenterOfMass.normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p D (z params) params = 0) ∧
      Set.EqOn z c (B ∩ V) := by
  apply Analysis.exists_root_extension_of_local_homeomorph
    (G := fun z params => CenterOfMass.normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p D z params)
    hA hAB c hc hzero
  intro params hparams
  exact CenterOfMass.existsPinnedLocal
    (fun z params => CenterOfMass.normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p D z params)
    (c params) params one_ne_zero (hjoint params hparams) (hinv params hparams)

omit [T3Space M] in
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [ConnectedSpace M] in
theorem exists_center_of_mass_equation_extension
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) {ι : Type} [Fintype ι]
    {A B : Set ((ι -> Real) × (ι -> E))} (hA : IsCompact A) (hAB : A ⊆ B)
    (c : ((ι -> Real) × (ι -> E)) -> E) (hc : ContinuousOn c B)
    (hzero : ∀ params ∈ B,
      CenterOfMass.normalChartCenterOfMassEquationStandard (I := I) g hEnorm p (c params) params = 0)
    (hjoint : ∀ params ∈ A, ContDiffAt Real 1
      (fun w : E × ((ι -> Real) × (ι -> E)) =>
        CenterOfMass.normalChartCenterOfMassEquationStandard (I := I) g hEnorm p w.1 w.2) (c params, params))
    (hinv : ∀ params ∈ A, ∃ L : E ≃L[Real] E,
      HasFDerivAt
        (fun z : E => CenterOfMass.normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z params)
        (L : E →L[Real] E) (c params)) :
    ∃ (T : Set (E × ((ι -> Real) × (ι -> E))))
        (V : Set ((ι -> Real) × (ι -> E)))
        (z : ((ι -> Real) × (ι -> E)) -> E),
      IsOpen T ∧ IsOpen V ∧
      (∀ params ∈ A, (c params, params) ∈ T) ∧
      Set.InjOn
        (fun w : E × ((ι -> Real) × (ι -> E)) =>
          (CenterOfMass.normalChartCenterOfMassEquationStandard (I := I) g hEnorm p w.1 w.2, w.2)) T ∧
      A ⊆ V ∧ ContinuousOn z V ∧
      (∀ params ∈ V, CenterOfMass.normalChartCenterOfMassEquationStandard (I := I) g hEnorm p (z params) params = 0) ∧
      Set.EqOn z c (B ∩ V) := by
  apply Analysis.exists_root_extension_of_local_homeomorph
    (G := fun z params => CenterOfMass.normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z params)
    hA hAB c hc hzero
  intro params hparams
  exact CenterOfMass.existsPinnedLocal
    (fun z params => CenterOfMass.normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z params)
    (c params) params one_ne_zero (hjoint params hparams) (hinv params hparams)

omit [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] in
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem chartCenterOn_cont
    (g : SmoothRiemannianMetric I M) (p : M) {ι : Type} [Fintype ι]
    (join : M -> M -> Real -> M) (r : Real)
    (V : Set ((ι -> Real) × (ι -> E)))
    (h : ∀ params, params ∈ V ->
      CenterOfMass.CenterOfMassConditions (I := I) g params.1
        (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i))
        join p r)
    (hpts : Continuous (fun params : V => fun i =>
      (NormalCoordinates.normalChartAt (I := I) g p).symm (params.1.2 i)))
    (hsrc : ∀ params : V,
      CenterOfMass.centerOfMass (I := I) g params.1.1
        (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.1.2 i))
        join p r (h params params.2) ∈
          (NormalCoordinates.normalChartAt (I := I) g p).source) :
    ContinuousOn (chartCenterOn (I := I) g p join r V h) V := by
  rw [continuousOn_iff_continuous_domRestrict]
  let H : ∀ params : V,
      CenterOfMass.CenterOfMassConditions (I := I) g params.1.1
        (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.1.2 i))
        join p r := fun params => h params params.2
  let f : V -> E := fun params =>
    NormalCoordinates.normalChartAt (I := I) g p
      (CenterOfMass.centerOfMass (I := I) g params.1.1
        (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.1.2 i))
        join p r (H params))
  have hf : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro params
    have hμ : Continuous (fun q : V => q.1.1) :=
      continuous_fst.comp continuous_subtype_val
    have hcm := CenterOfMass.centerOfMass_cont (I := I) g
      (fun q : V => q.1.1)
      (fun q : V => fun i =>
        (NormalCoordinates.normalChartAt (I := I) g p).symm (q.1.2 i))
      join p r params H hμ hpts
    have hchart : ContinuousAt
        (fun q : M => (NormalCoordinates.normalChartAt (I := I) g p q : E))
        (CenterOfMass.centerOfMass (I := I) g params.1.1
          (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm
            (params.1.2 i)) join p r (H params)) :=
      (NormalCoordinates.normalChartAt (I := I) g p).contMDiffOn_toFun.continuousOn.continuousAt
        ((NormalCoordinates.normalChartAt (I := I) g p).open_source.mem_nhds
          (hsrc params))
    exact hchart.tendsto.comp hcm
  have heq : V.domRestrict (chartCenterOn (I := I) g p join r V h) = f := by
    funext params
    change NormalCoordinates.normalChartAt (I := I) g p
      (centerConfigurationOn (I := I) g p join r V h params) = f params
    rw [centerConfigurationOn_eq (I := I) g p join r h params.2]
  rw [heq]
  exact hf

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem center_of_mass_equation_extension_with_branch_contDiffOn
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : forall (x : M) (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (p : M) (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {ι : Type} [Fintype ι]
    (z : ((ι -> Real) × (ι -> E)) -> E)
    {V : Set ((ι -> Real) × (ι -> E))} (hV : IsOpen V)
    (hchz : ∀ params0 ∈ V, forall n : Nat, ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun z : E => (NormalCoordinates.normalChartAt (I := I) g p).symm z)
      (z params0))
    (hchxi : ∀ params0 ∈ V, forall n : Nat, forall i, ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun xi : E => (NormalCoordinates.normalChartAt (I := I) g p).symm xi)
      (params0.2 i))
    (hsm : ∀ params0 ∈ V, forall n : Nat, forall i,
      ContMDiffAt (I.prod I) 𝓘(ℝ, E) (n : ℕ∞)
        (fun yq : M × M => B.diagonalInverseCoordinates yq)
        ((NormalCoordinates.normalChartAt (I := I) g p).symm (z params0),
          (NormalCoordinates.normalChartAt (I := I) g p).symm (params0.2 i)))
    (hinv : ∀ params0 ∈ V, exists L : E ≃L[Real] E,
      HasFDerivAt (fun z : E => CenterOfMass.normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B z params0)
        (L : E →L[Real] E) (z params0))
    (hzero : ∀ params0 ∈ V,
      CenterOfMass.normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B (z params0) params0 = 0)
    (hzcont : ContinuousOn z V) :
    ContDiffOn Real (∞ : WithTop ℕ∞) z V := by
  rw [contDiffOn_infty]
  intro n params0 hparams
  have hsolves : ∀ᶠ eventuallyParams in nhds params0,
      CenterOfMass.normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B (z eventuallyParams) eventuallyParams = 0 := by
    filter_upwards [hV.mem_nhds hparams] with params hparamsV
    exact hzero params hparamsV
  have hcont : Filter.Tendsto z (nhds params0) (nhds (z params0)) :=
    (hzcont.continuousAt (hV.mem_nhds hparams)).tendsto
  obtain ⟨f, _hf0, hfcd, _hfsolves, huniq⟩ :=
    CenterOfMass.normalChartCenterOfMassEquationWithBranch_implicitFunction_contDiffAt (I := I) g hEnorm p B (z params0) params0
      (max 1 n) (le_max_left 1 n)
    (hchz params0 hparams (max 1 n))
    (hchxi params0 hparams (max 1 n))
    (hsm params0 hparams (max 1 n))
    (hinv params0 hparams) (hzero params0 hparams)
  have huniq' := (hcont.prodMk_nhds Filter.tendsto_id).eventually huniq
  have hid : z =ᶠ[nhds params0] f := by
    filter_upwards [huniq', hsolves] with params hu hs
    exact hu hs
  exact ((hfcd.congr_of_eventuallyEq hid).of_le
    (by exact_mod_cast le_max_right 1 n)).contDiffWithinAt

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem center_of_mass_equation_extension_contDiffOn
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : forall (x : M) (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (p : M) {ι : Type} [Fintype ι]
    (z : ((ι -> Real) × (ι -> E)) -> E)
    {V : Set ((ι -> Real) × (ι -> E))} (hV : IsOpen V)
    (hchz : ∀ params0 ∈ V, forall n : Nat, ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun z : E => (NormalCoordinates.normalChartAt (I := I) g p).symm z)
      (z params0))
    (hchxi : ∀ params0 ∈ V, forall n : Nat, forall i, ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun xi : E => (NormalCoordinates.normalChartAt (I := I) g p).symm xi)
      (params0.2 i))
    (hsm : ∀ params0 ∈ V, forall n : Nat, forall i,
      ContMDiffAt (I.prod I) 𝓘(ℝ, E) (n : ℕ∞)
        (fun yq : M × M => (trivializationAt E (TangentSpace I) p
          (diagExpInv (I := I) g hEnorm p yq)).2)
        ((NormalCoordinates.normalChartAt (I := I) g p).symm (z params0),
          (NormalCoordinates.normalChartAt (I := I) g p).symm (params0.2 i)))
    (hinv : ∀ params0 ∈ V, exists L : E ≃L[Real] E,
      HasFDerivAt (fun z : E => CenterOfMass.normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z params0)
        (L : E →L[Real] E) (z params0))
    (hzero : ∀ params0 ∈ V,
      CenterOfMass.normalChartCenterOfMassEquationStandard (I := I) g hEnorm p (z params0) params0 = 0)
    (hzcont : ContinuousOn z V) :
    ContDiffOn Real (∞ : WithTop ℕ∞) z V := by
  rw [contDiffOn_infty]
  intro n params0 hparams
  have hsolves : ∀ᶠ eventuallyParams in nhds params0,
      CenterOfMass.normalChartCenterOfMassEquationStandard (I := I) g hEnorm p (z eventuallyParams) eventuallyParams = 0 := by
    filter_upwards [hV.mem_nhds hparams] with params hparamsV
    exact hzero params hparamsV
  have hcont : Filter.Tendsto z (nhds params0) (nhds (z params0)) :=
    (hzcont.continuousAt (hV.mem_nhds hparams)).tendsto
  obtain ⟨f, _hf0, hfcd, _hfsolves, huniq⟩ :=
    CenterOfMass.normalChartCenterOfMassEquationStandard_implicitFunction_contDiffAt (I := I) g hEnorm p (z params0) params0
      (max 1 n) (le_max_left 1 n)
    (hchz params0 hparams (max 1 n))
    (hchxi params0 hparams (max 1 n))
    (hsm params0 hparams (max 1 n))
    (hinv params0 hparams) (hzero params0 hparams)
  have huniq' := (hcont.prodMk_nhds Filter.tendsto_id).eventually huniq
  have hid : z =ᶠ[nhds params0] f := by
    filter_upwards [huniq', hsolves] with params hu hs
    exact hu hs
  exact ((hfcd.congr_of_eventuallyEq hid).of_le
    (by exact_mod_cast le_max_right 1 n)).contDiffWithinAt

omit [T2Space (TangentBundle I M)] [ConnectedSpace M] [T3Space M] in
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] [ConnectedSpace M] [T3Space M] in
private theorem weighted_branchInverseCoordinates_eq_zero
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {ι : Type} [Fintype ι] (mu : ι → Real) (c : M) (points : ι → M)
    (hbase : c ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (hdom : ∀ i, (c, points i) ∈ B.dom)
    (hbook : ∑ i : ι, mu i •
      (show TangentSpace I c from (B.inv (c, points i)).snd) = 0) :
    (∑ i : ι, mu i • B.diagonalInverseCoordinates (c, points i)) = 0 := by
  classical
  have hinvBase (i : ι) :
      B.inv (c, points i) =
        (⟨c, (show TangentSpace I c from (B.inv (c, points i)).snd)⟩ :
          TangentBundle I M) := by
    refine Bundle.TotalSpace.ext (B.proj_eq (hdom i)) ?_
    exact heq_of_eq rfl
  have hterm (i : ι) :
      B.diagonalInverseCoordinates (c, points i) =
        (trivializationAt E (TangentSpace I) p).continuousLinearEquivAt Real c hbase
          (show TangentSpace I c from (B.inv (c, points i)).snd) := by
    unfold DiagonalInverseBranch.diagonalInverseCoordinates
    rw [hinvBase i]
    exact congrArg Prod.snd
      ((trivializationAt E (TangentSpace I) p).apply_eq_prod_continuousLinearEquivAt
        Real c hbase _)
  calc
    (∑ i : ι, mu i • B.diagonalInverseCoordinates (c, points i)) =
        (trivializationAt E (TangentSpace I) p).continuousLinearEquivAt Real c hbase
          (∑ i : ι, mu i •
            (show TangentSpace I c from (B.inv (c, points i)).snd)) := by
      simp_rw [hterm]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun i _ => (map_smul _ (mu i) _).symm)
    _ = (trivializationAt E (TangentSpace I) p).continuousLinearEquivAt Real c hbase 0 :=
      congrArg _ hbook
    _ = 0 := map_zero _

end SmoothDomain


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.CenterMap.Construction

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.CenterMap.Construction


open Set _root_.Bundle _root_.Manifold
open scoped _root_.Topology _root_.Manifold ContDiff
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Exponential.DiagonalExponential

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

theorem centerOfMass_normalChartCenterOfMassEquationWithBranch_eq_zero_of_normalBounds
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hb : NormalCoordinates.Metric.NormalCoordMetricBounds (I := I) X) (k : Nat)
    (hcomplete : CheegerGromov.Pointed.MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : NormalCoordinates.Phase.IsNormalDiag (I := I) (X.obj k) hcomplete x q δ e)
    (hf : NormalCoordinates.Phase.NormalDiagFence (I := I) (X.obj k) x q e)
    {ι : Type} [Fintype ι] (mu : ι → Real) (xi : ι → E)
    (join : (X.obj k).M → (X.obj k).M → Real → (X.obj k).M)
    (p : (X.obj k).M) (r : Real) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle (I := I)
    letI : (z : (X.obj k).M) → InnerProductSpace Real (TangentSpace I z) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      CheegerGromov.Pointed.MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    let points : ι → (X.obj k).M := fun i ↦
      (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x).symm (xi i)
    ∀ h : CenterOfMass.CenterOfMassConditions (I := I) (X.obj k).metric mu points join p r,
      0 < ρ →
      2 * ρ < (q : Real) →
      ρ ≤ hb.radius k x →
      ρ / 2 ≤ Exponential.GaussLemma.metricCoerciveExpRadius (I := I) (X.obj k).metric x →
      let c := CenterOfMass.centerOfMass (I := I) (X.obj k).metric mu points join p r h
      (∀ i, max (riemannianEDist I x c) (riemannianEDist I x (points i)) <
        ENNReal.ofReal (ρ / 2)) →
      let B : DiagonalInverseBranch (I := I) (X.obj k).metric
          (NormalCoordinates.Phase.normal_enorm (I := I) (X.obj k)) x :=
        NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) (Y := X.obj k)
          (hcomplete := hcomplete) (x := x)
          (q := q) (δ := δ) (e := e) (hq := hq) (h := he)
      CenterOfMass.normalChartCenterOfMassEquationWithBranch (I := I) (X.obj k).metric
        (NormalCoordinates.Phase.normal_enorm (I := I) (X.obj k)) x B
        (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x c)
        (mu, xi) = 0 := by
  classical
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle (I := I)
  let : (z : (X.obj k).M) → InnerProductSpace Real (TangentSpace I z) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    CheegerGromov.Pointed.MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  let points : ι → (X.obj k).M := fun i ↦
    (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x).symm (xi i)
  change ∀ h : CenterOfMass.CenterOfMassConditions (I := I) (X.obj k).metric mu points join p r, _
  intro h hρ hρq hρmetric hρexp
  let c := CenterOfMass.centerOfMass (I := I) (X.obj k).metric mu points join p r h
  let B := NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) (X.obj k) hcomplete x hq he
  change (∀ i, max (riemannianEDist I x c) (riemannianEDist I x (points i)) <
    ENNReal.ofReal (ρ / 2)) →
      CenterOfMass.normalChartCenterOfMassEquationWithBranch (I := I) (X.obj k).metric
        (NormalCoordinates.Phase.normal_enorm (I := I) (X.obj k)) x B
        (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x c) (mu, xi) = 0
  intro hpairs
  have hdiff (i : ι) : MDifferentiableAt I 𝓘(Real, Real)
      (CenterOfMass.halfSqDist (points i)) c := by
    let S : Set (X.obj k).M :=
      {z | max (riemannianEDist I x z) (riemannianEDist I x (points i)) <
        ENNReal.ofReal (ρ / 2)}
    have hSopen : IsOpen S := by
      dsimp only [S]
      exact isOpen_lt
        ((Distance.continuous_riemannianEDist (I := I) (X.obj k).metric x).max
          continuous_const) continuous_const
    have hsmooth : ContMDiffOn I 𝓘(Real) ∞
        (CenterOfMass.halfSqDist (points i)) S := by
      exact NormalCoordinates.Phase.IsNormalDiag.halfSqDist_contMDiffOn (I := I) hb k hcomplete hconn x hq he hf
          hρ hρq hρmetric hρexp
    have hcS : c ∈ S := by
      exact hpairs i
    exact (hsmooth.contMDiffAt (hSopen.mem_nhds hcS)).mdifferentiableAt (by simp)
  have hgrad (i : ι) :
      gradientFun (I := I) (X.obj k).metric
          (CenterOfMass.halfSqDist (points i)) c =
        -(show TangentSpace I c from (B.inv (c, points i)).snd) := by
    exact NormalCoordinates.Phase.IsNormalDiag.grad_half_inv (I := I) hb k hcomplete hconn x hq he hf
        hρ hρq hρmetric hρexp (hpairs i)
  have hbook : ∑ i : ι, mu i •
      (show TangentSpace I c from (B.inv (c, points i)).snd) = 0 :=
    CenterOfMass.centerOfMass.invB_equation (I := I) h
      (fun i ↦ show TangentSpace I c from (B.inv (c, points i)).snd) hdiff hgrad
  obtain ⟨i₀, _hi₀⟩ := h.μ_pos
  have hcLt : riemannianEDist I x c < ENNReal.ofReal (ρ / 2) :=
    (le_max_left _ _).trans_lt (hpairs i₀)
  have hcFin : riemannianEDist I x c ≠ ⊤ :=
    ne_of_lt (hcLt.trans ENNReal.ofReal_lt_top)
  have hcReal : (riemannianEDist I x c).toReal < ρ / 2 :=
    (ENNReal.lt_ofReal_iff_toReal_lt hcFin).mp hcLt
  have hcSource :=
    (NormalCoordinates.Metric.NormalCoordMetricBounds.chart_mem_norm_le (I := I)
      k x c ⟨hcFin, hcReal.trans_le hρexp⟩).1
  have hbase : c ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    apply NormalCoordinates.exp_target_sub_chart (I := I) (X.obj k).metric x
    rwa [← NormalCoordinates.normalChartAt_source_eq]
  have hdom (i : ι) : (c, points i) ∈ B.dom := by
    exact (NormalCoordinates.Phase.IsNormalDiag.inv_is_min (I := I) hb k hcomplete hconn x hq he hf
      hρ hρq hρmetric hρexp (hpairs i)).choose_spec.1
  have hcoordinates : (∑ i : ι, mu i • B.diagonalInverseCoordinates (c, points i)) = 0 :=
    weighted_branchInverseCoordinates_eq_zero (I := I) (X.obj k).metric
      (NormalCoordinates.Phase.normal_enorm (I := I) (X.obj k)) x B mu c points hbase hdom hbook
  have hdecode :
      (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x).symm
          (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x c) = c :=
    (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x).left_inv hcSource
  exact (congrArg
    (fun y : (X.obj k).M ↦ ∑ i : ι, mu i • B.diagonalInverseCoordinates (y, points i))
    hdecode).trans hcoordinates


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.CenterMap.Construction

import DifferentialGeometry.Geometry.Connection.DivergenceCovariantTrace
import DifferentialGeometry.Geometry.Operator.Laplacian.Rough
import DifferentialGeometry.Geometry.Coordinates.Frame.Coordinate
import DifferentialGeometry.Geometry.Coordinates.Connection.Christoffel
import DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.Inverse
import DifferentialGeometry.Geometry.Connection.TensorNabla.InducedConnection
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

noncomputable section



open Bundle Manifold Set IsManifold ContinuousLinearMap Filter
open scoped Manifold Topology Bundle ContDiff BigOperators Matrix


namespace DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

def nablaCovTensor (g : SmoothRiemannianMetric I M)
    (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (b : M) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 b :=
  (((continuousMultilinearCurryFin1 ℝ (TangentSpace I b) ℝ).symm.toContinuousLinearMap).comp
    ((g.inner b).comp ((LeviCivita (I := I) g).toFun Z.toFun b))).uncurryLeft

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [T2Space M] [SigmaCompactSpace M] in
@[simp] lemma nablaCovTensor_apply (g : SmoothRiemannianMetric I M)
    (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (b : M)
    (v : Fin 2 → TangentSpace I b) :
    nablaCovTensor (I := I) g Z b v =
      g.inner b ((LeviCivita (I := I) g).toFun Z.toFun b (v 0)) (v 1) := by
  simp only [nablaCovTensor]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartInvGram_metricInverse (g : SmoothRiemannianMetric I M) (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    MetricInverseInBasis (I := I) g b (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hb)
      (fun m n => chartInvGramMatrix (I := I) g α b m n) := by
  intro i j
  refine ⟨?_, ?_⟩
  · have hmul := chartInvGramMatrix_mul_chartGramMatrix (I := I) g α hb
    have hentry : (chartInvGramMatrix (I := I) g α b * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b) i j
        = (1 : Matrix _ _ ℝ) i j := by rw [hmul]
    rw [Matrix.mul_apply, Matrix.one_apply] at hentry
    rw [← hentry]
    exact Finset.sum_congr rfl fun k _ => by
      rw [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply, DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply, DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply]
  · have hmul := chartGramMatrix_mul_chartInvGramMatrix (I := I) g α hb
    have hentry : (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b * chartInvGramMatrix (I := I) g α b) i j
        = (1 : Matrix _ _ ℝ) i j := by rw [hmul]
    rw [Matrix.mul_apply, Matrix.one_apply] at hentry
    rw [← hentry]
    exact Finset.sum_congr rfl fun k _ => by
      rw [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply, DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply, DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [T2Space M] [SigmaCompactSpace M] in
private lemma metricTracePair0SAt_nablaCov_eq_chartSum
    (g : SmoothRiemannianMetric I M) (α : M)
    (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    metricTracePair0SAt (I := I) g (nablaCovTensor (I := I) g Z b) =
      ∑ m : Fin (Module.finrank ℝ E), ∑ n : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g α b m n *
          g.inner b
            ((LeviCivita (I := I) g).toFun Z.toFun b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m b))
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α n b) := by
  rw [metricTracePair0SAt_eq_sum_basis (I := I) g (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hb)
    (fun m n => chartInvGramMatrix (I := I) g α b m n)
    (chartInvGram_metricInverse (I := I) g α hb)]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [nablaCovTensor_apply]
  rw [DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply, DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply]
  simp only [vec2]
  norm_num

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma self_mem_goodSet (x : M) :
    x ∈ chartLeviCivitaGoodSet (I := I) x := by
  rw [mem_chartLeviCivitaGoodSet_iff]
  refine ⟨mem_extChartAt_source (I := I) x,
    mem_baseSet_trivializationAt E (TangentSpace I) x, ?_⟩
  rw [(isOpen_extChartAt_target (I := I) x).interior_eq]
  exact (extChartAt I x).map_source (mem_extChartAt_source (I := I) x)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem metricTracePair0SAt_nablaCov_eq_divergence
    (g : SmoothRiemannianMetric I M)
    (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    metricTracePair0SAt (I := I) g (nablaCovTensor (I := I) g Z x) =
      divergenceG (I := I) g Z x := by
  classical
  have hx_good : x ∈ chartLeviCivitaGoodSet (I := I) x := self_mem_goodSet (I := I) x
  have hx_base : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hx_good
  have hx_source : x ∈ (chartAt H x).source := mem_chart_source H x
  rw [metricTracePair0SAt_nablaCov_eq_chartSum (I := I) g x Z hx_base]
  rw [metricTrace_eq_coord_covariant_divergence (I := I) g x Z hx_good]
  rw [voss_weyl_divergence_formula (I := I) g x Z hx_source]
  rw [localDivergence_eq_coord_covariant_divergence (I := I) g x Z hx_good]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [show (∑ i : Fin (Module.finrank ℝ E),
          chartCoeffOnE (I := I) x Z i (extChartAt I x x) *
            ∑ k : Fin (Module.finrank ℝ E),
              chartChristoffel (I := I) g x i k k (extChartAt I x x)) =
        ∑ i : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
          chartChristoffel (I := I) g x i k k (extChartAt I x x) *
            chartCoeffOnE (I := I) x Z i (extChartAt I x x) from by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [chartChristoffel_symm (I := I) g x k i k]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem divergence_g_eq_finBasis_metricTrace
    (g : SmoothRiemannianMetric I M)
    (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    divergenceG (I := I) g Z x =
      ∑ i : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E,
        ∑ j : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E,
          DifferentialGeometry.Tensor.Coordinates.inverseMetricFlatModelInChartComponent
              (I := I) g x i j (extChartAt I x x) *
            g.inner x
              ((LeviCivita (I := I) g).toFun Z.toFun x
                (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x i x))
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x j x) := by
  classical
  rw [← metricTracePair0SAt_nablaCov_eq_divergence (I := I) g Z x]
  rw [metricTracePair0SAt_eq_sum_basis (I := I) g
    (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtToBasis (I := I) x)
    (fun i j => DifferentialGeometry.Tensor.Coordinates.inverseMetricFlatModelInChartComponent
      (I := I) g x i j (extChartAt I x x))
    (Coordinates.inverseMetricFlatModelInChart_metricInverseInBasis_center
      (I := I) g x)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [nablaCovTensor_apply]
  rw [DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_toBasis_apply,
    DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_toBasis_apply]
  simp only [vec2]
  norm_num

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma coordinateFrameCoeff_mdifferentiableAt_center
    (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x₀ : M)
    (l : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E) :
    MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M =>
        (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one (I := I)
          x₀).coeff l y (Z.toFun y)) x₀ := by
  classical
  set e := DifferentialGeometry.Tensor.Coordinates.coordinateTrivializationAt (I := I) x₀ with
    he_def
  have hxe : x₀ ∈ e.baseSet := by
    simp [e, DifferentialGeometry.Tensor.Coordinates.coordinateTrivializationAt]
  change MDifferentiableAt I 𝓘(Real, Real)
    (fun y => (Trivialization.localFrameCoeff I e (Module.finBasis Real E) l y) (Z.toFun y)) x₀
  exact mdifferentiableAt_localFrameCoeff
    (I := I) (V := TangentSpace I) (e := e)
    (b := Module.finBasis Real E) (s := Z.toFun) hxe Z.mdifferentiableAt l

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma covariantDerivative_sum_smul_at
    {ι : Type*} [Fintype ι]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (f : ι → M → Real) (V : ι → (y : M) → TangentSpace I y) (x : M)
    (hf : ∀ l, MDifferentiableAt I 𝓘(Real, Real) (f l) x)
    (hV : ∀ l, MDifferentiableAt I (I.prod 𝓘(Real, E))
      (fun y : M => (⟨y, V l y⟩ : TotalSpace E (TangentSpace I : M -> Type _))) x) :
    cov (fun y : M => ∑ l, f l y • V l y) x =
      ∑ l, (f l x • cov (V l) x +
        (mvfderiv (I := I) (f l) x).smulRight (V l x)) := by
  classical
  have hsummand : ∀ l : ι,
      MDifferentiableAt I (I.prod 𝓘(Real, E))
        (fun y : M => (⟨y, f l y • V l y⟩ :
          TotalSpace E (TangentSpace I : M -> Type _))) x :=
    fun l => (hf l).smul_section (hV l)
  have hpartial : ∀ s : Finset ι,
      MDifferentiableAt I (I.prod 𝓘(Real, E))
        (fun y : M => (⟨y, ∑ l ∈ s, f l y • V l y⟩ :
          TotalSpace E (TangentSpace I : M -> Type _))) x :=
    fun _ => MDifferentiableAt.sum_section (fun l _ => hsummand l)
  have hadd : ∀ s : Finset ι,
      cov (fun y : M => ∑ l ∈ s, f l y • V l y) x =
        ∑ l ∈ s, (f l x • cov (V l) x +
          (mvfderiv (I := I) (f l) x).smulRight (V l x)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact cov.isCovariantDerivativeOnUniv.zero
    | insert a s ha ih =>
        have heqfun : (fun y : M => ∑ l ∈ insert a s, f l y • V l y) =
            ((fun y : M => f a y • V a y) + fun y : M => ∑ l ∈ s, f l y • V l y) := by
          funext y; simp only [Pi.add_apply]; rw [Finset.sum_insert ha]
        rw [heqfun]
        rw [cov.isCovariantDerivativeOnUniv.add (hsummand a) (hpartial s)]
        rw [Finset.sum_insert ha, ih]
        congr 1
        have hleib := cov.isCovariantDerivativeOnUniv.leibniz
          (σ := V a) (g := f a) (hV a) (hf a)
        change cov (f a • V a) x = _
        rw [hleib]
  exact hadd Finset.univ

private lemma frameCoeff_sum_leibniz
    {ι V W : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace Real V]
    [NormedAddCommGroup W] [NormedSpace Real W]
    (k : ι) (c : W →ₗ[Real] Real) (A : ι → V →L[Real] W)
    (d : ι → V →L[Real] Real) (v : V) (frame : ι → W) (f : ι → Real)
    (hc : ∀ l, c (frame l) = if k = l then 1 else 0) :
    c ((∑ l, (f l • A l + (d l).smulRight (frame l))) v) =
      d k v + ∑ l, c (A l v) * f l := by
  have hd : (∑ l, d l v * c (frame l)) = d k v := by
    simp only [hc, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ k)]
  rw [sum_apply, map_sum]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    map_add, map_smul, smul_eq_mul]
  rw [Finset.sum_add_distrib, hd, add_comm]
  exact congrArg (fun t => d k v + t)
    (Finset.sum_congr rfl fun l _ => mul_comm (f l) (c (A l v)))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma coeff_cov_eq_deriv_add_christoffel
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (x₀ : M) (i k : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E) :
    (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one (I := I) x₀).coeff k
      x₀
        ((cov Z.toFun x₀) (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x₀ i
          x₀)) =
      mvfderiv (I := I)
          (fun y : M =>
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one (I := I)
              x₀).coeff k y (Z.toFun y))
          x₀ (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x₀ i x₀) +
        ∑ l : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E,
          DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame cov
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x₀)
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one (I := I)
                x₀) x₀ i l k *
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one (I := I)
              x₀).coeff l x₀ (Z.toFun x₀) := by
  classical
  set hframe := DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one (I := I)
    x₀ with hframe_def
  set frame := DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x₀ with hfr_def
  set u := DifferentialGeometry.Tensor.Coordinates.coordinateFrameSet (I := I) x₀ with hu_def
  have hx₀ : x₀ ∈ u := DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_mem (I := I) x₀
  have hu_open : IsOpen u := DifferentialGeometry.Tensor.Coordinates.coordinateFrameSet_open
    (I := I) x₀
  have hu_nhds : u ∈ 𝓝 x₀ := hu_open.mem_nhds hx₀
  set Zc : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E -> M -> Real :=
    fun l y => hframe.coeff l y (Z.toFun y) with hZc_def
  have hZc_diff : ∀ l, MDifferentiableAt I 𝓘(Real, Real) (Zc l) x₀ :=
    fun l => coordinateFrameCoeff_mdifferentiableAt_center (I := I) Z x₀ l
  have hframevec_diff : ∀ l,
      MDifferentiableAt I (I.prod 𝓘(Real, E))
        (fun y : M => (⟨y, frame l y⟩ : TotalSpace E (TangentSpace I : M -> Type _))) x₀ :=
    fun l => DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_mdifferentiableAt (I := I) x₀
               l
  have hZdiff :
      MDifferentiableAt I (I.prod 𝓘(Real, E))
        (fun y : M => (⟨y, Z.toFun y⟩ : TotalSpace E (TangentSpace I : M -> Type _))) x₀ :=
    Z.mdifferentiableAt
  have hZexp : ∀ᶠ y in 𝓝 x₀, Z.toFun y = ∑ l, Zc l y • frame l y := by
    filter_upwards [hu_nhds] with y hy
    exact hframe.coeff_sum_eq (fun z => Z.toFun z) hy
  have hcovZ :
      cov Z.toFun x₀ =
        ∑ l, (Zc l x₀ • cov (frame l) x₀ +
          (mvfderiv (I := I) (Zc l) x₀).smulRight (frame l x₀)) := by
    calc cov Z.toFun x₀ = cov (fun y : M => ∑ l, Zc l y • frame l y) x₀ :=
        cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hZdiff
          (MDifferentiableAt.sum_section
            (fun l _ => (hZc_diff l).smul_section (hframevec_diff l)))
          univ_mem hZexp
      _ = _ := covariantDerivative_sum_smul_at cov Zc frame x₀ hZc_diff hframevec_diff
  have hcoeff_frame : ∀ l,
      hframe.coeff k x₀ (frame l x₀) = (if k = l then (1 : Real) else 0) := by
    intro l
    rw [IsLocalFrameOn.coeff_apply_of_mem hframe hx₀]
    rw [show frame l x₀ = (hframe.toBasisAt hx₀) l from
      (IsLocalFrameOn.toBasisAt_coe hframe hx₀ l).symm]
    rw [Module.Basis.repr_self_apply]
    by_cases hlk : l = k
    · simp only [hlk]
    · rw [ite_eq_right hlk, ite_eq_right (fun h => hlk h.symm)]
  rw [hcovZ]
  exact frameCoeff_sum_leibniz k (hframe.coeff k x₀)
    (fun l => cov (frame l) x₀) (fun l => mvfderiv (I := I) (Zc l) x₀)
    (frame i x₀) (fun l => frame l x₀) (fun l => Zc l x₀) hcoeff_frame

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma inner_cov_frame_eq
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (x₀ : M) (i j : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E) :
    g.inner x₀ ((cov Z.toFun x₀)
      (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x₀ i x₀))
        (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x₀ j x₀) =
      ∑ k : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E,
        (mvfderiv (I := I)
            (fun y : M =>
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one (I := I)
                x₀).coeff k y (Z.toFun y))
            x₀ (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x₀ i x₀) +
          ∑ l : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E,
            DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame cov
                (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x₀)
                (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one (I := I)
                  x₀) x₀ i l k *
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one (I := I)
                x₀).coeff l x₀ (Z.toFun x₀)) *
        g.inner x₀ (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x₀ k x₀)
          (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x₀ j x₀) := by
  classical
  set hframe := DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one (I := I)
    x₀ with hframe_def
  set frame := DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x₀ with hfr_def
  have hx₀ : x₀ ∈ DifferentialGeometry.Tensor.Coordinates.coordinateFrameSet (I := I) x₀ :=
    DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_mem (I := I) x₀
  have hexpand : (cov Z.toFun x₀) (frame i x₀) =
      ∑ k, hframe.coeff k x₀ ((cov Z.toFun x₀) (frame i x₀)) • frame k x₀ :=
    hframe.coeff_sum_eq (fun _ => (cov Z.toFun x₀) (frame i x₀)) hx₀
  rw [hexpand]
  rw [map_sum, sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_apply, smul_eq_mul]
  rw [coeff_cov_eq_deriv_add_christoffel cov Z x₀ i k]

private lemma frame_contraction_sum
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C : ι → ι → Real)
    (hcontract : ∀ i k, (∑ j, A i j * B k j) = if i = k then 1 else 0) :
    (∑ i, ∑ j, A i j * ∑ k, C i k * B k j) = ∑ i, C i i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  calc (∑ j, A i j * ∑ k, C i k * B k j)
      = ∑ k, C i k * ∑ j, A i j * B k j := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    _ = ∑ k, C i k * (if i = k then 1 else 0) := by
        exact Finset.sum_congr rfl fun k _ => congrArg (C i k * ·) (hcontract i k)
    _ = C i i := by
        rw [Finset.sum_eq_single i]
        · rw [ite_eq_left rfl, mul_one]
        · intro k _ hki; rw [ite_eq_right (fun h => hki h.symm), mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem divergence_g_eq_coordinateFrame_covariant_divergence
    (g : SmoothRiemannianMetric I M)
    (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    divergenceG (I := I) g Z x =
      ∑ p : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E,
        (mvfderiv (I := I)
            (fun y : M =>
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one (I := I)
                x).coeff p y (Z.toFun y))
            x (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x p x) +
          ∑ l : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E,
            DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame (LeviCivita (I := I) g)
                (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x)
                (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one (I := I)
                  x) x p l p *
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one (I := I)
                x).coeff l x (Z.toFun x)) := by
  classical
  set frame := DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x with hfr_def
  set hfo := DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one (I := I) x
    with hfo_def
  set gInv : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E →
      DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E → Real :=
    fun i j => DifferentialGeometry.Tensor.Coordinates.inverseMetricFlatModelInChartComponent
      (I := I) g x i j (extChartAt I x x) with hgInv_def
  have hinv :=
    Coordinates.inverseMetricFlatModelInChart_metricInverseInBasis_center
    (I := I) g x
  set hfb := DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtToBasis (I := I) x with
    hfb_def
  have hbasis_app : ∀ q, hfb q = frame q x := fun q =>
    DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_toBasis_apply (I := I) x q
  set C : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E →
      DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E → Real :=
    fun i k =>
      mvfderiv (I := I) (fun y : M => hfo.coeff k y (Z.toFun y)) x (frame i x) +
        ∑ l, DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
          (LeviCivita (I := I) g)
            frame hfo x i l k * hfo.coeff l x (Z.toFun x) with hC_def
  rw [divergence_g_eq_finBasis_metricTrace (I := I) g Z x]
  have hcontract : ∀ i k,
      (∑ j, gInv i j * g.inner x (frame k x) (frame j x)) = (if i = k then (1 : Real) else 0) := by
    intro i k
    have h := (hinv i k).1
    calc (∑ j, gInv i j * g.inner x (frame k x) (frame j x))
        = ∑ j, gInv i j * g.inner x (hfb j) (hfb k) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hbasis_app j, hbasis_app k, g.symm x (frame k x) (frame j x)]
      _ = if i = k then (1 : Real) else 0 := h
  calc (∑ i, ∑ j, gInv i j * g.inner x ((LeviCivita (I := I) g).toFun Z.toFun x (frame i x))
    (frame j x))
      = ∑ i, ∑ j, gInv i j * ∑ k, C i k * g.inner x (frame k x) (frame j x) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [inner_cov_frame_eq (LeviCivita (I := I) g) g Z x i j]
    _ = ∑ i, C i i := frame_contraction_sum gInv
      (fun k j => g.inner x (frame k x) (frame j x)) C hcontract

end DifferentialGeometry.Geometry.Connection

module

public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Evaluation
public import DifferentialGeometry.Geometry.Exponential.Variation.Jacobi
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section


noncomputable section

open Set Bundle
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Comparison.Volume




open DifferentialGeometry.Geometry.Comparison.NormalCoordinates
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Comparison.Variation.Jacobi
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Analysis.Integration.Measure.Parametric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local instance NormalChartMeasure.instMeasurableSpace_differentialGeometry_1 : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

section NormalChart

variable [I.Boundaryless] [CompleteSpace E] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]

def normalChartDensity (g : SmoothRiemannianMetric I M) (p : M) : E → ℝ :=
  paramDensity (I := I) g (expMapDiffeo (I := I) g p)

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma normalChartDensity_apply
    (g : SmoothRiemannianMetric I M) (p : M) (w : E) :
    normalChartDensity (I := I) g p w =
      paramDensity (I := I) g (expMapDiffeo (I := I) g p) w := rfl

def normalGramMatrix (g : SmoothRiemannianMetric I M) (p : M) :
    E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  paramGramMatrix (I := I) g (expMapDiffeo (I := I) g p)

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma normalGram_apply
    (g : SmoothRiemannianMetric I M) (p : M) (w : E)
    (i j : Fin (Module.finrank ℝ E)) :
    normalGramMatrix (I := I) g p w i j =
      g.inner (expMapDiffeo (I := I) g p w)
        (mfderiv 𝓘(ℝ, E) I (expMapDiffeo (I := I) g p) w ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
        (mfderiv 𝓘(ℝ, E) I (expMapDiffeo (I := I) g p) w ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) :=
  rfl

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma normalDensity_det
    (g : SmoothRiemannianMetric I M) (p : M) (w : E) :
    normalChartDensity (I := I) g p w =
      Real.sqrt (normalGramMatrix (I := I) g p w).det :=
  rfl

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
lemma normalGram_contAt
    (g : SmoothRiemannianMetric I M) (p : M) :
    ContinuousAt (normalGramMatrix (I := I) g p) 0 := by
  let Ψ := expMapDiffeo (I := I) g p
  let U : Set E := Ψ.source ∩
    Ψ ⁻¹' (trivializationAt E (TangentSpace I) p).baseSet
  have hUopen : IsOpen U := by
    dsimp only [U]
    exact Ψ.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
      Ψ.open_source (trivializationAt E (TangentSpace I) p).open_baseSet
  have hzero_source : (0 : E) ∈ Ψ.source := by
    simpa only [Ψ] using zero_mem_expMapDiffeo_source (I := I) g p
  have hzeroU : (0 : E) ∈ U := by
    refine ⟨hzero_source, ?_⟩
    change Ψ (0 : E) ∈ (trivializationAt E (TangentSpace I) p).baseSet
    rw [show Ψ (0 : E) = p by
      simpa only [Ψ] using expMapDiffeo_zero (I := I) g p]
    exact mem_baseSet_trivializationAt E (TangentSpace I) p
  have hcont : ContinuousOn (normalGramMatrix (I := I) g p) U := by
    simpa only [normalGramMatrix, Ψ] using
      paramGram_contOn (I := I) g p Ψ hUopen
        Set.inter_subset_left (fun w hw => hw.2)
  exact hcont.continuousAt (hUopen.mem_nhds hzeroU)

omit [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
theorem exists_radialJacobi_radius
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r : ℝ, 0 < r ∧ ∀ x w : E, ‖x‖ < r → ‖w‖ < r → ∀ t₀ ∈ Set.Ioo (0 : ℝ) 1,
      IsJacobiAt (I := I) g
        (fun v : ℝ => (expMap (I := I) g p (show TangentSpace I p from (v • x)) : M))
        (Variation.radialJacobiField (I := I) g p x w) t₀ := by
  obtain ⟨r, hr, h⟩ :=
    DifferentialGeometry.Geometry.Exponential.Variation.exists_radial_jacobi_radius (I := I) g p
  refine ⟨r, hr, ?_⟩
  intro x w hx hw t₀ ht₀
  rw [show Variation.radialJacobiField (I := I) g p x w = fun v =>
      (show TangentSpace I
          (expMap (I := I) g p (show TangentSpace I p from (v • x))) from
        mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ =>
          (expMap (I := I) g p
            (show TangentSpace I p from (v • (x + s • w))) : M)) 0 (1 : ℝ)) by
    funext v
    exact Variation.radialJacobiField_eq (I := I) g p x w v]
  exact h x w hx hw t₀ ht₀

omit [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] [CompleteSpace E] in
theorem exists_radialJacobi_zero_radius
    (g : SmoothRiemannianMetric I M)
    (p : M) :
    ∃ r : ℝ, 0 < r ∧ ∀ x w : E, ‖x‖ < r → ‖w‖ < r →
      IsJacobiAt (I := I) g
        (fun v : ℝ => (expMap (I := I) g p (show TangentSpace I p from (v • x)) : M))
        (Variation.radialJacobiField (I := I) g p x w) 0 := by
  obtain ⟨r, hr, h⟩ :=
    DifferentialGeometry.Geometry.Exponential.Variation.exists_jacobi_zero (I := I) g p
  refine ⟨r, hr, ?_⟩
  intro x w hx hw
  rw [show Variation.radialJacobiField (I := I) g p x w = fun v =>
      (show TangentSpace I
          (expMap (I := I) g p (show TangentSpace I p from (v • x))) from
        mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ =>
          (expMap (I := I) g p
            (show TangentSpace I p from (v • (x + s • w))) : M)) 0 (1 : ℝ)) by
    funext v
    exact Variation.radialJacobiField_eq (I := I) g p x w v]
  exact h x w hx hw

omit [T2Space M] in
omit [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
theorem exists_radialJacobi_deriv_radius
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r : ℝ, 0 < r ∧ ∀ x w : E, ‖x‖ < r → ‖w‖ < r →
      (covDerivAlong (I := I) g
        (fun v : ℝ => (expMap (I := I) g p (show TangentSpace I p from (v • x)) : M))
        (Variation.radialJacobiField (I := I) g p x w) 0 : E) = w := by
  obtain ⟨r, hr, h⟩ :=
    DifferentialGeometry.Geometry.Exponential.Variation.exists_radial_jacobi_deriv_radius (I := I) g p
  refine ⟨r, hr, ?_⟩
  intro x w hx hw
  rw [show Variation.radialJacobiField (I := I) g p x w = fun v =>
      (show TangentSpace I
          (expMap (I := I) g p (show TangentSpace I p from (v • x))) from
        mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ =>
          (expMap (I := I) g p
            (show TangentSpace I p from (v • (x + s • w))) : M)) 0 (1 : ℝ)) by
    funext v
    exact Variation.radialJacobiField_eq (I := I) g p x w v]
  exact h x w hx hw

def radialJacobiGram (g : SmoothRiemannianMetric I M) (p : M) (x : E) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  Matrix.of fun i j =>
    g.inner (expMap (I := I) g p (show TangentSpace I p from x))
      (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1)
      (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) 1)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E] [T2Space M]
    [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
@[simp] lemma radialJacobiGram_apply
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    (i j : Fin (Module.finrank ℝ E)) :
    radialJacobiGram (I := I) g p x i j =
      g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) 1) :=
  rfl

omit [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
lemma radialJacobi_one
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E)
    (hx : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p) :
    Variation.radialJacobiField (I := I) g p x w 1 =
      mfderiv 𝓘(ℝ, E) I
        (fun b : E => (expMap (I := I) g p (show TangentSpace I p from b) : M)) x
          ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x).symm w) := by
  rw [Variation.radialJacobiField_eq (I := I)]
  have hbase :
      (expMap (I := I) g p
          (show TangentSpace I p from ((1 : ℝ) • (x + (0 : ℝ) • w))) : M) =
        expMap (I := I) g p (show TangentSpace I p from ((1 : ℝ) • x)) := by
    apply congrArg (fun z : E =>
      (expMap (I := I) g p (show TangentSpace I p from z) : M))
    module
  have h :=
    DifferentialGeometry.Geometry.Exponential.Variation.radial_jacobi_one (I := I) g p x w hx
  rw [hbase] at h
  with_unfolding_all exact h

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
    [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
lemma radialJacobi_scale
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) (t : ℝ) :
    Variation.radialJacobiField (I := I) g p x w t =
      Variation.radialJacobiField (I := I) g p (t • x) (t • w) 1 := by
  have hfun :
      (fun s : ℝ => (expMap (I := I) g p
        (show TangentSpace I p from t • (x + s • w)) : M)) =
      fun s : ℝ => (expMap (I := I) g p
        (show TangentSpace I p from (1 : ℝ) • (t • x + s • (t • w))) : M) := by
    funext s
    apply congrArg (fun v : E =>
      (expMap (I := I) g p (show TangentSpace I p from v) : M))
    module
  unfold Variation.radialJacobiField
  rw [hfun]
  rfl

omit [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
lemma radialJacobi_at
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) (t : ℝ)
    (htx : ‖t • x‖ < GaussLemma.expMapC2Radius (I := I) g p) :
    Variation.radialJacobiField (I := I) g p x w t =
      mfderiv 𝓘(ℝ, E) I
        (fun b : E => (expMap (I := I) g p (show TangentSpace I p from b) : M))
        (t • x) ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) (t • x)).symm
          (t • w)) := by
  rw [radialJacobi_scale (I := I) g p x w t,
    radialJacobi_one (I := I) g p (t • x) (t • w) htx]

omit [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
lemma radialJacobi_sum_at
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    (w : ι → E) (c : ι → ℝ) (t : ℝ)
    (htx : ‖t • x‖ < GaussLemma.expMapC2Radius (I := I) g p) :
    Variation.radialJacobiField (I := I) g p x (∑ i, c i • w i) t =
      ∑ i, c i • Variation.radialJacobiField (I := I) g p x (w i) t := by
  classical
  rw [radialJacobi_at (I := I) g p x (∑ i, c i • w i) t htx]
  set L : E →L[ℝ] TangentSpace I
      (expMap (I := I) g p (show TangentSpace I p from t • x)) :=
    (mfderiv 𝓘(ℝ, E) I
      (fun b : E => (expMap (I := I) g p (show TangentSpace I p from b) : M))
      (t • x)).comp
        (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) (t • x)).symm.toContinuousLinearMap
  have hinput : t • ∑ i, c i • w i = ∑ i, c i • (t • w i) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    module
  rw [hinput]
  have hmap : L (∑ i, c i • (t • w i)) =
      ∑ i, L (c i • (t • w i)) := by
    exact map_sum L (fun i : ι => c i • (t • w i)) Finset.univ
  calc
    L (∑ i, c i • (t • w i)) = ∑ i, L (c i • (t • w i)) := hmap
    _ = ∑ i, c i • Variation.radialJacobiField (I := I) g p x (w i) t := by
      refine Finset.sum_congr rfl fun i _ => ?_
      calc
        L (c i • (t • w i)) = c i • L (t • w i) :=
          L.map_smul (c i) (t • w i)
        _ = c i • Variation.radialJacobiField (I := I) g p x (w i) t := by
          rw [radialJacobi_at (I := I) g p x (w i) t htx]
          rfl

omit [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
lemma radialJacobi_one_smul
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) (a : ℝ)
    (hx : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p) :
    Variation.radialJacobiField (I := I) g p x (a • w) 1 =
      a • Variation.radialJacobiField (I := I) g p x w 1 := by
  rw [radialJacobi_one (I := I) g p x (a • w) hx,
    radialJacobi_one (I := I) g p x w hx]
  exact (mfderiv 𝓘(ℝ, E) I
    (fun b : E => (expMap (I := I) g p (show TangentSpace I p from b) : M)) x).map_smul a
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x).symm w)

omit [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
lemma radialJacobi_sum
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    (w : ι → E) (c : ι → ℝ)
    (hx : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p) :
    Variation.radialJacobiField (I := I) g p x (∑ i, c i • w i) 1 =
      ∑ i, c i • Variation.radialJacobiField (I := I) g p x (w i) 1 := by
  classical
  rw [radialJacobi_one (I := I) g p x (∑ i, c i • w i) hx]
  set L : E →L[ℝ] TangentSpace I
      (expMap (I := I) g p (show TangentSpace I p from x)) :=
    (mfderiv 𝓘(ℝ, E) I
      (fun b : E => (expMap (I := I) g p (show TangentSpace I p from b) : M)) x).comp
        (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x).symm.toContinuousLinearMap
  change L (∑ i, c i • w i) =
    ∑ i, c i • Variation.radialJacobiField (I := I) g p x (w i) 1
  rw [map_sum L]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [radialJacobi_one (I := I) g p x (w i) hx]
  exact L.map_smul (c i) (w i)

omit [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
lemma radialJacobi_one_sum
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    (c : Fin (Module.finrank ℝ E) → ℝ)
    (hx : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p) :
    Variation.radialJacobiField (I := I) g p x
        (∑ i, c i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1 =
      ∑ i, c i • Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1 := by
  exact radialJacobi_sum (I := I) g p x (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) c hx

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma expDiffeo_mfderiv
    (g : SmoothRiemannianMetric I M) (p : M) {x : E}
    (hx : x ∈ (expMapDiffeo (I := I) g p).source) :
    mfderiv 𝓘(ℝ, E) I (expMapDiffeo (I := I) g p) x =
      mfderiv 𝓘(ℝ, E) I
        (fun b : E => (expMap (I := I) g p (show TangentSpace I p from b) : M)) x := by
  have hsrc : ∀ᶠ y in 𝓝 x, y ∈ (expMapDiffeo (I := I) g p).source :=
    (expMapDiffeo (I := I) g p).open_source.mem_nhds hx
  have hagree :
      (fun y : E => expMapDiffeo (I := I) g p y) =ᶠ[𝓝 x]
        (fun y : E => (expMap (I := I) g p (show TangentSpace I p from y) : M)) := by
    filter_upwards [hsrc] with y hy
    exact expMapDiffeo_apply_eq (I := I) g p hy
  exact hagree.mfderiv_eq

omit [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
lemma normalGram_radial
    (g : SmoothRiemannianMetric I M) (p : M) {x : E}
    (hxsrc : x ∈ (expMapDiffeo (I := I) g p).source)
    (hxrad : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p)
    (i j : Fin (Module.finrank ℝ E)) :
    normalGramMatrix (I := I) g p x i j =
      g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) 1) := by
  rw [normalGram_apply]
  have hbase := expMapDiffeo_apply_eq (I := I) g p hxsrc
  have hderiv := expDiffeo_mfderiv (I := I) g p hxsrc
  have hi :
      mfderiv 𝓘(ℝ, E) I (expMapDiffeo (I := I) g p) x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) =
        mfderiv 𝓘(ℝ, E) I
          (fun b : E => (expMap (I := I) g p (show TangentSpace I p from b) : M))
          x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) :=
    congrArg (fun L => L ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) hderiv
  have hj :
      mfderiv 𝓘(ℝ, E) I (expMapDiffeo (I := I) g p) x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) =
        mfderiv 𝓘(ℝ, E) I
          (fun b : E => (expMap (I := I) g p (show TangentSpace I p from b) : M))
          x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) :=
    congrArg (fun L => L ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) hderiv
  have hiRadial :
      mfderiv 𝓘(ℝ, E) I
          (fun b : E => (expMap (I := I) g p (show TangentSpace I p from b) : M))
          x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) =
        Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1 := by
    with_unfolding_all exact
      (radialJacobi_one (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) hxrad).symm
  have hjRadial :
      mfderiv 𝓘(ℝ, E) I
          (fun b : E => (expMap (I := I) g p (show TangentSpace I p from b) : M))
          x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) =
        Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) 1 := by
    with_unfolding_all exact
      (radialJacobi_one (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) hxrad).symm
  rw [hi, hj, hbase]
  rw [hiRadial, hjRadial]

omit [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
lemma normalGram_radialMat
    (g : SmoothRiemannianMetric I M) (p : M) {x : E}
    (hxsrc : x ∈ (expMapDiffeo (I := I) g p).source)
    (hxrad : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p) :
    normalGramMatrix (I := I) g p x = radialJacobiGram (I := I) g p x := by
  ext i j
  exact normalGram_radial (I := I) g p hxsrc hxrad i j

omit [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
lemma normalDensity_radial
    (g : SmoothRiemannianMetric I M) (p : M) {x : E}
    (hxsrc : x ∈ (expMapDiffeo (I := I) g p).source)
    (hxrad : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p) :
    normalChartDensity (I := I) g p x =
      Real.sqrt (radialJacobiGram (I := I) g p x).det := by
  rw [normalDensity_det, normalGram_radialMat (I := I) g p hxsrc hxrad]

omit [NeZero (Module.finrank ℝ E)] in
theorem normalChart_volume_eq
    (g : SmoothRiemannianMetric I M) (p : M)
    {A : Set M} (hA_meas : MeasurableSet A)
    (hA_source : A ⊆ (normalChartAt (I := I) g p).source) :
    Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g A =
      ∫⁻ w in (normalChartAt (I := I) g p) '' A,
        ENNReal.ofReal (normalChartDensity (I := I) g p w)
          ∂(Analysis.Integration.Measure.Chart.modelHaar (E := E)) := by
  have hA_target : A ⊆ (expMapDiffeo (I := I) g p).target := by
    simpa [normalChartAt_source_eq (I := I) g p] using hA_source
  simpa [normalChartAt, normalChartDensity] using
    riemannianVolumeMeasure_param_target_eq (I := I) (M := M) g
      (expMapDiffeo (I := I) g p) hA_meas hA_target

omit [NeZero (Module.finrank ℝ E)] in
theorem normalChart_volume_radial
    (g : SmoothRiemannianMetric I M) (p : M)
    {A : Set M} (hA_meas : MeasurableSet A)
    (hA_source : A ⊆ (normalChartAt (I := I) g p).source)
    (hA_rad : (normalChartAt (I := I) g p) '' A ⊆
      Metric.ball (0 : E) (GaussLemma.expMapC2Radius (I := I) g p)) :
    Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g A =
      ∫⁻ w in (normalChartAt (I := I) g p) '' A,
        ENNReal.ofReal (Real.sqrt (radialJacobiGram (I := I) g p w).det)
          ∂(Analysis.Integration.Measure.Chart.modelHaar (E := E)) := by
  have hA_target : A ⊆ (expMapDiffeo (I := I) g p).target := by
    simpa [normalChartAt_source_eq (I := I) g p] using hA_source
  have hB_meas : MeasurableSet ((normalChartAt (I := I) g p) '' A) := by
    simpa [normalChartAt] using
      measurableSet_symm_image_param (I := I) (M := M)
        (Ψ := expMapDiffeo (I := I) g p) hA_meas hA_target
  rw [normalChart_volume_eq (I := I) (M := M) g p hA_meas hA_source]
  refine MeasureTheory.setLIntegral_congr_fun hB_meas ?_
  intro w hw
  have hwsrc : w ∈ (expMapDiffeo (I := I) g p).source := by
    rcases hw with ⟨y, hyA, hyw⟩
    have hy_source : y ∈ (normalChartAt (I := I) g p).source := hA_source hyA
    have hw_target : normalChartAt (I := I) g p y ∈
        (normalChartAt (I := I) g p).target :=
      (normalChartAt (I := I) g p).map_source hy_source
    rw [hyw] at hw_target
    simpa [normalChartAt_target_eq (I := I) g p] using hw_target
  have hwrad : ‖w‖ < GaussLemma.expMapC2Radius (I := I) g p := by
    have hwball : w ∈ Metric.ball (0 : E) (GaussLemma.expMapC2Radius (I := I) g p) := hA_rad hw
    simpa [Metric.mem_ball, dist_eq_norm] using hwball
  simpa using
    congrArg ENNReal.ofReal (normalDensity_radial (I := I) g p hwsrc hwrad)

end NormalChart




end DifferentialGeometry.Geometry.Comparison.Volume

section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

theorem normalChristoffelFirstJet_repeated
    (A : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] F)
    (hsymm : ∀ x y z, A x y z = A x z y)
    (hdiag : ∀ x, A x x x = 0)
    (a b : E) :
    A a a b = -(1 / 3 : ℝ) • (A b a a - A a b a) := by
  have hp := hdiag (a + b)
  have hm := hdiag (a - b)
  have ha := hdiag a
  have hb := hdiag b
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at hp hm
  rw [hsymm a b a] at hp hm
  rw [hsymm b b a] at hp hm
  have htwice : (2 : ℝ) • ((2 : ℝ) • A a a b + A b a a) = 0 := by
    linear_combination (norm := module) hp - hm - hb - hb
  have hsum : (2 : ℝ) • A a a b + A b a a = 0 :=
    (smul_eq_zero.mp htwice).resolve_left two_ne_zero
  have hY : A b a a = -(2 : ℝ) • A a a b := by
    linear_combination (norm := module) hsum
  rw [hsymm a b a]
  rw [hY]
  module

end DifferentialGeometry.Geometry.Comparison.Volume

end

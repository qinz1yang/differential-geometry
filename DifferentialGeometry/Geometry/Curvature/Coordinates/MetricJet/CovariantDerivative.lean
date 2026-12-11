module

public import DifferentialGeometry.Geometry.Connection.ChartBridge.CovariantDerivativeCoordinates
public import DifferentialGeometry.Geometry.Connection.ChartBridge.TensorDerivative
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Regularity.TotalNabla0S

@[expose] public section


set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Geometry.Curvature
open _root_.Bundle Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated
open DifferentialGeometry.Geometry.Coordinates.Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

def chartNablaRicComponent (g : SmoothRiemannianMetric I M) (p : M)
    (a i j : Coordinates.CoordinateIdx (𝕜 := ℝ) E) (y : E) : ℝ :=
  let x := (extChartAt I p).symm y
  metricNablaRic (I := I) g x
    (vec3 (chartBasisVecFiber (I := I) p a x) (chartBasisVecFiber (I := I) p i x)
      (chartBasisVecFiber (I := I) p j x))

def chartNabla2RicComponent (g : SmoothRiemannianMetric I M) (p : M)
    (d a i j : Coordinates.CoordinateIdx (𝕜 := ℝ) E) (y : E) : ℝ :=
  let x := (extChartAt I p).symm y
  metricNabla2Ric (I := I) g x
    (vec4 (chartBasisVecFiber (I := I) p d x) (chartBasisVecFiber (I := I) p a x)
      (chartBasisVecFiber (I := I) p i x) (chartBasisVecFiber (I := I) p j x))

omit [SigmaCompactSpace M] in
theorem chartNablaRicComponent_eq [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (p : M) (a i j : Coordinates.CoordinateIdx (𝕜 := ℝ) E)
    {y : E} (hy : y ∈ (extChartAt I p).target) :
    chartNablaRicComponent g p a i j y =
      Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (chartRicciTensor (I := I) g p i j) y -
        ∑ k, ChartBridge.Christoffel.chartChristoffel (I := I) g p a i k y * chartRicciTensor (I := I) g p k j y -
        ∑ k, ChartBridge.Christoffel.chartChristoffel (I := I) g p a j k y * chartRicciTensor (I := I) g p i k y := by
  let x := (extChartAt I p).symm y
  let K : Fin 3 → Coordinates.CoordinateIdx (𝕜 := ℝ) E := Fin.cons a (Fin.cons i (fun _ => j))
  have hxgood : x ∈ chartLeviCivitaGoodSet (I := I) p :=
    (mem_chartLeviCivitaGoodSet_iff_mem_extChartAt_source (I := I) p x).2
      ((extChartAt I p).map_target hy)
  have hright : extChartAt I p x = y := (extChartAt I p).right_inv hy
  have hraw := nablaRicChartComp (I := I) g (metricRicci (I := I) g) (fun _ => rfl) p K hxgood
  have hslots : (fun r : Fin 3 => chartBasisVecFiber (I := I) p (K r) x) =
      vec3 (chartBasisVecFiber (I := I) p a x) (chartBasisVecFiber (I := I) p i x)
        (chartBasisVecFiber (I := I) p j x) := by
    funext r
    fin_cases r <;> rfl
  rw [hslots, show K 0 = a from rfl, show K 1 = i from rfl,
    show K 2 = j from rfl, hright] at hraw
  exact hraw

omit [SigmaCompactSpace M] in
theorem chartNabla2RicComponent_eq [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (p : M) (d a i j : Coordinates.CoordinateIdx (𝕜 := ℝ) E)
    {y : E} (hy : y ∈ (extChartAt I p).target) :
    chartNabla2RicComponent g p d a i j y =
      Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (chartNablaRicComponent g p a i j) y -
        ∑ k, ChartBridge.Christoffel.chartChristoffel (I := I) g p d a k y * chartNablaRicComponent g p k i j y -
        ∑ k, ChartBridge.Christoffel.chartChristoffel (I := I) g p d i k y * chartNablaRicComponent g p a k j y -
        ∑ k, ChartBridge.Christoffel.chartChristoffel (I := I) g p d j k y * chartNablaRicComponent g p a i k y := by
  classical
  let x := (extChartAt I p).symm y
  let slots : Fin 3 → Coordinates.CoordinateIdx (𝕜 := ℝ) E := Fin.cons a (Fin.cons i (fun _ => j))
  have hxgood : x ∈ chartLeviCivitaGoodSet (I := I) p :=
    (mem_chartLeviCivitaGoodSet_iff_mem_extChartAt_source (I := I) p x).2
      ((extChartAt I p).map_target hy)
  have hright : extChartAt I p x = y := (extChartAt I p).right_inv hy
  have hreal : TotalNabla0SRealizes (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      3 (metricCov (I := I) g) (metricNablaRic (I := I) g) (metricNabla2Ric (I := I) g) := by
    exact totalNabla0S_realizes (𝕜 := ℝ) (I := I) 3 (metricCov (I := I) g)
      (metricNablaRic (I := I) g)
      (TensorNabla.Regularity.totalNabla0S_regularity (I := I) 3 (metricCov (I := I) g) (metricCov_smooth (I := I) g)
        (metricNablaRic (I := I) g))
  have hstep := totalNabla0S_chartComponent g (metricNablaRic (I := I) g)
    (metricNabla2Ric (I := I) g) hreal p hxgood d slots
  have hvec (z : M) : (fun r : Fin 3 => chartBasisVecFiber (I := I) p (slots r) z) =
      vec3 (chartBasisVecFiber (I := I) p a z) (chartBasisVecFiber (I := I) p i z)
        (chartBasisVecFiber (I := I) p j z) := by
    funext r
    fin_cases r <;> rfl
  have hcons : Fin.cons (chartBasisVecFiber (I := I) p d x)
      (fun r : Fin 3 => chartBasisVecFiber (I := I) p (slots r) x) =
      vec4 (chartBasisVecFiber (I := I) p d x) (chartBasisVecFiber (I := I) p a x)
        (chartBasisVecFiber (I := I) p i x) (chartBasisVecFiber (I := I) p j x) := by
    funext r
    fin_cases r <;> rfl
  have hupdate₀ (k : Coordinates.CoordinateIdx (𝕜 := ℝ) E) :
      (fun r => chartBasisVecFiber (I := I) p (Function.update slots 0 k r) x) =
      vec3 (chartBasisVecFiber (I := I) p k x) (chartBasisVecFiber (I := I) p i x)
        (chartBasisVecFiber (I := I) p j x) := by
    funext r
    fin_cases r <;> simp [slots, vec3, Function.update]
    rfl
  have hupdate₁ (k : Coordinates.CoordinateIdx (𝕜 := ℝ) E) :
      (fun r => chartBasisVecFiber (I := I) p (Function.update slots 1 k r) x) =
      vec3 (chartBasisVecFiber (I := I) p a x) (chartBasisVecFiber (I := I) p k x)
        (chartBasisVecFiber (I := I) p j x) := by
    funext r
    fin_cases r <;> simp [slots, vec3, Function.update]
    rfl
  have hupdate₂ (k : Coordinates.CoordinateIdx (𝕜 := ℝ) E) :
      (fun r => chartBasisVecFiber (I := I) p (Function.update slots 2 k r) x) =
      vec3 (chartBasisVecFiber (I := I) p a x) (chartBasisVecFiber (I := I) p i x)
        (chartBasisVecFiber (I := I) p k x) := by
    funext r
    fin_cases r <;> simp [slots, vec3, Function.update]
  rw [hcons, hright, Fin.sum_univ_three] at hstep
  simp only [hvec, hupdate₀, hupdate₁, hupdate₂,
    show slots 0 = a from rfl, show slots 1 = i from rfl, show slots 2 = j from rfl] at hstep
  unfold Analysis.Multilinear.Coordinates.partialDeriv chartNabla2RicComponent chartNablaRicComponent
  simpa only [x, sub_add_eq_sub_sub] using hstep

end DifferentialGeometry.Geometry.Curvature

end

module

public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Classical
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Divergence
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Divergence.Local
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Laplacian
public import DifferentialGeometry.Geometry.HarmonicMap.ConformalSource
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskDifferential
public import DifferentialGeometry.Geometry.Analytic.AnalyticChartChristoffel
public import DifferentialGeometry.Topology.Morse.Strip.Foundations.RelativePerturbation
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

section

noncomputable section
open Set Filter Bundle Manifold InnerProductSpace
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Operator
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem toEuclidean_chartCoord (v : E) (k : Fin (Module.finrank ℝ E)) :
    toEuclidean v k = chartCoord k v := by
  unfold chartCoord chartModelBasis
  rw [Module.Basis.map_repr]
  change toEuclidean v k = (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).repr
    (toEuclidean v) k
  exact (EuclideanSpace.basisFun_repr _ _ _ k).symm

theorem toEuclidean_chartChristoffelContraction
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M) (v w y : E)
    (k : Fin (Module.finrank ℝ E)) :
    toEuclidean (chartChristoffelContraction g p v w y) k =
      ∑ a, ∑ b, Connection.ChartBridge.Christoffel.chartChristoffel g p a b k y * toEuclidean v a * toEuclidean w b := by
  rw [toEuclidean_chartCoord]
  simp only [chartChristoffelContraction, chartCoord, Module.Basis.repr_sum_self]
  simp only [toEuclidean_chartCoord, chartCoord]

theorem diskMapTension_eq_zero_of_chart_laplacian
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {z : ℂ}
    (hU : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 2 U z) {p : M}
    (hsrc : U z ∈ (chartAt E p).source)
    (heq : let X : ℂ → H := fun x => toEuclidean (extChartAt 𝓘(ℝ, E) p (U x))
      ∀ k, Laplacian.laplacian (fun x => X x k) z =
        -(∑ j : Fin 2, ∑ a, ∑ b,
          Connection.ChartBridge.Christoffel.chartChristoffel g p a b k ((toEuclidean (E := E)).symm (X z)) *
            (fderiv ℝ X z (Complex.orthonormalBasisOneI j)) a *
            (fderiv ℝ X z (Complex.orthonormalBasisOneI j)) b)) :
    diskMapTension g U z = 0 := by
  let Y : ℂ → E := extChartAt 𝓘(ℝ, E) p ∘ U
  let X : ℂ → H := fun x => toEuclidean (Y x)
  have hY : ContDiffAt ℝ 2 Y z :=
    ((contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := 2) hsrc).comp z hU).contDiffAt
  have hd (v : ℂ) : fderiv ℝ X z v = toEuclidean (fderiv ℝ Y z v) := by
    rw [show X = (toEuclidean (E := E)) ∘ Y from rfl]
    have hh := (toEuclidean (E := E)).hasFDerivAt.comp z
      (hY.differentiableAt (by norm_num)).hasFDerivAt
    rw [hh.fderiv]
    rfl
  have hΔ (k : Fin (Module.finrank ℝ E)) :
      Laplacian.laplacian (fun x => X x k) z =
        toEuclidean (Laplacian.laplacian Y z) k := by
    let L : E →L[ℝ] ℝ := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (Module.finrank ℝ E) => ℝ) k).comp
      (toEuclidean (E := E)).toContinuousLinearMap
    exact hY.laplacian_CLM_comp_left (l := L)
  have hzero : Laplacian.laplacian Y z +
      chartChristoffelContraction g p (fderiv ℝ Y z 1) (fderiv ℝ Y z 1) (Y z) +
      chartChristoffelContraction g p (fderiv ℝ Y z Complex.I)
        (fderiv ℝ Y z Complex.I) (Y z) = 0 := by
    apply (toEuclidean (E := E)).injective
    ext k
    simp only [map_add, map_zero, PiLp.add_apply, PiLp.zero_apply]
    rw [← hΔ k, toEuclidean_chartChristoffelContraction, toEuclidean_chartChristoffelContraction]
    have hh := heq k
    change Laplacian.laplacian (fun x => X x k) z =
      -(∑ j : Fin 2, ∑ a, ∑ b,
        Connection.ChartBridge.Christoffel.chartChristoffel g p a b k ((toEuclidean (E := E)).symm (X z)) *
          (fderiv ℝ X z (Complex.orthonormalBasisOneI j)) a *
          (fderiv ℝ X z (Complex.orthonormalBasisOneI j)) b) at hh
    have hXz : (toEuclidean (E := E)).symm (X z) = Y z :=
      ContinuousLinearEquiv.symm_apply_apply _ _
    rw [hXz] at hh
    simp only [Fin.sum_univ_two, Complex.coe_orthonormalBasisOneI,
      Matrix.cons_val_zero, Matrix.cons_val_one, hd] at hh
    change Laplacian.laplacian (fun x => X x k) z + _ + _ = 0
    linarith
  have hchart := chart_planarTension g hU hsrc
  have hb : U z ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hsrc
  let τ := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p
  apply (τ.continuousLinearEquivAt ℝ (U z) hb).injective
  simp only [Trivialization.coe_continuousLinearEquivAt_eq τ hb, map_zero]
  change (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearMapAt ℝ (U z)
    (planarTension g U z) = 0
  exact hchart.trans hzero

end DifferentialGeometry.Geometry

end

end

section

noncomputable section

open Set Filter MeasureTheory Manifold InnerProductSpace Metric
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped ContDiff Topology Manifold ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem diskMapTension_eq_zero_of_shifted_chart_weak_divergence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {b : ℂ}
    (hU : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 2 U b) {p : M} {r : ℝ} (hr : 0 < r)
    (hsrc : MapsTo (fun x : V => U (b + Complex.orthonormalBasisOneI.repr.symm x))
      (ball (0 : V) r) (extChartAt 𝓘(ℝ, E) p).source) :
    let Z : V → H := fun x => toEuclidean
      (extChartAt 𝓘(ℝ, E) p (U (b + Complex.orthonormalBasisOneI.repr.symm x)))
    ContDiffOn ℝ 2 Z (ball (0 : V) r) →
    (hz : ∀ k, DeGiorgi.MemW1pWitness 2 (fun x => Z x k) (ball (0 : V) r)) →
    (∀ k, DeGiorgi.HasWeakDiv (fun x => -(∑ j : Fin 2, ∑ a, ∑ c,
      Connection.ChartBridge.Christoffel.chartChristoffel g p a c k ((toEuclidean (E := E)).symm (Z x)) *
        (hz a).weakGrad x j * (hz c).weakGrad x j)) (hz k).weakGrad (ball (0 : V) r)) →
    diskMapTension g U b = 0 := by
  intro Z hZ2 hz hdiv0
  let e := Complex.orthonormalBasisOneI.repr.symm
  let X : ℂ → H := fun x => toEuclidean (extChartAt 𝓘(ℝ, E) p (U x))
  let T : ℂ → H := fun x => X (b + x)
  let R := r / 2
  have hR : 0 < R := half_pos hr
  have hball : closedBall (0 : V) R ⊆ ball 0 r := closedBall_subset_ball (half_lt_self hr)
  have hsub : ball (0 : V) R ⊆ ball 0 r := ball_subset_closedBall.trans hball
  have hZcomponent (k : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ 2 (fun x => Z x k) (ball (0 : V) r) :=
    (contDiff_piLp_apply (p := 2) (i := k)).comp_contDiffOn hZ2
  let D (k : Fin (Module.finrank ℝ E)) (x : V) :=
    DeGiorgi.smoothGradField (fun y => Z y k) x
  have hDae (k : Fin (Module.finrank ℝ E)) :
      (hz k).weakGrad =ᵐ[volume.restrict (ball (0 : V) R)] D k :=
    (hz k).weakGrad_ae_eq_smoothGradField_on_ball (by norm_num) isOpen_ball
      ((hZcomponent k).of_le (by decide)) hball
  have hcolumn (k : Fin (Module.finrank ℝ E)) (x : V) (hx : x ∈ ball (0 : V) R) (j : Fin 2) :
      D k x j = (fderiv ℝ Z x (EuclideanSpace.single j 1)) k := by
    let L : H →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin (Module.finrank ℝ E) => ℝ) k
    have hh := L.hasFDerivAt.comp x
      ((hZ2.contDiffAt (isOpen_ball.mem_nhds (hsub hx))).differentiableAt
        (by decide)).hasFDerivAt
    change fderiv ℝ (L ∘ Z) x (EuclideanSpace.single j 1) = _
    rw [hh.fderiv]
    rfl
  have hZderiv : ContinuousOn (fderiv ℝ Z) (ball (0 : V) R) :=
    (hZ2.mono hsub).continuousOn_fderiv_of_isOpen isOpen_ball (by decide)
  let Γ (k a c : Fin (Module.finrank ℝ E)) (y : H) :=
    Connection.ChartBridge.Christoffel.chartChristoffel g p a c k ((toEuclidean (E := E)).symm y)
  let Fk (k : Fin (Module.finrank ℝ E)) (x : V) :=
    -(∑ j : Fin 2, ∑ a, ∑ c, Γ k a c (Z x) * D a x j * D c x j)
  have hFk (k : Fin (Module.finrank ℝ E)) : ContinuousOn (Fk k) (ball (0 : V) R) := by
    have hDcont (a : Fin (Module.finrank ℝ E)) (j : Fin 2) :
        ContinuousOn (fun x => D a x j) (ball (0 : V) R) := by
      have hproj : Continuous (fun v : H => v a) :=
        (show ContDiff ℝ 2 (fun v : H => v a) from
          contDiff_piLp_apply (p := 2) (i := a)).continuous
      have hcont : ContinuousOn
          (fun x => (fderiv ℝ Z x (EuclideanSpace.single j 1)) a) (ball (0 : V) R) :=
        hproj.comp_continuousOn (hZderiv.clm_apply continuousOn_const)
      apply hcont.congr
      intro x hx
      exact hcolumn a x hx j
    have hΓ (a c : Fin (Module.finrank ℝ E)) :
        ContinuousOn (fun x => Γ k a c (Z x)) (ball (0 : V) R) := by
      have hg := (chartChristoffel_contDiffOn_interior g p a c k).continuousOn
      rw [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) p).interior_eq] at hg
      apply hg.comp ((toEuclidean (E := E)).symm.continuous.comp_continuousOn
        (hZ2.continuousOn.mono hsub))
      intro x hx
      change (toEuclidean (E := E)).symm (toEuclidean
        (extChartAt 𝓘(ℝ, E) p (U (b + e x)))) ∈ (extChartAt 𝓘(ℝ, E) p).target
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact (extChartAt 𝓘(ℝ, E) p).map_source (hsrc (hsub hx))
    exact (continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun a _ =>
      continuousOn_finsetSum _ fun c _ => ((hΓ a c).mul (hDcont a j)).mul (hDcont c j)).neg
  have hdiv (k : Fin (Module.finrank ℝ E)) :
      DeGiorgi.HasWeakDiv (Fk k) (hz k).weakGrad (ball (0 : V) R) := by
    apply ((hdiv0 k).restrict hsub).congr_ae _ (EventuallyEq.rfl)
    filter_upwards [ae_all_iff.mpr hDae] with x hx
    simp only [Fk, Γ, hx]
  have hLap (k : Fin (Module.finrank ℝ E)) :
      EqOn (Laplacian.laplacian (fun x => Z x k)) (Fk k) (ball (0 : V) R) :=
    laplacian_eq_of_contDiffOn_of_memW1p_hasWeakDiv isOpen_ball (by norm_num)
      ((hz k).restrict isOpen_ball hsub)
      ((hZcomponent k).mono hsub)
      (hFk k) (hdiv k)
  have hcenter : (0 : V) ∈ ball (0 : V) R := mem_ball_self hR
  have hZ0 : Z 0 = X b := by simp only [Z, X, map_zero, add_zero]
  have hds (j : Fin 2) : fderiv ℝ Z 0 (EuclideanSpace.single j 1) =
      fderiv ℝ X b (Complex.orthonormalBasisOneI j) := by
    rw [show Z = T ∘ e.toContinuousLinearEquiv from rfl,
      e.toContinuousLinearEquiv.comp_right_fderiv]
    change fderiv ℝ T (e 0) (e (EuclideanSpace.single j 1)) = _
    rw [map_zero, show e (EuclideanSpace.single j 1) = Complex.orthonormalBasisOneI j by
      apply e.symm.injective
      rw [e.symm_apply_apply]
      exact (Complex.orthonormalBasisOneI.repr_self j).symm]
    dsimp only [T]
    rw [fderiv_comp_add_left, add_zero]
  have hLapshift (k : Fin (Module.finrank ℝ E)) :
      Laplacian.laplacian (fun x => Z x k) 0 = Laplacian.laplacian (fun x => X x k) b := by
    rw [show (fun x => Z x k) = (fun x => T x k) ∘ e from rfl,
      LinearIsometryEquiv.laplacian_comp, map_zero]
    have ht := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun x => X x k) 2 b 0
    simp only [T, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, ht, add_zero]
  apply diskMapTension_eq_zero_of_chart_laplacian g hU (p := p)
    (by simpa only [extChartAt_source, map_zero, add_zero] using hsrc (mem_ball_self hr))
  dsimp only
  intro k
  have hh := hLap k hcenter
  rw [hLapshift] at hh
  simpa only [Fk, Γ, hcolumn _ 0 hcenter, hZ0, hds] using hh

end DifferentialGeometry.Geometry

end

end

section

noncomputable section

open Set Filter Manifold Finset
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.HarmonicMap

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Analytic

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] in
theorem metricCoeff_symm (G : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (e : OpenPartialHomeomorph M E) (u w y : E) :
    metricCoeff G e u w y = metricCoeff G e w u y :=
  G.symm _ _ _

def coordForm {ι : Type*} (b : Module.Basis ι ℝ E) (i j : ι) : E →L[ℝ] E →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap (b.coord i)).smulRight
    (LinearMap.toContinuousLinearMap (b.coord j))

theorem coordForm_apply {ι : Type*} (b : Module.Basis ι ℝ E) (i j : ι) (u w : E) :
    coordForm b i j u w = b.repr u i * b.repr w j := by
  rfl

def metricForm (G : SmoothRiemannianMetric 𝓘(ℝ, E) M) (e : OpenPartialHomeomorph M E)
    (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ∑ i, ∑ j, metricCoeff G e (Module.finBasis ℝ E i) (Module.finBasis ℝ E j) y •
    coordForm (Module.finBasis ℝ E) i j

theorem metricForm_apply (G : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (e : OpenPartialHomeomorph M E) (y u w : E) :
    metricForm G e y u w = metricCoeff G e u w y := by
  rw [metricCoeff_eq_sum_basis G e (Module.finBasis ℝ E)]
  simp only [metricForm, _root_.sum_apply, smul_apply, smul_eq_mul, coordForm_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem contDiffOn_transition {e e' : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) :
    ContDiffOn ℝ ∞ (e' ∘ e.symm) (e.target ∩ e.symm ⁻¹' e'.source) := by
  have hc := IsManifold.compatible_of_mem_maximalAtlas he he'
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hc
  have h1 := hc.1
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    range_id, preimage_id_eq, id_eq, inter_univ, Function.id_comp, Function.comp_id,
    OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    OpenPartialHomeomorph.coe_trans] at h1
  exact h1

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem contDiffAt_transition {e e' : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {y : E} (hy : y ∈ e.target)
    (hy' : e.symm y ∈ e'.source) : ContDiffAt ℝ ∞ (e' ∘ e.symm) y :=
  (contDiffOn_transition he he').contDiffAt
    ((e.isOpen_inter_preimage_symm e'.open_source).mem_nhds ⟨hy, hy'⟩)

theorem contDiffAt_metricCoeff (G : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {y : E}
    (hy : y ∈ e.target) (u w : E) : ContDiffAt ℝ ∞ (metricCoeff G e u w) y := by
  set a : M := e.symm y with ha
  set e₀ := chartAt E a with he₀def
  have he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M :=
    IsManifold.chart_mem_maximalAtlas a
  have hya : e.symm y ∈ e₀.source := mem_chart_source E a
  set b := DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E with hb
  set τ := e₀ ∘ e.symm with hτdef
  have hτ : ContDiffAt ℝ ∞ τ y := contDiffAt_transition he he₀ hy hya
  have hτy : τ y ∈ e₀.target := e₀.map_source hya
  have hrepr : ∀ (v : E) (i : Fin (Module.finrank ℝ E)),
      ContDiffAt ℝ ∞ (fun x => b.repr (fderiv ℝ τ x v) i) y := by
    intro v i
    let L : (E →L[ℝ] E) →L[ℝ] ℝ :=
      (LinearMap.toContinuousLinearMap (b.coord i)).comp (ContinuousLinearMap.apply ℝ E v)
    have hD : ContDiffAt ℝ ∞ (fderiv ℝ τ) y := hτ.fderiv_right (by simp)
    exact (L.contDiff.contDiffAt.comp y hD).congr_of_eventuallyEq
      (Eventually.of_forall fun x => rfl)
  have hgram : ∀ i j : Fin (Module.finrank ℝ E),
      ContDiffAt ℝ ∞ (metricCoeff G e₀ (b i) (b j)) (τ y) := by
    intro i j
    have htarget : IsOpen e₀.target := e₀.open_target
    have hc := (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn
      (I := 𝓘(ℝ, E)) G a i j)
    have hext : (extChartAt 𝓘(ℝ, E) a).target = e₀.target := by
      simp [he₀def]
    rw [hext] at hc
    refine (hc.contDiffAt (htarget.mem_nhds hτy)).congr_of_eventuallyEq ?_
    filter_upwards [htarget.mem_nhds hτy] with x hx
    exact (chartGramOnE_eq_metricCoeff G a hx i j).symm
  have hR : ContDiffAt ℝ ∞ (fun x => ∑ i, ∑ j,
      (b.repr (fderiv ℝ τ x u) i * b.repr (fderiv ℝ τ x w) j) *
        metricCoeff G e₀ (b i) (b j) (τ x)) y := by
    refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
    exact ((hrepr u i).mul (hrepr w j)).mul ((hgram i j).comp y hτ)
  refine hR.congr_of_eventuallyEq ?_
  filter_upwards [(e.isOpen_inter_preimage_symm e₀.open_source).mem_nhds ⟨hy, hya⟩] with x hx
  rw [metricCoeff_eq_transition G he he₀ hx.1 hx.2, metricCoeff_eq_sum_basis G e₀ b]

theorem contDiffAt_metricForm (G : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {y : E}
    (hy : y ∈ e.target) : ContDiffAt ℝ ∞ (metricForm G e) y := by
  unfold metricForm
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  exact (contDiffAt_metricCoeff G he hy _ _).smul contDiffAt_const

def christoffelBilin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) M) (e : OpenPartialHomeomorph M E)
    (b : Module.Basis ι ℝ E) (y : E) : E →L[ℝ] E →L[ℝ] E :=
  ∑ i, ∑ j, ∑ k, christoffel G e b i j k y •
    (LinearMap.toContinuousLinearMap (b.coord i)).smulRight
      ((LinearMap.toContinuousLinearMap (b.coord j)).smulRight (b k))

theorem christoffelBilin_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) M) (e : OpenPartialHomeomorph M E)
    (b : Module.Basis ι ℝ E) (y ξ η : E) :
    christoffelBilin G e b y ξ η =
      ∑ i, ∑ j, ∑ k, (christoffel G e b i j k y * (b.repr ξ i * b.repr η j)) • b k := by
  simp only [christoffelBilin, _root_.sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap',
    Module.Basis.coord_apply, smul_smul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  congr 1
  ring

theorem christoffelBilin_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) M) (e : OpenPartialHomeomorph M E)
    (b : Module.Basis ι ℝ E) (y : E) (i j : ι) :
    christoffelBilin G e b y (b i) (b j) = ∑ k, christoffel G e b i j k y • b k := by
  rw [christoffelBilin_apply]
  simp only [Module.Basis.repr_self, Finsupp.single_apply]
  simp

theorem analyticOnNhd_christoffelBilin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝒜 : Set (OpenPartialHomeomorph M E)} {P : Set M} {G : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : IsAnalyticMetricOn 𝒜 P G) (hP : IsOpen P)
    (h𝒜 : ∀ e ∈ 𝒜, e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {e : OpenPartialHomeomorph M E}
    (he : e ∈ 𝒜) (b : Module.Basis ι ℝ E) :
    AnalyticOnNhd ℝ (christoffelBilin G e b) (e '' (P ∩ e.source)) := by
  intro y hy
  exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    Finset.analyticAt_fun_sum _ fun k _ =>
      (hG.analyticOnNhd_christoffel hP h𝒜 he b i j k y hy).smul analyticAt_const

omit [FiniteDimensional ℝ E] in
theorem trilinear_ext {ι : Type*} (b : Module.Basis ι ℝ E)
    {T₁ T₂ : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ}
    (h : ∀ i j m, T₁ (b i) (b j) (b m) = T₂ (b i) (b j) (b m)) : T₁ = T₂ := by
  apply ContinuousLinearMap.coe_injective
  refine b.ext fun i => ?_
  apply ContinuousLinearMap.coe_injective
  refine b.ext fun j => ?_
  apply ContinuousLinearMap.coe_injective
  exact b.ext fun m => h i j m

def koszulCLM (G : SmoothRiemannianMetric 𝓘(ℝ, E) M) (e : OpenPartialHomeomorph M E)
    (y : E) : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (fderiv ℝ (metricForm G e) y + (fderiv ℝ (metricForm G e) y).flip -
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearMap.comp
      (fderiv ℝ (metricForm G e) y).flip)

theorem koszulCLM_apply (G : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (e : OpenPartialHomeomorph M E) (y ξ η ζ : E) :
    koszulCLM G e y ξ η ζ = (1 / 2 : ℝ) * (fderiv ℝ (metricForm G e) y ξ η ζ +
      fderiv ℝ (metricForm G e) y η ξ ζ - fderiv ℝ (metricForm G e) y ζ ξ η) := by
  rfl

theorem fderiv_metricCoeff (G : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {e : OpenPartialHomeomorph M E} {y : E}
    (hd : DifferentiableAt ℝ (metricForm G e) y) (u w ξ : E) :
    fderiv ℝ (metricCoeff G e u w) y ξ = fderiv ℝ (metricForm G e) y ξ u w := by
  let L : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u)
  have hfun : metricCoeff G e u w = fun x => L (metricForm G e x) := by
    funext x
    simp only [L, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.apply_apply, metricForm_apply]
  have h := L.hasFDerivAt.comp y hd.hasFDerivAt
  rw [hfun, show (fun x => L (metricForm G e x)) = ⇑L ∘ metricForm G e from rfl, h.fderiv]
  rfl

theorem metricCoeff_christoffelBilin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) M) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (b : Module.Basis ι ℝ E) {y : E}
    (hy : y ∈ e.target) (ξ η ζ : E) :
    metricCoeff G e (christoffelBilin G e b y ξ η) ζ y = koszulCLM G e y ξ η ζ := by
  have hd : DifferentiableAt ℝ (metricForm G e) y :=
    (contDiffAt_metricForm G he hy).differentiableAt (by simp)
  set A := metricGram G e b y with hA
  have hdet : IsUnit A.det := (metricGram_det_ne_zero G he b hy).isUnit
  have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hT : (ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ) (metricForm G e y)).comp
      (christoffelBilin G e b y) = koszulCLM G e y := by
    refine trilinear_ext b fun i j m => ?_
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.compL_apply]
    have hd₁ := fderiv_metricCoeff G hd (b j) (b m) (b i)
    have hd₂ := fderiv_metricCoeff G hd (b i) (b m) (b j)
    have hd₃ := fderiv_metricCoeff G hd (b i) (b j) (b m)
    rw [metricForm_apply, christoffelBilin_basis, koszulCLM_apply,
      ← hd₁, ← hd₂, ← hd₃]
    have hlin : metricCoeff G e (∑ k, christoffel G e b i j k y • b k) (b m) y =
        ∑ k, christoffel G e b i j k y * A m k := by
      rw [← metricForm_apply]
      simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [metricForm_apply, metricCoeff_symm]
      rfl
    rw [hlin]
    simp only [christoffel]
    have hcollapse : ∑ k, (1 / 2 : ℝ) * (∑ l, A⁻¹ k l *
        (fderiv ℝ (metricCoeff G e (b l) (b j)) y (b i) +
          fderiv ℝ (metricCoeff G e (b l) (b i)) y (b j) -
          fderiv ℝ (metricCoeff G e (b i) (b j)) y (b l))) * A m k =
        (1 / 2 : ℝ) * (fderiv ℝ (metricCoeff G e (b m) (b j)) y (b i) +
          fderiv ℝ (metricCoeff G e (b m) (b i)) y (b j) -
          fderiv ℝ (metricCoeff G e (b i) (b j)) y (b m)) := by
      have hrow : ∀ l, ∑ k, A m k * A⁻¹ k l = if m = l then 1 else 0 := by
        intro l
        have := congrFun (congrFun hAinv m) l
        rw [Matrix.mul_apply] at this
        rw [this, Matrix.one_apply]
      calc ∑ k, (1 / 2 : ℝ) * (∑ l, A⁻¹ k l *
            (fderiv ℝ (metricCoeff G e (b l) (b j)) y (b i) +
              fderiv ℝ (metricCoeff G e (b l) (b i)) y (b j) -
              fderiv ℝ (metricCoeff G e (b i) (b j)) y (b l))) * A m k
          = (1 / 2 : ℝ) * ∑ l, (∑ k, A m k * A⁻¹ k l) *
            (fderiv ℝ (metricCoeff G e (b l) (b j)) y (b i) +
              fderiv ℝ (metricCoeff G e (b l) (b i)) y (b j) -
              fderiv ℝ (metricCoeff G e (b i) (b j)) y (b l)) := by
            rw [mul_sum]
            simp only [sum_mul, mul_sum]
            rw [sum_comm]
            refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
            ring
        _ = _ := by
            simp only [hrow, ite_mul, one_mul, zero_mul, sum_ite_eq, Finset.mem_univ, ite_true]
    have hs1 : metricCoeff G e (b j) (b m) = metricCoeff G e (b m) (b j) := by
      funext x
      exact metricCoeff_symm G e _ _ _
    have hs2 : metricCoeff G e (b i) (b m) = metricCoeff G e (b m) (b i) := by
      funext x
      exact metricCoeff_symm G e _ _ _
    rw [hs1, hs2, ← hcollapse]
  have := congrArg (fun T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ => T ξ η ζ) hT
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.compL_apply] at this
  rw [← this, metricForm_apply]

theorem metricForm_symm (G : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (e : OpenPartialHomeomorph M E) (y u w : E) :
    metricForm G e y u w = metricForm G e y w u := by
  rw [metricForm_apply, metricForm_apply, metricCoeff_symm]

theorem fderiv_metricForm_transition (G : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {e e' : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {y : E} (hy : y ∈ e.target)
    (hy' : e.symm y ∈ e'.source) (ξ u w : E) :
    fderiv ℝ (metricForm G e) y ξ u w =
      metricForm G e' ((e' ∘ e.symm) y) (fderiv ℝ (e' ∘ e.symm) y u)
          (fderiv ℝ (fderiv ℝ (e' ∘ e.symm)) y ξ w) +
        metricForm G e' ((e' ∘ e.symm) y) (fderiv ℝ (fderiv ℝ (e' ∘ e.symm)) y ξ u)
          (fderiv ℝ (e' ∘ e.symm) y w) +
        fderiv ℝ (metricForm G e') ((e' ∘ e.symm) y) (fderiv ℝ (e' ∘ e.symm) y ξ)
          (fderiv ℝ (e' ∘ e.symm) y u) (fderiv ℝ (e' ∘ e.symm) y w) := by
  set φ := e' ∘ e.symm with hφdef
  have hφ : ContDiffAt ℝ ∞ φ y := contDiffAt_transition he he' hy hy'
  have hφy : φ y ∈ e'.target := e'.map_source hy'
  have hdφ : DifferentiableAt ℝ φ y := hφ.differentiableAt (by simp)
  have hD2 : DifferentiableAt ℝ (fderiv ℝ φ) y :=
    (hφ.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hg' : DifferentiableAt ℝ (metricForm G e') (φ y) :=
    (contDiffAt_metricForm G he' hφy).differentiableAt (by simp)
  have hB : HasFDerivAt (fun x => metricForm G e' (φ x))
      ((fderiv ℝ (metricForm G e') (φ y)).comp (fderiv ℝ φ y)) y :=
    hg'.hasFDerivAt.comp y hdφ.hasFDerivAt
  have hp : ∀ v : E, HasFDerivAt (fun x => fderiv ℝ φ x v)
      ((ContinuousLinearMap.apply ℝ E v).comp (fderiv ℝ (fderiv ℝ φ) y)) y := fun v =>
    (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp y hD2.hasFDerivAt
  have h1 := hB.clm_apply (hp u)
  have h2 := h1.clm_apply (hp w)
  have hd : DifferentiableAt ℝ (metricForm G e) y :=
    (contDiffAt_metricForm G he hy).differentiableAt (by simp)
  rw [← fderiv_metricCoeff G hd]
  have heq : metricCoeff G e u w =ᶠ[𝓝 y]
      fun x => metricForm G e' (φ x) (fderiv ℝ φ x u) (fderiv ℝ φ x w) := by
    filter_upwards [(e.isOpen_inter_preimage_symm e'.open_source).mem_nhds ⟨hy, hy'⟩] with x hx
    rw [metricCoeff_eq_transition G he he' hx.1 hx.2, metricForm_apply]
  rw [heq.fderiv_eq, h2.fderiv]
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply]
  ring

theorem koszul_transition (G : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {e e' : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {y : E} (hy : y ∈ e.target)
    (hy' : e.symm y ∈ e'.source) (ξ η ζ : E) :
    koszulCLM G e y ξ η ζ =
      koszulCLM G e' ((e' ∘ e.symm) y) (fderiv ℝ (e' ∘ e.symm) y ξ)
          (fderiv ℝ (e' ∘ e.symm) y η) (fderiv ℝ (e' ∘ e.symm) y ζ) +
        metricCoeff G e' (fderiv ℝ (fderiv ℝ (e' ∘ e.symm)) y ξ η)
          (fderiv ℝ (e' ∘ e.symm) y ζ) ((e' ∘ e.symm) y) := by
  set φ := e' ∘ e.symm with hφdef
  have hφ : ContDiffAt ℝ ∞ φ y := contDiffAt_transition he he' hy hy'
  have hsym : ∀ a c : E, fderiv ℝ (fderiv ℝ φ) y a c = fderiv ℝ (fderiv ℝ φ) y c a :=
    fun a c => (hφ.isSymmSndFDerivAt (by simp)) a c
  have hT := fun (a : E) (b : E) (c : E) =>
    fderiv_metricForm_transition G he he' hy hy' a b c
  rw [koszulCLM_apply, koszulCLM_apply, hT ξ η ζ, hT η ξ ζ, hT ζ ξ η,
    ← metricForm_apply]
  set g' := metricForm G e' (φ y) with hg'
  set D := fderiv ℝ φ y with hD
  set D2 := fderiv ℝ (fderiv ℝ φ) y with hD2
  have s1 : g' (D η) (D2 ξ ζ) = g' (D2 ζ ξ) (D η) := by
    rw [hg', metricForm_symm, hsym]
  have s2 : g' (D ξ) (D2 η ζ) = g' (D ξ) (D2 ζ η) := by rw [hsym]
  have s3 : g' (D2 η ξ) (D ζ) = g' (D2 ξ η) (D ζ) := by rw [hsym]
  rw [s1, s2, s3]
  ring

omit [FiniteDimensional ℝ E] in
theorem metricCoeff_pos (G : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {y : E}
    (hy : y ∈ e.target) {v : E} (hv : v ≠ 0) : 0 < metricCoeff G e v v y :=
  G.pos _ _ fun h0 => hv (mfderiv_symm_injective he hy (h0.trans (map_zero _).symm))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem fderiv_transition_surjective {e e' : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {y : E} (hy : y ∈ e.target)
    (hy' : e.symm y ∈ e'.source) : Function.Surjective (fderiv ℝ (e' ∘ e.symm) y) := by
  set φ := e' ∘ e.symm with hφdef
  set ψ := e ∘ e'.symm with hψdef
  have hφy : φ y ∈ e'.target := e'.map_source hy'
  have hψφ : ψ (φ y) = y := by
    simp only [hψdef, hφdef, Function.comp_apply, e'.left_inv hy', e.right_inv hy]
  have hsy : e'.symm (φ y) ∈ e.source := by
    simp only [hφdef, Function.comp_apply, e'.left_inv hy']
    exact e.map_target hy
  have hψ : DifferentiableAt ℝ ψ (φ y) :=
    (contDiffAt_transition he' he hφy hsy).differentiableAt (by simp)
  have hφ : DifferentiableAt ℝ φ (ψ (φ y)) := by
    rw [hψφ]
    exact (contDiffAt_transition he he' hy hy').differentiableAt (by simp)
  have hid : φ ∘ ψ =ᶠ[𝓝 (φ y)] id := by
    filter_upwards [(e'.isOpen_inter_preimage_symm e.open_source).mem_nhds ⟨hφy, hsy⟩]
      with x hx
    simp only [hφdef, hψdef, Function.comp_apply, e.left_inv hx.2, e'.right_inv hx.1, id]
  have hcomp := fderiv_comp (φ y) hφ hψ
  rw [hid.fderiv_eq, fderiv_id, hψφ] at hcomp
  intro v
  refine ⟨fderiv ℝ ψ (φ y) v, ?_⟩
  have := congrArg (fun L : E →L[ℝ] E => L v) hcomp
  simpa using this.symm

theorem christoffelBilin_transition {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] (G : SmoothRiemannianMetric 𝓘(ℝ, E) M) {e e' : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (b : Module.Basis ι ℝ E)
    (b' : Module.Basis ι' ℝ E) {y : E} (hy : y ∈ e.target) (hy' : e.symm y ∈ e'.source)
    (ξ η : E) :
    fderiv ℝ (e' ∘ e.symm) y (christoffelBilin G e b y ξ η) =
      christoffelBilin G e' b' ((e' ∘ e.symm) y) (fderiv ℝ (e' ∘ e.symm) y ξ)
          (fderiv ℝ (e' ∘ e.symm) y η) +
        fderiv ℝ (fderiv ℝ (e' ∘ e.symm)) y ξ η := by
  set φ := e' ∘ e.symm with hφdef
  have hφy : φ y ∈ e'.target := e'.map_source hy'
  set V := fderiv ℝ φ y (christoffelBilin G e b y ξ η) -
    (christoffelBilin G e' b' (φ y) (fderiv ℝ φ y ξ) (fderiv ℝ φ y η) +
      fderiv ℝ (fderiv ℝ φ) y ξ η) with hV
  have horth : ∀ ζ : E, metricForm G e' (φ y) V (fderiv ℝ φ y ζ) = 0 := by
    intro ζ
    have hK := metricCoeff_christoffelBilin G he b hy ξ η ζ
    have hTrans := koszul_transition G he he' hy hy' ξ η ζ
    rw [metricCoeff_eq_transition G he he' hy hy', hTrans,
      ← metricCoeff_christoffelBilin G he' b' hφy] at hK
    rw [hV, map_sub, map_add, sub_apply, add_apply,
      metricForm_apply, metricForm_apply, metricForm_apply]
    rw [hφdef] at hK ⊢
    linarith
  obtain ⟨ζ, hζ⟩ := fderiv_transition_surjective he he' hy hy' V
  have h0 : metricCoeff G e' V V (φ y) = 0 := by
    rw [← metricForm_apply]
    have := horth ζ
    rwa [hζ] at this
  by_contra hne
  have hVne : V ≠ 0 := fun h => hne (sub_eq_zero.mp h)
  exact (metricCoeff_pos G he' hφy hVne).ne' h0

open DifferentialGeometry.Geometry.Geodesic.Equation DifferentialGeometry.Analysis.Multilinear.Coordinates
  DifferentialGeometry.Geometry.Operator _root_.InnerProductSpace in
private theorem bilin_trace_std {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] V) :
    (∑ i : Fin (Module.finrank ℝ ℂ), B (stdOrthonormalBasis ℝ ℂ i)
      (stdOrthonormalBasis ℝ ℂ i)) = B 1 1 + B Complex.I Complex.I := by
  calc
    _ = TensorProduct.lift B (canonicalCovariantTensor ℂ) := by
      rw [canonicalCovariantTensor_eq_sum ℂ (stdOrthonormalBasis ℝ ℂ)]
      simp
    _ = _ := by
      rw [canonicalCovariantTensor_eq_sum ℂ Complex.orthonormalBasisOneI]
      simp

open DifferentialGeometry.Geometry.Geodesic.Equation DifferentialGeometry.Analysis.Multilinear.Coordinates
  DifferentialGeometry.Geometry.Operator in
theorem chartChristoffelContraction_eq_christoffelBilin
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) M) (a : M) {y : E} (hy : y ∈ (chartAt E a).target)
    (v w : E) :
    chartChristoffelContraction (I := 𝓘(ℝ, E)) G a v w y =
      christoffelBilin G (chartAt E a) (chartModelBasis E) y v w := by
  rw [chartChristoffelContraction_def, christoffelBilin_apply]
  simp only [sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [chartChristoffel_eq_christoffel G a hy]
  simp only [chartCoord_def]
  congr 1
  ring

private theorem neg_add_trace_cancel {V : Type*} [AddCommGroup V]
    (a h₁ c h₂ : V) : -(a + h₁ + (c + h₂)) + (h₁ + h₂) = -(a + c) := by
  abel

omit [FiniteDimensional ℝ E] in
open _root_.InnerProductSpace in
private theorem laplacian_comp_trace {X : ℂ → E} {φ : E → E} {z : ℂ}
    (hX : ContDiffAt ℝ 2 X z) (hφ : ContDiffAt ℝ 2 φ (X z)) :
    Laplacian.laplacian (φ ∘ X) z =
      fderiv ℝ φ (X z) (Laplacian.laplacian X z) +
        (fderiv ℝ (fderiv ℝ φ) (X z) (fderiv ℝ X z 1) (fderiv ℝ X z 1) +
          fderiv ℝ (fderiv ℝ φ) (X z) (fderiv ℝ X z Complex.I)
            (fderiv ℝ X z Complex.I)) := by
  have hchain := hX.laplacian_comp hφ
  let D : ℂ →L[ℝ] E := fderiv ℝ X z
  let H : E →L[ℝ] E →L[ℝ] E := fderiv ℝ (fderiv ℝ φ) (X z)
  let B : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] E := LinearMap.mk₂ ℝ (fun v w => H (D v) (D w))
    (by intros; simp only [map_add, add_apply])
    (by intros; simp only [map_smul, smul_apply])
    (by intros; simp only [map_add]) (by intros; simp only [map_smul])
  have hsum := bilin_trace_std B
  simp only [B, LinearMap.mk₂_apply] at hsum
  rw [hsum] at hchain
  exact hchain

omit [FiniteDimensional ℝ E] in
open _root_.InnerProductSpace in
private theorem laplacian_eq_neg_of_transition {X Y : ℂ → E} {φ : E → E} {z : ℂ}
    (A B : E →L[ℝ] E →L[ℝ] E)
    (hX : ContDiffAt ℝ 2 X z) (hφ : ContDiffAt ℝ 2 φ (X z))
    (hloc : Y =ᶠ[𝓝 z] φ ∘ X)
    (hΔ : Laplacian.laplacian X z =
      -(A (fderiv ℝ X z 1) (fderiv ℝ X z 1) +
        A (fderiv ℝ X z Complex.I) (fderiv ℝ X z Complex.I)))
    (hT : ∀ v w : E, fderiv ℝ φ (X z) (A v w) =
      B (fderiv ℝ φ (X z) v) (fderiv ℝ φ (X z) w) +
        fderiv ℝ (fderiv ℝ φ) (X z) v w) :
    Laplacian.laplacian Y z =
      -(B (fderiv ℝ Y z 1) (fderiv ℝ Y z 1) +
        B (fderiv ℝ Y z Complex.I) (fderiv ℝ Y z Complex.I)) := by
  have hDX : ∀ v : ℂ, fderiv ℝ Y z v = fderiv ℝ φ (X z) (fderiv ℝ X z v) := by
    intro v
    rw [hloc.fderiv_eq, fderiv_comp z (hφ.differentiableAt (by norm_num))
      (hX.differentiableAt (by norm_num))]
    rfl
  rw [(laplacian_congr_nhds hloc).eq_of_nhds, laplacian_comp_trace hX hφ,
    hΔ, hDX, hDX, map_neg, map_add, hT, hT]
  exact neg_add_trace_cancel _ _ _ _

end DifferentialGeometry.Geometry.HarmonicMap

namespace DifferentialGeometry.Geometry.HarmonicMap


variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

open DifferentialGeometry.Geometry.Geodesic.Equation DifferentialGeometry.Analysis.Multilinear.Coordinates
  DifferentialGeometry.Geometry.Operator _root_.InnerProductSpace in
theorem laplacian_chart_eq_christoffelBilin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) M) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (b : Module.Basis ι ℝ E) {U : ℂ → M}
    {z : ℂ} (hU : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U z) (hsrc : U z ∈ e.source)
    (hτ : diskMapTension G U z = 0) :
    Laplacian.laplacian (e ∘ U) z =
      -(christoffelBilin G e b (e (U z)) (fderiv ℝ (e ∘ U) z 1) (fderiv ℝ (e ∘ U) z 1) +
        christoffelBilin G e b (e (U z)) (fderiv ℝ (e ∘ U) z Complex.I)
          (fderiv ℝ (e ∘ U) z Complex.I)) := by
  have he₀ : chartAt E (U z) ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (U z)
  have hsrc₀ : U z ∈ (chartAt E (U z)).source := mem_chart_source E (U z)
  have hU2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 2 U z := hU.of_le DifferentialGeometry.Topology.Morse.Strip.Foundations.two_le_infty
  have hch := chart_planarTension G hU2 hsrc₀
  have hτ' : planarTension G U z = 0 := hτ
  rw [hτ', map_zero] at hch
  dsimp only at hch
  obtain ⟨X₀, hX₀def⟩ : ∃ X₀ : ℂ → E, X₀ = extChartAt 𝓘(ℝ, E) (U z) ∘ U := ⟨_, rfl⟩
  rw [← hX₀def] at hch
  have hX₀e : X₀ = chartAt E (U z) ∘ U := by
    rw [hX₀def]
    rfl
  have hX₀ : ContDiffAt ℝ 2 X₀ z := by
    rw [hX₀def]
    exact ((contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := 2) hsrc₀).comp z hU2).contDiffAt
  have hy₀ : X₀ z ∈ (chartAt E (U z)).target := by
    rw [hX₀e]
    exact (chartAt E (U z)).map_source hsrc₀
  have hy₀' : (chartAt E (U z)).symm (X₀ z) ∈ e.source := by
    rw [hX₀e, Function.comp_apply, (chartAt E (U z)).left_inv hsrc₀]
    exact hsrc
  have hΔ₀ : Laplacian.laplacian X₀ z = -(christoffelBilin G (chartAt E (U z))
      (chartModelBasis E) (X₀ z) (fderiv ℝ X₀ z 1) (fderiv ℝ X₀ z 1) +
      christoffelBilin G (chartAt E (U z)) (chartModelBasis E) (X₀ z)
        (fderiv ℝ X₀ z Complex.I) (fderiv ℝ X₀ z Complex.I)) := by
    have h1 := chartChristoffelContraction_eq_christoffelBilin G (U z) hy₀
    rw [h1, h1] at hch
    rw [eq_neg_iff_add_eq_zero, ← add_assoc]
    exact hch.symm
  obtain ⟨φ, hφdef⟩ : ∃ φ : E → E, φ = e ∘ (chartAt E (U z)).symm := ⟨_, rfl⟩
  have hφ : ContDiffAt ℝ ∞ φ (X₀ z) := by
    rw [hφdef]
    exact contDiffAt_transition he₀ he hy₀ hy₀'
  have hφ2 : ContDiffAt ℝ 2 φ (X₀ z) := hφ.of_le DifferentialGeometry.Topology.Morse.Strip.Foundations.two_le_infty
  have hloc : e ∘ U =ᶠ[𝓝 z] φ ∘ X₀ := by
    have hcont : ContinuousAt U z := hU.continuousAt
    filter_upwards [hcont.preimage_mem_nhds ((chartAt E (U z)).open_source.mem_nhds hsrc₀)]
      with w hw
    simp only [hφdef, hX₀e, Function.comp_apply, (chartAt E (U z)).left_inv hw]
  have hφy₀ : φ (X₀ z) = e (U z) := by
    rw [hφdef, hX₀e]
    simp only [Function.comp_apply, (chartAt E (U z)).left_inv hsrc₀]
  rw [← hφy₀]
  apply laplacian_eq_neg_of_transition
    (christoffelBilin G (chartAt E (U z)) (chartModelBasis E) (X₀ z))
    (christoffelBilin G e b (φ (X₀ z))) hX₀ hφ2 hloc hΔ₀
  intro v w
  rw [hφdef]
  exact christoffelBilin_transition G he₀ he (chartModelBasis E) b hy₀ hy₀' v w


end DifferentialGeometry.Geometry.HarmonicMap

end

end

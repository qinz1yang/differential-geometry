import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
import DifferentialGeometry.Geometry.Coordinates.Frame.Chart
import DifferentialGeometry.Geometry.Geodesic.Equation.Basic
import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.MetricFamilySmoothOn
import DifferentialGeometry.Geometry.Operator.DirectionalDerivative

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Connection

open Bundle Filter Set
open scoped Manifold ContDiff Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private theorem continuousWithinAt_real_sum
    {X F ι : Type*} [TopologicalSpace X] [AddCommMonoid F]
    [TopologicalSpace F] [ContinuousAdd F]
    {x : X} {T : Set X} (s : Finset ι) (f : ι → X → F)
    (hf : ∀ i ∈ s, ContinuousWithinAt (f i) T x) :
    ContinuousWithinAt (fun y ↦ ∑ i ∈ s, f i y) T x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousWithinAt_const : ContinuousWithinAt (fun _ : X ↦ (0 : F)) T x)
  | @insert a s ha ih =>
      have hadd := (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      have hfun : f a + (fun y ↦ ∑ i ∈ s, f i y) =
          (fun y ↦ f a y + ∑ i ∈ s, f i y) := by rfl
      rw [hfun] at hadd
      simpa only [Finset.sum_insert ha] using hadd

omit [NeZero (Module.finrank Real E)] [T2Space M] [SigmaCompactSpace M] in
theorem continuousOn_covDerivAlong_of_contMDiff
    {D : RealTimeInterval} {g : Real → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn (I := I) (M := M) D g)
    {τ : Real → Real} {α : Real → M}
    {Y : ∀ t, TangentSpace I (α t)} {K Ω : Set Real}
    (hτ : ContinuousOn τ K)
    (hτreg : ∀ t ∈ K, τ t ∈ D.regular)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hα : ContMDiffOn (modelWithCornersSelf Real Real) I 2 α Ω)
    (hY : ContMDiffOn (modelWithCornersSelf Real Real) I.tangent 2
      (fun t : Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (α t) (Y t) : TangentBundle I M)) Ω) :
    ContinuousOn
      (fun t : Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (α t)
          (covDerivAlong (I := I) (g (τ t)) α Y t) :
            TangentBundle I M)) K := by
  classical
  intro t ht
  have htΩ : t ∈ Ω := hKΩ ht
  have halphaAt : ContMDiffAt (modelWithCornersSelf Real Real) I 2 α t :=
    (hα t htΩ).contMDiffAt (hΩ.mem_nhds htΩ)
  have hYAt : ContMDiffAt (modelWithCornersSelf Real Real) I.tangent 2
      (fun s : Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (α s) (Y s) : TangentBundle I M)) t :=
    (hY t htΩ).contMDiffAt (hΩ.mem_nhds htΩ)
  let e := trivializationAt E (TangentSpace I : M → Type _) (α t)
  let u : Real → E := chartCurve (I := I) (α t) α
  let rep : Real → E := chartRepAtBase (I := I) (α t) α Y
  have htreg : τ t ∈ D.regular := hτreg t ht
  have hu2 : ContDiffAt Real 2 u t := by
    have h := (contMDiffAt_extChartAt (I := I) (x := α t) (n := 2)).comp t halphaAt
    exact contMDiffAt_iff_contDiffAt.mp h
  have hrep2 : ContDiffAt Real 2 rep t := by
    have hcoord := (Bundle.contMDiffAt_totalSpace.mp hYAt).2
    have hcoord' : ContDiffAt Real 2
        (fun s : Real ↦ (e (TotalSpace.mk' E (α s) (Y s))).2) t :=
      contMDiffAt_iff_contDiffAt.mp hcoord
    have hbase : ∀ᶠ s in 𝓝 t, α s ∈ e.baseSet :=
      halphaAt.continuousAt.preimage_mem_nhds
        (e.open_baseSet.mem_nhds
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (α t)))
    refine hcoord'.congr_of_eventuallyEq ?_
    filter_upwards [hbase] with s hs
    dsimp only [rep]
    rw [chartRepAtBase_apply]
    rw [(trivializationAt E (TangentSpace I) (α t)).continuousLinearMapAt_apply
      (R := Real)]
    rw [(trivializationAt E (TangentSpace I) (α t)).coe_linearMapAt_of_mem hs]
  have hdu : ContinuousAt (deriv u) t := by
    have hfd : ContDiffAt Real 1 (fderiv Real u) t :=
      hu2.fderiv_right (m := 1) (by norm_num)
    have happ := (hfd.clm_apply (contDiffAt_const (c := (1 : Real)))).continuousAt
    have heq : (fun s ↦ fderiv Real u s (1 : Real)) = deriv u := by
      funext s
      exact fderiv_apply_one_eq_deriv
    rw [heq] at happ
    exact happ
  have hdrep : ContinuousAt (deriv rep) t := by
    have hfd : ContDiffAt Real 1 (fderiv Real rep) t :=
      hrep2.fderiv_right (m := 1) (by norm_num)
    have happ := (hfd.clm_apply (contDiffAt_const (c := (1 : Real)))).continuousAt
    have heq : (fun s ↦ fderiv Real rep s (1 : Real)) = deriv rep := by
      funext s
      exact fderiv_apply_one_eq_deriv
    rw [heq] at happ
    exact happ
  have hu : ContinuousAt u t := hu2.continuousAt
  have hrep : ContinuousAt rep t := hrep2.continuousAt
  have hτt : ContinuousWithinAt τ K t := hτ t ht
  have hΓ (i j k : Fin (Module.finrank Real E)) :
      ContinuousWithinAt
        (fun s ↦ chartChristoffel (I := I) (g (τ s))
          (α t) i j k (u s)) K t := by
    have hu_mem : u t ∈ interior (extChartAt I (α t)).target := by
      exact DifferentialGeometry.Integral.DivergenceTheorem.extChartAt_target_subset_interior_of_boundaryless (I := I) (α t)
        ((extChartAt I (α t)).map_source
          (mem_extChartAt_source (I := I) (α t)))
    have hopen : IsOpen
        (D.regular ×ˢ interior (extChartAt I (α t)).target) :=
      D.regular_isOpen.prod isOpen_interior
    have hraw := MetricFamilySmoothOn.chartChristoffelOnE_continuousOn
      (I := I) (g_fam := g) hg
      (J := D.regular) (fun _ hs ↦ hs) D.regular_isOpen.uniqueDiffOn
      (α t) i j k
    have hrawAt : ContinuousAt
        (fun p : Real × E ↦ chartChristoffel (I := I)
          (g p.1) (α t) i j k p.2) (τ t, u t) :=
      hraw.continuousAt (hopen.mem_nhds ⟨htreg, hu_mem⟩)
    have hbase : ContinuousWithinAt (fun s : Real ↦ (τ s, u s)) K t :=
      hτt.prodMk hu.continuousWithinAt
    have hcomp : ContinuousWithinAt
        ((fun p : Real × E ↦ chartChristoffel (I := I)
          (g p.1) (α t) i j k p.2) ∘
            fun s : Real ↦ (τ s, u s)) K t :=
      hrawAt.comp_continuousWithinAt (f := fun s : Real => (τ s, u s)) hbase
    change ContinuousWithinAt
      (fun s : Real => chartChristoffel (I := I) (g (τ s))
        (α t) i j k (u s)) K t at hcomp
    exact hcomp
  have hchrist : ContinuousWithinAt
      (fun s ↦ chartChristoffelContraction (I := I)
        (g (τ s)) (α t) (deriv u s) (rep s) (u s)) K t := by
    unfold chartChristoffelContraction
    refine continuousWithinAt_real_sum Finset.univ _ (fun k _ ↦ ?_)
    refine (continuousWithinAt_real_sum Finset.univ _ (fun i _ ↦
      continuousWithinAt_real_sum Finset.univ _ (fun j _ ↦ ?_))).smul
      continuousWithinAt_const
    exact (((hΓ i j k).mul
      (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap.continuous.continuousAt.comp_continuousWithinAt
        hdu.continuousWithinAt)).mul
      (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord j).toContinuousLinearMap.continuous.continuousAt.comp_continuousWithinAt
        hrep.continuousWithinAt))
  have hchart : ContinuousWithinAt
      (fun s ↦ chartCovDerivAlong (I := I) (g (τ s))
        (α t) α rep s) K t := by
    have hfun : (deriv rep + fun s ↦
        chartChristoffelContraction (I := I)
          (g (τ s)) (α t) (deriv u s) (rep s) (u s)) =
        (fun s ↦ chartCovDerivAlong (I := I) (g (τ s))
          (α t) α rep s) := by
      funext s
      rw [chartCovDerivAlong_def]
      rfl
    have hadd := hdrep.continuousWithinAt.add hchrist
    rw [hfun] at hadd
    exact hadd
  rw [FiberBundle.continuousWithinAt_totalSpace]
  refine ⟨halphaAt.continuousAt.continuousWithinAt, ?_⟩
  have hsrc : ∀ᶠ s in 𝓝 t, α s ∈ (chartAt H (α t)).source :=
    halphaAt.continuousAt.preimage_mem_nhds
      ((chartAt H (α t)).open_source.mem_nhds (mem_chart_source H (α t)))
  have heq :
      (fun s ↦
        (e (TotalSpace.mk' E (α s)
          (covDerivAlong (I := I) (g (τ s)) α Y s))).2)
        =ᶠ[𝓝 t]
      (fun s ↦ chartCovDerivAlong (I := I) (g (τ s))
        (α t) α rep s) := by
    filter_upwards [hsrc, hΩ.mem_nhds htΩ] with s hs hsΩ
    have halphaS : ContMDiffAt (modelWithCornersSelf Real Real) I 2 α s :=
      (hα s hsΩ).contMDiffAt (hΩ.mem_nhds hsΩ)
    have hYS : ContMDiffAt (modelWithCornersSelf Real Real) I.tangent 2
        (fun r : Real ↦
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (α r) (Y r) : TangentBundle I M)) s :=
      (hY s hsΩ).contMDiffAt (hΩ.mem_nhds hsΩ)
    have hYdiff := differentiableAt_chartRepAt_of_contMDiffAt_two (I := I) hYS
    have hinv := covDeriv_chartAt (I := I)
      (g (τ s)) α Y s (α t)
      (halphaS.mdifferentiableAt (by norm_num)) hs hYdiff
    have hbase : α s ∈ e.baseSet := by
      simpa only [e, DifferentialGeometry.Tensor.Coordinates.trivializationAt_baseSet_eq_chartAt_source] using hs
    have hcoord :
        (e (TotalSpace.mk' E (α s)
          (covDerivAlong (I := I) (g (τ s)) α Y s))).2 =
          e.continuousLinearMapAt Real (α s)
            (covDerivAlong (I := I) (g (τ s)) α Y s) := by
      symm
      rw [e.continuousLinearMapAt_apply (R := Real)]
      rw [e.coe_linearMapAt_of_mem hbase]
    rw [hcoord]
    rw [← hinv]
    exact (e.continuousLinearMapAt_symmL (R := Real) hbase _)
  exact hchart.congr_of_eventuallyEq_of_mem (heq.filter_mono nhdsWithin_le_nhds) ht

end DifferentialGeometry.Geometry.Connection

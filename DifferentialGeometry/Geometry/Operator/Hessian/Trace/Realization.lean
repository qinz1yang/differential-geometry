module

public import DifferentialGeometry.Geometry.TensorField.OutputLowering
public import DifferentialGeometry.Geometry.Operator.Hessian.Realization

@[expose] public section

open DifferentialGeometry.Geometry.Connection.RicciIdentity.OneForm
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Operator

open _root_.Bundle DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Coordinates
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem hess_sub_conn
    [T2Space M]
    (cov cov' : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (hcov' : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov'
      (∞ : WithTop ℕ∞))
    (u : M -> Real) (hu : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) u)
    (x : M) :
    hessianSec (I := I) cov hcov u hu x -
        hessianSec (I := I) cov' hcov' u hu x =
      -bilinearCovectorComp (I := I)
        (CovariantDerivative.difference cov cov' x) (duSec (I := I) u hu x) := by
  classical
  let basis : Module.Basis (Fin (Module.finrank Real (TangentSpace I x))) Real
      (TangentSpace I x) :=
    Module.finBasis Real (TangentSpace I x)
  apply Coordinates.ext0S_basis (I := I) basis
  intro slots
  let X : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x (basis (slots 0))).choose
  let Y : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x (basis (slots 1))).choose
  have hX : X x = basis (slots 0) :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x (basis (slots 0))).choose_spec
  have hY : Y x = basis (slots 1) :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x (basis (slots 1))).choose_spec
  have hslots :
      (fun a : Fin 2 => basis (slots a)) = vec2 (I := I) (X x) (Y x) := by
    funext a
    fin_cases a <;> simp [vec2, hX, hY]
  have hdiff :=
    Connection.TensorNabla.Iterated.nabla0SFun_sub_cov (I := I) cov cov' X (fun _ : Fin 1 => Y)
      (duSec (I := I) u hu) x
  simp only [Coordinates.component0S_apply]
  rw [hslots]
  change
    hessianSec (I := I) cov hcov u hu x (vec2 (I := I) (X x) (Y x)) -
        hessianSec (I := I) cov' hcov' u hu x (vec2 (I := I) (X x) (Y x)) =
      -Tensor0SSpace.eval
        (bilinearCovectorComp (I := I)
          (CovariantDerivative.difference cov cov' x) (duSec (I := I) u hu x))
        (vec2 (I := I) (X x) (Y x))
  rw [(hessianSec_nabla (I := I) cov hcov u hu) x X (Y x),
    (hessianSec_nabla (I := I) cov' hcov' u hu) x X (Y x)]
  rw [bilinearCovectorComp_apply]
  have hupdate :
      Function.update (fun _ : Fin 1 => Y x) 0
          (((CovariantDerivative.difference cov cov' x) (Y x)) (X x)) =
        fun _ : Fin 1 =>
          ((CovariantDerivative.difference cov cov' x) (Y x)) (X x) := by
    funext a
    fin_cases a
    simp
  convert hdiff using 1
  · exact (Tensor0SSpace.sub_apply (I := I) 1 x _ _
      (fun _ : Fin 1 => Y x)).symm
  · simp [vec2, hupdate, Tensor0SSpace.eval_eq]

theorem hessianSec_realizesAt
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (u : M -> Real) (hu : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) u)
    (x : M) :
    HessianRealizesNablaDuAt (I := I) cov (duSec (I := I) u hu)
      (fun y : M => hessianSec (I := I) cov hcov u hu y) x :=
  hess_of_nabla (I := I) cov (duSec (I := I) u hu)
    (fun y : M => hessianSec (I := I) cov hcov u hu y) x
    ((hessianSec_nabla (I := I) cov hcov u hu) x)

noncomputable def nablaHessSec
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (u : M -> Real) (hu : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) u) :
    Tensor0SSection (I := I) (M := M) 3 :=
  Connection.TensorNabla.Iterated.totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    2 cov (hessianSec (I := I) cov hcov u hu)
    (Connection.TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
      2 cov hcov (hessianSec (I := I) cov hcov u hu))

@[simp]
theorem nablaHess_apply
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (u : M -> Real) (hu : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) u)
    (x : M) :
    nablaHessSec (I := I) cov hcov u hu x =
      Connection.TensorNabla.Iterated.totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov (hessianSec (I := I) cov hcov u hu) x := by
  rfl

theorem nablaHess_realizes
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (u : M -> Real) (hu : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) u)
    (x : M) :
    Nabla2OneFormRealizesAt (I := I) cov (duSec (I := I) u hu)
      (hessianSec (I := I) cov hcov u hu) x
      (nablaHessSec (I := I) cov hcov u hu x) := by
  have h1 :
      Connection.TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        1 cov (duSec (I := I) u hu)
        (hessianSec (I := I) cov hcov u hu) := by
    simpa [hessianSec] using
      (Connection.TensorNabla.Iterated.totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        1 cov (duSec (I := I) u hu)
        (Connection.TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
          1 cov hcov (duSec (I := I) u hu)))
  have h2 :
      Connection.TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov (hessianSec (I := I) cov hcov u hu)
        (nablaHessSec (I := I) cov hcov u hu) := by
    simpa [nablaHessSec] using
      (Connection.TensorNabla.Iterated.totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov (hessianSec (I := I) cov hcov u hu)
        (Connection.TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
          2 cov hcov (hessianSec (I := I) cov hcov u hu)))
  exact nabla2OneFormRealizesAt_of_totalNabla (I := I) cov
    (duSec (I := I) u hu) (hessianSec (I := I) cov hcov u hu)
    (nablaHessSec (I := I) cov hcov u hu) h1 h2 x

theorem nablaHessSec_congr
    [T2Space M]
    (D C : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hD : CovariantDerivative.ContMDiffCovariantDerivativeLocally D ∞)
    (hC : CovariantDerivative.ContMDiffCovariantDerivativeLocally C ∞)
    (hDC : ∀ (σ : (y : M) → TangentSpace I y) (y : M),
      MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% σ) y → D σ y = C σ y)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (x : M) :
    nablaHessSec (I := I) D hD u hu x = nablaHessSec (I := I) C hC u hu x := by
  have hHess : hessianSec (I := I) D hD u hu = hessianSec (I := I) C hC u hu := by
    apply ContMDiffSection.ext
    intro y
    exact hessianSec_congr D C hD hC (fun σ hσ => hDC σ y hσ) u hu
  have hΓ : DifferentialGeometry.Geometry.Connection.TensorNabla.connectionEndomorphismInChartL
      (I := I) D x (extChartAt I x x) =
      DifferentialGeometry.Geometry.Connection.TensorNabla.connectionEndomorphismInChartL
        (I := I) C x (extChartAt I x x) := by
    ext X v
    rw [DifferentialGeometry.Geometry.Connection.TensorNabla.connectionEndomorphismInChartL_apply_of_mem
      D x (mem_extChartAt_target x),
      DifferentialGeometry.Geometry.Connection.TensorNabla.connectionEndomorphismInChartL_apply_of_mem
        C x (mem_extChartAt_target x)]
    rw [extChartAt_to_inv (I := I) x]
    rw [hDC _ x (DifferentialGeometry.Geometry.Connection.TensorNabla.mdifferentiableAt_tangentConstInChart_of_mem
      v (mem_baseSet_trivializationAt E (TangentSpace I) x))]
  change Connection.TensorNabla.Iterated.totalNabla0SFun 2 D (hessianSec (I := I) D hD u hu) x =
    Connection.TensorNabla.Iterated.totalNabla0SFun 2 C (hessianSec (I := I) C hC u hu) x
  rw [hHess]
  unfold Connection.TensorNabla.Iterated.totalNabla0SFun
  rw [hΓ]

theorem freezeFirst_elim0 {x : M}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :
    freezeFirstTwo0S (I := I) T Fin.elim0 = T := by
  classical
  let basis : Module.Basis (Fin (Module.finrank Real (TangentSpace I x))) Real
      (TangentSpace I x) :=
    Module.finBasis Real (TangentSpace I x)
  apply Coordinates.ext0S_basis (I := I) basis
  intro slots
  have hslots :
      (fun a : Fin 2 => basis (slots a)) =
        vec2 (I := I) (basis (slots 0)) (basis (slots 1)) := by
    funext a
    fin_cases a <;> rfl
  simp only [Coordinates.component0S_apply]
  rw [hslots, freezeFirstTwo0S_apply]
  congr 1
  funext a
  fin_cases a <;> rfl

theorem traceFirstTwo_elim0
    (g : SmoothRiemannianMetric I M) {x : M}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :
    metricTraceFirstTwo0SAt (I := I) g T Fin.elim0 =
      metricTracePair0SAt (I := I) g T := by
  rw [metricTraceFirstTwo0SAt, freezeFirst_elim0]

def scalarLapTraceAt
    (g : SmoothRiemannianMetric I M)
    {x : M}
    (hessF :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :
    Real :=
  metricTracePair0SAt (I := I) g hessF

@[simp]
theorem scalarLapTraceAt_eq_pair
    (g : SmoothRiemannianMetric I M)
    {x : M}
    (hessF :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :
    scalarLapTraceAt (I := I) g hessF =
      metricTracePair0SAt (I := I) g hessF := by
  rfl

theorem scalarLapTraceAt_eq_firstTwo
    (g : SmoothRiemannianMetric I M)
    {x : M}
    (hessF :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :
    scalarLapTraceAt (I := I) g hessF =
      metricTraceFirstTwo0SAt (I := I) g hessF Fin.elim0 := by
  rw [scalarLapTraceAt, traceFirstTwo_elim0]

def ScalarLaplacianRealizesTraceAt
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    {x : M}
    (f : M -> Real)
    (hessF :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :
    Prop :=
  laplacian (I := I) cov g f x =
    metricTraceFirstTwo0SAt (I := I) g hessF Fin.elim0

def ScalarLaplacianRealizesTraceAtInBasis
    {Idx : Type*} [Fintype Idx]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (f : M -> Real)
    (hessF :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :
    Prop :=
  laplacian (I := I) cov g f x =
    metricTrace0S2InBasis (I := I) basis gInv hessF Fin.elim0

theorem scalar_laplacian_trace_of_hessian
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    {x : M}
    (f : M -> Real)
    (hessF :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (htrace :
      laplacian (I := I) cov g f x =
        metricTraceFirstTwo0SAt (I := I) g hessF Fin.elim0) :
    ScalarLaplacianRealizesTraceAt (I := I) cov g f hessF :=
  htrace

theorem scalar_laplacian_trace_of_pair
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    {x : M}
    (f : M -> Real)
    (hessF :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (htrace :
      laplacian (I := I) cov g f x =
        scalarLapTraceAt (I := I) g hessF) :
    ScalarLaplacianRealizesTraceAt (I := I) cov g f hessF := by
  unfold ScalarLaplacianRealizesTraceAt
  rw [htrace, scalarLapTraceAt_eq_firstTwo]

theorem ScalarLaplacianRealizesTraceAt.eq_trace
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    {x : M}
    (f : M -> Real)
    (hessF :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (h : ScalarLaplacianRealizesTraceAt (I := I) cov g f hessF) :
    laplacian (I := I) cov g f x =
      scalarLapTraceAt (I := I) g hessF := by
  unfold ScalarLaplacianRealizesTraceAt at h
  rw [h, traceFirstTwo_elim0]
  rfl

theorem lapTrace_of_slots
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    {x : M} {s : ℕ}
    (f : M -> Real)
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (tail : Fin s -> TangentSpace I x)
    (hessF :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (hlap : ScalarLaplacianRealizesTraceAt (I := I) cov g f hessF)
    (hslots :
      ∀ X Y : TangentSpace I x,
        T (metricTraceInput (I := I) X Y tail) =
          hessF (vec2 (I := I) X Y)) :
    metricTraceFirstTwo0SAt (I := I) g T tail =
      laplacian (I := I) cov g f x := by
  classical
  have hfreeze : freezeFirstTwo0S (I := I) T tail = hessF := by
    let basis : Module.Basis (Fin (Module.finrank Real (TangentSpace I x))) Real
        (TangentSpace I x) :=
      Module.finBasis Real (TangentSpace I x)
    apply Coordinates.ext0S_basis (I := I) basis
    intro slots
    simp only [Coordinates.component0S_apply]
    have hslot_vec :
        (fun a : Fin 2 => basis (slots a)) =
          vec2 (I := I) (basis (slots 0)) (basis (slots 1)) := by
      funext a
      fin_cases a <;> rfl
    rw [hslot_vec, freezeFirstTwo0S_apply]
    exact hslots (basis (slots 0)) (basis (slots 1))
  have htrace :
      metricTraceFirstTwo0SAt (I := I) g T tail =
        scalarLapTraceAt (I := I) g hessF := by
    rw [metricTraceFirstTwo0SAt, hfreeze, scalarLapTraceAt]
  exact htrace.trans
    ((ScalarLaplacianRealizesTraceAt.eq_trace (I := I) cov g f hessF hlap).symm)

theorem ScalarLaplacianRealizesTraceAt.toInBasis
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (f : M -> Real)
    (hessF :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (h : ScalarLaplacianRealizesTraceAt (I := I) cov g f hessF) :
    ScalarLaplacianRealizesTraceAtInBasis (I := I) cov g basis gInv f hessF := by
  unfold ScalarLaplacianRealizesTraceAtInBasis
  rw [h, metricTrace0S2InBasis_eq_metricTrace (I := I) g basis gInv hinv hessF Fin.elim0]

def SmoothBasisFieldsAt
    {Idx : Type*}
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (X : Idx -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)) : Prop :=
  ∀ i : Idx, X i x = basis i

private theorem hessian_component_eq_inner_cov_gradient
    {Idx : Type*}
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (f : M -> Real)
    (duSec : Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (∞ : WithTop ℕ∞) 1)
    (hessF : (y : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 y)
    (X : Idx -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (hfields : SmoothBasisFieldsAt (I := I) basis X)
    (hdu : DuFieldRealizes (I := I) f duSec)
    (hHess : HessianRealizesNablaDuAt (I := I) cov duSec hessF x)
    (hgrad : MDiffAt (T% fun y : M => gradientFun (I := I) g f y) x)
    (i j : Idx) :
    hessF x (vec2 (I := I) (basis i) (basis j)) =
      g.inner x ((cov (fun y : M => gradientFun (I := I) g f y) x) (basis i))
        (basis j) := by
  classical
  let G : (y : M) -> TangentSpace I y := fun y => gradientFun (I := I) g f y
  have hXj : MDiffAt (T% fun y : M => X j y) x :=
    (X j).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hfun :
      (fun y : M => duSec y (fun _ : Fin 1 => X j y)) =
        fun y : M => g.inner y (G y) (X j y) := by
    funext y
    rw [hdu y]
    exact differential1FormFun_apply_eq_inner_gradientFun (I := I) g f y (X j y)
  have hmetric := DifferentialGeometry.Geometry.Connection.IsMetricCompatible.mvfderiv_inner
    (I := I) hmc (X i x) hgrad hXj
  have hmetric_ext :
      mvfderiv (I := I) (fun y : M => g.inner y (G y) (X j y)) x (X i x) =
        g.inner x (cov G x (X i x)) (X j x) +
          g.inner x (G x) (cov (fun y : M => X j y) x (X i x)) := by
    exact hmetric
  have hnabla_eval :
      nablaDuAt (I := I) cov (X i) duSec x (fun _ : Fin 1 => X j x) =
        mvfderiv (I := I) (fun y : M => duSec y (fun _ : Fin 1 => X j y)) x
            (X i x) -
          duSec x (fun _ : Fin 1 => (cov (fun y : M => X j y) x) (X i x)) := by
    simpa [nablaDuAt] using
      NablaComponents.OneForm.nabla0SFun_one_eval_smooth_slots (I := I) cov (X i) (X j) duSec x
  have hcorr :
      duSec x (fun _ : Fin 1 => (cov (fun y : M => X j y) x) (X i x)) =
        g.inner x (G x) (cov (fun y : M => X j y) x (X i x)) := by
    rw [hdu x]
    exact differential1FormFun_apply_eq_inner_gradientFun
      (I := I) g f x ((cov (fun y : M => X j y) x) (X i x))
  calc
    hessF x (vec2 (I := I) (basis i) (basis j))
        = hessF x (vec2 (I := I) (X i x) (X j x)) := by
            rw [hfields i, hfields j]
    _ = nablaDuAt (I := I) cov (X i) duSec x (fun _ : Fin 1 => X j x) := by
            exact hHess (X i) (X j x)
    _ = mvfderiv (I := I) (fun y : M => duSec y (fun _ : Fin 1 => X j y)) x
            (X i x) -
          duSec x (fun _ : Fin 1 => (cov (fun y : M => X j y) x) (X i x)) := by
            exact hnabla_eval
    _ = mvfderiv (I := I) (fun y : M => g.inner y (G y) (X j y)) x
            (X i x) -
          g.inner x (G x) (cov (fun y : M => X j y) x (X i x)) := by
            rw [hfun, hcorr]
    _ = g.inner x (cov G x (X i x)) (X j x) := by
            rw [hmetric_ext]
            ring
    _ = g.inner x ((cov (fun y : M => gradientFun (I := I) g f y) x) (basis i))
          (basis j) := by
            rw [hfields i, hfields j]

theorem scalarLaplacianRealizesTraceAt_of_nablaDu
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (f : M -> Real)
    (duSec : Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (∞ : WithTop ℕ∞) 1)
    (hessF : (y : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 y)
    (X : Idx -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (hfields : SmoothBasisFieldsAt (I := I) basis X)
    (hdu : DuFieldRealizes (I := I) f duSec)
    (hHess : HessianRealizesNablaDuAt (I := I) cov duSec hessF x)
    (hgrad : MDiffAt (T% fun y : M => gradientFun (I := I) g f y) x) :
    ScalarLaplacianRealizesTraceAt (I := I) cov g f (hessF x) := by
  classical
  unfold ScalarLaplacianRealizesTraceAt
  rw [← metricTrace0S2InBasis_eq_metricTrace (I := I) g basis gInv hinv
    (hessF x) Fin.elim0]
  unfold laplacian divergence metricTrace0S2InBasis
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.linearMap_trace_eq_sum_inv_inner_apply (I := I) g x basis gInv hinv
    (cov (fun y : M => gradientFun (I := I) g f y) x).toLinearMap]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have hinput :
      metricTraceInput (I := I) (basis i) (basis j) Fin.elim0 =
        vec2 (I := I) (basis i) (basis j) := by
    funext q
    fin_cases q
    · simp [metricTraceInput, vec2, DifferentialGeometry.Geometry.Curvature.vec2]
    · rfl
  rw [hinput]
  rw [hessian_component_eq_inner_cov_gradient
    (I := I) cov g hmc basis f duSec hessF X hfields hdu hHess hgrad i j]
  rfl

theorem scalarLapTraceAt_of_nablaDu
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (f : M -> Real)
    (duSec : Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (∞ : WithTop ℕ∞) 1)
    (hessF : (y : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 y)
    (X : Idx -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (hfields : SmoothBasisFieldsAt (I := I) basis X)
    (hdu : DuFieldRealizes (I := I) f duSec)
    (hHess : HessianRealizesNablaDuAt (I := I) cov duSec hessF x)
    (hgrad : MDiffAt (T% fun y : M => gradientFun (I := I) g f y) x) :
    laplacian (I := I) cov g f x =
      scalarLapTraceAt (I := I) g (hessF x) :=
  ScalarLaplacianRealizesTraceAt.eq_trace (I := I) cov g f (hessF x)
    (scalarLaplacianRealizesTraceAt_of_nablaDu (I := I) cov g hmc basis gInv
      hinv f duSec hessF X hfields hdu hHess hgrad)

theorem scalarLap_canon
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (g : SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    {x : M}
    (f : M -> Real)
    (hf : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) f)
    (hgrad : MDiffAt (T% fun y : M => gradientFun (I := I) g f y) x) :
    ScalarLaplacianRealizesTraceAt (I := I) cov g f
      (hessianSec (I := I) cov hcov f hf x) := by
  have : MDiffAt (T% fun y : M => gradientFun (I := I) g f y) x := hgrad
  unfold ScalarLaplacianRealizesTraceAt
  rw [laplacian_eq_metricTrace_hessian (I := I) cov hcov g hmc hf x]
  exact (traceFirstTwo_elim0 (I := I) g
    (hessianSec (I := I) cov hcov f hf x)).symm

theorem scalarLap_smooth
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (g : SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    {x : M}
    (f : M -> Real)
    (hf : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) f) :
    ScalarLaplacianRealizesTraceAt (I := I) cov g f
      (hessianSec (I := I) cov hcov f hf x) := by
  unfold ScalarLaplacianRealizesTraceAt
  rw [laplacian_eq_metricTrace_hessian (I := I) cov hcov g hmc hf x]
  exact (traceFirstTwo_elim0 (I := I) g
    (hessianSec (I := I) cov hcov f hf x)).symm

theorem lap_sub_conn
    [T2Space M]
    (cov cov' : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (hcov' : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov'
      (∞ : WithTop ℕ∞))
    (g g' : SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible
      (I := I) cov g)
    (hmc' : DifferentialGeometry.Geometry.Connection.IsMetricCompatible
      (I := I) cov' g')
    (u : M -> Real) (hu : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) u)
    (x : M) :
    laplacian (I := I) cov g u x - laplacian (I := I) cov' g' u x =
      (scalarLapTraceAt (I := I) g
          (hessianSec (I := I) cov' hcov' u hu x) -
        scalarLapTraceAt (I := I) g'
          (hessianSec (I := I) cov' hcov' u hu x)) -
      scalarLapTraceAt (I := I) g
        (bilinearCovectorComp (I := I)
          (CovariantDerivative.difference cov cov' x) (duSec (I := I) u hu x)) := by
  have hlap :
      laplacian (I := I) cov g u x =
        scalarLapTraceAt (I := I) g (hessianSec (I := I) cov hcov u hu x) :=
    (scalarLap_smooth (I := I) cov hcov g hmc (x := x) u hu).eq_trace
  have hlap' :
      laplacian (I := I) cov' g' u x =
        scalarLapTraceAt (I := I) g' (hessianSec (I := I) cov' hcov' u hu x) :=
    (scalarLap_smooth (I := I) cov' hcov' g' hmc' (x := x) u hu).eq_trace
  have hh := hess_sub_conn (I := I) cov cov' hcov hcov' u hu x
  have hHess :
      hessianSec (I := I) cov hcov u hu x =
        hessianSec (I := I) cov' hcov' u hu x -
          bilinearCovectorComp (I := I)
            (CovariantDerivative.difference cov cov' x) (duSec (I := I) u hu x) := by
    calc
      hessianSec (I := I) cov hcov u hu x =
          (hessianSec (I := I) cov hcov u hu x -
            hessianSec (I := I) cov' hcov' u hu x) +
              hessianSec (I := I) cov' hcov' u hu x := by abel
      _ = -(bilinearCovectorComp (I := I)
            (CovariantDerivative.difference cov cov' x) (duSec (I := I) u hu x)) +
              hessianSec (I := I) cov' hcov' u hu x := by rw [hh]
      _ = hessianSec (I := I) cov' hcov' u hu x -
          bilinearCovectorComp (I := I)
            (CovariantDerivative.difference cov cov' x) (duSec (I := I) u hu x) := by
        abel
  rw [hlap, hlap', hHess]
  simp only [scalarLapTraceAt, metricTracePair0SAt, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S,
    DifferentialGeometry.Geometry.Metric.MetricFiberData.inner, map_sub]
  ring

theorem lapTrace_nablaSec
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    (f : M -> Real)
    (duSec : Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (∞ : WithTop ℕ∞) 1)
    (hessF : (y : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 y)
    (hdu : DuFieldRealizes (I := I) f duSec)
    (hHess : ∀ y : M, HessianRealizesNablaDuAt (I := I) cov duSec hessF y)
    (hgrad : ∀ y : M, MDiffAt (T% fun z : M => gradientFun (I := I) g f z) y) :
    ∀ y : M,
      laplacian (I := I) cov g f y =
        scalarLapTraceAt (I := I) g (hessF y) := by
  intro y
  classical
  let basis :
      Module.Basis (CoordinateIdx (𝕜 := Real) E) Real (TangentSpace I y) :=
    DifferentialGeometry.Geometry.Coordinates.coordinateFrameAtToBasis (I := I) y
  let gInv : CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real :=
    fun k l =>
      DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g y k
        l
        (extChartAt I y y)
  let X :
      CoordinateIdx (𝕜 := Real) E ->
        ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
    fun i =>
      (ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
        y (basis i)).choose
  have hfields : SmoothBasisFieldsAt (I := I) basis X := by
    intro i
    dsimp [X]
    exact
      (ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
        y (basis i)).choose_spec
  exact scalarLapTraceAt_of_nablaDu (I := I) cov g hmc basis gInv
    (MetricCompatibility.inverseMetricFlatModelInChart_metricInverseInBasis_center
      (I := I) g y)
    f duSec hessF X hfields hdu (hHess y) (hgrad y)

end DifferentialGeometry.Geometry.Operator

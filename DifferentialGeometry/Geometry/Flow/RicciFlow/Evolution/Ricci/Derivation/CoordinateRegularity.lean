module
public import DifferentialGeometry.Geometry.Connection.Coordinates.ChristoffelCurvature

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.Christoffel
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Connection.Evolution
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.Evolution
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.InverseSmooth
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated
open DifferentialGeometry.Geometry.Coordinates
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

section Components

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
variable {u : Set M}

section CoordinateFrameRicciEvolution

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] [IsManifold I 1 M] in
theorem coordInvMdiff
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M) (t : Real)
    (a b : CoordinateIdx (𝕜 := Real) E) :
    MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M => coordInv (I := I) S x₀ t y a b) x₀ := by
  simpa [coordInv] using
    DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.gInvComp_mdiffAt (I := I) (S.metric t) x₀ a b

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] [IsManifold I 1 M] in
theorem coordInvMdiffOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M) (t : Real) (x : M)
    (hx : x ∈ coordinateFrameSet (I := I) x₀)
    (a b : CoordinateIdx (𝕜 := Real) E) :
    MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M => coordInv (I := I) S x₀ t y a b) x := by
  simpa [coordInv] using
    DifferentialGeometry.Geometry.Connection.coordGInvMdiff (I := I) (S.metric t) x₀ hx a b

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] [IsManifold I 1 M] in
theorem coordMetricMdiff
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M) (t : Real)
    (a b : CoordinateIdx (𝕜 := Real) E) :
    MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M =>
        metricCompInFrame (I := I) S (coordinateFrameAt (I := I) x₀)
          t y a b) x₀ := by
  simpa [metricCompInFrame, DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.metricCompForMetricInFrame]
    using
    DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.metricComp_mdiffAt (I := I) (S.metric t)
      (coordinateFrameAt (I := I) x₀)
      (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
      (coordinateFrameSet_open (I := I) x₀)
      (coordinateFrameAt_mem (I := I) x₀) a b

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] [IsManifold I 1 M] in
theorem coordMetricMdiffOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M) (t : Real) (x : M)
    (hx : x ∈ coordinateFrameSet (I := I) x₀)
    (a b : CoordinateIdx (𝕜 := Real) E) :
    MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M =>
        metricCompInFrame (I := I) S (coordinateFrameAt (I := I) x₀)
          t y a b) x := by
  simpa [metricCompInFrame, DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.metricCompForMetricInFrame]
    using
    DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.metricComp_mdiffAt (I := I) (S.metric t)
      (coordinateFrameAt (I := I) x₀)
      (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
      (coordinateFrameSet_open (I := I) x₀)
      hx a b

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] in
theorem coordInvCovZero
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M) (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (d k l : CoordinateIdx (𝕜 := Real) E) :
    inverseMetricCovDerivCompInFrame (I := I) (coordInv (I := I) S x₀)
      (S.connection (t : Real)) (coordinateFrameAt (I := I) x₀)
      (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
      (t : Real) x₀ d k l = 0 := by
  exact invCovZeroLocal
    (I := I) S (coordInv (I := I) S x₀)
    (S.connection (t : Real)) (coordinateFrameAt (I := I) x₀)
    (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
    (coordInvLocal (I := I) S x₀) (t : Real)
    (DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn.metricCompatibleAt_regular
      (I := I) (S.family D) t)
    (coordinateFrameSet_open (I := I) x₀)
    (coordinateFrameAt_mem (I := I) x₀)
    (fun a b => coordInvMdiff (I := I) S x₀ (t : Real) a b)
    (fun a b => coordMetricMdiff (I := I) S x₀ (t : Real) a b)
    d k l

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] in
theorem coordInvCovZeroOn
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M) (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (x : M) (hx : x ∈ coordinateFrameSet (I := I) x₀)
    (d k l : CoordinateIdx (𝕜 := Real) E) :
    inverseMetricCovDerivCompInFrame (I := I) (coordInv (I := I) S x₀)
      (S.connection (t : Real)) (coordinateFrameAt (I := I) x₀)
      (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
      (t : Real) x d k l = 0 := by
  exact invCovZeroLocal
    (I := I) S (coordInv (I := I) S x₀)
    (S.connection (t : Real)) (coordinateFrameAt (I := I) x₀)
    (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
    (coordInvLocal (I := I) S x₀) (t : Real)
    (DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn.metricCompatibleAt_regular
      (I := I) (S.family D) t)
    (coordinateFrameSet_open (I := I) x₀)
    hx
    (fun a b => coordInvMdiffOn (I := I) S x₀ (t : Real) x hx a b)
    (fun a b => coordMetricMdiffOn (I := I) S x₀ (t : Real) x hx a b)
    d k l

omit [SigmaCompactSpace M] in
theorem coordRicciMdiff
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M) (t : Real) (x : M)
    (hx : x ∈ coordinateFrameSet (I := I) x₀)
    (a b : CoordinateIdx (𝕜 := Real) E) :
    MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M =>
        ricciCompInFrame (I := I) S (coordinateFrameAt (I := I) x₀)
          t y a b) x := by
  let Idx := CoordinateIdx (𝕜 := Real) E
  let frame : Idx -> (x : M) -> TangentSpace I x :=
    coordinateFrameAt (I := I) x₀
  have hframeAt (r : Idx) :
      ContMDiffAt I (I.prod 𝓘(Real, E)) (∞ : WithTop ℕ∞)
        (fun y : M =>
          (⟨y, frame r y⟩ : TotalSpace E (TangentSpace I : M -> Type _))) x := by
    simpa [frame] using
      (coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffAt
        (coordinateFrameSet_open (I := I) x₀) hx r
  let V : Fin 2 -> (x : M) -> TangentSpace I x :=
    fun q y => if q = 0 then frame a y else frame b y
  have hV : ∀ q : Fin 2,
      ContMDiffAt I (I.prod 𝓘(Real, E)) (∞ : WithTop ℕ∞)
        (fun y : M =>
          (⟨y, V q y⟩ : TotalSpace E (TangentSpace I : M -> Type _))) x := by
    intro q
    fin_cases q
    · simpa [V] using hframeAt a
    · simpa [V] using hframeAt b
  have hslots : ∀ y,
      (fun q : Fin 2 => V q y) =
        DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (frame a y) (frame b y) := by
    intro y
    funext q
    fin_cases q <;> simp [V, DifferentialGeometry.Geometry.Curvature.vec2,
      DifferentialGeometry.Geometry.Curvature.vec2]
  have hfun :
      (fun y : M => S.ricci t y (fun q : Fin 2 => V q y)) =
        fun y : M =>
          ricciCompInFrame (I := I) S (coordinateFrameAt (I := I) x₀)
            t y a b := by
    funext y
    rw [hslots y]
    rfl
  have hEval :
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => S.ricci t y (fun q : Fin 2 => V q y)) x :=
    DifferentialGeometry.Geometry.Connection.TensorNabla.Regularity.tensor0SField_eval_C1_slots_mdiffAt
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (S.ricci t) V x
      (fun q => (hV q).of_le (by simp))
  rw [← hfun]
  exact hEval

omit [SigmaCompactSpace M] in
theorem coordNablaRegularity
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M) (t : Real)
    (a i j : CoordinateIdx (𝕜 := Real) E) :
    MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M =>
        nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀)
          t y a i j) x₀ := by
  let Idx := CoordinateIdx (𝕜 := Real) E
  let frame : Idx -> (x : M) -> TangentSpace I x :=
    coordinateFrameAt (I := I) x₀
  have hcov :
      CovariantDerivative.ContMDiffCovariantDerivativeLocally
        (S.connection t) (∞ : WithTop ℕ∞) := by
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, metricCov] using
      metricCov_smooth (I := I) (M := M) (S.metric t)
  let derivs :=
    CanonicalSpatialDerivs0S.ofSmoothConnection
      (E := E) (H := H) (I := I) (M := M)
      (S.connection t) hcov (S.ricci t)
  let V : Fin 3 -> (x : M) -> TangentSpace I x :=
    fun q y => if q = 0 then frame a y else if q = 1 then frame i y else frame j y
  have hframeAt (r : Idx) :
      ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
        (fun y : M => (⟨y, frame r y⟩ : TotalSpace E (TangentSpace I : M -> Type _)))
        x₀ := by
    have htop :
        ContMDiffAt I (I.prod 𝓘(Real, E)) (∞ : WithTop ℕ∞)
          (fun y : M =>
            (⟨y, frame r y⟩ : TotalSpace E (TangentSpace I : M -> Type _))) x₀ := by
      simpa [frame] using
        (coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffAt
          (coordinateFrameSet_open (I := I) x₀)
          (coordinateFrameAt_mem (I := I) x₀) r
    exact htop.of_le (by simp)
  have hV_at : ∀ q : Fin 3,
      ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
        (fun y : M => (⟨y, V q y⟩ : TotalSpace E (TangentSpace I : M -> Type _)))
        x₀ := by
    intro q
    fin_cases q
    · simpa [V] using hframeAt a
    · simpa [V] using hframeAt i
    · simpa [V] using hframeAt j
  have hslots : ∀ y,
      (fun q : Fin 3 => V q y) =
        DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (frame a y) (frame i y)
          (frame j y) := by
    intro y
    funext q
    fin_cases q <;> simp [V, DifferentialGeometry.Geometry.Curvature.vec3,
      DifferentialGeometry.Geometry.Curvature.vec3]
  have hmdiff :=
    DifferentialGeometry.Geometry.Connection.TensorNabla.Regularity.tensor0SField_eval_C1_slots_mdiffAt
      (I := I) (M := M) (α := derivs.nablaA) (V := V) x₀ hV_at
  have hfun :
      (fun y : M => derivs.nablaA y (fun q : Fin 3 => V q y)) =
        fun y : M =>
          nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀) t y a i j := by
    funext y
    rw [hslots y]
    simp [nablaRicComp, derivs, CanonicalSpatialDerivs0S.ofSmoothConnection,
      frame]
  simpa [hfun] using hmdiff

omit [SigmaCompactSpace M] in
theorem coordNablaRegularityOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M) (t : Real) (x : M)
    (hx : x ∈ coordinateFrameSet (I := I) x₀)
    (a i j : CoordinateIdx (𝕜 := Real) E) :
    MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M =>
        nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀)
          t y a i j) x := by
  let Idx := CoordinateIdx (𝕜 := Real) E
  let frame : Idx -> (x : M) -> TangentSpace I x :=
    coordinateFrameAt (I := I) x₀
  have hcov :
      CovariantDerivative.ContMDiffCovariantDerivativeLocally
        (S.connection t) (∞ : WithTop ℕ∞) := by
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, metricCov] using
      metricCov_smooth (I := I) (M := M) (S.metric t)
  let derivs :=
    CanonicalSpatialDerivs0S.ofSmoothConnection
      (E := E) (H := H) (I := I) (M := M)
      (S.connection t) hcov (S.ricci t)
  let V : Fin 3 -> (x : M) -> TangentSpace I x :=
    fun q y => if q = 0 then frame a y else if q = 1 then frame i y else frame j y
  have hframeAt (r : Idx) :
      ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
        (fun y : M => (⟨y, frame r y⟩ : TotalSpace E (TangentSpace I : M -> Type _)))
        x := by
    have htop :
        ContMDiffAt I (I.prod 𝓘(Real, E)) (∞ : WithTop ℕ∞)
          (fun y : M =>
            (⟨y, frame r y⟩ : TotalSpace E (TangentSpace I : M -> Type _))) x := by
      simpa [frame] using
        (coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffAt
          (coordinateFrameSet_open (I := I) x₀) hx r
    exact htop.of_le (by simp)
  have hV_at : ∀ q : Fin 3,
      ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
        (fun y : M => (⟨y, V q y⟩ : TotalSpace E (TangentSpace I : M -> Type _)))
        x := by
    intro q
    fin_cases q
    · simpa [V] using hframeAt a
    · simpa [V] using hframeAt i
    · simpa [V] using hframeAt j
  have hslots : ∀ y,
      (fun q : Fin 3 => V q y) =
        DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (frame a y) (frame i y)
          (frame j y) := by
    intro y
    funext q
    fin_cases q <;> simp [V, DifferentialGeometry.Geometry.Curvature.vec3,
      DifferentialGeometry.Geometry.Curvature.vec3]
  have hmdiff :=
    DifferentialGeometry.Geometry.Connection.TensorNabla.Regularity.tensor0SField_eval_C1_slots_mdiffAt
      (I := I) (M := M) (α := derivs.nablaA) (V := V) x hV_at
  have hfun :
      (fun y : M => derivs.nablaA y (fun q : Fin 3 => V q y)) =
        fun y : M =>
          nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀) t y a i j := by
    funext y
    rw [hslots y]
    simp [nablaRicComp, derivs, CanonicalSpatialDerivs0S.ofSmoothConnection,
      frame]
  simpa [hfun] using hmdiff

omit [SigmaCompactSpace M] in
theorem coordNablaReal
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M) (t : Real)
    (d a b : CoordinateIdx (𝕜 := Real) E) :
    nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀) t x₀ d a b =
      ricciCovDerivCompInFrame
        (I := I) S (coordinateFrameAt (I := I) x₀) t x₀ d a b := by
  classical
  let Idx := CoordinateIdx (𝕜 := Real) E
  let frame : Idx -> (x : M) -> TangentSpace I x :=
    coordinateFrameAt (I := I) x₀
  let hframe : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame
      (coordinateFrameSet (I := I) x₀) :=
    coordinateFrameAt_isLocalFrame_one (I := I) x₀
  have hx₀ : x₀ ∈ coordinateFrameSet (I := I) x₀ :=
    coordinateFrameAt_mem (I := I) x₀
  have hcov :
      CovariantDerivative.ContMDiffCovariantDerivativeLocally
        (S.connection t) (∞ : WithTop ℕ∞) := by
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, metricCov] using
      metricCov_smooth (I := I) (M := M) (S.metric t)
  let derivs :=
    CanonicalSpatialDerivs0S.ofSmoothConnection
      (E := E) (H := H) (I := I) (M := M)
      (S.connection t) hcov (S.ricci t)
  let V : Fin 2 -> (x : M) -> TangentSpace I x :=
    fun q y => if q = 0 then frame a y else frame b y
  let X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x₀ (frame d x₀)).choose
  have hX : X x₀ = frame d x₀ := by
    dsimp [X]
    exact
      (ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
        x₀ (frame d x₀)).choose_spec
  have hframeAt (r : Idx) :
      ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
        (fun y : M => (⟨y, frame r y⟩ : TotalSpace E (TangentSpace I : M -> Type _)))
        x₀ := by
    have htop :
        ContMDiffAt I (I.prod 𝓘(Real, E)) (∞ : WithTop ℕ∞)
          (fun y : M =>
            (⟨y, frame r y⟩ : TotalSpace E (TangentSpace I : M -> Type _))) x₀ := by
      simpa [frame] using
        (coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffAt
          (coordinateFrameSet_open (I := I) x₀)
          (coordinateFrameAt_mem (I := I) x₀) r
    exact htop.of_le (by simp)
  have hV_at : ∀ q : Fin 2,
      ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
        (fun y : M => (⟨y, V q y⟩ : TotalSpace E (TangentSpace I : M -> Type _)))
        x₀ := by
    intro q
    fin_cases q
    · simpa [V] using hframeAt a
    · simpa [V] using hframeAt b
  have hslots : ∀ y,
      (fun q : Fin 2 => V q y) =
        DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (frame a y) (frame b y) := by
    intro y
    funext q
    fin_cases q <;> simp [V, DifferentialGeometry.Geometry.Curvature.vec2,
      DifferentialGeometry.Geometry.Curvature.vec2]
  have heval :=
    TotalNabla0SRealizes.eval_C1_slots (I := I) (s := 2)
      (h := (derivs.first)) X V x₀ hV_at
  have hcons :
      Fin.cons (X x₀) (fun q : Fin 2 => V q x₀) =
        DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (frame d x₀) (frame a x₀)
          (frame b x₀) := by
    rw [hX, hslots x₀]
    funext q
    fin_cases q <;> rfl
  rw [hcons] at heval
  rw [hX] at heval
  have hleft :
      derivs.nablaA x₀
          (DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (frame d x₀) (frame a x₀)
            (frame b x₀)) =
        nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀) t x₀ d a b := by
    simp [nablaRicComp, derivs, CanonicalSpatialDerivs0S.ofSmoothConnection,
      frame]
  have hfun :
      (fun p : M => S.ricci t p (fun a : Fin 2 => V a p)) =
        fun p : M => ricciCompInFrame (I := I) S frame t p a b := by
    funext p
    rw [hslots p]
    rfl
  have hterm0 :
      S.ricci t x₀
          (Function.update (fun q : Fin 2 => V q x₀) (0 : Fin 2)
            ((S.connection t) (V 0) x₀ (frame d x₀))) =
        S.ricciAt t x₀
          (DifferentialGeometry.Geometry.Curvature.vec2
            ((S.connection t) (frame a) x₀ (frame d x₀))
            (frame b x₀)) := by
    have harg :
        Function.update (fun q : Fin 2 => V q x₀) (0 : Fin 2)
            ((S.connection t) (V 0) x₀ (frame d x₀)) =
          DifferentialGeometry.Geometry.Curvature.vec2
            ((S.connection t) (frame a) x₀ (frame d x₀))
            (frame b x₀) := by
      funext q
      fin_cases q <;> simp [Function.update, V, DifferentialGeometry.Geometry.Curvature.vec2,
        DifferentialGeometry.Geometry.Curvature.vec2]
    rw [harg]
    simp
  have hterm1 :
      S.ricci t x₀
          (Function.update (fun q : Fin 2 => V q x₀) (1 : Fin 2)
            ((S.connection t) (V 1) x₀ (frame d x₀))) =
        S.ricciAt t x₀
          (DifferentialGeometry.Geometry.Curvature.vec2
            (frame a x₀)
            ((S.connection t) (frame b) x₀ (frame d x₀))) := by
    have harg :
        Function.update (fun q : Fin 2 => V q x₀) (1 : Fin 2)
            ((S.connection t) (V 1) x₀ (frame d x₀)) =
          DifferentialGeometry.Geometry.Curvature.vec2
            (frame a x₀)
            ((S.connection t) (frame b) x₀ (frame d x₀)) := by
      funext q
      fin_cases q <;> simp [Function.update, V, DifferentialGeometry.Geometry.Curvature.vec2,
        DifferentialGeometry.Geometry.Curvature.vec2]
    rw [harg]
    simp
  rw [hleft, hfun] at heval
  rw [Fin.sum_univ_two, hterm0, hterm1] at heval
  simpa [ricciCovDerivCompInFrame, frame, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
    using heval

omit [SigmaCompactSpace M] in
theorem coordNablaRealOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M) :
    NablaRicciComponentsByConnectionInFrameOn
      (I := I) S (coordinateFrameAt (I := I) x₀)
      (coordinateFrameSet (I := I) x₀)
      (nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀)) := by
  classical
  intro t x hx d a b
  let Idx := CoordinateIdx (𝕜 := Real) E
  let frame : Idx -> (x : M) -> TangentSpace I x :=
    coordinateFrameAt (I := I) x₀
  let hframe : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame
      (coordinateFrameSet (I := I) x₀) :=
    coordinateFrameAt_isLocalFrame_one (I := I) x₀
  have hcov :
      CovariantDerivative.ContMDiffCovariantDerivativeLocally
        (S.connection t) (∞ : WithTop ℕ∞) := by
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, metricCov] using
      metricCov_smooth (I := I) (M := M) (S.metric t)
  let derivs :=
    CanonicalSpatialDerivs0S.ofSmoothConnection
      (E := E) (H := H) (I := I) (M := M)
      (S.connection t) hcov (S.ricci t)
  let V : Fin 2 -> (x : M) -> TangentSpace I x :=
    fun q y => if q = 0 then frame a y else frame b y
  let X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x (frame d x)).choose
  have hX : X x = frame d x := by
    dsimp [X]
    exact
      (ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
        x (frame d x)).choose_spec
  have hframeAt (r : Idx) :
      ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
        (fun y : M => (⟨y, frame r y⟩ : TotalSpace E (TangentSpace I : M -> Type _)))
        x := by
    have htop :
        ContMDiffAt I (I.prod 𝓘(Real, E)) (∞ : WithTop ℕ∞)
          (fun y : M =>
            (⟨y, frame r y⟩ : TotalSpace E (TangentSpace I : M -> Type _))) x := by
      simpa [frame] using
        (coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffAt
          (coordinateFrameSet_open (I := I) x₀) hx r
    exact htop.of_le (by simp)
  have hV_at : ∀ q : Fin 2,
      ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
        (fun y : M => (⟨y, V q y⟩ : TotalSpace E (TangentSpace I : M -> Type _)))
        x := by
    intro q
    fin_cases q
    · simpa [V] using hframeAt a
    · simpa [V] using hframeAt b
  have hslots : ∀ y,
      (fun q : Fin 2 => V q y) =
        DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (frame a y) (frame b y) := by
    intro y
    funext q
    fin_cases q <;> simp [V, DifferentialGeometry.Geometry.Curvature.vec2,
      DifferentialGeometry.Geometry.Curvature.vec2]
  have heval :=
    TotalNabla0SRealizes.eval_C1_slots (I := I) (s := 2)
      (h := (derivs.first)) X V x hV_at
  have hcons :
      Fin.cons (X x) (fun q : Fin 2 => V q x) =
        DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (frame d x) (frame a x)
          (frame b x) := by
    rw [hX, hslots x]
    funext q
    fin_cases q <;> rfl
  rw [hcons] at heval
  rw [hX] at heval
  have hleft :
      derivs.nablaA x
          (DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (frame d x) (frame a x)
            (frame b x)) =
        nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀) t x d a b := by
    simp [nablaRicComp, derivs, CanonicalSpatialDerivs0S.ofSmoothConnection,
      frame]
  have hfun :
      (fun p : M => S.ricci t p (fun a : Fin 2 => V a p)) =
        fun p : M => ricciCompInFrame (I := I) S frame t p a b := by
    funext p
    rw [hslots p]
    rfl
  have hterm0 :
      S.ricci t x
          (Function.update (fun q : Fin 2 => V q x) (0 : Fin 2)
            ((S.connection t) (V 0) x (frame d x))) =
        S.ricciAt t x
          (DifferentialGeometry.Geometry.Curvature.vec2
            ((S.connection t) (frame a) x (frame d x))
            (frame b x)) := by
    have harg :
        Function.update (fun q : Fin 2 => V q x) (0 : Fin 2)
            ((S.connection t) (V 0) x (frame d x)) =
          DifferentialGeometry.Geometry.Curvature.vec2
            ((S.connection t) (frame a) x (frame d x))
            (frame b x) := by
      funext q
      fin_cases q <;> simp [Function.update, V, DifferentialGeometry.Geometry.Curvature.vec2,
        DifferentialGeometry.Geometry.Curvature.vec2]
    rw [harg]
    simp
  have hterm1 :
      S.ricci t x
          (Function.update (fun q : Fin 2 => V q x) (1 : Fin 2)
            ((S.connection t) (V 1) x (frame d x))) =
        S.ricciAt t x
          (DifferentialGeometry.Geometry.Curvature.vec2
            (frame a x)
            ((S.connection t) (frame b) x (frame d x))) := by
    have harg :
        Function.update (fun q : Fin 2 => V q x) (1 : Fin 2)
            ((S.connection t) (V 1) x (frame d x)) =
          DifferentialGeometry.Geometry.Curvature.vec2
            (frame a x)
            ((S.connection t) (frame b) x (frame d x)) := by
      funext q
      fin_cases q <;> simp [Function.update, V, DifferentialGeometry.Geometry.Curvature.vec2,
        DifferentialGeometry.Geometry.Curvature.vec2]
    rw [harg]
    simp
  rw [hleft, hfun] at heval
  rw [Fin.sum_univ_two, hterm0, hterm1] at heval
  simpa [ricciCovDerivCompInFrame, frame, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
    using heval

omit [SigmaCompactSpace M] in
theorem coordNab2Can
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : Real) (x0 : M)
    (nablaA :
      DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 3)
    (nabla2A :
      DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 4)
    (h2 : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I)
      (M := M) 3 (S.connection t) nablaA nabla2A)
    (hnabla : ∀ y a i j,
      nablaA y
          (DifferentialGeometry.Geometry.Curvature.vec3 (I := I)
            (coordinateFrameAt (I := I) x0 a y)
            (coordinateFrameAt (I := I) x0 i y)
            (coordinateFrameAt (I := I) x0 j y)) =
        nablaRicComp (I := I) S
          (coordinateFrameAt (I := I) x0) t y a i j) :
    ∀ d a i j,
      nabla2A x0
          (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
            (coordinateFrameAt (I := I) x0 d x0)
            (coordinateFrameAt (I := I) x0 a x0)
            (coordinateFrameAt (I := I) x0 i x0)
            (coordinateFrameAt (I := I) x0 j x0)) =
        coordNab2Ric (I := I) S x0 t x0 d a i j := by
  classical
  intro d a i j
  let Idx := CoordinateIdx (𝕜 := Real) E
  let frame : Idx -> (x : M) -> TangentSpace I x :=
    coordinateFrameAt (I := I) x0
  let hframe : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame
      (coordinateFrameSet (I := I) x0) :=
    coordinateFrameAt_isLocalFrame_one (I := I) x0
  have hx0 : x0 ∈ coordinateFrameSet (I := I) x0 :=
    coordinateFrameAt_mem (I := I) x0
  let V : Fin 3 -> (x : M) -> TangentSpace I x :=
    fun q y => if q = 0 then frame a y else if q = 1 then frame i y else frame j y
  let X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x0 (frame d x0)).choose
  have hX : X x0 = frame d x0 := by
    dsimp [X]
    exact
      (ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
        x0 (frame d x0)).choose_spec
  have hframeAt (r : Idx) :
      ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
        (fun y : M => (⟨y, frame r y⟩ : TotalSpace E (TangentSpace I : M -> Type _)))
        x0 := by
    have htop :
        ContMDiffAt I (I.prod 𝓘(Real, E)) (∞ : WithTop ℕ∞)
          (fun y : M =>
            (⟨y, frame r y⟩ : TotalSpace E (TangentSpace I : M -> Type _))) x0 := by
      simpa [frame] using
        (coordinateFrameAt_isLocalFrame (I := I) x0).contMDiffAt
          (coordinateFrameSet_open (I := I) x0)
          (coordinateFrameAt_mem (I := I) x0) r
    exact htop.of_le (by simp)
  have hV_at : ∀ q : Fin 3,
      ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
        (fun y : M => (⟨y, V q y⟩ : TotalSpace E (TangentSpace I : M -> Type _)))
        x0 := by
    intro q
    fin_cases q
    · simpa [V] using hframeAt a
    · simpa [V] using hframeAt i
    · simpa [V] using hframeAt j
  have hslots3 : ∀ y,
      (fun q : Fin 3 => V q y) =
        DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (frame a y) (frame i y)
          (frame j y) := by
    intro y
    funext q
    fin_cases q <;> simp [V, DifferentialGeometry.Geometry.Curvature.vec3,
      DifferentialGeometry.Geometry.Curvature.vec3]
  have hslots4 :
      Fin.cons (X x0) (fun q : Fin 3 => V q x0) =
        DifferentialGeometry.Geometry.Curvature.vec4 (I := I) (frame d x0) (frame a x0)
          (frame i x0)
          (frame j x0) := by
    rw [hX, hslots3 x0]
    funext q
    fin_cases q <;> rfl
  have hfun :
      (fun y : M => nablaA y (fun q : Fin 3 => V q y)) =
        fun y : M =>
          nablaRicComp (I := I) S (coordinateFrameAt (I := I) x0)
            t y a i j := by
    funext y
    rw [hslots3 y]
    simpa [frame] using hnabla y a i j
  have heval :=
    TotalNabla0SRealizes.eval_C1_slots (I := I) h2 X V x0 hV_at
  rw [hslots4, hfun, hX] at heval
  let Γ : Idx -> Idx -> Idx -> Real :=
    fun u v p =>
      Connection.christoffelSymbolInFrame
        (S.connection t) frame hframe x0 u v p
  let N : Idx -> Idx -> Idx -> Real :=
    fun u v w =>
      nablaRicComp (I := I) S (coordinateFrameAt (I := I) x0)
        t x0 u v w
  have hterm0 :
      nablaA x0
          (Function.update (fun b : Fin 3 => V b x0) (0 : Fin 3)
            ((S.connection t) (V 0) x0 (frame d x0))) =
        ∑ p : Idx, Γ d a p * N p i j := by
    have hV0 : V 0 = frame a := by
      funext y
      simp [V]
    have hcov :
        (S.connection t) (V 0) x0 (frame d x0) =
          ∑ p : Idx, Γ d a p • frame p x0 := by
      rw [hV0]
      simpa [Γ] using
        Connection.covariantDerivative_eq_sum_christoffel
          (𝕜 := Real) (I := I) (cov := S.connection t)
          (frame := frame) (hframe := hframe) hx0 d a
    have hsum := (nablaA x0).toMultilinearMap.map_update_sum
      (Finset.univ : Finset Idx) (0 : Fin 3)
      (fun p : Idx => Γ d a p • frame p x0)
      (fun b : Fin 3 => V b x0)
    change
      (nablaA x0)
          (Function.update (fun b : Fin 3 => V b x0) (0 : Fin 3)
            (∑ p : Idx, Γ d a p • frame p x0)) =
        ∑ p : Idx,
          (nablaA x0)
            (Function.update (fun b : Fin 3 => V b x0) (0 : Fin 3)
              (Γ d a p • frame p x0)) at hsum
    calc
      nablaA x0
          (Function.update (fun b : Fin 3 => V b x0) (0 : Fin 3)
            ((S.connection t) (V 0) x0 (frame d x0))) =
        nablaA x0
          (Function.update (fun b : Fin 3 => V b x0) (0 : Fin 3)
            (∑ p : Idx, Γ d a p • frame p x0)) := by
          rw [hcov]
      _ = ∑ p : Idx,
            nablaA x0
              (Function.update (fun b : Fin 3 => V b x0) (0 : Fin 3)
                (Γ d a p • frame p x0)) := by
          simpa only [ContinuousMultilinearMap.map_update_smul,
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.map_update_smul, smul_eq_mul] using hsum
      _ = ∑ p : Idx, Γ d a p * N p i j := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [(nablaA x0).map_update_smul]
          have hslot :
              Function.update (fun b : Fin 3 => V b x0) (0 : Fin 3) (frame p x0) =
                DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (frame p x0) (frame i x0)
                  (frame j x0) := by
            funext q
            fin_cases q <;> simp [V, DifferentialGeometry.Geometry.Curvature.vec3,
              DifferentialGeometry.Geometry.Curvature.vec3]
          rw [hslot]
          rw [hnabla x0 p i j]
          simp [N, smul_eq_mul]
  have hterm1 :
      nablaA x0
          (Function.update (fun b : Fin 3 => V b x0) (1 : Fin 3)
            ((S.connection t) (V 1) x0 (frame d x0))) =
        ∑ p : Idx, Γ d i p * N a p j := by
    have hV1 : V 1 = frame i := by
      funext y
      simp [V]
    have hcov :
        (S.connection t) (V 1) x0 (frame d x0) =
          ∑ p : Idx, Γ d i p • frame p x0 := by
      rw [hV1]
      simpa [Γ] using
        Connection.covariantDerivative_eq_sum_christoffel
          (𝕜 := Real) (I := I) (cov := S.connection t)
          (frame := frame) (hframe := hframe) hx0 d i
    have hsum := (nablaA x0).toMultilinearMap.map_update_sum
      (Finset.univ : Finset Idx) (1 : Fin 3)
      (fun p : Idx => Γ d i p • frame p x0)
      (fun b : Fin 3 => V b x0)
    change
      (nablaA x0)
          (Function.update (fun b : Fin 3 => V b x0) (1 : Fin 3)
            (∑ p : Idx, Γ d i p • frame p x0)) =
        ∑ p : Idx,
          (nablaA x0)
            (Function.update (fun b : Fin 3 => V b x0) (1 : Fin 3)
              (Γ d i p • frame p x0)) at hsum
    calc
      nablaA x0
          (Function.update (fun b : Fin 3 => V b x0) (1 : Fin 3)
            ((S.connection t) (V 1) x0 (frame d x0))) =
        nablaA x0
          (Function.update (fun b : Fin 3 => V b x0) (1 : Fin 3)
            (∑ p : Idx, Γ d i p • frame p x0)) := by
          rw [hcov]
      _ = ∑ p : Idx,
            nablaA x0
              (Function.update (fun b : Fin 3 => V b x0) (1 : Fin 3)
                (Γ d i p • frame p x0)) := by
          simpa only [ContinuousMultilinearMap.map_update_smul,
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.map_update_smul, smul_eq_mul] using hsum
      _ = ∑ p : Idx, Γ d i p * N a p j := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [(nablaA x0).map_update_smul]
          have hslot :
              Function.update (fun b : Fin 3 => V b x0) (1 : Fin 3) (frame p x0) =
                DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (frame a x0) (frame p x0)
                  (frame j x0) := by
            funext q
            fin_cases q <;> simp [V, DifferentialGeometry.Geometry.Curvature.vec3,
              DifferentialGeometry.Geometry.Curvature.vec3]
          rw [hslot]
          rw [hnabla x0 a p j]
          simp [N, smul_eq_mul]
  have hterm2 :
      nablaA x0
          (Function.update (fun b : Fin 3 => V b x0) (2 : Fin 3)
            ((S.connection t) (V 2) x0 (frame d x0))) =
        ∑ p : Idx, Γ d j p * N a i p := by
    have hV2 : V 2 = frame j := by
      funext y
      simp [V]
    have hcov :
        (S.connection t) (V 2) x0 (frame d x0) =
          ∑ p : Idx, Γ d j p • frame p x0 := by
      rw [hV2]
      simpa [Γ] using
        Connection.covariantDerivative_eq_sum_christoffel
          (𝕜 := Real) (I := I) (cov := S.connection t)
          (frame := frame) (hframe := hframe) hx0 d j
    have hsum := (nablaA x0).toMultilinearMap.map_update_sum
      (Finset.univ : Finset Idx) (2 : Fin 3)
      (fun p : Idx => Γ d j p • frame p x0)
      (fun b : Fin 3 => V b x0)
    change
      (nablaA x0)
          (Function.update (fun b : Fin 3 => V b x0) (2 : Fin 3)
            (∑ p : Idx, Γ d j p • frame p x0)) =
        ∑ p : Idx,
          (nablaA x0)
            (Function.update (fun b : Fin 3 => V b x0) (2 : Fin 3)
              (Γ d j p • frame p x0)) at hsum
    calc
      nablaA x0
          (Function.update (fun b : Fin 3 => V b x0) (2 : Fin 3)
            ((S.connection t) (V 2) x0 (frame d x0))) =
        nablaA x0
          (Function.update (fun b : Fin 3 => V b x0) (2 : Fin 3)
            (∑ p : Idx, Γ d j p • frame p x0)) := by
          rw [hcov]
      _ = ∑ p : Idx,
            nablaA x0
              (Function.update (fun b : Fin 3 => V b x0) (2 : Fin 3)
                (Γ d j p • frame p x0)) := by
          simpa only [ContinuousMultilinearMap.map_update_smul,
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.map_update_smul, smul_eq_mul] using hsum
      _ = ∑ p : Idx, Γ d j p * N a i p := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [(nablaA x0).map_update_smul]
          have hslot :
              Function.update (fun b : Fin 3 => V b x0) (2 : Fin 3) (frame p x0) =
                DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (frame a x0) (frame i x0)
                  (frame p x0) := by
            funext q
            fin_cases q <;> simp [V, DifferentialGeometry.Geometry.Curvature.vec3,
              DifferentialGeometry.Geometry.Curvature.vec3]
          rw [hslot]
          rw [hnabla x0 a i p]
          simp [N, smul_eq_mul]
  have hcorr :
      (∑ q : Fin 3,
          nablaA x0
            (Function.update (fun b : Fin 3 => V b x0) q
            ((S.connection t) (V q) x0 (frame d x0)))) =
        (∑ p : Idx, Γ d a p * N p i j) +
          (∑ p : Idx, Γ d i p * N a p j) +
            (∑ p : Idx, Γ d j p * N a i p) := by
    rw [Fin.sum_univ_three]
    rw [hterm0, hterm1, hterm2]
  calc
    nabla2A x0
        (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) (frame d x0) (frame a x0)
          (frame i x0)
          (frame j x0)) =
        mvfderiv (I := I)
          (fun y : M =>
            nablaRicComp (I := I) S (coordinateFrameAt (I := I) x0)
              t y a i j) x0 (frame d x0) -
          (∑ q : Fin 3,
            nablaA x0
              (Function.update (fun b : Fin 3 => V b x0) q
                ((S.connection t) (V q) x0 (frame d x0)))) := heval
    _ = coordNab2Ric (I := I) S x0 t x0 d a i j := by
          rw [coordNab2Ric]
          dsimp [frame, Γ, N]
          rw [hcorr]
          ring

omit [SigmaCompactSpace M] in
theorem coordMetricDeriv
    [I.Boundaryless]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (x₀ : M) :
    forall a b : CoordinateIdx (𝕜 := Real) E,
      FixedBaseExtDerivTimeDerivativeOnRegular (I := I)
        D.carrier D.regular (coordinateFrameSet (I := I) x₀)
        (fun s x =>
          metricCompInFrame (I := I) S (coordinateFrameAt (I := I) x₀)
            s x a b)
        (fun t x => (-2 : Real) *
          ricciCompInFrame (I := I) S (coordinateFrameAt (I := I) x₀)
            t x a b) := by
  intro a b
  apply fixedBaseOnRegularity_of_timeDerivWithin
  · exact D.regular_subset
  · exact fun {_t} ht => D.regular_mem_nhds ht
  · intro t ht x hx
    exact
      (coordMetricSmoothAt (I := I) S hS x₀ ⟨t, ht⟩ x hx a b).of_le
        (WithTop.coe_le_coe.mpr le_top)
  · intro s hs x hx
    exact coordMetricMdiffOn (I := I) S x₀ s x hx a b
  · intro t ht x hx
    have h := (coordRicciMdiff (I := I) S x₀ t x hx a b).const_smul (-2 : Real)
    change MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M => (-2 : Real) *
        ricciCompInFrame (I := I) S (coordinateFrameAt (I := I) x₀)
          t y a b) x at h
    exact h
  · intro t ht x
    exact
      metricCompInFrame_hasDerivWithinAt
        (I := I) S hS (coordinateFrameAt (I := I) x₀)
        ⟨t, ht⟩ x a b

omit [SigmaCompactSpace M] in
theorem coordMetricMix
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (x₀ : M)
    (hmix :
      forall a b : CoordinateIdx (𝕜 := Real) E,
        FixedBaseExtDerivTimeDerivativeOnRegular (I := I)
          D.carrier D.regular (coordinateFrameSet (I := I) x₀)
          (fun s x =>
            metricCompInFrame (I := I) S (coordinateFrameAt (I := I) x₀)
              s x a b)
          (fun t x => (-2 : Real) *
            ricciCompInFrame (I := I) S (coordinateFrameAt (I := I) x₀)
              t x a b)) :
    MetricCovDerivDerivativeComponentsInFrameOnLocal
      (I := I) S D (coordinateFrameAt (I := I) x₀)
      (coordinateFrameSet (I := I) x₀)
      (fun t x d a b =>
        (-2 : Real) *
          nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀)
            t x d a b) := by
  exact metricCovDerivOfMix
    (I := I) S hS (coordinateFrameAt (I := I) x₀)
    (fun t x hx a b => coordRicciMdiff (I := I) S x₀ t x hx a b)
    hmix
    (nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀))
    (coordNablaRealOn (I := I) S x₀)

omit [SigmaCompactSpace M] in
theorem coordGammaEvolution
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (x₀ : M)
    (hmetric :
      MetricCovDerivDerivativeComponentsInFrameOnLocal
        (I := I) S D (coordinateFrameAt (I := I) x₀)
        (coordinateFrameSet (I := I) x₀)
        (fun t x d a b =>
          (-2 : Real) *
            nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀)
              t x d a b)) :
    ChristoffelEvolutionEquationInFrameOn
      (I := I) S D (coordInv (I := I) S x₀)
      (coordinateFrameAt (I := I) x₀)
      (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
      (nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀)) := by
  exact gammaEvolutionLocal
    (I := I) S (coordInv (I := I) S x₀)
    (coordinateFrameAt (I := I) x₀)
    (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
    (coordinateFrameSet_open (I := I) x₀)
    (fun t x d a b =>
      (-2 : Real) *
        nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀) t x d a b)
    (nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀))
    (coordInvLocal (I := I) S x₀)
    (coordInvEvolution (I := I) S hS x₀)
    hmetric
    (metricCovDerivDerivativeIsRicciFlowInFrame_neg_two
      (M := M)
      (nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀)))



omit [SigmaCompactSpace M] in
theorem coordGammaRhsMd
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M) (t : Real) (x : M)
    (hx : x ∈ coordinateFrameSet (I := I) x₀)
    (i j k : CoordinateIdx (𝕜 := Real) E) :
    MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M =>
        christoffelEvolutionRHSInFrame
          (M := M) (coordInv (I := I) S x₀)
          (nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀))
          t y i j k) x := by
  classical
  unfold christoffelEvolutionRHSInFrame
  have hsum :
      MDifferentiableAt I 𝓘(Real, Real)
        (∑ l : CoordinateIdx (𝕜 := Real) E,
          fun y : M =>
            coordInv (I := I) S x₀ t y k l *
              christoffelVariationLoweredRHSInFrame
                (nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀))
                t y i j l) x := by
    refine MDifferentiableAt.sum (𝕜 := Real) (I := I) (M := M) (E' := Real)
      (z := x) (t := (Finset.univ : Finset (CoordinateIdx (𝕜 := Real) E)))
      (f := fun l y =>
        coordInv (I := I) S x₀ t y k l *
          christoffelVariationLoweredRHSInFrame
            (nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀))
            t y i j l) ?_
    intro l _
    have hg :
        MDifferentiableAt I 𝓘(Real, Real)
          (fun y : M => coordInv (I := I) S x₀ t y k l) x :=
      coordInvMdiffOn (I := I) S x₀ t x hx k l
    have h₁ :
        MDifferentiableAt I 𝓘(Real, Real)
          (fun y : M =>
            nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀)
              t y i j l) x :=
      coordNablaRegularityOn (I := I) S x₀ t x hx i j l
    have h₂ :
        MDifferentiableAt I 𝓘(Real, Real)
          (fun y : M =>
            nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀)
              t y j i l) x :=
      coordNablaRegularityOn (I := I) S x₀ t x hx j i l
    have h₃ :
        MDifferentiableAt I 𝓘(Real, Real)
          (fun y : M =>
            nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀)
              t y l i j) x :=
      coordNablaRegularityOn (I := I) S x₀ t x hx l i j
    have h := hg.mul (((h₁.neg).sub h₂).add h₃)
    change MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M => coordInv (I := I) S x₀ t y k l *
        christoffelVariationLoweredRHSInFrame
          (nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀))
          t y i j l) x at h
    exact h
  exact hsum.congr_of_eventuallyEq (by
    filter_upwards with y
    simp [Finset.sum_apply])

omit [SigmaCompactSpace M] in
private theorem coordDgSmAt
    [I.Boundaryless]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (x₀ : M) (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M)
    (hx : x ∈ coordinateFrameSet (I := I) x₀)
    (a i j : CoordinateIdx (𝕜 := Real) E) :
    ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M =>
        fderivWithin Real
          (DifferentialGeometry.Geometry.Connection.metricFlatModelInChartComponent
            (I := I) (S.metric p.1) x₀ i j)
          (Set.range I) (extChartAt I x₀ p.2)
          ((Module.finBasis Real E) a))
      ((t : Real), x) := by
  let frame := coordinateFrameAt (I := I) x₀
  let F : Real × M -> Real := fun p =>
    metricCompInFrame (I := I) S frame p.1 p.2 i j
  let X : (y : M) -> TangentSpace I y := frame a
  have hF :
      ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real)
        (∞ : WithTop ℕ∞) F ((t : Real), x) :=
    coordMetricSmoothAt (I := I) S hS x₀ t x hx i j
  have hX :
      ContMDiffAt I (I.prod 𝓘(Real, E))
        (∞ : WithTop ℕ∞) (T% X) x :=
    (coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffAt
      (coordinateFrameSet_open (I := I) x₀) hx a
  have hD :
      ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real)
        (∞ : WithTop ℕ∞)
        (fun p : Real × M =>
          mvfderiv (I := I) (fun y : M => F (p.1, y)) p.2 (X p.2))
        ((t : Real), x) :=
    contMDiffAt_partial_mvfderiv_apply_infty (I := I) (F := F) (X := X) hF hX
  have heq :
      (fun p : Real × M =>
        fderivWithin Real
          (DifferentialGeometry.Geometry.Connection.metricFlatModelInChartComponent
            (I := I) (S.metric p.1) x₀ i j)
          (Set.range I) (extChartAt I x₀ p.2)
          ((Module.finBasis Real E) a))
        =ᶠ[nhds ((t : Real), x)]
      fun p : Real × M =>
        mvfderiv (I := I) (fun y : M => F (p.1, y)) p.2 (X p.2) := by
    have hopen :
        IsOpen {p : Real × M | p.2 ∈ coordinateFrameSet (I := I) x₀} :=
      (coordinateFrameSet_open (I := I) x₀).preimage continuous_snd
    filter_upwards [hopen.mem_nhds hx] with p hp
    have hflat :=
      DifferentialGeometry.Geometry.Connection.metricFlatModelInChart_component_deriv_of_mem
        (I := I) (g := S.metric p.1) x₀ hp a i j
    simpa [F, X, frame, metricCompInFrame,
      ] using hflat
  exact hD.congr_of_eventuallyEq heq

omit [SigmaCompactSpace M] in
private theorem gammaRhsSm
    [I.Boundaryless]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (x₀ : M) (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M)
    (hx : x ∈ coordinateFrameSet (I := I) x₀)
    (i j k : CoordinateIdx (𝕜 := Real) E) :
    ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M =>
        DifferentialGeometry.Geometry.Connection.leviCivitaChristoffelModelRHS
          (I := I) (S.metric p.1) x₀ i j k (extChartAt I x₀ p.2))
      ((t : Real), x) := by
  classical
  unfold DifferentialGeometry.Geometry.Connection.leviCivitaChristoffelModelRHS
  refine contMDiffAt_const.mul ?_
  refine ContMDiffAt.sum fun l _ => ?_
  have hInv :
      ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M =>
          coordInv (I := I) S x₀ p.1 p.2 k l) ((t : Real), x) :=
    coordInvSmoothAt (I := I) S hS x₀ t x hx k l
  have hInv' :
      ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M =>
          (Module.finBasis Real E).coord k
            ((ContinuousLinearMap.inverse
                (DifferentialGeometry.Geometry.Connection.metricFlatModelInChart
                  (I := I) (S.metric p.1) x₀
                  (extChartAt I x₀ p.2)))
              (LinearMap.toContinuousLinearMap
                ((Module.finBasis Real E).coord l)))) ((t : Real), x) := by
    change ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M =>
        (Module.finBasis Real E).coord k
          ((ContinuousLinearMap.inverse
              (DifferentialGeometry.Geometry.Connection.metricFlatModelInChart
                (I := I) (S.metric p.1) x₀
                (extChartAt I x₀ p.2)))
            (LinearMap.toContinuousLinearMap
              ((Module.finBasis Real E).coord l)))) ((t : Real), x) at hInv
    exact hInv
  have h₁ := coordDgSmAt (I := I) S hS x₀ t x hx i j l
  have h₂ := coordDgSmAt (I := I) S hS x₀ t x hx j i l
  have h₃ := coordDgSmAt (I := I) S hS x₀ t x hx l i j
  exact hInv'.mul ((h₁.add h₂).sub h₃)

omit [SigmaCompactSpace M] in
theorem coordGammaSmoothInf
    [I.Boundaryless]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (x₀ : M) (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M)
    (hx : x ∈ coordinateFrameSet (I := I) x₀)
    (i j k : CoordinateIdx (𝕜 := Real) E) :
    ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M =>
        Connection.christoffelSymbolInFrame
          (S.connection p.1) (coordinateFrameAt (I := I) x₀)
          (coordinateFrameAt_isLocalFrame_one (I := I) x₀) p.2 i j k)
      ((t : Real), x) := by
  have hmodel := gammaRhsSm (I := I) S hS x₀ t x hx i j k
  have heq :
      (fun p : Real × M =>
        Connection.christoffelSymbolInFrame
          (S.connection p.1) (coordinateFrameAt (I := I) x₀)
          (coordinateFrameAt_isLocalFrame_one (I := I) x₀) p.2 i j k)
        =ᶠ[nhds ((t : Real), x)]
      fun p : Real × M =>
        DifferentialGeometry.Geometry.Connection.leviCivitaChristoffelModelRHS
          (I := I) (S.metric p.1) x₀ i j k (extChartAt I x₀ p.2) := by
    have hopen :
        IsOpen {p : Real × M | p.2 ∈ coordinateFrameSet (I := I) x₀} :=
      (coordinateFrameSet_open (I := I) x₀).preimage continuous_snd
    filter_upwards [hopen.mem_nhds hx] with p hp
    exact DifferentialGeometry.Geometry.Connection.coord_gamma_form (I := I) S x₀ p.1 hp i j k
  exact hmodel.congr_of_eventuallyEq heq

omit [SigmaCompactSpace M] in
theorem coordGammaSmoothAt
    [I.Boundaryless]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (x₀ : M) (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M)
    (hx : x ∈ coordinateFrameSet (I := I) x₀)
    (i j k : CoordinateIdx (𝕜 := Real) E) :
    ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) 2
      (fun p : Real × M =>
        Connection.christoffelSymbolInFrame
          (S.connection p.1) (coordinateFrameAt (I := I) x₀)
          (coordinateFrameAt_isLocalFrame_one (I := I) x₀) p.2 i j k)
      ((t : Real), x) := by
  exact (coordGammaSmoothInf (I := I) S hS x₀ t x hx i j k).of_le
    (WithTop.coe_le_coe.mpr le_top)

omit [SigmaCompactSpace M] in
theorem coordGammaMix
    [I.Boundaryless]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (x₀ : M)
    (hGamma :
      ChristoffelEvolutionEquationInFrameOn
        (I := I) S D (coordInv (I := I) S x₀)
        (coordinateFrameAt (I := I) x₀)
        (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
        (nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀))) :
    ChristoffelVariationMixedDerivativeInFrameOnRegular
      (I := I) S D (coordinateFrameAt (I := I) x₀)
      (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
      (christoffelEvolutionRHSInFrame
        (M := M) (coordInv (I := I) S x₀)
        (nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀))) := by
  intro i j k
  refine fixedBaseOnRegularityLocal
    (I := I) (timeSet := D.carrier) (regularSet := D.regular)
    (u := coordinateFrameSet (I := I) x₀)
    (F := fun s x =>
      Connection.christoffelSymbolInFrame
        (S.connection s) (coordinateFrameAt (I := I) x₀)
        (coordinateFrameAt_isLocalFrame_one (I := I) x₀) x i j k)
    (Ft := fun t x =>
      christoffelEvolutionRHSInFrame
        (M := M) (coordInv (I := I) S x₀)
        (nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀))
        t x i j k)
    (coordinateFrameSet_open (I := I) x₀) D.regular_subset
    (fun {_t} ht => D.regular_mem_nhds ht) ?_ ?_ ?_ ?_
  · intro t ht x hx
    exact coordGammaSmoothAt (I := I) S hS x₀ ⟨t, ht⟩ x hx i j k
  · intro s _hs x hx
    exact DifferentialGeometry.Geometry.Connection.coord_gamma_mdiff (I := I) S x₀ s x hx i j k
  · intro t _ht x hx
    exact coordGammaRhsMd (I := I) S x₀ t x hx i j k
  · intro t ht x hx
    exact hGamma ⟨t, ht⟩ x hx i j k

omit [SigmaCompactSpace M] in
theorem coordGammaBack
    [I.Boundaryless]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (x₀ : M) (T tau : Real)
    (ht : T - tau ∈ D.regular) (x : M)
    (hx : x ∈ coordinateFrameSet (I := I) x₀)
    (i j k : CoordinateIdx (𝕜 := Real) E) :
    HasDerivAt
      (fun s : Real ↦
        Connection.christoffelSymbolInFrame
          (S.connection (T - s)) (coordinateFrameAt (I := I) x₀)
          (coordinateFrameAt_isLocalFrame_one (I := I) x₀) x i j k)
      (-christoffelEvolutionRHSInFrame
        (M := M) (coordInv (I := I) S x₀)
        (nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀))
        (T - tau) x i j k)
      tau := by
  have hmetric := coordMetricMix (I := I) S hS x₀
    (coordMetricDeriv (I := I) S hS x₀)
  have hforward := coordGammaEvolution (I := I) S hS x₀ hmetric
    ⟨T - tau, ht⟩ x hx i j k
  have hforwardAt := hforward.hasDerivAt (D.regular_mem_nhds ht)
  have hsub : HasDerivAt (fun s : Real ↦ T - s) (-1) tau := by
    exact (hasDerivAt_id tau).const_sub T
  have hcomp := hforwardAt.comp tau hsub
  convert hcomp using 1
  · rfl
  · simp [mul_comm]

omit [SigmaCompactSpace M] in
theorem coordConnBack
    [I.Boundaryless]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (x₀ : M) (T tau : Real)
    (ht : T - tau ∈ D.regular) (x : M)
    (hx : x ∈ coordinateFrameSet (I := I) x₀)
    (i j l : CoordinateIdx (𝕜 := Real) E) :
    HasDerivAt
      (fun s : Real ↦
        connectionDiffLoweredInFrame (I := I) S
          (coordinateFrameAt (I := I) x₀)
          (T - s) (T - tau) (T - s) x i j l)
      (-christoffelVariationLoweredRHSInFrame
        (nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀))
        (T - tau) x i j l)
      tau := by
  let frame := coordinateFrameAt (I := I) x₀
  let N := nablaRicComp (I := I) S frame
  let metricDt : Real → M → CoordinateIdx (𝕜 := Real) E →
      CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E → Real :=
    fun t y d a b ↦ (-2 : Real) * N t y d a b
  have hmetric := coordMetricMix (I := I) S hS x₀
    (coordMetricDeriv (I := I) S hS x₀)
  have hdiff := variableMetricConnectionDiffDerivative_of_metricCovDeriv
    (I := I) S frame (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
    (coordinateFrameSet_open (I := I) x₀) metricDt N hmetric
    (metricCovDerivDerivativeIsRicciFlowInFrame_neg_two (M := M) N)
    ⟨T - tau, ht⟩ x hx i j l
  have hforwardAt := hdiff.hasDerivAt (D.regular_mem_nhds ht)
  have hsub : HasDerivAt (fun s : Real ↦ T - s) (-1) tau := by
    exact (hasDerivAt_id tau).const_sub T
  have hcomp := hforwardAt.comp tau hsub
  convert hcomp using 1
  · rfl
  · simp only [frame, N]
    ring

omit [SigmaCompactSpace M] in
theorem coordNab2At
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M) (t : Real)
    (d a i j : CoordinateIdx (𝕜 := Real) E) :
    coordNab2Ric (I := I) S x₀ t x₀ d a i j =
      ricciSecondCovDerivCompInFrame
        (I := I) S (coordinateFrameAt (I := I) x₀)
        (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
        (nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀))
        t x₀ d a i j := by
  rfl

omit [SigmaCompactSpace M] in
theorem coordNab2On
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M) :
    Nabla2RicciComponentsByConnectionInFrameOn
      (I := I) S (coordinateFrameAt (I := I) x₀)
      (coordinateFrameSet (I := I) x₀)
      (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
      (nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀))
      (coordNab2Ric (I := I) S x₀) := by
  intro t x _hx d a i j
  rfl

end CoordinateFrameRicciEvolution

end Components

end DifferentialGeometry.RicciFlow

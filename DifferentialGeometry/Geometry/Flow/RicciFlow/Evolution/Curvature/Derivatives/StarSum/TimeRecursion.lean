module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.HeatEquation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.StarSum.ResidualDecomposition
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Connection.Components

@[expose] public section

open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Coordinates.Connection
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaRicReal_frame
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) {x : M} {u : Set M}
    {Idx : Type*} [Finite Idx]
    (frame : Idx → (y : M) → TangentSpace I y)
    (hframe : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame u) (hu : IsOpen u) (hx : x ∈ u)
    (d a b : Idx) :
    nablaRicComp (I := I) S frame t x d a b = ricciCovDerivCompInFrame (I := I) S frame t x d a
      b := by
  let _ := (inferInstance : (Finite Idx))
  classical
  let := Fintype.ofFinite Idx
  have hcov :
      CovariantDerivative.ContMDiffCovariantDerivativeLocally
        (S.connection t) (∞ : WithTop ℕ∞) := by
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, metricCov] using
      metricCov_smooth (I := I) (M := M) (S.metric t)
  let derivs :=
    TensorNabla.Iterated.CanonicalSpatialDerivs0S.ofSmoothConnection
      (E := E) (H := H) (I := I) (M := M)
      (S.connection t) hcov (S.ricci t)
  let V : Fin 2 → (y : M) → TangentSpace I y :=
    fun q y => if q = 0 then frame a y else frame b y
  let X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x (frame d x)).choose
  have hX : X x = frame d x :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x (frame d x)).choose_spec
  have hframeAt (r : Idx) :
      ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
        (fun y : M => (⟨y, frame r y⟩ : TotalSpace E (TangentSpace I : M → Type _)))
        x :=
    hframe.contMDiffAt hu hx r
  have hV_at : ∀ q : Fin 2,
      ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
        (fun y : M => (⟨y, V q y⟩ : TotalSpace E (TangentSpace I : M → Type _)))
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
    fin_cases q <;> simp [V, DifferentialGeometry.Geometry.Curvature.vec2]
  have heval :=
    TensorNabla.Iterated.TotalNabla0SRealizes.eval_C1_slots (I := I) (s := 2)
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
        nablaRicComp (I := I) S frame t x d a b := by
    simp [nablaRicComp, derivs, TensorNabla.Iterated.CanonicalSpatialDerivs0S.ofSmoothConnection]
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
      fin_cases q <;> simp [Function.update, V, DifferentialGeometry.Geometry.Curvature.vec2]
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
      fin_cases q <;> simp [Function.update, V, DifferentialGeometry.Geometry.Curvature.vec2]
    rw [harg]
    simp
  rw [hleft, hfun] at heval
  rw [Fin.sum_univ_two, hterm0, hterm1] at heval
  simpa [ricciCovDerivCompInFrame, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
    using heval

omit [I.Boundaryless] in
omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
theorem ricciCovDeriv_trace_nablaRm
    [Module.Finite ℝ E]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) {x : M} {u : Set M}
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (frame : Idx → (y : M) → TangentSpace I y)
    (hframe : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame u) (hu : IsOpen u) (hx : x ∈ u)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hbasis : ∀ i, frame i x = basis i)
    (horth : ∀ i j : Idx,
      (S.metric t).inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (d a b : Idx) :
    ricciCovDerivCompInFrame (I := I) S frame t x d a b
      = ∑ e : Idx, DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t 1 x
          (vec5 (I := I) (frame d x) (frame e x) (frame a x) (frame b x) (frame e x)) := by
  classical
  have hcollapse : ∀ f : Idx → Idx → Real,
      (∑ i : Idx, ∑ j : Idx, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric i j * f i j) = ∑ e : Idx, f e e := by
    intro f
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric_apply_self, one_mul]
    · intro j _ hj
      rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric_eq_zero_of_ne (fun h => hj h.symm), zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hk : ∀ e : Idx,
      DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t 1 x
          (vec5 (I := I) (frame d x) (frame e x) (frame a x) (frame b x) (frame e x))
        = TensorNabla.Iterated.totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            4 (S.connection t) (S.rm04 t) x
            (vec5 (I := I) (frame d x) (frame e x) (frame a x) (frame b x) (frame e x)) := by
    intro e
    rw [DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_succ, TensorNabla.Iterated.totalNabla0S_apply, DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_zero]
  rw [← nablaRicReal_frame S t frame hframe hu hx d a b, nablaRicComp_apply]
  simp_rw [hk]
  simp only [hbasis]
  have hinv :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_identity_of_orthonormal (I := I) (S.metric t) basis horth
  have heq :=
    (DifferentialGeometry.Geometry.Curvature.Metric.levi_civita_bianchi_trace_identities (I := I) (S.metric t) basis DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric hinv).2.2
      (frame d x) (frame a x) (frame b x)
  simp only [hbasis] at heq
  exact heq.trans
    (hcollapse fun i j => TensorNabla.Iterated.totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      4 (S.connection t) (S.rm04 t) x
      (vec5 (I := I) (basis d) (basis i) (basis a) (basis b) (basis j)))

def lfBase
    {Idx : Type*}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (frame : Idx → (y : M) → TangentSpace I y) :
    Real → M → (Fin 4 → Idx) → Real :=
  fun s => frameComp0S (I := I) (S.rm04 s) frame

def lfChr
    {Idx : Type*}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (frame : Idx → (y : M) → TangentSpace I y) {u : Set M}
    (hframe : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame u) :
    Real → M → Idx → Idx → Idx → Real :=
  fun s y =>
    christoffelSymbolInFrame (S.connection s) frame hframe y

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] [IsManifold I 2 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
omit [IsManifold I 1 M] in
private theorem traceOrthoEq
    [Module.Finite ℝ E]
    (g : SmoothRiemannianMetric I M) {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx, g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    {s : ℕ}
    (T : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (s + 2) x)
    (tail : Fin s → TangentSpace I x) :
    metricTrace0S2TensorInBasis (I := I) basis (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) T tail
      = metricTraceFirstTwo0STensor (I := I) g T tail := by
  rw [metricTrace0S2TensorInBasis_apply, metricTraceFirstTwo0STensor_apply]
  exact metricTrace0S2InBasis_eq_metricTrace (I := I) g basis (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx))
    (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_identity_of_orthonormal (I := I) g basis horth) T tail

def gammaStarCost (k : ℕ) : Real :=
  9 * (12 + 3 * k)

def gammaStarField
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (k : ℕ) :
    DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + (k + 1)) :=
  (-1 : Real) •
      (∑ q : Fin (4 + k),
        starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic1 k q)) +
    (-1 : Real) •
      (∑ q : Fin (4 + k),
        starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic2 k q)) +
    ∑ q : Fin (4 + k),
      starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic3 k q)

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem gammaStarField_cost
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (k : ℕ)
    {Idx : Type*} [Fintype Idx] :
    StarSum2Cost (I := I) Idx S D t (k + 1)
      (gammaStarField (I := I) S t k)
      (rmGammaCost (Fintype.card Idx) k) := by
  classical
  let TA := ∑ q : Fin (4 + k), starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic1 k q)
  let TB := ∑ q : Fin (4 + k), starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic2 k q)
  let TC := ∑ q : Fin (4 + k), starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic3 k q)
  have hTA : StarSum2Cost (I := I) Idx S D t (k + 1) TA
      (∑ _q : Fin (4 + k), ((Fintype.card Idx : Real) ^ 2)) := by
    dsimp only [TA]
    refine starSum2Cost_sum (I := I) (Idx := Idx) (S := S) (t := t) Finset.univ
      (fun q => starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic1 k q))
      (fun _q => (Fintype.card Idx : Real) ^ 2) ?_
    intro q _
    exact StarSum2Cost.base (I := I) (Idx := Idx) (k + 1) 1 k 0 (sigmaRic1 k q)
  have hTB : StarSum2Cost (I := I) Idx S D t (k + 1) TB
      (∑ _q : Fin (4 + k), ((Fintype.card Idx : Real) ^ 2)) := by
    dsimp only [TB]
    refine starSum2Cost_sum (I := I) (Idx := Idx) (S := S) (t := t) Finset.univ
      (fun q => starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic2 k q))
      (fun _q => (Fintype.card Idx : Real) ^ 2) ?_
    intro q _
    exact StarSum2Cost.base (I := I) (Idx := Idx) (k + 1) 1 k 0 (sigmaRic2 k q)
  have hTC : StarSum2Cost (I := I) Idx S D t (k + 1) TC
      (∑ _q : Fin (4 + k), ((Fintype.card Idx : Real) ^ 2)) := by
    dsimp only [TC]
    refine starSum2Cost_sum (I := I) (Idx := Idx) (S := S) (t := t) Finset.univ
      (fun q => starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic3 k q))
      (fun _q => (Fintype.card Idx : Real) ^ 2) ?_
    intro q _
    exact StarSum2Cost.base (I := I) (Idx := Idx) (k + 1) 1 k 0 (sigmaRic3 k q)
  change StarSum2Cost (I := I) Idx S D t (k + 1)
    ((-1 : Real) • TA + (-1 : Real) • TB + TC)
    (rmGammaCost (Fintype.card Idx) k)
  convert ((hTA.smul (-1)).add (hTB.smul (-1))).add hTC using 1
  simp only [abs_neg, abs_one, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, rmGammaCost]
  push_cast
  ring

omit [I.Boundaryless] in
omit [FiniteDimensional Real E] in
omit [SigmaCompactSpace M] in
private theorem gammaStarU
    [Module.Finite ℝ E]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (k : ℕ)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {u : Set M}
    (frame : Idx → (y : M) → TangentSpace I y)
    (hframe : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame u) (hu : IsOpen u)
    (horthU : ∀ y : M, y ∈ u → ∀ i j : Idx,
      (S.metric t).inner y (frame i y) (frame j y) = if i = j then (1 : Real) else 0)
    (chrDt : Real → M → Idx → Idx → Idx → Real)
    (hchrIdU : ∀ y : M, y ∈ u → ∀ i j p : Idx,
      chrDt t y i j p =
        - ricciCovDerivCompInFrame (I := I) S frame t y i j p
        - ricciCovDerivCompInFrame (I := I) S frame t y j i p
        + ricciCovDerivCompInFrame (I := I) S frame t y p i j) :
    ∀ (y : M), y ∈ u → ∀ I0 : Fin (4 + (k + 1)) → Idx,
      covDerivStepDt (chrDt t y)
          (fun m : Fin (4 + k) → Idx =>
            DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k y (fun q => frame (m q) y)) I0
        = tensor0SComponent (I := I)
            (gammaStarField (I := I) S t k y) (fun i => frame i y) I0 := by
  classical
  let TA := ∑ q : Fin (4 + k), starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic1 k q)
  let TB := ∑ q : Fin (4 + k), starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic2 k q)
  let TC := ∑ q : Fin (4 + k), starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic3 k q)
  change ∀ (y : M), y ∈ u → ∀ I0 : Fin (4 + (k + 1)) → Idx,
    covDerivStepDt (chrDt t y)
        (fun m : Fin (4 + k) → Idx =>
          DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k y (fun q => frame (m q) y)) I0 =
      tensor0SComponent (I := I)
        (((-1 : Real) • TA + (-1 : Real) • TB + TC) y) (fun i => frame i y) I0
  · intro y hy I0
    have hbasis_y : ∀ i : Idx, frame i y = (hframe.toBasisAt hy) i :=
      fun i => (hframe.toBasisAt_coe hy i).symm
    have horth_y : ∀ i j : Idx,
        (S.metric t).inner y ((hframe.toBasisAt hy) i) ((hframe.toBasisAt hy) j)
          = if i = j then (1 : Real) else 0 := by
      intro i j
      rw [← hbasis_y i, ← hbasis_y j]
      exact horthU y hy i j
    have hbridge_y : ∀ d a b : Idx,
        ricciCovDerivCompInFrame (I := I) S frame t y d a b
          = ∑ e : Idx, DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t 1 y
              (vec5 (I := I) (frame d y) (frame e y) (frame a y) (frame b y) (frame e y)) :=
      fun d a b =>
        ricciCovDeriv_trace_nablaRm (I := I) S t frame hframe hu hy
          (hframe.toBasisAt hy) hbasis_y horth_y d a b
    have hLHS_y : ∀ I0' : Fin (4 + (k + 1)) → Idx,
        covDerivStepDt (chrDt t y)
            (fun m : Fin (4 + k) → Idx =>
              DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k y (fun q => (hframe.toBasisAt hy) (m q))) I0'
          = ∑ s : Fin (4 + k), ∑ p : Idx,
              (( - ∑ e : Idx, DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t 1 y
                    (vec5 (I := I) (frame (I0' 0) y) (frame e y)
                      (frame (Fin.tail I0' s) y) (frame p y) (frame e y)))
               - (∑ e : Idx, DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t 1 y
                    (vec5 (I := I) (frame (Fin.tail I0' s) y) (frame e y)
                      (frame (I0' 0) y) (frame p y) (frame e y)))
               + (∑ e : Idx, DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t 1 y
                    (vec5 (I := I) (frame p y) (frame e y)
                      (frame (I0' 0) y) (frame (Fin.tail I0' s) y) (frame e y))))
              * DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k y
                  (fun q => (hframe.toBasisAt hy) (Function.update (Fin.tail I0') s p q)) := by
      intro I0'
      simp only [covDerivStepDt]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p _ => ?_
      rw [hchrIdU y hy (I0' 0) (Fin.tail I0' s) p,
        hbridge_y (I0' 0) (Fin.tail I0' s) p,
        hbridge_y (Fin.tail I0' s) (I0' 0) p,
        hbridge_y p (I0' 0) (Fin.tail I0' s)]
    simp only [hbasis_y]
    rw [hLHS_y I0]
    have hDeq : ∀ (s : Fin (4 + k)) (p : Idx),
        (fun q' : Fin (4 + k) => (hframe.toBasisAt hy) (Function.update (Fin.tail I0) s p q')) =
          Function.update (fun p' : Fin (4 + k) => (hframe.toBasisAt hy) (I0 p'.succ)) s
            ((hframe.toBasisAt hy) p) := by
      intro s p
      funext q'
      rw [Function.update_apply, Function.update_apply]
      rcases eq_or_ne q' s with h | h
      · simp [h]
      · simp [h, Fin.tail]
    have hTAp : (TA y) (fun p => (hframe.toBasisAt hy) (I0 p)) =
        ∑ q : Fin (4 + k),
          (starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic1 k q) y)
            (fun p => (hframe.toBasisAt hy) (I0 p)) := by
      dsimp only [TA]
      let Sset : Finset (Fin (4 + k)) := Finset.univ
      change (((∑ q ∈ Sset,
          starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic1 k q)) :
          DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            (n := (∞ : WithTop ℕ∞)) (4 + (k + 1))) y) (fun p => (hframe.toBasisAt hy) (I0 p)) =
        ∑ q ∈ Sset,
          (starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic1 k q) y)
            (fun p => (hframe.toBasisAt hy) (I0 p))
      induction Sset using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          simp only [ContMDiffSection.coe_add, Pi.add_apply, add_apply]
          rw [ih]
    have hTBp : (TB y) (fun p => (hframe.toBasisAt hy) (I0 p)) =
        ∑ q : Fin (4 + k),
          (starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic2 k q) y)
            (fun p => (hframe.toBasisAt hy) (I0 p)) := by
      dsimp only [TB]
      let Sset : Finset (Fin (4 + k)) := Finset.univ
      change (((∑ q ∈ Sset,
          starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic2 k q)) :
          DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            (n := (∞ : WithTop ℕ∞)) (4 + (k + 1))) y) (fun p => (hframe.toBasisAt hy) (I0 p)) =
        ∑ q ∈ Sset,
          (starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic2 k q) y)
            (fun p => (hframe.toBasisAt hy) (I0 p))
      induction Sset using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          simp only [ContMDiffSection.coe_add, Pi.add_apply, add_apply]
          rw [ih]
    have hTCp : (TC y) (fun p => (hframe.toBasisAt hy) (I0 p)) =
        ∑ q : Fin (4 + k),
          (starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic3 k q) y)
            (fun p => (hframe.toBasisAt hy) (I0 p)) := by
      dsimp only [TC]
      let Sset : Finset (Fin (4 + k)) := Finset.univ
      change (((∑ q ∈ Sset,
          starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic3 k q)) :
          DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            (n := (∞ : WithTop ℕ∞)) (4 + (k + 1))) y) (fun p => (hframe.toBasisAt hy) (I0 p)) =
        ∑ q ∈ Sset,
          (starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic3 k q) y)
            (fun p => (hframe.toBasisAt hy) (I0 p))
      induction Sset using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          simp only [ContMDiffSection.coe_add, Pi.add_apply, add_apply]
          rw [ih]
    simp only [tensor0SComponent_apply, ContMDiffSection.coe_add, Pi.add_apply,
      add_apply, ContMDiffSection.coe_smul, Pi.smul_apply,
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.smul_apply, hTAp, hTBp, hTCp]
    rw [Finset.smul_sum, Finset.smul_sum]
    simp only [neg_one_smul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [slotRic1 (I := I) S t k s (hframe.toBasisAt hy) horth_y I0,
      slotRic2 (I := I) S t k s (hframe.toBasisAt hy) horth_y I0,
      slotRic3 (I := I) S t k s (hframe.toBasisAt hy) horth_y I0]
    simp only [hbasis_y, hDeq, Finset.sum_mul, sub_mul, add_mul, neg_mul,
      ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [show Fin.tail I0 s = I0 s.succ from rfl]
    ring

def resStarNext
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : Analysis.TimeInterval.RealTimeInterval.RegularTime D) (k : ℕ)
    (Tk : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + k)) :
    DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + (k + 1)) :=
  stNabla (I := I) S (t : Real) Tk +
    (-1 : Real) • commStarField (I := I) S t k +
    (-1 : Real) • gammaStarField (I := I) S (t : Real) k

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem resStarNext_cost
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (k : ℕ) (t : Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    {Idx : Type*} [Fintype Idx]
    (Tk : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + k))
    (hTk : StarSum2Cost (I := I) Idx S D (t : Real) k Tk
      (rmResidualCost (Fintype.card Idx) k)) :
    StarSum2Cost (I := I) Idx S D (t : Real) (k + 1)
      (resStarNext (I := I) S t k Tk)
      (rmResidualCost (Fintype.card Idx) (k + 1)) := by
  classical
  have hcomm := commStarField_cost (I := I) S t k (Idx := Idx)
  have hgamma := gammaStarField_cost (I := I) (D := D) S (t : Real) k (Idx := Idx)
  unfold resStarNext
  convert ((hTk.nabla).add (hcomm.smul (-1))).add (hgamma.smul (-1)) using 1
  simp only [abs_neg, abs_one, one_mul, rmResidualCost]

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem resStarNext_spec
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (k : ℕ) (t : Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {u : Set M}
    (frame : Idx → (y : M) → TangentSpace I y)
    (hframe : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame u)
    (hu : IsOpen u)
    (horthU : ∀ y : M, y ∈ u → ∀ i j : Idx,
      (S.metric (t : Real)).inner y (frame i y) (frame j y) = if i = j then (1 : Real) else 0)
    (baseDt : Real → M → (Fin 4 → Idx) → Real)
    (chrDt : Real → M → Idx → Idx → Idx → Real)
    (hrm : ∀ (y : M), y ∈ u → ∀ m : Fin 4 → Idx,
      HasDerivWithinAt (fun s : Real => lfBase (I := I) S frame s y m)
        (baseDt (t : Real) y m) D.carrier (t : Real))
    (hchr : ∀ (y : M), y ∈ u → ∀ i a p : Idx,
      HasDerivWithinAt (fun s : Real => lfChr (I := I) S frame hframe s y i a p)
        (chrDt (t : Real) y i a p) D.carrier (t : Real))
    (hchrId : ∀ (y : M), y ∈ u → ∀ i j p : Idx,
      chrDt (t : Real) y i j p =
        - ricciCovDerivCompInFrame (I := I) S frame (t : Real) y i j p
        - ricciCovDerivCompInFrame (I := I) S frame (t : Real) y j i p
        + ricciCovDerivCompInFrame (I := I) S frame (t : Real) y p i j)
    (hswap : ∀ (y : M), y ∈ u → ∀ (k' : ℕ) (d : Idx) (m : Fin (4 + k') → Idx),
      HasDerivWithinAt
        (fun s : Real =>
          mvfderiv (I := I)
            (fun z : M =>
              iteratedRmComp (I := I) frame (lfChr (I := I) S frame hframe)
                (lfBase (I := I) S frame) k' s z m) y (frame d y))
        (mvfderiv (I := I)
          (fun z : M =>
            iteratedRmCompDt (I := I) frame (lfChr (I := I) S frame hframe) chrDt
              (lfBase (I := I) S frame) baseDt k' (t : Real) z m) y (frame d y))
        D.carrier (t : Real))
    (Tk : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + k))
    (hTk : StarSum2Cost (I := I) Idx S D (t : Real) k Tk
      (rmResidualCost (Fintype.card Idx) k))
    (hIH : ∀ (y : M) (hy : y ∈ u) (I0 : Fin (4 + k) → Idx),
      HasDerivWithinAt
        (fun r : Real =>
          tensor0SComponent (I := I) (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S r k y)
            (fun i => frame i y) I0)
        (tensor0SComponent (I := I)
          (metricTrace0S2TensorInBasis (I := I) (hframe.toBasisAt hy)
              (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx))
              (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 2) y) + Tk y)
          (fun i => frame i y) I0)
        D.carrier (t : Real)) :
      StarSum2Cost (I := I) Idx S D (t : Real) (k + 1)
          (resStarNext (I := I) S t k Tk)
          (rmResidualCost (Fintype.card Idx) (k + 1)) ∧
      ∀ (y : M) (hy : y ∈ u) (I0 : Fin (4 + (k + 1)) → Idx),
        HasDerivWithinAt
          (fun r : Real =>
            tensor0SComponent (I := I) (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S r (k + 1) y)
              (fun i => frame i y) I0)
          (tensor0SComponent (I := I)
            (metricTrace0S2TensorInBasis (I := I) (hframe.toBasisAt hy)
                (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx))
                (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 1 + 2) y) +
              resStarNext (I := I) S t k Tk y)
            (fun i => frame i y) I0)
          D.carrier (t : Real) := by
  classical
  let Tcomm := commStarField (I := I) S t k
  have hTcomm : StarSum2Cost (I := I) Idx S D (t : Real) (k + 1) Tcomm
      (commStarCost (Fintype.card Idx) k) :=
    commStarField_cost (I := I) S t k
  let Tgamma := gammaStarField (I := I) S (t : Real) k
  have hTgamma : StarSum2Cost (I := I) Idx S D (t : Real) (k + 1) Tgamma
      (rmGammaCost (Fintype.card Idx) k) :=
    gammaStarField_cost (I := I) (D := D) S (t : Real) k
  have hgamma :=
    gammaStarU (I := I) S (t : Real) k frame hframe hu horthU chrDt hchrId
  change StarSum2Cost (I := I) Idx S D (t : Real) (k + 1)
        (stNabla (I := I) S (t : Real) Tk + (-1 : Real) • Tcomm + (-1 : Real) • Tgamma)
        (rmResidualCost (Fintype.card Idx) (k + 1)) ∧ _
  refine ⟨?_, ?_⟩
  · convert ((hTk.nabla).add (hTcomm.smul (-1))).add (hTgamma.smul (-1)) using 1
    simp only [abs_neg, abs_one, one_mul, rmResidualCost]
  · intro y hy I0
    have hLHSfun : (fun r : Real =>
          tensor0SComponent (I := I) (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S r (k + 1) y)
            (fun i => frame i y) I0)
        = (fun s : Real =>
          iteratedRmComp (I := I) frame (lfChr (I := I) S frame hframe)
            (lfBase (I := I) S frame) (k + 1) s y I0) := by
      funext s
      rw [show iteratedRmComp (I := I) frame (lfChr (I := I) S frame hframe)
            (lfBase (I := I) S frame) (k + 1) s y I0
          = DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S s (k + 1) y (frameTuple (I := I) frame y I0) from
        iteratedRmComp_eq_nablaKRm04Field_of_isLocalFrameOn (I := I) S s frame hframe hu (k + 1) hy I0]
      rfl
    have hderiv :=
      iteratedRmComp_hasDerivWithinAt (I := I) frame (lfChr (I := I) S frame hframe) chrDt
        (lfBase (I := I) S frame) baseDt y (hrm y hy) (hchr y hy) (hswap y hy) (k + 1) I0
    rw [hLHSfun]
    have hval :
        tensor0SComponent (I := I)
            (metricTrace0S2TensorInBasis (I := I) (hframe.toBasisAt hy)
                (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx))
                (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 1 + 2) y)
              + (stNabla (I := I) S (t : Real) Tk
                  + (-1 : Real) • Tcomm + (-1 : Real) • Tgamma) y)
            (fun i => frame i y) I0
          = iteratedRmCompDt (I := I) frame (lfChr (I := I) S frame hframe) chrDt
              (lfBase (I := I) S frame) baseDt (k + 1) (t : Real) y I0 := by
      have hmem : D.carrier ∈ nhds (t : Real) := D.regular_mem_nhds t.2
      have hfieldU : ∀ z, z ∈ u →
          (fun m : Fin (4 + k) → Idx =>
            iteratedRmCompDt (I := I) frame (lfChr (I := I) S frame hframe) chrDt
              (lfBase (I := I) S frame) baseDt k (t : Real) z m)
            = frameComp0S (I := I)
                (metricTraceFirstTwoField (I := I) (S.metric (t : Real))
                    (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 2)) + Tk) frame z := by
        intro z hz
        funext m
        have hfun_z : (fun s : Real =>
              iteratedRmComp (I := I) frame (lfChr (I := I) S frame hframe)
                (lfBase (I := I) S frame) k s z m)
            = (fun r : Real =>
              tensor0SComponent (I := I) (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S r k z)
                (fun i => frame i z) m) := by
          funext s
          rw [show iteratedRmComp (I := I) frame (lfChr (I := I) S frame hframe)
                (lfBase (I := I) S frame) k s z m
              = DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S s k z (frameTuple (I := I) frame z m) from
            iteratedRmComp_eq_nablaKRm04Field_of_isLocalFrameOn (I := I) S s frame hframe hu k hz m]
          rfl
        have hd1 := iteratedRmComp_hasDerivWithinAt (I := I) frame
          (lfChr (I := I) S frame hframe) chrDt (lfBase (I := I) S frame) baseDt z
          (hrm z hz) (hchr z hz) (hswap z hz) k m
        rw [hfun_z] at hd1
        have huniq := (hd1.hasDerivAt hmem).unique ((hIH z hz m).hasDerivAt hmem)
        have horth_z : ∀ i j : Idx,
            (S.metric (t : Real)).inner z ((hframe.toBasisAt hz) i) ((hframe.toBasisAt hz) j)
              = if i = j then (1 : Real) else 0 := by
          intro i j
          rw [hframe.toBasisAt_coe hz i, hframe.toBasisAt_coe hz j]
          exact horthU z hz i j
        rw [huniq, frameComp0S_apply]
        simp only [tensor0SComponent_apply, add_apply,
          ContMDiffSection.coe_add, Pi.add_apply, metricTraceFirstTwoField_apply]
        rw [traceOrthoEq (I := I) (S.metric (t : Real)) (hframe.toBasisAt hz) horth_z
          (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 2) z) (fun a => frame (m a) z)]
      have horth_y : ∀ i j : Idx,
          (S.metric (t : Real)).inner y ((hframe.toBasisAt hy) i) ((hframe.toBasisAt hy) j)
            = if i = j then (1 : Real) else 0 := by
        intro i j
        rw [hframe.toBasisAt_coe hy i, hframe.toBasisAt_coe hy j]
        exact horthU y hy i j
      have hgam : covDerivStepDt (chrDt (t : Real) y)
            (iteratedRmComp (I := I) frame (lfChr (I := I) S frame hframe)
              (lfBase (I := I) S frame) k (t : Real) y) I0
          = tensor0SComponent (I := I) (Tgamma y) (fun i => frame i y) I0 := by
        have hiter : (iteratedRmComp (I := I) frame (lfChr (I := I) S frame hframe)
              (lfBase (I := I) S frame) k (t : Real) y)
            = (fun m : Fin (4 + k) → Idx =>
                DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) k y (fun q => frame (m q) y)) := by
          funext m
          exact iteratedRmComp_eq_nablaKRm04Field_of_isLocalFrameOn (I := I) S (t : Real) frame hframe hu k hy m
        rw [hiter]
        exact hgamma y hy I0
      have hExtEq : (fun z : M =>
            iteratedRmCompDt (I := I) frame (lfChr (I := I) S frame hframe) chrDt
              (lfBase (I := I) S frame) baseDt k (t : Real) z)
          =ᶠ[nhds y] frameComp0S (I := I)
              (metricTraceFirstTwoField (I := I) (S.metric (t : Real))
                  (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 2)) + Tk) frame := by
        filter_upwards [hu.mem_nhds hy] with z hz
        exact hfieldU z hz
      have hcs : covDerivStepComp
            (frameDirectionalDerivatives (I := I) frame
              (fun z : M => iteratedRmCompDt (I := I) frame (lfChr (I := I) S frame hframe)
                chrDt (lfBase (I := I) S frame) baseDt k (t : Real) z) y)
            (lfChr (I := I) S frame hframe (t : Real) y)
            (iteratedRmCompDt (I := I) frame (lfChr (I := I) S frame hframe) chrDt
              (lfBase (I := I) S frame) baseDt k (t : Real) y) I0
          = tensor0SComponent (I := I)
              (stNabla (I := I) S (t : Real)
                (metricTraceFirstTwoField (I := I) (S.metric (t : Real))
                    (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 2)) + Tk) y)
              (fun i => frame i y) I0 := by
        have hframeEq : frameDirectionalDerivatives (I := I) frame
              (fun z : M => iteratedRmCompDt (I := I) frame (lfChr (I := I) S frame hframe) chrDt
                (lfBase (I := I) S frame) baseDt k (t : Real) z) y
            = frameDirectionalDerivatives (I := I) frame
                (frameComp0S (I := I)
                  (metricTraceFirstTwoField (I := I) (S.metric (t : Real))
                      (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 2)) + Tk) frame) y := by
          funext m d
          simp only [frameDirectionalDerivatives]
          exact DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.deriv_congr_nhds (I := I) (frame d y) (hExtEq.mono fun z hz => congrFun hz m)
        rw [hframeEq,
          show (iteratedRmCompDt (I := I) frame (lfChr (I := I) S frame hframe) chrDt
                (lfBase (I := I) S frame) baseDt k (t : Real) y)
              = frameComp0S (I := I)
                  (metricTraceFirstTwoField (I := I) (S.metric (t : Real))
                      (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 2)) + Tk) frame y from
            hfieldU y hy]
        exact covDerivStepComp_frameComp_eq (I := I) (S.connection (t : Real))
          (metricTraceFirstTwoField (I := I) (S.metric (t : Real))
              (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 2)) + Tk)
          (stNabla (I := I) S (t : Real)
            (metricTraceFirstTwoField (I := I) (S.metric (t : Real))
                (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 2)) + Tk))
          (stNabla_realizes (I := I) S (t : Real) _) frame hframe hu hy I0
      have hsplit : tensor0SComponent (I := I)
            (stNabla (I := I) S (t : Real)
              (metricTraceFirstTwoField (I := I) (S.metric (t : Real))
                  (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 2)) + Tk) y)
            (fun i => frame i y) I0
          = tensor0SComponent (I := I)
              (stNabla (I := I) S (t : Real)
                (metricTraceFirstTwoField (I := I) (S.metric (t : Real))
                    (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 2))) y)
              (fun i => frame i y) I0
            + tensor0SComponent (I := I) (stNabla (I := I) S (t : Real) Tk y)
                (fun i => frame i y) I0 := by
        rw [stNabla_add]
        simp [tensor0SComponent_apply]
      have hc' : tensor0SComponent (I := I)
            (metricTraceFirstTwo0STensor (I := I) (S.metric (t : Real))
              (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 3) y)) (fun i => frame i y) I0
          - tensor0SComponent (I := I)
            (TensorNabla.Iterated.totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (4 + k)
              (S.connection (t : Real))
              (metricTraceFirstTwoField (I := I) (S.metric (t : Real))
                (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 2))) y) (fun i => frame i y) I0
          = tensor0SComponent (I := I) (Tcomm y) (fun i => frame i y) I0 := by
        have hc := commStarField_spec (I := I) S t k y
          (hframe.toBasisAt hy) horth_y I0
        simpa only [tensor0SComponent_apply, hframe.toBasisAt_coe hy] using hc
      have htrace : tensor0SComponent (I := I)
            (metricTrace0S2TensorInBasis (I := I) (hframe.toBasisAt hy)
              (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx))
              (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 1 + 2) y)) (fun i => frame i y) I0
          = tensor0SComponent (I := I)
            (metricTraceFirstTwo0STensor (I := I) (S.metric (t : Real))
              (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 3) y)) (fun i => frame i y) I0 := by
        simp only [tensor0SComponent_apply]
        exact traceOrthoEq (I := I) (S.metric (t : Real)) (hframe.toBasisAt hy) horth_y
          (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 1 + 2) y) (fun a => frame (I0 a) y)
      have hLHS : tensor0SComponent (I := I)
            (metricTrace0S2TensorInBasis (I := I) (hframe.toBasisAt hy)
                (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx))
                (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 1 + 2) y)
              + (stNabla (I := I) S (t : Real) Tk + (-1 : Real) • Tcomm
                  + (-1 : Real) • Tgamma) y)
            (fun i => frame i y) I0
          = tensor0SComponent (I := I)
                (metricTrace0S2TensorInBasis (I := I) (hframe.toBasisAt hy)
                  (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx))
                  (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 1 + 2) y))
                (fun i => frame i y) I0
            + tensor0SComponent (I := I) (stNabla (I := I) S (t : Real) Tk y)
                (fun i => frame i y) I0
            + (-1 : Real) * tensor0SComponent (I := I) (Tcomm y) (fun i => frame i y) I0
            + (-1 : Real) * tensor0SComponent (I := I) (Tgamma y) (fun i => frame i y) I0 := by
        simp only [tensor0SComponent_apply]
        simp
        ring
      have hMfeval : tensor0SComponent (I := I)
            (stNabla (I := I) S (t : Real)
              (metricTraceFirstTwoField (I := I) (S.metric (t : Real))
                (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 2))) y) (fun i => frame i y) I0
          = tensor0SComponent (I := I)
            (TensorNabla.Iterated.totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (4 + k)
              (S.connection (t : Real))
              (metricTraceFirstTwoField (I := I) (S.metric (t : Real))
                (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 2))) y) (fun i => frame i y) I0 := rfl
      rw [hLHS, htrace, iteratedRmCompDt_succ, Pi.sub_apply, hcs, hgam, hsplit, hMfeval]
      linarith [hc']
    unfold resStarNext
    exact hderiv.congr_deriv hval.symm

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem resStarSucc
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (k : ℕ) (t : Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {u : Set M}
    (frame : Idx → (y : M) → TangentSpace I y)
    (hframe : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame u)
    (hu : IsOpen u)
    (horthU : ∀ y : M, y ∈ u → ∀ i j : Idx,
      (S.metric (t : Real)).inner y (frame i y) (frame j y) =
        if i = j then (1 : Real) else 0)
    (baseDt : Real → M → (Fin 4 → Idx) → Real)
    (chrDt : Real → M → Idx → Idx → Idx → Real)
    (hrm : ∀ (y : M), y ∈ u → ∀ m : Fin 4 → Idx,
      HasDerivWithinAt (fun s : Real => lfBase (I := I) S frame s y m)
        (baseDt (t : Real) y m) D.carrier (t : Real))
    (hchr : ∀ (y : M), y ∈ u → ∀ i a p : Idx,
      HasDerivWithinAt (fun s : Real => lfChr (I := I) S frame hframe s y i a p)
        (chrDt (t : Real) y i a p) D.carrier (t : Real))
    (hchrId : ∀ (y : M), y ∈ u → ∀ i j p : Idx,
      chrDt (t : Real) y i j p =
        - ricciCovDerivCompInFrame (I := I) S frame (t : Real) y i j p
        - ricciCovDerivCompInFrame (I := I) S frame (t : Real) y j i p
        + ricciCovDerivCompInFrame (I := I) S frame (t : Real) y p i j)
    (hswap : ∀ (y : M), y ∈ u → ∀ (k' : ℕ) (d : Idx)
        (m : Fin (4 + k') → Idx),
      HasDerivWithinAt
        (fun s : Real =>
          mvfderiv (I := I)
            (fun z : M =>
              iteratedRmComp (I := I) frame (lfChr (I := I) S frame hframe)
                (lfBase (I := I) S frame) k' s z m) y (frame d y))
        (mvfderiv (I := I)
          (fun z : M =>
            iteratedRmCompDt (I := I) frame (lfChr (I := I) S frame hframe) chrDt
              (lfBase (I := I) S frame) baseDt k' (t : Real) z m) y (frame d y))
        D.carrier (t : Real))
    (Tk : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + k))
    (hTk : StarSum2Cost (I := I) Idx S D (t : Real) k Tk
      (rmResidualCost (Fintype.card Idx) k))
    (hIH : ∀ (y : M) (hy : y ∈ u) (I0 : Fin (4 + k) → Idx),
      HasDerivWithinAt
        (fun r : Real =>
          tensor0SComponent (I := I) (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S r k y)
            (fun i => frame i y) I0)
        (tensor0SComponent (I := I)
          (metricTrace0S2TensorInBasis (I := I) (hframe.toBasisAt hy)
              (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx))
              (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 2) y) + Tk y)
          (fun i => frame i y) I0)
        D.carrier (t : Real)) :
    ∃ T : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) (4 + (k + 1)),
      StarSum2Cost (I := I) Idx S D (t : Real) (k + 1) T
          (rmResidualCost (Fintype.card Idx) (k + 1)) ∧
      ∀ (y : M) (hy : y ∈ u) (I0 : Fin (4 + (k + 1)) → Idx),
        HasDerivWithinAt
          (fun r : Real =>
            tensor0SComponent (I := I) (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S r (k + 1) y)
              (fun i => frame i y) I0)
          (tensor0SComponent (I := I)
            (metricTrace0S2TensorInBasis (I := I) (hframe.toBasisAt hy)
                (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx))
                (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 1 + 2) y) + T y)
            (fun i => frame i y) I0)
          D.carrier (t : Real) := by
  refine ⟨resStarNext (I := I) S t k Tk, ?_⟩
  exact resStarNext_spec (I := I) S k t frame hframe hu horthU
    baseDt chrDt hrm hchr hchrId hswap Tk hTk hIH

def resStarCost : ℕ → Real
  | 0 => 108
  | k + 1 => 2 * resStarCost k + commStarCost 3 k + gammaStarCost k

private theorem gammaCost_eq (k : ℕ) :
    gammaStarCost k = rmGammaCost 3 k := by
  norm_num [gammaStarCost, rmGammaCost]

private theorem resCost_eq (k : ℕ) :
    resStarCost k = rmResidualCost 3 k := by
  induction k with
  | zero => norm_num [resStarCost, rmResidualCost]
  | succ k ih =>
      simp only [resStarCost, rmResidualCost]
      rw [ih, gammaCost_eq]

open DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra in
omit [I.Boundaryless] in
omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
theorem exists_residualStarSum_with_cost_of_localFrame
    [Module.Finite ℝ E]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (k : ℕ) (t : Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    {u : Set M}
    (frame : Fin 3 → (y : M) → TangentSpace I y)
    (hframe : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame u)
    (hu : IsOpen u)
    (hdim : ∀ y : M, Module.finrank Real (TangentSpace I y) = 3)
    (horthU : ∀ y : M, y ∈ u → ∀ i j : Fin 3,
      (S.metric (t : Real)).inner y (frame i y) (frame j y) = if i = j then (1 : Real) else 0)
    (hbase : ∀ (y : M) (bas : Module.Basis (Fin 3) Real (TangentSpace I y))
        (_horth : ∀ i j : Fin 3,
          (S.metric (t : Real)).inner y (bas i) (bas j) = if i = j then (1 : Real) else 0)
        (I0 : Fin 4 → Fin 3),
        HasDerivWithinAt
          (fun r : Real => S.rm04 r y (fun p => bas (I0 p)))
          (tensor0SComponent (I := I)
              (metricTrace0S2TensorInBasis (I := I) bas (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin 3))
                (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) 2 y)) (fun i => bas i) I0
            + (-2 * (Bt (fun i j => S.ricciAt (t : Real) y (vec2 (I := I) (bas i) (bas j)))
                      (I0 0) (I0 1) (I0 2) (I0 3)
                    - Bt (fun i j => S.ricciAt (t : Real) y (vec2 (I := I) (bas i) (bas j)))
                      (I0 0) (I0 1) (I0 3) (I0 2)
                    + Bt (fun i j => S.ricciAt (t : Real) y (vec2 (I := I) (bas i) (bas j)))
                      (I0 0) (I0 2) (I0 1) (I0 3)
                    - Bt (fun i j => S.ricciAt (t : Real) y (vec2 (I := I) (bas i) (bas j)))
                      (I0 0) (I0 3) (I0 1) (I0 2))
                - drift (fun i j => S.ricciAt (t : Real) y (vec2 (I := I) (bas i) (bas j)))
                      (I0 0) (I0 1) (I0 2) (I0 3)))
          D.carrier (t : Real))
    (baseDt : Real → M → (Fin 4 → Fin 3) → Real)
    (chrDt : Real → M → Fin 3 → Fin 3 → Fin 3 → Real)
    (hrm : ∀ (y : M), y ∈ u → ∀ m : Fin 4 → Fin 3,
      HasDerivWithinAt (fun s : Real => lfBase (I := I) S frame s y m)
        (baseDt (t : Real) y m) D.carrier (t : Real))
    (hchr : ∀ (y : M), y ∈ u → ∀ i a p : Fin 3,
      HasDerivWithinAt (fun s : Real => lfChr (I := I) S frame hframe s y i a p)
        (chrDt (t : Real) y i a p) D.carrier (t : Real))
    (hchrId : ∀ (y : M), y ∈ u → ∀ i j p : Fin 3,
      chrDt (t : Real) y i j p =
        - ricciCovDerivCompInFrame (I := I) S frame (t : Real) y i j p
        - ricciCovDerivCompInFrame (I := I) S frame (t : Real) y j i p
        + ricciCovDerivCompInFrame (I := I) S frame (t : Real) y p i j)
    (hswap : ∀ (y : M), y ∈ u → ∀ (k' : ℕ) (d : Fin 3) (m : Fin (4 + k') → Fin 3),
      HasDerivWithinAt
        (fun s : Real =>
          mvfderiv (I := I)
            (fun z : M =>
              iteratedRmComp (I := I) frame (lfChr (I := I) S frame hframe)
                (lfBase (I := I) S frame)
                k' s z m) y (frame d y))
        (mvfderiv (I := I)
          (fun z : M =>
            iteratedRmCompDt (I := I) frame (lfChr (I := I) S frame hframe) chrDt
              (lfBase (I := I) S frame) baseDt k' (t : Real) z m) y (frame d y))
        D.carrier (t : Real)) :
    ∃ T : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) (4 + k),
      StarSum2Cost (I := I) (Fin 3) S D (t : Real) k T (resStarCost k) ∧
      ∀ (y : M) (hy : y ∈ u) (I0 : Fin (4 + k) → Fin 3),
        HasDerivWithinAt
          (fun r : Real =>
            tensor0SComponent (I := I) (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S r k y) (fun i => frame i y) I0)
          (tensor0SComponent (I := I)
            (metricTrace0S2TensorInBasis (I := I) (hframe.toBasisAt hy)
                (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin 3))
                (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 2) y) + T y)
            (fun i => frame i y) I0)
          D.carrier (t : Real) := by
  classical
  induction k with
  | zero =>
      refine ⟨e0Field (I := I) S (t : Real), ?_, fun y hy I0 => ?_⟩
      · simpa [resStarCost] using e0Field_cost (I := I) S (t : Real)
      obtain ⟨_, _, hcomp⟩ := residualStarSum_zero (I := I) S t hdim hbase
      have horthy : ∀ i j : Fin 3,
          (S.metric (t : Real)).inner y ((hframe.toBasisAt hy) i) ((hframe.toBasisAt hy) j)
            = if i = j then (1 : Real) else 0 := by
        intro i j
        rw [hframe.toBasisAt_coe hy i, hframe.toBasisAt_coe hy j]
        exact horthU y hy i j
      have hb := hcomp y (hframe.toBasisAt hy) horthy I0
      simpa only [hframe.toBasisAt_coe hy] using hb
  | succ k _ih =>
      obtain ⟨Tk, hTk, hIH⟩ := _ih
      have hTk' : StarSum2Cost (I := I) (Fin 3) S D (t : Real) k Tk
          (rmResidualCost (Fintype.card (Fin 3)) k) := by
        rw [Fintype.card_fin, ← resCost_eq]
        exact hTk
      obtain ⟨T, hT, hderiv⟩ :=
        resStarSucc (I := I) S k t frame hframe hu horthU baseDt chrDt
          hrm hchr hchrId hswap Tk hTk' hIH
      refine ⟨T, ?_, hderiv⟩
      rw [resCost_eq]
      simpa only [Fintype.card_fin] using hT

end DifferentialGeometry.RicciFlow

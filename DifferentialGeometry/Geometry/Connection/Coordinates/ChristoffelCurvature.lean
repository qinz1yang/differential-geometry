module

public import DifferentialGeometry.Geometry.Connection.LocalFrameRegularity
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Connection.Smooth
public import DifferentialGeometry.Geometry.Coordinates.Connection.Christoffel
public import DifferentialGeometry.Geometry.Coordinates.Frame.Coordinate
public import DifferentialGeometry.Geometry.Curvature.Riemann.RawFields
public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.MetricFlatBasis
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Connection.Christoffel
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.Christoffel
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear
public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.MetricFamilySmoothOn
public import DifferentialGeometry.Geometry.Geodesic.Equation.Basic

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Connection.Coordinates

open _root_.Bundle
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section CoordinateChristoffelCurvature

open DifferentialGeometry.Geometry.Coordinates

def christoffelCoordAt
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (x₀ : M) (i j k : CoordinateIdx (𝕜 := Real) E) : Real :=
  Connection.christoffelSymbolInFrame cov (coordinateFrameAt (I := I) x₀)
    (coordinateFrameAt_isLocalFrame_one (I := I) x₀) x₀ i j k

def christoffelCoordFun
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (x₀ : M) (i j k : CoordinateIdx (𝕜 := Real) E) (x : M) : Real :=
  Connection.christoffelSymbolInFrame cov (coordinateFrameAt (I := I) x₀)
    (coordinateFrameAt_isLocalFrame_one (I := I) x₀) x i j k

def christoffelCoordDerivAt
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (x₀ : M) (dir i j k : CoordinateIdx (𝕜 := Real) E) : Real :=
  mvfderiv (I := I) (christoffelCoordFun (I := I) cov x₀ i j k) x₀
    (coordinateFrameAt (I := I) x₀ dir x₀)

def christoffelCurvCoeffAt
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (x₀ : M) (i k j m : CoordinateIdx (𝕜 := Real) E) : Real :=
  christoffelCoordDerivAt (I := I) cov x₀ i k j m -
    christoffelCoordDerivAt (I := I) cov x₀ k i j m +
    (∑ a : CoordinateIdx (𝕜 := Real) E,
      christoffelCoordAt (I := I) cov x₀ k j a *
        christoffelCoordAt (I := I) cov x₀ i a m) -
    (∑ a : CoordinateIdx (𝕜 := Real) E,
      christoffelCoordAt (I := I) cov x₀ i j a *
        christoffelCoordAt (I := I) cov x₀ k a m)

theorem christoffelCoordAt_congr
    (D C : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x₀ : M) (i j k : CoordinateIdx (𝕜 := Real) E)
    (hDC : ∀ σ : (y : M) → TangentSpace I y,
      MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% σ) x₀ → D σ x₀ = C σ x₀) :
    christoffelCoordAt (I := I) D x₀ i j k =
      christoffelCoordAt (I := I) C x₀ i j k := by
  exact Connection.christoffelSymbolInFrame_congr D C _ _ x₀ i j k hDC
    (coordinateFrameAt_mdifferentiableAt (I := I) x₀ j)

theorem christoffelCoordFun_eventuallyEq
    (D C : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x₀ : M) (i j k : CoordinateIdx (𝕜 := Real) E)
    (hDC : ∀ (σ : (y : M) → TangentSpace I y) (y : M),
      MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% σ) y → D σ y = C σ y) :
    christoffelCoordFun (I := I) D x₀ i j k =ᶠ[nhds x₀]
      christoffelCoordFun (I := I) C x₀ i j k := by
  filter_upwards [(coordinateFrameSet_open (I := I) x₀).mem_nhds
    (coordinateFrameAt_mem (I := I) x₀)] with y hy
  exact Connection.christoffelSymbolInFrame_congr D C _ _ y i j k (fun σ => hDC σ y)
    (((coordinateFrameAt_isLocalFrame_one (I := I) x₀).contMDiffAt
      (coordinateFrameSet_open (I := I) x₀) hy j).mdifferentiableAt one_ne_zero)

theorem christoffelCoordDerivAt_congr
    (D C : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x₀ : M) (dir i j k : CoordinateIdx (𝕜 := Real) E)
    (hDC : ∀ (σ : (y : M) → TangentSpace I y) (y : M),
      MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% σ) y → D σ y = C σ y) :
    christoffelCoordDerivAt (I := I) D x₀ dir i j k =
      christoffelCoordDerivAt (I := I) C x₀ dir i j k := by
  have h := christoffelCoordFun_eventuallyEq D C x₀ i j k hDC
  unfold christoffelCoordDerivAt mvfderiv
  rw [h.mfderiv_eq, h.eq_of_nhds]
  rfl

theorem christoffelCurvCoeffAt_congr
    (D C : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x₀ : M) (i k j m : CoordinateIdx (𝕜 := Real) E)
    (hDC : ∀ (σ : (y : M) → TangentSpace I y) (y : M),
      MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% σ) y → D σ y = C σ y) :
    christoffelCurvCoeffAt (I := I) D x₀ i k j m =
      christoffelCurvCoeffAt (I := I) C x₀ i k j m := by
  unfold christoffelCurvCoeffAt
  simp only [christoffelCoordDerivAt_congr D C x₀ _ _ _ _ hDC,
    christoffelCoordAt_congr D C x₀ _ _ _ (fun σ => hDC σ x₀)]

private theorem covariantDerivative_coordFrame_coeff
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (x₀ : M) (V : (x : M) -> TangentSpace I x)
    (i m : CoordinateIdx (𝕜 := Real) E)
    (hV : MDiffAt (T% V) x₀)
    (hcoeff : ∀ a : CoordinateIdx (𝕜 := Real) E,
      MDifferentiableAt I 𝓘(Real, Real)
        (fun p : M =>
          (coordinateFrameAt_isLocalFrame_one (I := I) x₀).coeff a p (V p)) x₀) :
    (coordinateFrameAt_isLocalFrame_one (I := I) x₀).coeff m x₀
        ((cov V x₀) (coordinateFrameAt (I := I) x₀ i x₀)) =
      mvfderiv (I := I)
        (fun p : M =>
          (coordinateFrameAt_isLocalFrame_one (I := I) x₀).coeff m p (V p)) x₀
        (coordinateFrameAt (I := I) x₀ i x₀) +
        ∑ a : CoordinateIdx (𝕜 := Real) E,
          (coordinateFrameAt_isLocalFrame_one (I := I) x₀).coeff a x₀ (V x₀) *
            christoffelCoordAt (I := I) cov x₀ i a m := by
  classical
  let frame := coordinateFrameAt (I := I) x₀
  let hframe := coordinateFrameAt_isLocalFrame_one (I := I) x₀
  let z : CoordinateIdx (𝕜 := Real) E -> M -> Real :=
    fun a p => hframe.coeff a p (V p)
  let term : CoordinateIdx (𝕜 := Real) E -> (p : M) -> TangentSpace I p :=
    fun a => z a • frame a
  have hx₀ : x₀ ∈ coordinateFrameSet (I := I) x₀ :=
    coordinateFrameAt_mem (I := I) x₀
  have hframe_mdiff (a : CoordinateIdx (𝕜 := Real) E) :
      MDiffAt (T% (frame a)) x₀ :=
    coordinateFrameAt_mdifferentiableAt (I := I) x₀ a
  have hterm_diff (a : CoordinateIdx (𝕜 := Real) E) : MDiffAt (T% (term a)) x₀ := by
    exact (hcoeff a).smul_section (hframe_mdiff a)
  have hsum_diff : MDiffAt
      (T% ((Finset.univ : Finset (CoordinateIdx (𝕜 := Real) E)).sum term)) x₀ := by
    simpa using MDifferentiableAt.sum_section
      (s := (Finset.univ : Finset (CoordinateIdx (𝕜 := Real) E))) (t := term)
      (fun a _ => hterm_diff a)
  have hV_ev :
      V =ᶠ[nhds x₀]
        fun p : M => ∑ a : CoordinateIdx (𝕜 := Real) E, z a p • frame a p := by
    filter_upwards
      [(coordinateFrameSet_open (I := I) x₀).mem_nhds hx₀] with p hp
    change V p = ∑ a, hframe.coeff a p (V p) • frame a p
    exact hframe.coeff_sum_eq V hp
  have hcov_congr :
      cov V x₀ = cov ((Finset.univ : Finset (CoordinateIdx (𝕜 := Real) E)).sum term) x₀ :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hV hsum_diff
      (by simp) (by
        filter_upwards [hV_ev] with p hp
        calc
          V p = ∑ a, z a p • frame a p := hp
          _ = ∑ a, (z a • frame a) p := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rfl
          _ = ((Finset.univ : Finset (CoordinateIdx (𝕜 := Real) E)).sum term) p := by
            rw [Finset.sum_apply])
  have hcov_sum :
      (cov V x₀) (frame i x₀) =
        ∑ a : CoordinateIdx (𝕜 := Real) E,
          (mvfderiv (I := I) (z a) x₀ (frame i x₀) • frame a x₀ +
            z a x₀ • (cov (frame a) x₀) (frame i x₀)) := by
    calc
      (cov V x₀) (frame i x₀)
          = (cov ((Finset.univ : Finset (CoordinateIdx (𝕜 := Real) E)).sum term) x₀)
              (frame i x₀) := by
            rw [hcov_congr]
      _ = ∑ a : CoordinateIdx (𝕜 := Real) E, (cov (term a) x₀) (frame i x₀) := by
            exact covariantDerivative_finset_sum_tangent (I := I) cov
              (Finset.univ : Finset (CoordinateIdx (𝕜 := Real) E)) term (frame i x₀) hterm_diff
      _ = ∑ a : CoordinateIdx (𝕜 := Real) E,
            (mvfderiv (I := I) (z a) x₀ (frame i x₀) • frame a x₀ +
              z a x₀ • (cov (frame a) x₀) (frame i x₀)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            have hleib := congr($(cov.isCovariantDerivativeOnUniv.leibniz
              (σ := frame a) (g := z a) (x := x₀)
              (hframe_mdiff a) (hcoeff a)) (frame i x₀))
            simpa [term, z, Pi.smul_apply, add_comm] using hleib
  rw [hcov_sum]
  rw [map_sum]
  simp only [map_add, map_smul, smul_eq_mul]
  rw [Finset.sum_add_distrib]
  have hdiag :
      (∑ a : CoordinateIdx (𝕜 := Real) E,
          mvfderiv (I := I) (z a) x₀ (frame i x₀) *
            hframe.coeff m x₀ (frame a x₀)) =
        mvfderiv (I := I) (z m) x₀ (frame i x₀) := by
    have hcoeff_frame (a : CoordinateIdx (𝕜 := Real) E) :
        hframe.coeff m x₀ (frame a x₀) = if a = m then 1 else 0 := by
      rw [DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt_coeff_eq_toBasis_coord (I := I) x₀ (frame a x₀) m]
      rw [show frame a x₀ = coordinateFrameAtToBasis (I := I) x₀ a by
        simp [frame]]
      change ((coordinateFrameAtToBasis (I := I) x₀).repr
          ((coordinateFrameAtToBasis (I := I) x₀) a)) m =
        if a = m then 1 else 0
      by_cases ham : a = m
      · subst ham
        have hb := congrArg (fun f => f a)
          (Module.Basis.repr_self (coordinateFrameAtToBasis (I := I) x₀) a)
        simpa [coordinateFrameAt_toBasis_apply] using hb
      · have hb := congrArg (fun f => f m)
          (Module.Basis.repr_self (coordinateFrameAtToBasis (I := I) x₀) a)
        simpa [coordinateFrameAt_toBasis_apply, Finsupp.single_apply, ham] using hb
    rw [show
      (∑ a : CoordinateIdx (𝕜 := Real) E,
          mvfderiv (I := I) (z a) x₀ (frame i x₀) *
            hframe.coeff m x₀ (frame a x₀)) =
        ∑ a : CoordinateIdx (𝕜 := Real) E,
          (if a = m then mvfderiv (I := I) (z m) x₀ (frame i x₀) else 0) by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hcoeff_frame a]
        by_cases ham : a = m
        · subst ham
          simp
        · simp [ham]]
    simp
  have hconn :
      (∑ a : CoordinateIdx (𝕜 := Real) E,
          z a x₀ * hframe.coeff m x₀ ((cov (frame a) x₀) (frame i x₀))) =
        ∑ a : CoordinateIdx (𝕜 := Real) E,
          hframe.coeff a x₀ (V x₀) * christoffelCoordAt (I := I) cov x₀ i a m := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [z, christoffelCoordAt, frame]
  rw [hdiag, hconn]

private theorem coordinateFrame_covariantDeriv_contMDiffAt
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (x₀ : M) (k j : CoordinateIdx (𝕜 := Real) E) :
    ContMDiffAt I (I.prod 𝓘(Real, E)) (∞ : WithTop ℕ∞)
      (fun p : M =>
        (⟨p, (cov (coordinateFrameAt (I := I) x₀ j) p)
          (coordinateFrameAt (I := I) x₀ k p)⟩ :
          TotalSpace E (TangentSpace I : M -> Type _))) x₀ := by
  let u := coordinateFrameSet (I := I) x₀
  let frame := coordinateFrameAt (I := I) x₀
  have hu : IsOpen u := coordinateFrameSet_open (I := I) x₀
  have hx₀ : x₀ ∈ u := coordinateFrameAt_mem (I := I) x₀
  have hframe_j :
      CMDiff[u] ((∞ : WithTop ℕ∞) + 1) (T% (frame j)) := by
    exact ((coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffOn j).of_le
      (by simp)
  have hcov_j :
      ContMDiffOn I (I.prod 𝓘(Real, E →L[Real] E)) (∞ : WithTop ℕ∞)
        (fun p : M =>
          (⟨p, cov (frame j) p⟩ :
            TotalSpace (E →L[Real] E)
              (fun p : M => TangentSpace I p →L[Real] TangentSpace I p)))
        u := by
    simpa [u, frame] using (hcov hu).contMDiff hframe_j
  have hframe_k :
      CMDiff[u] (∞ : WithTop ℕ∞) (T% (frame k)) :=
    ((coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffOn k).of_le
      (by simp)
  have hW_on :
      ContMDiffOn I (I.prod 𝓘(Real, E)) (∞ : WithTop ℕ∞)
        (fun p : M =>
          (⟨p, (cov (frame j) p) (frame k p)⟩ :
            TotalSpace E (TangentSpace I : M -> Type _)))
        u := by
    simpa [frame] using hcov_j.clm_bundle_apply hframe_k
  simpa [u, frame] using (hW_on x₀ hx₀).contMDiffAt (hu.mem_nhds hx₀)


private theorem coordinateFrame_coeff_contMDiffAt_of_contMDiffAt
    (Z : (x : M) -> TangentSpace I x) {x₀ : M}
    (hZ : ContMDiffAt I (I.prod 𝓘(Real, E)) (∞ : WithTop ℕ∞)
      (fun y : M => (⟨y, Z y⟩ :
        TotalSpace E (TangentSpace I : M -> Type _))) x₀)
    (j : CoordinateIdx (𝕜 := Real) E) :
    ContMDiffAt I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
      (fun y : M =>
        (coordinateFrameAt_isLocalFrame_one (I := I) x₀).coeff j y (Z y)) x₀ := by
  let e := coordinateTrivializationAt (I := I) x₀
  have hx : x₀ ∈ e.baseSet := by
    simp [e, coordinateTrivializationAt]
  have hcoeff :=
    contMDiffAt_localFrameCoeff
      (I := I) (V := TangentSpace I) (e := e)
      (b := Module.finBasis Real E) (s := Z)
      (k := (∞ : WithTop ℕ∞)) hx hZ j
  change ContMDiffAt I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
    (fun y => (Trivialization.localFrameCoeff I
      (trivializationAt E (TangentSpace I) x₀) (Module.finBasis ℝ E) j y) (Z y)) x₀
  exact hcoeff


end CoordinateChristoffelCurvature

end DifferentialGeometry.Geometry.Connection.Coordinates

namespace DifferentialGeometry.Geometry.Connection

open _root_.Bundle
open scoped _root_.Manifold ContDiff BigOperators
open DifferentialGeometry.Geometry.Coordinates
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem connectionRiemannCurvatureField_coordFrame_eq_christoffel
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (x₀ : M) (i k j : CoordinateIdx (𝕜 := Real) E) :
    connectionRiemannCurvatureField (I := I) cov
        (coordinateFrameAt (I := I) x₀ i)
        (coordinateFrameAt (I := I) x₀ k)
        (coordinateFrameAt (I := I) x₀ j) x₀ =
      ∑ m : CoordinateIdx (𝕜 := Real) E,
        Coordinates.christoffelCurvCoeffAt (I := I) cov x₀ i k j m •
          coordinateFrameAt (I := I) x₀ m x₀ := by
  classical
  let frame := coordinateFrameAt (I := I) x₀
  let hframe := coordinateFrameAt_isLocalFrame_one (I := I) x₀
  let Vkj : (x : M) -> TangentSpace I x :=
    fun p => (cov (frame j) p) (frame k p)
  let Vij : (x : M) -> TangentSpace I x :=
    fun p => (cov (frame j) p) (frame i p)
  have hVkj_smooth :
      ContMDiffAt I (I.prod 𝓘(Real, E)) (∞ : WithTop ℕ∞)
        (fun p : M =>
          (⟨p, Vkj p⟩ : TotalSpace E (TangentSpace I : M -> Type _))) x₀ := by
    simpa [Vkj, frame] using
      Coordinates.coordinateFrame_covariantDeriv_contMDiffAt (I := I) cov hcov x₀ k j
  have hVij_smooth :
      ContMDiffAt I (I.prod 𝓘(Real, E)) (∞ : WithTop ℕ∞)
        (fun p : M =>
          (⟨p, Vij p⟩ : TotalSpace E (TangentSpace I : M -> Type _))) x₀ := by
    simpa [Vij, frame] using
      Coordinates.coordinateFrame_covariantDeriv_contMDiffAt (I := I) cov hcov x₀ i j
  have hVkj : MDiffAt (T% Vkj) x₀ :=
    hVkj_smooth.mdifferentiableAt (by simp)
  have hVij : MDiffAt (T% Vij) x₀ :=
    hVij_smooth.mdifferentiableAt (by simp)
  have hcoeff_kj (a : CoordinateIdx (𝕜 := Real) E) :
      MDifferentiableAt I 𝓘(Real, Real)
        (fun p : M => hframe.coeff a p (Vkj p)) x₀ :=
    (Coordinates.coordinateFrame_coeff_contMDiffAt_of_contMDiffAt (I := I) Vkj
      hVkj_smooth a).mdifferentiableAt (by simp)
  have hcoeff_ij (a : CoordinateIdx (𝕜 := Real) E) :
      MDifferentiableAt I 𝓘(Real, Real)
        (fun p : M => hframe.coeff a p (Vij p)) x₀ :=
    (Coordinates.coordinateFrame_coeff_contMDiffAt_of_contMDiffAt (I := I) Vij
      hVij_smooth a).mdifferentiableAt (by simp)
  have hcov_i (m : CoordinateIdx (𝕜 := Real) E) :=
    Coordinates.covariantDerivative_coordFrame_coeff (I := I) cov x₀ Vkj i m hVkj
      hcoeff_kj
  have hcov_k (m : CoordinateIdx (𝕜 := Real) E) :=
    Coordinates.covariantDerivative_coordFrame_coeff (I := I) cov x₀ Vij k m hVij
      hcoeff_ij
  have hbracket :
      (cov (frame j) x₀) (VectorField.mlieBracket I (frame i) (frame k) x₀) = 0 := by
    rw [coordinateFrameAt_bracket_zero (I := I) x₀ i k]
    simp
  calc
    (connectionRiemannCurvatureField (I := I) cov (frame i) (frame k) (frame j)) x₀
        = (cov Vkj x₀) (frame i x₀) - (cov Vij x₀) (frame k x₀) := by
          simp [connectionRiemannCurvatureField,
            DifferentialGeometry.Geometry.Curvature.connectionRiemannCurvatureField, Vkj, Vij,
              frame, hbracket]
    _ = ∑ m : CoordinateIdx (𝕜 := Real) E,
          Coordinates.christoffelCurvCoeffAt (I := I) cov x₀ i k j m • frame m x₀ := by
          have hx₀ : x₀ ∈ coordinateFrameSet (I := I) x₀ :=
            coordinateFrameAt_mem (I := I) x₀
          rw [show
            (cov Vkj x₀) (frame i x₀) - (cov Vij x₀) (frame k x₀) =
              ∑ m : CoordinateIdx (𝕜 := Real) E,
                hframe.coeff m x₀
                  ((cov Vkj x₀) (frame i x₀) - (cov Vij x₀) (frame k x₀)) •
                  frame m x₀ by
            simpa [frame, hframe] using
              (hframe.coeff_sum_eq
                (fun _ : M => (cov Vkj x₀) (frame i x₀) -
                  (cov Vij x₀) (frame k x₀)) hx₀)]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [map_sub]
          rw [hcov_i m, hcov_k m]
          unfold Coordinates.christoffelCurvCoeffAt
          unfold Coordinates.christoffelCoordDerivAt
          unfold Coordinates.christoffelCoordFun
          unfold Connection.christoffelSymbolInFrame
          congr 1
          have hVkj_coeff (a : CoordinateIdx (𝕜 := Real) E) :
              hframe.coeff a x₀ (Vkj x₀) =
                Coordinates.christoffelCoordAt (I := I) cov x₀ k j a := by
            simp [Vkj, Coordinates.christoffelCoordAt, frame]
          have hVij_coeff (a : CoordinateIdx (𝕜 := Real) E) :
              hframe.coeff a x₀ (Vij x₀) =
                Coordinates.christoffelCoordAt (I := I) cov x₀ i j a := by
            simp [Vij, Coordinates.christoffelCoordAt, frame]
          simp_rw [hVkj_coeff, hVij_coeff]
          simp [Vkj, Vij]
          ring


end DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.Geometry.Connection

open Set Filter _root_.Bundle
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Coordinates
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Topology _root_.Manifold ContDiff BigOperators

section ChristoffelCoeff

variable {E1 : Type*} [NormedAddCommGroup E1] [NormedSpace ℝ E1]
variable {H1 : Type*} [TopologicalSpace H1] {I1 : ModelWithCorners ℝ E1 H1}
variable {M1 : Type*} [TopologicalSpace M1] [ChartedSpace H1 M1] [IsManifold I1 ∞ M1]

theorem christoffel_coeff_eq_basis_repr
    {Idx : Type*} {frame : Idx → (y : M1) → TangentSpace I1 y} {u : Set M1}
    (hframe : IsLocalFrameOn I1 E1 (1 : WithTop ℕ∞) frame u)
    (basisOf : (p : M1) → Module.Basis Idx ℝ (TangentSpace I1 p))
    {x : M1} (hbasis : ∀ᶠ p in 𝓝 x, ∀ a, basisOf p a = frame a p)
    (hx : x ∈ u) (w : TangentSpace I1 x) (p : Idx) :
    hframe.coeff p x w = (basisOf x).repr w p := by
  have hb : hframe.toBasisAt hx = basisOf x := by
    ext k
    rw [IsLocalFrameOn.toBasisAt_coe]
    exact (hbasis.self_of_nhds k).symm
  rw [IsLocalFrameOn.coeff_apply_of_mem hframe hx (fun _ : M1 => w) p]
  rw [hb]


end ChristoffelCoeff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

omit [CompleteSpace E] in
theorem chartCoord_comp_differentiableWithinAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : F → E} {J : Set F} {t : F}
    (i : Fin (Module.finrank ℝ E)) (hX : DifferentiableWithinAt ℝ X J t) :
    DifferentiableWithinAt ℝ (fun s => chartCoord (E := E) i (X s)) J t := by
  set L : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord i) with hLdef
  have hLapply : ∀ v : E, L v = chartCoord (E := E) i v := by
    intro v
    rw [hLdef]
    simp only [LinearMap.coe_toContinuousLinearMap']
    rfl
  have h3 : DifferentiableWithinAt ℝ (fun s => L (X s)) J t :=
    L.differentiableAt.comp_differentiableWithinAt (x := t) (f := X) hX
  exact h3.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun s => hLapply (X s)))
    (hLapply (X t))

omit [CompleteSpace E] [TopologicalSpace H] in
theorem hasDerivWithinAt_chartCoord_comp {P : ℝ → E} {P' : E} {J : Set ℝ} {t : ℝ}
    (hP : HasDerivWithinAt P P' J t) (i : Fin (Module.finrank ℝ E)) :
    HasDerivWithinAt (fun r => chartCoord (E := E) i (P r)) (chartCoord (E := E) i P') J t := by
  set L : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord i) with hLdef
  have hLapply : ∀ v : E, L v = chartCoord (E := E) i v := by
    intro v
    rw [hLdef]
    simp only [LinearMap.coe_toContinuousLinearMap']
    rfl
  have h := L.hasFDerivAt.comp_hasDerivWithinAt t hP
  simpa only [Function.comp_def, hLapply] using h

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] in
theorem coord_gamma_form
    [I.Boundaryless]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M) (s : Real) {x : M}
    (hx : x ∈ coordinateFrameSet (I := I) x₀)
    (i j k : CoordinateIdx (𝕜 := Real) E) :
    Connection.christoffelSymbolInFrame
        (S.connection s) (coordinateFrameAt (I := I) x₀)
        (coordinateFrameAt_isLocalFrame_one (I := I) x₀) x i j k =
      DifferentialGeometry.Geometry.Connection.leviCivitaChristoffelModelRHS
        (I := I) (S.metric s) x₀ i j k (extChartAt I x₀ x) := by
  simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection] using
    (DifferentialGeometry.Geometry.Connection.leviCivitaChristoffelModelRHS_eq_christoffel_of_mem
      (I := I) (g := S.metric s) x₀ hx i j k).symm

omit [SigmaCompactSpace M] [T2Space M] in
theorem coord_gamma_mdiff
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M) (s : Real) (x : M)
    (hx : x ∈ coordinateFrameSet (I := I) x₀)
    (i j k : CoordinateIdx (𝕜 := Real) E) :
    MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M =>
        Connection.christoffelSymbolInFrame
          (S.connection s) (coordinateFrameAt (I := I) x₀)
          (coordinateFrameAt_isLocalFrame_one (I := I) x₀) y i j k) x := by
  let e := coordinateTrivializationAt (I := I) x₀
  let b := Module.finBasis Real E
  have hcont :
      ContMDiffAt I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun y : M =>
          e.localFrameCoeff I b k y
            ((DifferentialGeometry.Geometry.Connection.leviCivitaConnection
                (I := I) (S.metric s) (e.localFrame b j) y)
              (e.localFrame b i y))) x := by
    simpa [e, b] using
      DifferentialGeometry.Geometry.Connection.lc_christoffel_contMDiffAt
        (I := I) (e := coordinateTrivializationAt (I := I) x₀)
        (b := Module.finBasis Real E) (g := S.metric s)
        (x := x) hx i j k
  have hmdiff := hcont.mdifferentiableAt (by simp)
  have heq :
      (fun y : M =>
        Connection.christoffelSymbolInFrame
          (S.connection s) (coordinateFrameAt (I := I) x₀)
          (coordinateFrameAt_isLocalFrame_one (I := I) x₀) y i j k)
        =ᶠ[nhds x]
      fun y : M =>
        e.localFrameCoeff I b k y
          ((DifferentialGeometry.Geometry.Connection.leviCivitaConnection
              (I := I) (S.metric s) (e.localFrame b j) y)
            (e.localFrame b i y)) := by
    filter_upwards [(coordinateFrameSet_open (I := I) x₀).mem_nhds hx] with y hy
    have hye : y ∈ e.baseSet := by
      simpa [e, coordinateFrameSet, coordinateTrivializationAt] using hy
    have hye' : y ∈ (coordinateTrivializationAt (I := I) x₀).baseSet := by
      simpa [e] using hye
    let hframe := coordinateFrameAt_isLocalFrame_one (I := I) x₀
    have hbasis :
        hframe.toBasisAt hy =
          e.basisAt b hye := by
      ext r
      rw [IsLocalFrameOn.toBasisAt_coe]
      simpa [hframe, e, b, coordinateFrameAt] using
        (Bundle.Trivialization.localFrame_apply_of_mem_baseSet e b
          (i := r) hye)
    simp only [Connection.christoffelSymbolInFrame, coordinateFrameAt,
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, e, b]
    let V : (z : M) -> TangentSpace I z :=
      fun z =>
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection
            (I := I) (S.metric s) (e.localFrame b j) z)
          (e.localFrame b i z)
    change
      hframe.coeff k y (V y) =
        e.localFrameCoeff I b k y (V y)
    rw [hframe.coeff_apply_of_mem hy V k]
    rw [Bundle.Trivialization.localFrameCoeff_apply_of_mem_baseSet
      (I := I) e b hye V k]
    rw [hbasis]
  exact hmdiff.congr_of_eventuallyEq heq.symm

section SmoothContraction

variable [I.Boundaryless]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] [IsManifold I 1 M] in
theorem contDiffWithinAt_chartChristoffelOnE_comp
    {D : Analysis.TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g)
    {J : Set ℝ} (hJreg : J ⊆ D.regular) (hJun : UniqueDiffOn ℝ J)
    {β : M} {Φ : ℝ × ℝ → E} {z : ℝ × ℝ} (hz : z ∈ (univ : Set ℝ) ×ˢ J)
    (hΦ : ContDiffWithinAt ℝ ∞ Φ ((univ : Set ℝ) ×ˢ J) z)
    (hΦint : Φ z ∈ interior (extChartAt I β).target)
    (i j k : Fin (Module.finrank ℝ E)) :
    ContDiffWithinAt ℝ ∞
      (fun q : ℝ × ℝ => ChartBridge.Christoffel.chartChristoffel (I := I) (g q.2) β i j k (Φ q))
      ((univ : Set ℝ) ×ˢ J) z := by
  have hWc : ((univ : Set ℝ) ×ˢ J) ∈ 𝓝[((univ : Set ℝ) ×ˢ J)] z := self_mem_nhdsWithin
  set Uset : Set (ℝ × ℝ) := ((univ : Set ℝ) ×ˢ J) ∩ Φ ⁻¹' interior (extChartAt I β).target
    with hUset
  have hcw : ContinuousWithinAt Φ ((univ : Set ℝ) ×ˢ J) z := hΦ.continuousWithinAt
  have hV : Φ ⁻¹' (interior (extChartAt I β).target : Set E) ∈ 𝓝[((univ : Set ℝ) ×ˢ J)] z :=
    hcw.preimage_mem_nhdsWithin (isOpen_interior.mem_nhds hΦint)
  have hcont : ContDiffWithinAt ℝ ∞
      (fun p : ℝ × E => ChartBridge.Christoffel.chartChristoffel (I := I) (g p.1) β i j k p.2)
      (J ×ˢ interior (extChartAt I β).target) (z.2, Φ z) :=
    (DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn.chartChristoffelOnE_contDiffOn (I := I) (D := D)
      (g_fam := g) hG hJreg hJun β i j k).contDiffWithinAt ⟨hz.2, hΦint⟩
  have hψ : ContDiffWithinAt ℝ ∞ (fun q : ℝ × ℝ => (q.2, Φ q)) Uset z :=
    (contDiffWithinAt_snd (𝕜 := ℝ) (s := Uset) (p := z) :
      ContDiffWithinAt ℝ ∞ (fun q : ℝ × ℝ => q.2) Uset z).prodMk
      (hΦ.mono (t := Uset) (by rw [hUset]; exact Set.inter_subset_left))
  have hmaps : MapsTo (fun q : ℝ × ℝ => (q.2, Φ q)) Uset
      (J ×ˢ interior (extChartAt I β).target) :=
    fun q hq => ⟨hq.1.2, hq.2⟩
  have hcomp := hcont.comp z hψ hmaps
  refine hcomp.mono_of_mem_nhdsWithin ?_
  rw [hUset]
  simpa only [Set.inter_comm] using Filter.inter_mem hV hWc

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] [IsManifold I 1 M] in
theorem contDiffWithinAt_chartChristoffelContraction
    {D : Analysis.TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g)
    {J : Set ℝ} (hJreg : J ⊆ D.regular) (hJun : UniqueDiffOn ℝ J)
    {β : M} {P Q Φ : ℝ × ℝ → E} {z : ℝ × ℝ} (hz : z ∈ (univ : Set ℝ) ×ˢ J)
    (hP : ContDiffWithinAt ℝ ∞ P ((univ : Set ℝ) ×ˢ J) z)
    (hQ : ContDiffWithinAt ℝ ∞ Q ((univ : Set ℝ) ×ˢ J) z)
    (hΦ : ContDiffWithinAt ℝ ∞ Φ ((univ : Set ℝ) ×ˢ J) z)
    (hΦint : Φ z ∈ interior (extChartAt I β).target) :
    ContDiffWithinAt ℝ ∞
      (fun q : ℝ × ℝ => chartChristoffelContraction (I := I) (g q.2) β (P q) (Q q) (Φ q))
      ((univ : Set ℝ) ×ˢ J) z := by
  have hsum : ContDiffWithinAt ℝ ∞
      (fun q : ℝ × ℝ => ∑ k : Fin (Module.finrank ℝ E),
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          ChartBridge.Christoffel.chartChristoffel (I := I) (g q.2) β i j k (Φ q) *
            chartCoord (E := E) i (P q) * chartCoord (E := E) j (Q q)) •
        DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k)
      ((univ : Set ℝ) ×ˢ J) z := by
    refine ContDiffWithinAt.sum (s := Finset.univ) (fun k _ => ?_)
    refine ContDiffWithinAt.smul_const ?_ (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k)
    refine ContDiffWithinAt.sum (s := Finset.univ) (fun i _ => ?_)
    refine ContDiffWithinAt.sum (s := Finset.univ) (fun j _ => ?_)
    have hPi : ContDiffWithinAt ℝ ∞ (fun q : ℝ × ℝ => chartCoord (E := E) i (P q))
        ((univ : Set ℝ) ×ˢ J) z := by
      have h1 : ContDiffWithinAt ℝ ∞
          (fun q : ℝ × ℝ =>
            DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear.chartCoordCLM E i (P q))
          ((univ : Set ℝ) ×ˢ J) z :=
        hP.continuousLinearMap_comp
          (DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear.chartCoordCLM E i)
      refine h1.congr (fun q _ => ?_) ?_
      · simp only [DifferentialGeometry.Geometry.Metric.Coordinates.chartCoordCLM_apply,
          chartCoord_def, Module.Basis.equivFun_apply]
      · simp only [DifferentialGeometry.Geometry.Metric.Coordinates.chartCoordCLM_apply,
          chartCoord_def, Module.Basis.equivFun_apply]
    have hQj : ContDiffWithinAt ℝ ∞ (fun q : ℝ × ℝ => chartCoord (E := E) j (Q q))
        ((univ : Set ℝ) ×ˢ J) z := by
      have h1 : ContDiffWithinAt ℝ ∞
          (fun q : ℝ × ℝ =>
            DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear.chartCoordCLM E j (Q q))
          ((univ : Set ℝ) ×ˢ J) z :=
        hQ.continuousLinearMap_comp
          (DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear.chartCoordCLM E j)
      refine h1.congr (fun q _ => ?_) ?_
      · simp only [DifferentialGeometry.Geometry.Metric.Coordinates.chartCoordCLM_apply,
          chartCoord_def, Module.Basis.equivFun_apply]
      · simp only [DifferentialGeometry.Geometry.Metric.Coordinates.chartCoordCLM_apply,
          chartCoord_def, Module.Basis.equivFun_apply]
    exact (((contDiffWithinAt_chartChristoffelOnE_comp (I := I) (D := D) (g := g) hG
      hJreg hJun hz hΦ hΦint i j k).mul
        hPi).mul hQj)
  refine hsum.congr (fun q _ => ?_) ?_
  · exact (chartChristoffelContraction_def (I := I) (g q.2) β (P q) (Q q) (Φ q)).symm
  · exact (chartChristoffelContraction_def (I := I) (g z.2) β (P z) (Q z) (Φ z)).symm

end SmoothContraction

end DifferentialGeometry.Geometry.Connection

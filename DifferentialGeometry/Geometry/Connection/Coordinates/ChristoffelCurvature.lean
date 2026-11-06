module

public import DifferentialGeometry.Geometry.Connection.LocalFrameRegularity
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Connection.Smooth
public import DifferentialGeometry.Geometry.Coordinates.Connection.Christoffel
public import DifferentialGeometry.Geometry.Coordinates.Frame.Coordinate
public import DifferentialGeometry.Geometry.Curvature.Riemann.RawFields

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section CoordinateChristoffelCurvature

open DifferentialGeometry.Tensor.Coordinates

def christoffelCoordAt
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (x₀ : M) (i j k : CoordinateIdx (𝕜 := Real) E) : Real :=
  christoffelSymbolInFrame cov (coordinateFrameAt (I := I) x₀)
    (coordinateFrameAt_isLocalFrame_one (I := I) x₀) x₀ i j k

def christoffelCoordFun
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (x₀ : M) (i j k : CoordinateIdx (𝕜 := Real) E) (x : M) : Real :=
  christoffelSymbolInFrame cov (coordinateFrameAt (I := I) x₀)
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
  exact christoffelSymbolInFrame_congr D C _ _ x₀ i j k hDC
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
  exact christoffelSymbolInFrame_congr D C _ _ y i j k (fun σ => hDC σ y)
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
      rw [DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_coeff_eq_toBasis_coord (I := I) x₀ (frame a x₀) m]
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

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Connection

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators
open DifferentialGeometry.Tensor.Coordinates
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
        christoffelCurvCoeffAt (I := I) cov x₀ i k j m •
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
      coordinateFrame_covariantDeriv_contMDiffAt (I := I) cov hcov x₀ k j
  have hVij_smooth :
      ContMDiffAt I (I.prod 𝓘(Real, E)) (∞ : WithTop ℕ∞)
        (fun p : M =>
          (⟨p, Vij p⟩ : TotalSpace E (TangentSpace I : M -> Type _))) x₀ := by
    simpa [Vij, frame] using
      coordinateFrame_covariantDeriv_contMDiffAt (I := I) cov hcov x₀ i j
  have hVkj : MDiffAt (T% Vkj) x₀ :=
    hVkj_smooth.mdifferentiableAt (by simp)
  have hVij : MDiffAt (T% Vij) x₀ :=
    hVij_smooth.mdifferentiableAt (by simp)
  have hcoeff_kj (a : CoordinateIdx (𝕜 := Real) E) :
      MDifferentiableAt I 𝓘(Real, Real)
        (fun p : M => hframe.coeff a p (Vkj p)) x₀ :=
    (coordinateFrame_coeff_contMDiffAt_of_contMDiffAt (I := I) Vkj
      hVkj_smooth a).mdifferentiableAt (by simp)
  have hcoeff_ij (a : CoordinateIdx (𝕜 := Real) E) :
      MDifferentiableAt I 𝓘(Real, Real)
        (fun p : M => hframe.coeff a p (Vij p)) x₀ :=
    (coordinateFrame_coeff_contMDiffAt_of_contMDiffAt (I := I) Vij
      hVij_smooth a).mdifferentiableAt (by simp)
  have hcov_i (m : CoordinateIdx (𝕜 := Real) E) :=
    covariantDerivative_coordFrame_coeff (I := I) cov x₀ Vkj i m hVkj
      hcoeff_kj
  have hcov_k (m : CoordinateIdx (𝕜 := Real) E) :=
    covariantDerivative_coordFrame_coeff (I := I) cov x₀ Vij k m hVij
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
          christoffelCurvCoeffAt (I := I) cov x₀ i k j m • frame m x₀ := by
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
          unfold christoffelCurvCoeffAt
          unfold christoffelCoordDerivAt
          unfold christoffelCoordFun
          unfold christoffelSymbolInFrame
          congr 1
          have hVkj_coeff (a : CoordinateIdx (𝕜 := Real) E) :
              hframe.coeff a x₀ (Vkj x₀) =
                christoffelCoordAt (I := I) cov x₀ k j a := by
            simp [Vkj, christoffelCoordAt, frame]
          have hVij_coeff (a : CoordinateIdx (𝕜 := Real) E) :
              hframe.coeff a x₀ (Vij x₀) =
                christoffelCoordAt (I := I) cov x₀ i j a := by
            simp [Vij, christoffelCoordAt, frame]
          simp_rw [hVkj_coeff, hVij_coeff]
          simp [Vkj, Vij]
          ring


end DifferentialGeometry.Geometry.Connection

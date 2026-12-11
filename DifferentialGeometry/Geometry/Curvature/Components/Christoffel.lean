module

public import DifferentialGeometry.Geometry.Curvature.Components.Basic
public import DifferentialGeometry.Geometry.Curvature.Sections.Connection
public import DifferentialGeometry.Geometry.Connection.Coordinates.ChristoffelCurvature

@[expose] public section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
variable {x : M}

section CoordinateChristoffelCurvature

open DifferentialGeometry.Geometry.Coordinates

def christoffelRicciCoeffAt
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (x₀ : M) (i j : CoordinateIdx (𝕜 := Real) E) : Real :=
  ∑ k : CoordinateIdx (𝕜 := Real) E,
    Connection.Coordinates.christoffelCurvCoeffAt (I := I) cov x₀ k i j k

theorem christoffelRicciCoeffAt_eq
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (x₀ : M) (i j : CoordinateIdx (𝕜 := Real) E) :
    christoffelRicciCoeffAt (I := I) cov x₀ i j =
      (∑ k : CoordinateIdx (𝕜 := Real) E,
        Connection.Coordinates.christoffelCoordDerivAt (I := I) cov x₀ k i j k) -
      (∑ k : CoordinateIdx (𝕜 := Real) E,
        Connection.Coordinates.christoffelCoordDerivAt (I := I) cov x₀ i k j k) +
      (∑ k : CoordinateIdx (𝕜 := Real) E,
        ∑ a : CoordinateIdx (𝕜 := Real) E,
          Connection.Coordinates.christoffelCoordAt (I := I) cov x₀ i j a *
            Connection.Coordinates.christoffelCoordAt (I := I) cov x₀ k a k) -
      (∑ k : CoordinateIdx (𝕜 := Real) E,
        ∑ a : CoordinateIdx (𝕜 := Real) E,
          Connection.Coordinates.christoffelCoordAt (I := I) cov x₀ k j a *
            Connection.Coordinates.christoffelCoordAt (I := I) cov x₀ i a k) := by
  classical
  simp [christoffelRicciCoeffAt, Connection.Coordinates.christoffelCurvCoeffAt,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

def ConnectionCurvatureCoordAt
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (x₀ : M) : Prop :=
  ∀ i k j : CoordinateIdx (𝕜 := Real) E,
    (connectionRiemannCurvatureField (I := I) cov
      (coordinateFrameAt (I := I) x₀ i)
      (coordinateFrameAt (I := I) x₀ k)
      (coordinateFrameAt (I := I) x₀ j)) x₀ =
        ∑ m : CoordinateIdx (𝕜 := Real) E,
          Connection.Coordinates.christoffelCurvCoeffAt (I := I) cov x₀ i k j m •
            coordinateFrameAt (I := I) x₀ m x₀

private theorem coordinateFrame_covariantDeriv_mdiffAt_one
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (1 : WithTop ℕ∞))
    (x₀ : M) (k j : CoordinateIdx (𝕜 := Real) E) :
    MDiffAt
      (T% (fun p : M =>
        (cov (coordinateFrameAt (I := I) x₀ j) p)
          (coordinateFrameAt (I := I) x₀ k p))) x₀ := by
  let u := coordinateFrameSet (I := I) x₀
  let frame := coordinateFrameAt (I := I) x₀
  have hu : IsOpen u := coordinateFrameSet_open (I := I) x₀
  have hx₀ : x₀ ∈ u := coordinateFrameAt_mem (I := I) x₀
  have hframe_j :
      CMDiff[u] ((1 : WithTop ℕ∞) + 1) (T% (frame j)) := by
    exact ((coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffOn j).of_le
      (by
        change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
        exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hcov_j :
      ContMDiffOn I (I.prod 𝓘(Real, E →L[Real] E)) (1 : WithTop ℕ∞)
        (fun p : M =>
          (⟨p, cov (frame j) p⟩ :
            TotalSpace (E →L[Real] E)
              (fun p : M => TangentSpace I p →L[Real] TangentSpace I p)))
        u := by
    simpa [u, frame] using (hcov hu).contMDiff hframe_j
  have hframe_k :
      CMDiff[u] (1 : WithTop ℕ∞) (T% (frame k)) :=
    ((coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffOn k).of_le
      (by norm_num)
  have hW_on :
      ContMDiffOn I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
        (fun p : M =>
          (⟨p, (cov (frame j) p) (frame k p)⟩ :
          TotalSpace E (TangentSpace I : M -> Type _)))
        u := by
    simpa [frame] using hcov_j.clm_bundle_apply hframe_k
  exact ((hW_on x₀ hx₀).contMDiffAt (hu.mem_nhds hx₀)).mdifferentiableAt
    (by norm_num)

theorem christoffelCoordFun_mdiffAt_one
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (1 : WithTop ℕ∞))
    (x₀ : M) (i j k : CoordinateIdx (𝕜 := Real) E) :
    MDifferentiableAt I 𝓘(Real, Real)
      (Connection.Coordinates.christoffelCoordFun (I := I) cov x₀ i j k) x₀ := by
  let e := coordinateTrivializationAt (I := I) x₀
  let b := Module.finBasis Real E
  let frame := coordinateFrameAt (I := I) x₀
  let Z : (x : M) -> TangentSpace I x :=
    fun p => (cov (frame j) p) (frame i p)
  have hx : x₀ ∈ e.baseSet := by
    simp [e, coordinateTrivializationAt]
  have hZ : MDiffAt (T% Z) x₀ := by
    simpa [Z, frame] using
      coordinateFrame_covariantDeriv_mdiffAt_one (I := I) cov hcov x₀ i j
  have hcoeff :=
    mdifferentiableAt_localFrameCoeff
      (I := I) (e := e) (b := b) hx hZ k
  change MDifferentiableAt I 𝓘(Real, Real)
    (fun x => (Trivialization.localFrameCoeff I
      (trivializationAt E (TangentSpace I) x₀) (Module.finBasis ℝ E) k x)
      ((cov (coordinateFrameAt (I := I) x₀ j) x)
        (coordinateFrameAt (I := I) x₀ i x))) x₀
  exact hcoeff

theorem connection_curvature_coord_of_christoffel
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (x₀ : M) :
    ConnectionCurvatureCoordAt (I := I) cov x₀ := by
  intro i k j
  exact DifferentialGeometry.Geometry.Connection.connectionRiemannCurvatureField_coordFrame_eq_christoffel
    (I := I) cov hcov x₀ i k j

omit [Fintype Idx] [DecidableEq Idx] in
theorem connectionCurvatureCoordAt_congr
    (D C : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hD : CovariantDerivative.ContMDiffCovariantDerivativeLocally D ∞)
    (hC : CovariantDerivative.ContMDiffCovariantDerivativeLocally C ∞)
    (x₀ : M) : ConnectionCurvatureCoordAt D x₀ ↔ ConnectionCurvatureCoordAt C x₀ := by
  exact iff_of_true (connection_curvature_coord_of_christoffel D hD x₀)
    (connection_curvature_coord_of_christoffel C hC x₀)

omit [FiniteDimensional ℝ E] in
private theorem smoothSections_cov_apply_mdiffAt
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (1 : WithTop ℕ∞))
    (X Y : SmoothTangentSection (I := I) (M := M)) (x : M) :
    MDiffAt (T% (fun p : M => (cov (fun q : M => Y q) p) (X p))) x := by
  exact (CovariantDerivative.smoothSections_cov_contMDiffAt_one
    (𝕜 := Real) (I := I) cov hcov X Y x).mdifferentiableAt
      (by norm_num)

private theorem connectionRiemannCurvatureField_eq_smooth_of_coordFrame
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (1 : WithTop ℕ∞))
    {x₀ : M} (i k j : CoordinateIdx (𝕜 := Real) E)
    (Xs Ys Zs : SmoothTangentSection (I := I) (M := M))
    (hX : (fun p : M => Xs p) =ᶠ[nhds x₀] coordinateFrameAt (I := I) x₀ i)
    (hY : (fun p : M => Ys p) =ᶠ[nhds x₀] coordinateFrameAt (I := I) x₀ k)
    (hZ : (fun p : M => Zs p) =ᶠ[nhds x₀] coordinateFrameAt (I := I) x₀ j) :
    connectionRiemannCurvatureField (I := I) cov
        (coordinateFrameAt (I := I) x₀ i)
        (coordinateFrameAt (I := I) x₀ k)
        (coordinateFrameAt (I := I) x₀ j) x₀ =
      connectionRiemannCurvatureField (I := I) cov
        (fun p : M => Xs p) (fun p : M => Ys p) (fun p : M => Zs p) x₀ := by
  classical
  let Xc : (p : M) -> TangentSpace I p := coordinateFrameAt (I := I) x₀ i
  let Yc : (p : M) -> TangentSpace I p := coordinateFrameAt (I := I) x₀ k
  let Zc : (p : M) -> TangentSpace I p := coordinateFrameAt (I := I) x₀ j
  have hX' : Xc =ᶠ[nhds x₀] fun p : M => Xs p := by
    simpa [Xc] using hX.symm
  have hY' : Yc =ᶠ[nhds x₀] fun p : M => Ys p := by
    simpa [Yc] using hY.symm
  have hZ' : Zc =ᶠ[nhds x₀] fun p : M => Zs p := by
    simpa [Zc] using hZ.symm
  have hXx : Xc x₀ = Xs x₀ := hX'.self_of_nhds
  have hYx : Yc x₀ = Ys x₀ := hY'.self_of_nhds
  have hbr :
      VectorField.mlieBracket I Xc Yc x₀ =
        VectorField.mlieBracket I (fun p : M => Xs p) (fun p : M => Ys p) x₀ := by
    exact hX'.mlieBracket_vectorField_eq (I := I) hY'
  have hZ_at :
      cov Zc x₀ = cov (fun p : M => Zs p) x₀ := by
    exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (by simpa [Zc] using coordinateFrameAt_mdifferentiableAt (I := I) x₀ j)
      (Zs.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      (by simp) hZ'
  have hx₀ : x₀ ∈ coordinateFrameSet (I := I) x₀ :=
    coordinateFrameAt_mem (I := I) x₀
  have hinnerY :
      (fun p : M => (cov Zc p) (Yc p)) =ᶠ[nhds x₀]
        (fun p : M => (cov (fun q : M => Zs q) p) (Ys p)) := by
    rcases mem_nhds_iff.mp (hZ' : {p : M | Zc p = Zs p} ∈ nhds x₀) with
      ⟨U, hUsub, hUopen, hxU⟩
    filter_upwards [hUopen.mem_nhds hxU, hY',
      (coordinateFrameSet_open (I := I) x₀).mem_nhds hx₀] with p hpU hYp hpFrame
    have hZp : Zc =ᶠ[nhds p] fun q : M => Zs q :=
      Filter.eventuallyEq_of_mem (hUopen.mem_nhds hpU) fun q hq => hUsub hq
    have hZc_md : MDiffAt (T% Zc) p := by
      exact ((coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffAt
        (coordinateFrameSet_open (I := I) x₀) hpFrame j).mdifferentiableAt (by simp)
    have hcovp :
        cov Zc p = cov (fun q : M => Zs q) p := by
      exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        hZc_md (Zs.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
        (by simp) hZp
    rw [hcovp, hYp]
  have hinnerX :
      (fun p : M => (cov Zc p) (Xc p)) =ᶠ[nhds x₀]
        (fun p : M => (cov (fun q : M => Zs q) p) (Xs p)) := by
    rcases mem_nhds_iff.mp (hZ' : {p : M | Zc p = Zs p} ∈ nhds x₀) with
      ⟨U, hUsub, hUopen, hxU⟩
    filter_upwards [hUopen.mem_nhds hxU, hX',
      (coordinateFrameSet_open (I := I) x₀).mem_nhds hx₀] with p hpU hXp hpFrame
    have hZp : Zc =ᶠ[nhds p] fun q : M => Zs q :=
      Filter.eventuallyEq_of_mem (hUopen.mem_nhds hpU) fun q hq => hUsub hq
    have hZc_md : MDiffAt (T% Zc) p := by
      exact ((coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffAt
        (coordinateFrameSet_open (I := I) x₀) hpFrame j).mdifferentiableAt (by simp)
    have hcovp :
        cov Zc p = cov (fun q : M => Zs q) p := by
      exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        hZc_md (Zs.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
        (by simp) hZp
    rw [hcovp, hXp]
  have hcovZY :
      cov (fun p : M => (cov Zc p) (Yc p)) x₀ =
        cov (fun p : M => (cov (fun q : M => Zs q) p) (Ys p)) x₀ := by
    exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (by
        simpa [Zc, Yc] using
          coordinateFrame_covariantDeriv_mdiffAt_one (I := I) cov hcov x₀ k j)
      (smoothSections_cov_apply_mdiffAt (I := I) cov hcov Ys Zs x₀)
      (by simp) hinnerY
  have hcovZX :
      cov (fun p : M => (cov Zc p) (Xc p)) x₀ =
        cov (fun p : M => (cov (fun q : M => Zs q) p) (Xs p)) x₀ := by
    exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (by
        simpa [Zc, Xc] using
          coordinateFrame_covariantDeriv_mdiffAt_one (I := I) cov hcov x₀ i j)
      (smoothSections_cov_apply_mdiffAt (I := I) cov hcov Xs Zs x₀)
      (by simp) hinnerX
  have hXval : coordinateFrameAt (I := I) x₀ i x₀ = Xs x₀ := by
    simpa [Xc] using hXx
  have hYval : coordinateFrameAt (I := I) x₀ k x₀ = Ys x₀ := by
    simpa [Yc] using hYx
  simp only [connectionRiemannCurvatureField,
    DifferentialGeometry.Geometry.Curvature.connectionRiemannCurvatureField]
  rw [hcovZY, hcovZX, hZ_at, hbr]
  rw [hXval, hYval]

theorem eval_eq_christoffelCurvCoord
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (1 : WithTop ℕ∞))
    (Rm13 : Tensor13Section (I := I) (M := M))
    (x₀ : M)
    (alpha :
      TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x₀)
    (hRm : rm13RealizesConnection (I := I) cov Rm13)
    (hcurv : ConnectionCurvatureCoordAt (I := I) cov x₀)
    (i k j : CoordinateIdx (𝕜 := Real) E) :
    Rm13 x₀ alpha
        (vec3 (coordinateFrameAt (I := I) x₀ i x₀)
          (coordinateFrameAt (I := I) x₀ k x₀)
          (coordinateFrameAt (I := I) x₀ j x₀)) =
      ∑ m : CoordinateIdx (𝕜 := Real) E,
        Connection.Coordinates.christoffelCurvCoeffAt (I := I) cov x₀ i k j m *
          alpha (fun _ : Fin 1 => coordinateFrameAt (I := I) x₀ m x₀) := by
  classical
  let frame := coordinateFrameAt (I := I) x₀
  let hframe := coordinateFrameAt_isLocalFrame (I := I) x₀
  obtain ⟨s', hs'⟩ := hframe.exists_contMDiffSection_eqOn_nhd
    (coordinateFrameSet_open (I := I) x₀) (coordinateFrameAt_mem (I := I) x₀)
  let Xs : SmoothTangentSection (I := I) (M := M) := s' i
  let Ys : SmoothTangentSection (I := I) (M := M) := s' k
  let Zs : SmoothTangentSection (I := I) (M := M) := s' j
  have hXnear : (fun p : M => Xs p) =ᶠ[nhds x₀] frame i := by
    filter_upwards [hs'] with p hp
    exact hp i
  have hYnear : (fun p : M => Ys p) =ᶠ[nhds x₀] frame k := by
    filter_upwards [hs'] with p hp
    exact hp k
  have hZnear : (fun p : M => Zs p) =ᶠ[nhds x₀] frame j := by
    filter_upwards [hs'] with p hp
    exact hp j
  have hXx : Xs x₀ = frame i x₀ := hXnear.self_of_nhds
  have hYx : Ys x₀ = frame k x₀ := hYnear.self_of_nhds
  have hZx : Zs x₀ = frame j x₀ := hZnear.self_of_nhds
  have hcurv_smooth :
      connectionRiemannCurvatureField (I := I) cov
          (fun p : M => Xs p) (fun p : M => Ys p) (fun p : M => Zs p) x₀ =
        connectionRiemannCurvatureField (I := I) cov
          (frame i) (frame k) (frame j) x₀ := by
    exact (connectionRiemannCurvatureField_eq_smooth_of_coordFrame
      (I := I) cov hcov i k j Xs Ys Zs hXnear hYnear hZnear).symm
  have hRm_eval := hRm Xs Ys Zs x₀ alpha
  have hcurv_raw := hcurv i k j
  calc
    Rm13 x₀ alpha (vec3 (frame i x₀) (frame k x₀) (frame j x₀))
        = Rm13 x₀ alpha (vec3 (Xs x₀) (Ys x₀) (Zs x₀)) := by
          simp [hXx, hYx, hZx]
    _ = cotangentToDual (I := I) alpha
        ((connectionRiemannCurvatureField (I := I) cov
          (fun p : M => Xs p) (fun p : M => Ys p) (fun p : M => Zs p)) x₀) := hRm_eval
    _ = cotangentToDual (I := I) alpha
        ((connectionRiemannCurvatureField (I := I) cov
          (frame i) (frame k) (frame j)) x₀) := by
          rw [hcurv_smooth]
    _ = ∑ m : CoordinateIdx (𝕜 := Real) E,
        Connection.Coordinates.christoffelCurvCoeffAt (I := I) cov x₀ i k j m *
          alpha (fun _ : Fin 1 => frame m x₀) := by
          rw [hcurv_raw]
          simp [cotangentToDual_apply, map_sum, frame]

theorem coord_expand
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (1 : WithTop ℕ∞))
    (Rm13 : Tensor13Section (I := I) (M := M))
    (x₀ : M)
    (alpha :
      TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x₀)
    (hRm : rm13RealizesConnection (I := I) cov Rm13)
    (hcurv : ConnectionCurvatureCoordAt (I := I) cov x₀)
    (X Y Z : TangentSpace I x₀) :
    Rm13 x₀ alpha (vec3 X Y Z) =
      ∑ r : Fin 3 -> CoordinateIdx (𝕜 := Real) E,
        (∏ q : Fin 3,
          (coordinateFrameAtToBasis (I := I) x₀).repr
            (vec3 X Y Z q) (r q)) *
          (∑ m : CoordinateIdx (𝕜 := Real) E,
            Connection.Coordinates.christoffelCurvCoeffAt (I := I) cov x₀ (r 0) (r 1) (r 2) m *
              alpha (fun _ : Fin 1 => coordinateFrameAt (I := I) x₀ m x₀)) := by
  classical
  let basis := coordinateFrameAtToBasis (I := I) x₀
  let slot : Fin 3 -> TangentSpace I x₀ := vec3 X Y Z
  let g : (q : Fin 3) -> CoordinateIdx (𝕜 := Real) E -> TangentSpace I x₀ :=
    fun q i => basis.repr (slot q) i • basis i
  have hslot : (fun q : Fin 3 => ∑ i : CoordinateIdx (𝕜 := Real) E, g q i) = slot := by
    funext q
    simp [g]
  calc
    Rm13 x₀ alpha (vec3 X Y Z) =
        Rm13 x₀ alpha (fun q : Fin 3 => ∑ i : CoordinateIdx (𝕜 := Real) E, g q i) := by
          rw [hslot]
    _ = ∑ r : Fin 3 -> CoordinateIdx (𝕜 := Real) E,
        Rm13 x₀ alpha (fun q : Fin 3 => g q (r q)) := by
          rw [TensorField.Tensor0SSpace.map_sum (Rm13 x₀ alpha) g]
    _ =
      ∑ r : Fin 3 -> CoordinateIdx (𝕜 := Real) E,
        (∏ q : Fin 3,
          (coordinateFrameAtToBasis (I := I) x₀).repr
            (vec3 X Y Z q) (r q)) *
          (∑ m : CoordinateIdx (𝕜 := Real) E,
            Connection.Coordinates.christoffelCurvCoeffAt (I := I) cov x₀ (r 0) (r 1) (r 2) m *
              alpha (fun _ : Fin 1 => coordinateFrameAt (I := I) x₀ m x₀)) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          have hsmul :
              Rm13 x₀ alpha (fun q : Fin 3 => g q (r q)) =
                (∏ q : Fin 3, basis.repr (slot q) (r q)) *
                  Rm13 x₀ alpha (fun q : Fin 3 => basis (r q)) := by
            rw [(Rm13 x₀ alpha).map_smul_univ]
            simp [smul_eq_mul]
          have hbasisSlots :
              (fun q : Fin 3 => basis (r q)) =
                vec3 (basis (r 0)) (basis (r 1)) (basis (r 2)) := by
            funext q
            fin_cases q <;> simp [DifferentialGeometry.Geometry.Curvature.vec3]
          have hbasisEval :
              Rm13 x₀ alpha (fun q : Fin 3 => basis (r q)) =
                ∑ m : CoordinateIdx (𝕜 := Real) E,
                  Connection.Coordinates.christoffelCurvCoeffAt (I := I) cov x₀ (r 0) (r 1) (r 2) m *
                    alpha (fun _ : Fin 1 => coordinateFrameAt (I := I) x₀ m x₀) := by
            rw [hbasisSlots]
            simpa [basis, coordinateFrameAt_toBasis_apply] using
              eval_eq_christoffelCurvCoord
                (I := I) cov hcov Rm13 x₀ alpha hRm hcurv (r 0) (r 1) (r 2)
          rw [hsmul, hbasisEval]

theorem ricciFromRm13At_coordFrame_eq_christoffelRicciCoeffAt
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (1 : WithTop ℕ∞))
    (Rm13 : Tensor13Section (I := I) (M := M))
    (x₀ : M)
    (hRm : rm13RealizesConnection (I := I) cov Rm13)
    (hcurv : ConnectionCurvatureCoordAt (I := I) cov x₀)
    (i j : CoordinateIdx (𝕜 := Real) E) :
    ricciFromRm13At (I := I) (M := M) (Rm13 x₀)
        (vec2 (coordinateFrameAt (I := I) x₀ i x₀)
          (coordinateFrameAt (I := I) x₀ j x₀)) =
      christoffelRicciCoeffAt (I := I) cov x₀ i j := by
  classical
  let basis := coordinateFrameAtToBasis (I := I) x₀
  rw [show coordinateFrameAt (I := I) x₀ i x₀ = basis i by
    simp [basis, coordinateFrameAt_toBasis_apply]]
  rw [show coordinateFrameAt (I := I) x₀ j x₀ = basis j by
    simp [basis, coordinateFrameAt_toBasis_apply]]
  rw [ricciFromRm13At_apply_basis_trace (I := I) basis (Rm13 x₀) (basis i) (basis j)]
  unfold christoffelRicciCoeffAt
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := eval_eq_christoffelCurvCoord (I := I) cov hcov Rm13 x₀
    (dualToCotangent (I := I) (basis.coord a)) hRm hcurv a i j
  have hcoord (m : CoordinateIdx (𝕜 := Real) E) :
      ((coordinateFrameAtToBasis (I := I) x₀).repr
          (coordinateFrameAt (I := I) x₀ m x₀)) a =
        if m = a then 1 else 0 := by
    rw [show coordinateFrameAt (I := I) x₀ m x₀ =
        (coordinateFrameAtToBasis (I := I) x₀) m by
      simp [coordinateFrameAt_toBasis_apply]]
    by_cases hma : m = a
    · rw [hma]
      have hb := congrArg (fun f => f a)
        (Module.Basis.repr_self (coordinateFrameAtToBasis (I := I) x₀) a)
      simpa [coordinateFrameAt_toBasis_apply] using hb
    · have hb := congrArg (fun f => f a)
        (Module.Basis.repr_self (coordinateFrameAtToBasis (I := I) x₀) m)
      simpa [coordinateFrameAt_toBasis_apply, Finsupp.single_apply, hma] using hb
  have hsum :
      (∑ m : CoordinateIdx (𝕜 := Real) E,
          Connection.Coordinates.christoffelCurvCoeffAt (I := I) cov x₀ a i j m *
            ((coordinateFrameAtToBasis (I := I) x₀).repr
              (coordinateFrameAt (I := I) x₀ m x₀)) a) =
        Connection.Coordinates.christoffelCurvCoeffAt (I := I) cov x₀ a i j a := by
    rw [show
        (∑ m : CoordinateIdx (𝕜 := Real) E,
            Connection.Coordinates.christoffelCurvCoeffAt (I := I) cov x₀ a i j m *
              ((coordinateFrameAtToBasis (I := I) x₀).repr
                (coordinateFrameAt (I := I) x₀ m x₀)) a) =
          ∑ m : CoordinateIdx (𝕜 := Real) E,
            (if m = a then Connection.Coordinates.christoffelCurvCoeffAt (I := I) cov x₀ a i j a
              else 0) by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hcoord m]
      by_cases hma : m = a
      · subst hma
        simp
      · simp [hma]]
    simp
  have h' :
      ((Rm13 x₀) (dualToCotangent (I := I) (basis.coord a)))
          (vec3 (basis a) (basis i) (basis j)) =
        ∑ m : CoordinateIdx (𝕜 := Real) E,
          Connection.Coordinates.christoffelCurvCoeffAt (I := I) cov x₀ a i j m *
            ((coordinateFrameAtToBasis (I := I) x₀).repr
              (coordinateFrameAt (I := I) x₀ m x₀)) a := by
    calc
      ((Rm13 x₀) (dualToCotangent (I := I) (basis.coord a)))
          (vec3 (basis a) (basis i) (basis j)) =
        ∑ m : CoordinateIdx (𝕜 := Real) E,
          Connection.Coordinates.christoffelCurvCoeffAt (I := I) cov x₀ a i j m *
            (dualToCotangent (I := I) (basis.coord a))
              (fun _ : Fin 1 => coordinateFrameAt (I := I) x₀ m x₀) := by
        simpa [basis, coordinateFrameAt_toBasis_apply] using h
      _ = ∑ m : CoordinateIdx (𝕜 := Real) E,
          Connection.Coordinates.christoffelCurvCoeffAt (I := I) cov x₀ a i j m *
            ((coordinateFrameAtToBasis (I := I) x₀).repr
              (coordinateFrameAt (I := I) x₀ m x₀)) a := by
        refine Finset.sum_congr rfl (fun m _ => ?_)
        congr 1
  rw [h']
  exact hsum

end CoordinateChristoffelCurvature
end DifferentialGeometry.Geometry.Curvature

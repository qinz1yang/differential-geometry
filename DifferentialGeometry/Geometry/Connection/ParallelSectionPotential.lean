module

public import DifferentialGeometry.Geometry.Connection.ExteriorDerivative
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs

public section

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Connection

universe uE uH uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]

open DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated

omit [I.Boundaryless] in
private theorem cotangentCov_parallelTwoTensor_dual_eq_zero
    (g : SmoothRiemannianMetric I M)
    {b : TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2}
    (hb : ∀ x (u v w : TangentSpace I x),
      totalNabla0SFun 2 (leviCivitaConnection (I := I) g) b x ![u, v, w] = 0)
    {U : Set M}
    {X : Cₛ^∞⟮I; E, TangentSpace I⟯}
    (hX : ∀ y ∈ U, ∀ v : TangentSpace I y,
      (leviCivitaConnection (I := I) g) X y v = 0)
    {theta : ∀ y : M, TangentSpace I y →L[ℝ] ℝ}
    (htheta : ∀ (y : M) (v : TangentSpace I y), theta y v = b y ![X y, v])
    (hform : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y : M => TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M => TangentSpace I z →L[ℝ] ℝ) y (theta y)))
    {x : M} (hx : x ∈ U) (u : TangentSpace I x) :
    ((cotangentCov (leviCivitaConnection (I := I) g)).toFun theta x) u = 0 := by
  ext v
  obtain ⟨Ufield, hUfieldx⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x u
  obtain ⟨Y, hYx⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x v
  let V : Fin 2 → (y : M) → TangentSpace I y := ![X, Y]
  have hV_at : ∀ a : Fin 2,
      ContMDiffAt I (I.prod 𝓘(ℝ, E)) (1 : WithTop ℕ∞)
        (fun y : M => (⟨y, V a y⟩ : TangentBundle I M)) x := by
    intro a
    fin_cases a
    · simpa [V] using X.contMDiff.contMDiffAt.of_le (by simp)
    · simpa [V] using Y.contMDiff.contMDiffAt.of_le (by simp)
  have hθ : DifferentialGeometry.Geometry.Connection.MDiffAtCotangent theta x :=
    hform.contMDiffAt.mdifferentiableAt (by simp)
  have hpair := cotangentCov_dualPairing (leviCivitaConnection (I := I) g) hθ
    (Y.contMDiff.mdifferentiableAt (by simp)) u
  have htotal := totalNabla0SFun_apply_section (𝕜 := ℝ) (E := E) (H := H) (I := I)
    (M := M) 2 (leviCivitaConnection (I := I) g) Ufield b x (fun a : Fin 2 => V a x)
  have hcons : (Fin.cons (Ufield x) (fun a : Fin 2 => V a x)) =
      ![Ufield x, X x, Y x] := by
    funext i
    fin_cases i <;> rfl
  have hzero : totalNabla0SFun 2 (leviCivitaConnection (I := I) g) b x
      (Fin.cons (Ufield x) (fun a : Fin 2 => V a x)) = 0 := by
    rw [hcons]
    exact hb x (Ufield x) (X x) (Y x)
  have hderiv : mvfderiv (I := I) (fun y : M => b y ![X y, Y y]) x u =
      b x ![((leviCivitaConnection (I := I) g) X x u), Y x] +
        b x ![X x, ((leviCivitaConnection (I := I) g) Y x u)] := by
    have hnabla := htotal.symm.trans hzero
    have heval := TensorNabla.Regularity.nabla0SFun_eval_C1_slots (𝕜 := ℝ) (E := E) (H := H) (I := I)
      (M := M) (leviCivitaConnection (I := I) g) Ufield V b x hV_at
    rw [heval] at hnabla
    have hsum : (∑ a : Fin 2,
        b x (Function.update (fun b : Fin 2 => V b x) a
          ((leviCivitaConnection (I := I) g) (V a) x (Ufield x)))) =
        b x ![((leviCivitaConnection (I := I) g) X x u), Y x] +
          b x ![X x, ((leviCivitaConnection (I := I) g) Y x u)] := by
      rw [Fin.sum_univ_two]
      have h0 : Function.update (fun b : Fin 2 => V b x) 0
          ((leviCivitaConnection (I := I) g) (V 0) x (Ufield x)) =
          ![((leviCivitaConnection (I := I) g) X x u), Y x] := by
        funext i
        fin_cases i <;> simp [V, hUfieldx]
      have h1 : Function.update (fun b : Fin 2 => V b x) 1
          ((leviCivitaConnection (I := I) g) (V 1) x (Ufield x)) =
          ![X x, ((leviCivitaConnection (I := I) g) Y x u)] := by
        funext i
        fin_cases i <;> simp [V, hUfieldx]
      rw [h0, h1]
    rw [hsum] at hnabla
    have hnabla' : mvfderiv (I := I)
        (fun y : M => b y (fun a : Fin 2 => V a y)) x (Ufield x) =
        b x ![((leviCivitaConnection (I := I) g) X x u), Y x] +
          b x ![X x, ((leviCivitaConnection (I := I) g) Y x u)] := by
      linarith
    have hVfun : (fun y : M => b y (fun a : Fin 2 => V a y)) =
        fun y => b y ![X y, Y y] := by
      funext y
      congr 1
      funext a
      fin_cases a <;> rfl
    rw [hVfun] at hnabla'
    simpa [hUfieldx] using hnabla'
  have hcov : ((cotangentCov (leviCivitaConnection (I := I) g)).toFun theta x) u (Y x) =
      b x ![((leviCivitaConnection (I := I) g) X x u), Y x] := by
    have hpair' : mvfderiv (I := I) (fun y : M => b y ![X y, Y y]) x u =
        ((cotangentCov (leviCivitaConnection (I := I) g)).toFun theta x) u (Y x) +
        b x ![X x, ((leviCivitaConnection (I := I) g) Y x u)] := by
      simpa [htheta] using hpair
    rw [hderiv] at hpair'
    linarith
  rw [← hYx, hcov, hX x hx u]
  have hupd : (![(0 : TangentSpace I x), Y x]) =
      Function.update ![X x, Y x] 0 0 := by
    funext i
    fin_cases i <;> simp
  rw [hupd]
  exact (b x).map_update_zero ![X x, Y x] 0

omit [I.Boundaryless] in
theorem totalNabla0SFun_metricTensorField_eq_zero
    (g : SmoothRiemannianMetric I M) (x : M)
    (u v w : TangentSpace I x) :
    totalNabla0SFun 2 (leviCivitaConnection (I := I) g) (MetricCompatibility.Tensor.metricTensorField (I := I) g) x
      ![u, v, w] = 0 := by
  obtain ⟨Ufield, hUfieldx⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x u
  have hvec : (Fin.cons (Ufield x) ![v, w]) = ![u, v, w] := by
    funext i
    fin_cases i <;> simp [hUfieldx]
  rw [← hvec, totalNabla0SFun_apply_section (𝕜 := ℝ) (E := E) (H := H) (I := I)
    (M := M) 2 (leviCivitaConnection (I := I) g) Ufield (MetricCompatibility.Tensor.metricTensorField (I := I) g) x ![v, w]]
  have hzero := MetricCompatibility.Tensor.nabla_metric_zero (E := E) (H := H) (I := I) (M := M)
    (leviCivitaConnection (I := I) g) g (leviCivitaConnection_isMetricCompatible (I := I) g) Ufield x
  rw [hzero]
  simp

theorem exteriorDerivative_eq_zero_on_of_parallel_twoTensor_dual
    (g : SmoothRiemannianMetric I M)
    {b : TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2}
    (hb : ∀ x (u v w : TangentSpace I x),
      totalNabla0SFun 2 (leviCivitaConnection (I := I) g) b x ![u, v, w] = 0)
    {U : Set M}
    {X : Cₛ^∞⟮I; E, TangentSpace I⟯}
    (hX : ∀ y ∈ U, ∀ v : TangentSpace I y,
      (leviCivitaConnection (I := I) g) X y v = 0)
    {theta : ∀ y : M, TangentSpace I y →L[ℝ] ℝ}
    (htheta : ∀ (y : M) (v : TangentSpace I y), theta y v = b y ![X y, v])
    (hform : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y : M => TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M => TangentSpace I z →L[ℝ] ℝ) y (theta y))) :
    ∀ y ∈ U,
      DifferentialForm.exteriorDerivative
        (DifferentialForm.ofCotangent theta hform) y = 0 := by
  intro y hy
  apply ContinuousAlternatingMap.ext
  intro q
  have hq : q = ![q 0, q 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hq, DifferentialForm.exteriorDerivative_ofCotangent_apply
    (leviCivitaConnection (I := I) g) theta hform]
  have hcov := cotangentCov_parallelTwoTensor_dual_eq_zero g hb hX htheta hform hy
  change ((cotangentCov (leviCivitaConnection (I := I) g)).toFun theta y) (q 0) (q 1) -
      ((cotangentCov (leviCivitaConnection (I := I) g)).toFun theta y) (q 1) (q 0) +
      theta y ((((leviCivitaConnection (I := I) g).torsion y) (q 0)) (q 1)) = 0
  have htor := leviCivitaConnection_torsion_eq_zero (I := I) g
  rw [htor]
  have h0 := hcov (q 0)
  have h1 := hcov (q 1)
  rw [h0, h1]
  simp

theorem isClosed_parallelTwoTensor_dual_of_parallel_section
    (g : SmoothRiemannianMetric I M)
    {b : TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2}
    (hb : ∀ x (u v w : TangentSpace I x),
      totalNabla0SFun 2 (leviCivitaConnection (I := I) g) b x ![u, v, w] = 0)
    {X : Cₛ^∞⟮I; E, TangentSpace I⟯}
    (hX : ∀ y, ∀ v : TangentSpace I y,
      (leviCivitaConnection (I := I) g) X y v = 0)
    {theta : ∀ y : M, TangentSpace I y →L[ℝ] ℝ}
    (htheta : ∀ (y : M) (v : TangentSpace I y), theta y v = b y ![X y, v])
    (hform : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y : M => TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M => TangentSpace I z →L[ℝ] ℝ) y (theta y))) :
    (DifferentialForm.ofCotangent theta hform).isClosed := by
  have hcov : (cotangentCov (leviCivitaConnection (I := I) g)).toFun theta = 0 := by
    funext x
    apply ContinuousLinearMap.ext
    intro u
    exact cotangentCov_parallelTwoTensor_dual_eq_zero g hb
      (U := Set.univ) (fun y _ => hX y) htheta hform (Set.mem_univ x) u
  exact DifferentialForm.isClosed_of_cotangentCov_eq_zero_of_torsion_eq_zero
    (leviCivitaConnection (I := I) g) theta hform hcov (leviCivitaConnection_torsion_eq_zero (I := I) g)

end DifferentialGeometry.Geometry.Connection

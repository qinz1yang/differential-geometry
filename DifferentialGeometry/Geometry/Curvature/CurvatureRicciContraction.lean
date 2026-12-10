module

public import DifferentialGeometry.Geometry.Comparison.BonnetMyers.SectionalRicci
public import DifferentialGeometry.Geometry.Curvature.Riemann.Contractions

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

def curvatureRicciContractionSlots : Equiv.Perm (Fin 4) where
  toFun := ![0, 2, 3, 1]
  invFun := ![0, 3, 1, 2]
  left_inv := by decide
  right_inv := by decide

def curvatureRicciContractionAt
    (g : SmoothRiemannianMetric I M) (x : M) : TensorField.Tensor0SSpace 2 I x :=
  metricTraceFirstTwo0STensor (I := I) g
    (ricSlotOpFib (I := I) (M := M) g 3 x
      ((metricRm04At (I := I) (M := M) g x).domDomCongr
        curvatureRicciContractionSlots))

omit [SigmaCompactSpace M] in
theorem curvatureRicciContractionAt_apply_eq_sum_orthonormalBasis
    (g : SmoothRiemannianMetric I M) (x : M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx,
      g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (v w : TangentSpace I x) :
    curvatureRicciContractionAt (I := I) (M := M) g x (vec2 (I := I) v w) =
      ∑ i : Idx,
        metricRm04StandardAt (I := I) (M := M) g x
          (ricEndoRaisedFib (I := I) g x (basis i)) v w (basis i) := by
  classical
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
      (identityInvMetric (Idx := Idx)) :=
    metricInverseInBasis_identity_of_orthonormal (I := I) g basis horth
  rw [curvatureRicciContractionAt, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis
      (identityInvMetric (Idx := Idx)) hinv]
  unfold metricTrace0S2InBasis
  rw [show (∑ i : Idx, ∑ j : Idx,
      identityInvMetric i j *
        ricSlotOpFib (I := I) (M := M) g 3 x
          ((metricRm04At (I := I) (M := M) g x).domDomCongr
            curvatureRicciContractionSlots)
          (metricTraceInput (I := I) (basis i) (basis j) (vec2 (I := I) v w))) =
      ∑ i : Idx,
        ricSlotOpFib (I := I) (M := M) g 3 x
          ((metricRm04At (I := I) (M := M) g x).domDomCongr
            curvatureRicciContractionSlots)
          (metricTraceInput (I := I) (basis i) (basis i) (vec2 (I := I) v w)) by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hij : i ≠ j := Ne.symm hji
      simp [identityInvMetric, diagonalInvMetric, hij]
    · simp]
  apply Finset.sum_congr rfl
  intro i _
  have hinput :
      metricTraceInput (I := I) (basis i) (basis i) (vec2 (I := I) v w) =
        Fin.cons (basis i) (Fin.cons (basis i) (vec2 (I := I) v w)) := by
    funext a
    fin_cases a <;> rfl
  rw [hinput]
  change TensorField.Tensor0SSpace.eval
      (ricSlotOpFib (I := I) (M := M) g 3 x
        ((metricRm04At (I := I) (M := M) g x).domDomCongr
          curvatureRicciContractionSlots))
      (Fin.cons (basis i) (Fin.cons (basis i) (vec2 (I := I) v w))) = _
  rw [ricSlotOpFib_apply_eval (I := I) (M := M)]
  rfl

omit [SigmaCompactSpace M] in
theorem curvatureRicciContractionAt_eq_neg_rm04RicciContractionAt
    (g : SmoothRiemannianMetric I M) (x : M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx,
      g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (a b : Idx) :
    curvatureRicciContractionAt (I := I) (M := M) g x
        (vec2 (I := I) (basis a) (basis b)) =
      -rm04RicciContractionAt (I := I) basis
        (metricRm04At (I := I) (M := M) g x)
        (identityInvMetric (Idx := Idx))
        (metricRicciAt (I := I) (M := M) g x) a b := by
  classical
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
      (identityInvMetric (Idx := Idx)) :=
    metricInverseInBasis_identity_of_orthonormal (I := I) g basis horth
  have hraise (i : Idx) :
      ricEndoRaisedFib (I := I) g x (basis i) =
        ∑ k : Idx, ricciTensor (I := I) g x (basis i) (basis k) • basis k := by
    have hcoeff (j : Idx) :
        basis.repr (ricEndoRaisedFib (I := I) g x (basis i)) j =
          ricciTensor (I := I) g x (basis i) (basis j) := by
      rw [basis_repr_eq_sum_inv_inner (I := I) g x basis
        (identityInvMetric (Idx := Idx)) hinv]
      rw [Finset.sum_eq_single j]
      · simp only [identityInvMetric, diagonalInvMetric, ite_eq_left, one_mul]
        rw [inner_ricEndoRaisedFib (I := I) (M := M)]
      · intro k _ hkj
        simp [identityInvMetric, diagonalInvMetric, Ne.symm hkj]
      · simp
    calc
      ricEndoRaisedFib (I := I) g x (basis i) =
          ∑ k : Idx, basis.repr (ricEndoRaisedFib (I := I) g x (basis i)) k • basis k :=
        (basis.sum_repr _).symm
      _ = ∑ k : Idx, ricciTensor (I := I) g x (basis i) (basis k) • basis k := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hcoeff k]
  have hexpand (i : Idx) :
      metricRm04At (I := I) (M := M) g x
          (vec4 (I := I)
            (∑ k : Idx, ricciTensor (I := I) g x (basis i) (basis k) • basis k)
            (basis a) (basis b) (basis i)) =
        ∑ k : Idx, ricciTensor (I := I) g x (basis i) (basis k) *
          metricRm04At (I := I) (M := M) g x
            (vec4 (I := I) (basis k) (basis a) (basis b) (basis i)) := by
    let m := vec4 (I := I) (0 : TangentSpace I x) (basis a) (basis b) (basis i)
    have hupd (v : TangentSpace I x) :
        Function.update m (0 : Fin 4) v =
          vec4 (I := I) v (basis a) (basis b) (basis i) := by
      funext q
      fin_cases q <;> rfl
    rw [show vec4 (I := I)
          (∑ k : Idx, ricciTensor (I := I) g x (basis i) (basis k) • basis k)
          (basis a) (basis b) (basis i) =
        Function.update m (0 : Fin 4)
          (∑ k : Idx, ricciTensor (I := I) g x (basis i) (basis k) • basis k) by
      rw [hupd]]
    have hsum := (metricRm04At (I := I) (M := M) g x).toMultilinearMap.map_update_sum
      Finset.univ (0 : Fin 4)
      (fun k : Idx => ricciTensor (I := I) g x (basis i) (basis k) • basis k) m
    change metricRm04At (I := I) (M := M) g x
        (Function.update m (0 : Fin 4)
          (∑ k : Idx, ricciTensor (I := I) g x (basis i) (basis k) • basis k)) =
      ∑ k : Idx, metricRm04At (I := I) (M := M) g x
        (Function.update m (0 : Fin 4)
          (ricciTensor (I := I) g x (basis i) (basis k) • basis k)) at hsum
    rw [hsum]
    apply Finset.sum_congr rfl
    intro k _
    rw [(metricRm04At (I := I) (M := M) g x).map_update_smul, hupd]
    rfl
  rw [curvatureRicciContractionAt_apply_eq_sum_orthonormalBasis
    (I := I) (M := M) g x basis horth]
  simp only [hraise, metricRm04StandardAt_apply, hexpand]
  simp only [rm04RicciContractionAt, raised02CompAt,
    identityInvMetric, diagonalInvMetric, metricRicciAt_apply_eq_ricciTensor,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, reduceIte]
  rw [Finset.sum_comm]
  calc
    (∑ k : Idx, ∑ i : Idx,
        ricciTensor (I := I) g x (basis i) (basis k) *
          metricRm04At (I := I) (M := M) g x
            (vec4 (I := I) (basis k) (basis a) (basis b) (basis i))) =
        ∑ k : Idx, ∑ i : Idx,
          -(metricRm04At (I := I) (M := M) g x
              (vec4 (I := I) (basis a) (basis k) (basis b) (basis i)) *
            ricciTensor (I := I) g x (basis k) (basis i)) := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      rw [ricciTensor_symm (I := I) g x (basis i) (basis k)]
      have hskew :=
        DifferentialGeometry.Geometry.Connection.rm04InputSkewAt_of_leviCivita_realizes
          (I := I) (M := M) g (metricRm04 (I := I) (M := M) g)
          (metricCurvatureSections (I := I) (M := M) g).rm04Realizes (x := x)
      rw [show metricRm04At (I := I) (M := M) g x
          (vec4 (I := I) (basis k) (basis a) (basis b) (basis i)) =
          -metricRm04At (I := I) (M := M) g x
            (vec4 (I := I) (basis a) (basis k) (basis b) (basis i)) by
        simpa only [metricRm04_apply] using
          hskew (basis a) (basis k) (basis b) (basis i)]
      rw [mul_neg, mul_comm]
    _ = -∑ k : Idx, ∑ i : Idx,
        metricRm04At (I := I) (M := M) g x
            (vec4 (I := I) (basis a) (basis k) (basis b) (basis i)) *
          ricciTensor (I := I) g x (basis k) (basis i) := by
      simp only [Finset.sum_neg_distrib]


omit [SigmaCompactSpace M] in
theorem curvatureRicciContractionAt_nonneg_of_sectionalNonnegative
    (g : SmoothRiemannianMetric I M) (x : M)
    (hsec : metricRm04At (I := I) (M := M) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (v : TangentSpace I x) :
    0 ≤ curvatureRicciContractionAt (I := I) (M := M) g x
      (vec2 (I := I) v v) := by
  classical
  let D := (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := I) g x).metric
  let : InnerProductSpace.Core Real (TangentSpace I x) := D.toCore
  let : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real (TangentSpace I x) _ _ _
      D.toCore
  let : InnerProductSpace Real (TangentSpace I x) :=
    @InnerProductSpace.ofCore Real (TangentSpace I x) _ _ _ D.toCore.toCore
  let T : TangentSpace I x →ₗ[Real] TangentSpace I x :=
    (ricEndoRaisedFib (I := I) g x).toLinearMap
  have hT : T.IsSymmetric := by
    intro X Y
    rw [DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D (T X) Y,
      DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D X (T Y)]
    change g.inner x (ricEndoRaisedFib (I := I) g x X) Y =
      g.inner x X (ricEndoRaisedFib (I := I) g x Y)
    rw [inner_ricEndoRaisedFib (I := I) (M := M),
      g.symm x X, inner_ricEndoRaisedFib (I := I) (M := M),
      ricciTensor_symm (I := I) g x X Y]
  let n := Module.finrank Real (TangentSpace I x)
  have hn : Module.finrank Real (TangentSpace I x) = n := rfl
  let ob := hT.eigenvectorBasis hn
  let basis : Module.Basis (Fin n) Real (TangentSpace I x) := ob.toBasis
  let rho : Fin n → Real := fun i => hT.eigenvalues hn i
  have horth : ∀ i j : Fin n,
      g.inner x (basis i) (basis j) = if i = j then 1 else 0 := by
    intro i j
    have hinner : Inner.inner Real (ob i) (ob j) = D.inner (ob i) (ob j) :=
      DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D (ob i) (ob j)
    change D.inner (ob i) (ob j) = if i = j then 1 else 0
    exact hinner.symm.trans (ob.inner_eq_ite i j)
  have heigen (i : Fin n) :
      ricEndoRaisedFib (I := I) g x (basis i) = rho i • basis i := by
    change T (ob i) = rho i • ob i
    exact hT.apply_eigenvectorBasis hn i
  have hrho (i : Fin n) : 0 ≤ rho i := by
    have hric := Comparison.BonnetMyers.ricci_nonneg_of_sec
      (I := I) (M := M) g x hsec (basis i)
    rw [← inner_ricEndoRaisedFib (I := I) (M := M) g x,
      heigen i] at hric
    have hii : g.inner x (basis i) (basis i) = 1 := by
      simpa using horth i i
    have hscale :
        g.inner x (rho i • basis i) (basis i) =
          rho i * g.inner x (basis i) (basis i) := by
      rw [map_smul]
      rfl
    rw [hscale] at hric
    rw [hii] at hric
    simpa [rho] using hric
  rw [curvatureRicciContractionAt_apply_eq_sum_orthonormalBasis
    (I := I) (M := M) g x basis horth v v]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [heigen i]
  have hcurv :=
    (metricRm04At_mem_tensor04SectionalNonnegativeCone_iff
      (I := I) (M := M) g x).mp hsec (basis i) v
  change 0 ≤ metricRm04At (I := I) (M := M) g x
    (vec4 (I := I) (rho i • basis i) v v (basis i))
  have hsmul := (metricRm04At (I := I) (M := M) g x).map_update_smul
    (vec4 (I := I) (basis i) v v (basis i)) (0 : Fin 4) (rho i) (basis i)
  have hupdate : Function.update
      (vec4 (I := I) (basis i) v v (basis i)) (0 : Fin 4) (rho i • basis i) =
      vec4 (I := I) (rho i • basis i) v v (basis i) := by
    funext a
    fin_cases a <;> simp [vec4, Function.update]
  rw [hupdate] at hsmul
  rw [hsmul]
  exact mul_nonneg (hrho i) hcurv

theorem sum_diagonalInvMetric_mul {Idx : Type*} [Fintype Idx]
    [DecidableEq Idx] (mu : Idx → ℝ) (i : Idx) (f : Idx → ℝ) :
    (∑ j, diagonalInvMetric mu i j * f j) = mu i * f i := by
  simp [diagonalInvMetric]

section Trace

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
variable [T2Space M'] [BoundarylessManifold I M']

omit [I.Boundaryless] in
theorem metricScalarAt_eq_sum_ricciTensor
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M') {z : M'}
    (basis : Module.Basis Idx ℝ (TangentSpace I z))
    (gInv : Idx → Idx → ℝ)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g z basis gInv) :
    metricScalarAt (I := I) g z =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j * ricciTensor (I := I) g z (basis i) (basis j) := by
  rw [metricScalarAt_def,
    metricTracePair0SAt_eq_sum_basis (I := I) g basis gInv hinv
      (metricRicciAt (I := I) g z)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [metricRicciAt_apply_eq_ricciTensor (I := I) g z (basis i) (basis j)]

omit [I.Boundaryless] in
theorem metricScalarAt_eq_sum_ricciTensor_diagonal
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M') {z : M'}
    (basis : Module.Basis Idx ℝ (TangentSpace I z)) (μ : Idx → ℝ)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g z basis (diagonalInvMetric μ)) :
    metricScalarAt (I := I) g z =
      ∑ i : Idx, μ i * ricciTensor (I := I) g z (basis i) (basis i) := by
  classical
  rw [metricScalarAt_eq_sum_ricciTensor (I := I) g basis (diagonalInvMetric μ) hinv]
  exact Finset.sum_congr rfl fun i _ =>
    sum_diagonalInvMetric_mul μ i (fun j => ricciTensor (I := I) g z (basis i) (basis j))

omit [I.Boundaryless] in
theorem metricScalarAt_eq_sum_ricciTensor_orthonormal
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M') {z : M'}
    (basis : Module.Basis Idx ℝ (TangentSpace I z))
    (hON : ∀ i j : Idx, g.inner z (basis i) (basis j) = if i = j then (1 : ℝ) else 0) :
    metricScalarAt (I := I) g z =
      ∑ i : Idx, ricciTensor (I := I) g z (basis i) (basis i) := by
  classical
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g z basis
      (diagonalInvMetric (fun _ : Idx => (1 : ℝ))) :=
    metricInverseInBasis_of_orthonormal (I := I) g basis hON
  rw [metricScalarAt_eq_sum_ricciTensor_diagonal (I := I) g basis
    (fun _ : Idx => (1 : ℝ)) hinv]
  exact Finset.sum_congr rfl fun i _ => one_mul _

end Trace


end DifferentialGeometry.Geometry.Curvature

import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
import DifferentialGeometry.Geometry.Connection.LeviCivita.Curvature.DifferentiatedContractedBianchi
import DifferentialGeometry.Geometry.Curvature.Riemann.Contractions
import DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.Formula
import DifferentialGeometry.Geometry.Operator.Laplacian.Rough
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsManifold I 1 M] [T2Space M]

private theorem sum_ite_mul
    {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (F : ι → ℝ) :
    (∑ j : ι, (if i = j then (1 : ℝ) else 0) * F j) = F i := by
  calc
    (∑ j : ι, (if i = j then (1 : ℝ) else 0) * F j) =
        ∑ j : ι, (if i = j then F j else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i = j <;> simp [h]
    _ = F i := by simp

private theorem metricNabla2Ric_nabla20SRealizesAt
    (g : SmoothRiemannianMetric I M) (x : M) :
    SecondNablaRealizesAt (I := I) 2 (metricCov g)
      (metricRicci g) (metricNablaRic g) x ((metricNabla2Ric g) x) := by
  constructor
  · intro x X slots
    exact (totalNabla0S_realizes (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      2 (metricCov g) (metricRicci g)
      (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
        2 (metricCov g) (metricCov_smooth (I := I) g) (metricRicci g)))
      X x slots
  · intro X slots
    exact (totalNabla0S_realizes (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      3 (metricCov g) (metricNablaRic g)
      (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
        3 (metricCov g) (metricCov_smooth (I := I) g) (metricNablaRic g)))
      X x slots

private theorem metricRicciIdentityAt (g : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SRicciIdentityAt (metricRm13 g) (metricRicciAt g x)
      ((metricNabla2Ric g) x) := by
  exact tensor0S_ricciIdentity_of_leviCivita (I := I) g (metricRm13 g)
    (metricRicci g) (metricNablaRic g) (metricRicciAt g x)
    (metricNablaRic g x) ((metricNabla2Ric g) x)
    (metricCurvatureSections g).rm13Realizes rfl rfl
    (metricNabla2Ric_nabla20SRealizesAt g x)

def divPPerm : Equiv.Perm (Fin 4) where
  toFun q := if q = 0 then 0 else if q = 1 then 2 else if q = 2 then 3 else 1
  invFun q := if q = 0 then 0 else if q = 1 then 3 else if q = 2 then 1 else 2
  left_inv q := by
    fin_cases q <;> simp
  right_inv q := by
    fin_cases q <;> simp

private def ricciSquarePerm : Equiv.Perm (Fin 4) where
  toFun q := if q = 0 then 2 else if q = 1 then 0 else if q = 2 then 1 else 3
  invFun q := if q = 0 then 1 else if q = 1 then 2 else if q = 2 then 0 else 3
  left_inv q := by
    fin_cases q <;> simp
  right_inv q := by
    fin_cases q <;> simp
private def curvatureRicciPerm : Equiv.Perm (Fin 6) where
  toFun q :=
    if q = 0 then 4 else if q = 1 then 0 else if q = 2 then 2 else
      if q = 3 then 5 else if q = 4 then 1 else 3
  invFun q :=
    if q = 0 then 1 else if q = 1 then 4 else if q = 2 then 2 else
      if q = 3 then 5 else if q = 4 then 0 else 3
  left_inv q := by
    fin_cases q <;> simp
  right_inv q := by
    fin_cases q <;> simp

noncomputable def hessianScalar (g : SmoothRiemannianMetric I M) (x : M) :
    Tensor02At (I := I) (M := M) x :=
  hessianSec (I := I) (metricCov g) (metricCov_smooth (I := I) g)
    (fun y => metricTracePair0SAt (I := I) g
      ((metricRicci (I := I) (M := M) g) y))
    (trace02_smooth (I := I) (M := M) g (metricRicci (I := I) (M := M) g)) x

noncomputable def ricciSquare (g : SmoothRiemannianMetric I M) (x : M) :
    Tensor02At (I := I) (M := M) x :=
  metricTraceFirstTwo0STensor (I := I) g
    ((Tensor0SSpace.product
      (metricRicci (I := I) (M := M) g x)
      (metricRicci (I := I) (M := M) g x)).domDomCongr ricciSquarePerm)

noncomputable def rmRicciContraction (g : SmoothRiemannianMetric I M) (x : M) :
    Tensor02At (I := I) (M := M) x :=
  metricTraceFirstTwo0STensor (I := I) g
    (metricTraceFirstTwo0STensor (I := I) g
      ((Tensor0SSpace.product
        (metricRm04 (I := I) (M := M) g x)
        (metricRicci (I := I) (M := M) g x)).domDomCongr curvatureRicciPerm))

@[simp] theorem hessianScalar_apply_def
    (g : SmoothRiemannianMetric I M) (x : M) :
    hessianScalar (I := I) (M := M) g x =
      hessianSec (I := I) (metricCov g) (metricCov_smooth (I := I) g)
        (fun y => metricTracePair0SAt (I := I) g
          ((metricRicci (I := I) (M := M) g) y))
        (trace02_smooth (I := I) (M := M) g (metricRicci (I := I) (M := M) g)) x := rfl

@[simp] theorem ricciSquare_apply_def
    (g : SmoothRiemannianMetric I M) (x : M) :
    ricciSquare (I := I) (M := M) g x =
      metricTraceFirstTwo0STensor (I := I) g
        ((Tensor0SSpace.product
          (metricRicci (I := I) (M := M) g x)
          (metricRicci (I := I) (M := M) g x)).domDomCongr ricciSquarePerm) := rfl

@[simp] theorem rmRicciContraction_apply_def
    (g : SmoothRiemannianMetric I M) (x : M) :
    rmRicciContraction (I := I) (M := M) g x =
      metricTraceFirstTwo0STensor (I := I) g
        (metricTraceFirstTwo0STensor (I := I) g
          ((Tensor0SSpace.product
            (metricRm04 (I := I) (M := M) g x)
            (metricRicci (I := I) (M := M) g x)).domDomCongr curvatureRicciPerm)) := rfl

private theorem ricciSquare_apply_orthonormal
    (g : SmoothRiemannianMetric I M) (x : M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (basis : Module.Basis Idx ℝ (TangentSpace I x))
    (horth : ∀ i j : Idx,
      g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (a b : Idx) :
    ricciSquare (I := I) (M := M) g x (vec2 (basis a) (basis b)) =
      ricciQuadraticAt (I := I) basis (identityInvMetric (Idx := Idx))
        (metricRicciAt (I := I) (M := M) g x) a b := by
  classical
  let delta : Idx → Idx → ℝ := identityInvMetric (Idx := Idx)
  have hinv : MetricInverseInBasis (I := I) (M := M) g x basis delta :=
    metricInverseInBasis_identity_of_orthonormal (I := I) g basis horth
  rw [ricciSquare_apply_def, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis delta hinv]
  unfold metricTrace0S2InBasis ricciQuadraticAt raisedSecondCompAt
  simp only [delta, identityInvMetric, diagonalInvMetric]
  simp only [Tensor0SSpace.domDomCongr_apply, Tensor0SSpace.product_apply]
  have hleft (i j : Idx) :
      ((fun q => metricTraceInput (I := I) (basis i) (basis j) (vec2 (basis a) (basis b))
        (ricciSquarePerm q)) ∘ Fin.castAdd 2) =
        vec2 (basis a) (basis i) := by
    funext q
    fin_cases q <;> rfl
  have hright (i j : Idx) :
      ((fun q => metricTraceInput (I := I) (basis i) (basis j) (vec2 (basis a) (basis b))
        (ricciSquarePerm q)) ∘ Fin.natAdd 2) =
        vec2 (basis j) (basis b) := by
    funext q
    fin_cases q <;> rfl
  simp only [hleft, hright]
  have hcollapse (k : Idx) (F : Idx → ℝ) :
      (∑ j : Idx, (if k = j then (1 : ℝ) else 0) * F j) = F k := by
    calc
      (∑ j : Idx, (if k = j then (1 : ℝ) else 0) * F j) =
          ∑ j : Idx, (if k = j then F j else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : k = j <;> simp [h]
      _ = F k := by simp
  have hleftSum :
      (∑ k : Idx, ∑ j : Idx,
        (if k = j then (1 : ℝ) else 0) *
          (metricRicciAt (I := I) (M := M) g x (vec2 (basis a) (basis k)) *
            metricRicciAt (I := I) (M := M) g x (vec2 (basis j) (basis b)))) =
        ∑ k : Idx,
          metricRicciAt (I := I) (M := M) g x (vec2 (basis a) (basis k)) *
            metricRicciAt (I := I) (M := M) g x (vec2 (basis k) (basis b)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    exact hcollapse k (fun j => metricRicciAt (I := I) (M := M) g x (vec2 (basis a) (basis k)) *
      metricRicciAt (I := I) (M := M) g x (vec2 (basis j) (basis b)))
  have hrightSum :
      (∑ k : Idx,
        (∑ j : Idx, (if k = j then (1 : ℝ) else 0) *
          metricRicciAt (I := I) (M := M) g x (vec2 (basis a) (basis j))) *
          metricRicciAt (I := I) (M := M) g x (vec2 (basis k) (basis b))) =
        ∑ k : Idx,
          metricRicciAt (I := I) (M := M) g x (vec2 (basis a) (basis k)) *
            metricRicciAt (I := I) (M := M) g x (vec2 (basis k) (basis b)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcollapse k (fun j => metricRicciAt (I := I) (M := M) g x (vec2 (basis a) (basis j)))]
  simp only [metricRicci_apply]
  rw [hleftSum, hrightSum]

private theorem metricTraceFirstTwo_divPPerm_apply_orthonormal
    (g : SmoothRiemannianMetric I M) (x : M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (basis : Module.Basis Idx ℝ (TangentSpace I x))
    (horth : ∀ i j : Idx,
      g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (A B : TangentSpace I x) :
    metricTraceFirstTwo0STensor (I := I) g
        ((metricNabla2Ric (I := I) (M := M) g x).domDomCongr divPPerm)
        (vec2 A B) =
      ∑ i : Idx,
        metricNabla2Ric (I := I) (M := M) g x
          (vec4 (basis i) A B (basis i)) := by
  classical
  let delta : Idx → Idx → ℝ := identityInvMetric (Idx := Idx)
  have hinv : MetricInverseInBasis (I := I) (M := M) g x basis delta :=
    metricInverseInBasis_identity_of_orthonormal (I := I) g basis horth
  rw [metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis delta hinv]
  unfold metricTrace0S2InBasis
  simp only [Tensor0SSpace.domDomCongr_apply]
  have hinput (i j : Idx) :
      (fun q => metricTraceInput (I := I) (basis i) (basis j) (vec2 A B)
        (divPPerm q)) = vec4 (basis i) A B (basis j) := by
    funext q
    fin_cases q <;> rfl
  simp only [hinput, delta, identityInvMetric, diagonalInvMetric]
  simp_rw [sum_ite_mul]

private theorem hessianTrace_eq_half_hessianScalar
    (g : SmoothRiemannianMetric I M) (x : M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (basis : Module.Basis Idx ℝ (TangentSpace I x))
    (horth : ∀ i j : Idx,
      g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (A B : TangentSpace I x) :
    (∑ i : Idx,
      metricNabla2Ric (I := I) (M := M) g x
        (vec4 A (basis i) (basis i) B)) =
      (1 / 2 : ℝ) * hessianScalar (I := I) (M := M) g x (vec2 A B) := by
  classical
  let delta : Idx → Idx → ℝ := identityInvMetric (Idx := Idx)
  have hinv : MetricInverseInBasis (I := I) (M := M) g x basis delta :=
    metricInverseInBasis_identity_of_orthonormal (I := I) g basis horth
  have h := levi_civita_nabla_contracted_bianchi (I := I) (M := M) g basis delta hinv A B
  simpa [delta, identityInvMetric, diagonalInvMetric, hessianScalar,
    metricNablaRic, metricNabla2Ric] using h

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I 1 M] [T2Space M] in
private theorem rm04RicciContractionAt_identityInvMetric_apply
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] {x : M}
    (basis : Module.Basis Idx ℝ (TangentSpace I x))
    (Rm04 : Tensor04At (I := I) (M := M) x)
    (A : Tensor02At (I := I) (M := M) x) (a b : Idx) :
    rm04RicciContractionAt (I := I) basis Rm04
        (identityInvMetric (Idx := Idx)) A a b =
      ∑ k : Idx, ∑ l : Idx,
        Rm04 (vec4 (basis a) (basis k) (basis b) (basis l)) *
          A (vec2 (basis k) (basis l)) := by
  classical
  have hinner (k l : Idx) :
      (∑ x₃ : Idx, ∑ x₄ : Idx,
        ((if k = x₃ then (1 : ℝ) else 0) *
          (if l = x₄ then (1 : ℝ) else 0)) * A (vec2 (basis x₃) (basis x₄))) =
        A (vec2 (basis k) (basis l)) := by
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single l]
      · simp
      · intro x₄ _ hx₄
        simp [Ne.symm hx₄]
      · simp
    · intro x₃ _ hx₃
      simp [Ne.symm hx₃]
    · simp
  unfold rm04RicciContractionAt raised02CompAt
  simp only [identityInvMetric, diagonalInvMetric]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [hinner k l]

private theorem rmRicciContraction_apply_orthonormal
    (g : SmoothRiemannianMetric I M) (x : M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (basis : Module.Basis Idx ℝ (TangentSpace I x))
    (horth : ∀ i j : Idx,
      g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (a b : Idx) :
    rmRicciContraction (I := I) (M := M) g x (vec2 (basis a) (basis b)) =
      -rm04RicciContractionAt (I := I) basis
        ((metricRm04 (I := I) (M := M) g) x)
        (identityInvMetric (Idx := Idx))
        (metricRicciAt (I := I) (M := M) g x) a b := by
  classical
  let delta : Idx → Idx → ℝ := identityInvMetric (Idx := Idx)
  have hinv : MetricInverseInBasis (I := I) (M := M) g x basis delta :=
    metricInverseInBasis_identity_of_orthonormal (I := I) g basis horth
  have hOutput : Rm04OutputSkewAt ((metricRm04 (I := I) (M := M) g) x) :=
    rm04OutputSkewAt_of_leviCivita_realizes (I := I) g
      (metricRm04 (I := I) (M := M) g)
      (metricCurvatureSections g).rm04Realizes
  have hleft (i j k l : Idx) :
      ((fun q =>
        metricTraceInput (I := I) (basis k) (basis l)
          (metricTraceInput (I := I) (basis i) (basis j) (vec2 (basis a) (basis b)))
          (curvatureRicciPerm q)) ∘ Fin.castAdd 2) =
        vec4 (basis a) (basis k) (basis i) (basis b) := by
    funext q
    fin_cases q <;> rfl
  have hright (i j k l : Idx) :
      ((fun q =>
        metricTraceInput (I := I) (basis k) (basis l)
          (metricTraceInput (I := I) (basis i) (basis j) (vec2 (basis a) (basis b)))
          (curvatureRicciPerm q)) ∘ Fin.natAdd 4) =
        vec2 (basis l) (basis j) := by
    funext q
    fin_cases q <;> rfl
  calc
    rmRicciContraction (I := I) (M := M) g x (vec2 (basis a) (basis b)) =
        ∑ i : Idx, ∑ j : Idx,
          delta i j *
            metricTraceFirstTwo0STensor (I := I) g
              ((Tensor0SSpace.product
                (metricRm04 (I := I) (M := M) g x)
                (metricRicci (I := I) (M := M) g x)).domDomCongr curvatureRicciPerm)
              (metricTraceInput (I := I) (basis i) (basis j) (vec2 (basis a) (basis b))) := by
      rw [rmRicciContraction_apply_def, metricTraceFirstTwo0STensor_apply,
        metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis delta hinv]
      unfold metricTrace0S2InBasis
      rfl
    _ = ∑ i : Idx, ∑ j : Idx,
        delta i j *
          (∑ k : Idx, ∑ l : Idx,
            delta k l *
              (((metricRm04 (I := I) (M := M) g) x)
                  (vec4 (basis a) (basis k) (basis i) (basis b)) *
                metricRicciAt (I := I) (M := M) g x
                  (vec2 (basis l) (basis j)))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        rw [metricTraceFirstTwo0STensor_apply,
          metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis delta hinv]
        unfold metricTrace0S2InBasis
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        rw [Tensor0SSpace.domDomCongr_apply, Tensor0SSpace.product_apply,
          metricRicci_apply, hleft i j k l, hright i j k l]
    _ = ∑ i : Idx, ∑ k : Idx,
        ((metricRm04 (I := I) (M := M) g) x)
            (vec4 (basis a) (basis k) (basis i) (basis b)) *
          metricRicciAt (I := I) (M := M) g x (vec2 (basis k) (basis i)) := by
        simp only [delta, identityInvMetric, diagonalInvMetric]
        simp_rw [sum_ite_mul]
    _ = -rm04RicciContractionAt (I := I) basis
        ((metricRm04 (I := I) (M := M) g) x) delta
        (metricRicciAt (I := I) (M := M) g x) a b := by
        rw [← Finset.sum_comm]
        have hskew (k i : Idx) :
            ((metricRm04 (I := I) (M := M) g) x)
                (vec4 (basis a) (basis k) (basis i) (basis b)) =
              -(((metricRm04 (I := I) (M := M) g) x)
                (vec4 (basis a) (basis k) (basis b) (basis i))) :=
          hOutput (basis a) (basis k) (basis i) (basis b)
        calc
          (∑ k : Idx, ∑ i : Idx,
              ((metricRm04 (I := I) (M := M) g) x)
                  (vec4 (basis a) (basis k) (basis i) (basis b)) *
                metricRicciAt (I := I) (M := M) g x (vec2 (basis k) (basis i))) =
            ∑ k : Idx, ∑ i : Idx,
              -(((metricRm04 (I := I) (M := M) g) x)
                  (vec4 (basis a) (basis k) (basis b) (basis i)) *
                metricRicciAt (I := I) (M := M) g x (vec2 (basis k) (basis i))) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hskew k i, neg_mul]
          _ = -(∑ k : Idx, ∑ i : Idx,
              ((metricRm04 (I := I) (M := M) g) x)
                  (vec4 (basis a) (basis k) (basis b) (basis i)) *
                metricRicciAt (I := I) (M := M) g x (vec2 (basis k) (basis i))) := by
              simp only [Finset.sum_neg_distrib]
          _ = -rm04RicciContractionAt (I := I) basis
              ((metricRm04 (I := I) (M := M) g) x) delta
              (metricRicciAt (I := I) (M := M) g x) a b := by
              congr 1
              rw [show delta = identityInvMetric (Idx := Idx) by rfl]
              rw [rm04RicciContractionAt_identityInvMetric_apply
                (I := I) basis ((metricRm04 (I := I) (M := M) g) x)
                (metricRicciAt (I := I) (M := M) g x) a b]

private theorem curvatureAction_sum_eq_ricciSquare_sub_rmRicci
    (g : SmoothRiemannianMetric I M) (x : M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (basis : Module.Basis Idx ℝ (TangentSpace I x))
    (horth : ∀ i j : Idx,
      g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (a b : Idx) :
    (∑ i : Idx,
      curvatureAction0SAt (I := I) (metricRm13 (I := I) (M := M) g)
        (metricRicciAt (I := I) (M := M) g x)
        (basis i) (basis a) (vec2 (basis b) (basis i))) =
      ricciSquare (I := I) (M := M) g x (vec2 (basis a) (basis b)) -
        rmRicciContraction (I := I) (M := M) g x (vec2 (basis a) (basis b)) := by
  classical
  let delta : Idx → Idx → ℝ := identityInvMetric (Idx := Idx)
  have hinv : MetricInverseInBasis (I := I) (M := M) g x basis delta :=
    metricInverseInBasis_identity_of_orthonormal (I := I) g basis horth
  have hInv : ∀ i j : Idx, delta i j = delta j i := by
    intro i j
    by_cases h : i = j <;>
      simp [delta, identityInvMetric, diagonalInvMetric, h, eq_comm]
  have hLower : Rm04LowersRm13At (I := I) g x
      ((metricRm13 (I := I) (M := M) g) x)
      ((metricRm04 (I := I) (M := M) g) x) :=
    rm04LowersRm13At_of_realizes (I := I) g (metricCov g)
      (metricRm13 (I := I) (M := M) g)
      (metricRm04 (I := I) (M := M) g)
      (metricCurvatureSections g).rm13Realizes
      (metricCurvatureSections g).rm04Realizes x
  have hTrace : RicciRealizesRm04FirstTraceAt (I := I)
      (metricRicciAt (I := I) (M := M) g x)
      ((metricRm04 (I := I) (M := M) g) x) delta basis :=
    ricciFirstTraceAt_of_rm13 (I := I) g basis delta hinv
      (metricRicciAt (I := I) (M := M) g x)
      (metricRm13At (I := I) (M := M) g x)
      ((metricRm04 (I := I) (M := M) g) x)
      (metricRicciAt_eq_trace (I := I) (M := M) g x)
      (by simpa [metricRm13, metricRm13At] using hLower)
  have hPair : ∀ W X Y Z : TangentSpace I x,
      ((metricRm04 (I := I) (M := M) g) x) (vec4 W X Y Z) =
        ((metricRm04 (I := I) (M := M) g) x) (vec4 Y Z W X) := by
    intro W X Y Z
    exact rm04PairSymmAt_of_leviCivita_realizes (I := I) g
      (metricRm04 (I := I) (M := M) g)
      (metricCurvatureSections g).rm04Realizes W X Y Z
  have hOutput : Rm04OutputSkewAt ((metricRm04 (I := I) (M := M) g) x) :=
    rm04OutputSkewAt_of_leviCivita_realizes (I := I) g
      (metricRm04 (I := I) (M := M) g)
      (metricCurvatureSections g).rm04Realizes
  have hFirst : FirstBianchiAt ((metricRm04 (I := I) (M := M) g) x) :=
    firstBianchiAt_of_leviCivita_realizes (I := I) g
      (metricRm04 (I := I) (M := M) g)
      (metricCurvatureSections g).rm04Realizes
  have hInput : ∀ X Y Z W : TangentSpace I x,
      ((metricRm04 (I := I) (M := M) g) x) (vec4 Y X Z W) =
        -(((metricRm04 (I := I) (M := M) g) x) (vec4 X Y Z W)) := by
    intro X Y Z W
    exact rm04InputSkewAt_of_leviCivita_realizes (I := I) g
      (metricRm04 (I := I) (M := M) g)
      (metricCurvatureSections g).rm04Realizes X Y Z W
  have hRicSymm : ∀ i j : Idx,
      metricRicciAt (I := I) (M := M) g x (vec2 (basis i) (basis j)) =
        metricRicciAt (I := I) (M := M) g x (vec2 (basis j) (basis i)) := by
    intro i j
    exact ricciSymm_of_rm04 (I := I) basis delta
      (metricRicciAt (I := I) (M := M) g x)
      ((metricRm04 (I := I) (M := M) g) x)
      hTrace hPair hOutput hInput hInv i j
  have hca := contracted_curvatureAction0SAt_vec2_eq (I := I) g basis delta hinv
    (metricRm13 (I := I) (M := M) g)
    ((metricRm04 (I := I) (M := M) g) x)
    (metricRicciAt (I := I) (M := M) g x)
    hLower hTrace hPair hOutput hFirst hRicSymm hInv a b
  have hleft :
      (∑ i : Idx,
        curvatureAction0SAt (I := I) (metricRm13 (I := I) (M := M) g)
          (metricRicciAt (I := I) (M := M) g x)
          (basis i) (basis a) (vec2 (basis b) (basis i))) =
        ∑ k : Idx, ∑ l : Idx,
          delta k l *
            curvatureAction0SAt (I := I) (metricRm13 (I := I) (M := M) g)
              (metricRicciAt (I := I) (M := M) g x)
              (basis k) (basis a) (vec2 (basis b) (basis l)) := by
    rw [show (∑ i : Idx,
        curvatureAction0SAt (I := I) (metricRm13 (I := I) (M := M) g)
          (metricRicciAt (I := I) (M := M) g x)
          (basis i) (basis a) (vec2 (basis b) (basis i))) =
        ∑ k : Idx, ∑ l : Idx, delta k l *
          curvatureAction0SAt (I := I) (metricRm13 (I := I) (M := M) g)
            (metricRicciAt (I := I) (M := M) g x)
            (basis k) (basis a) (vec2 (basis b) (basis l)) by
      simp only [delta, identityInvMetric, diagonalInvMetric]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sum_ite_mul]]
  have hright := hca
  rw [← hleft] at hca
  rw [ricciSquare_apply_orthonormal (I := I) g x basis horth a b,
    rmRicciContraction_apply_orthonormal (I := I) g x basis horth a b]
  linarith

theorem metricTraceFirstTwo_nabla2Ric_eq_half_hessian_add_ricciSquare_sub_curvatureRicci
    (g : SmoothRiemannianMetric I M) (x : M) :
    metricTraceFirstTwo0STensor (I := I) g
        ((metricNabla2Ric (I := I) (M := M) g x).domDomCongr divPPerm) =
      (1 / 2 : ℝ) • hessianScalar (I := I) (M := M) g x +
        ricciSquare (I := I) (M := M) g x -
        rmRicciContraction (I := I) (M := M) g x := by
  classical
  obtain ⟨basis, horth⟩ :=
    exists_orthonormal_basis (I := I) (M := M) g x
  apply ext0S_basis (I := I) basis
  intro slots
  let a : Fin (Module.finrank ℝ (TangentSpace I x)) := slots 0
  let b : Fin (Module.finrank ℝ (TangentSpace I x)) := slots 1
  have hslots : (fun i : Fin 2 => basis (slots i)) = vec2 (basis a) (basis b) := by
    funext i
    fin_cases i <;> rfl
  simp only [component0S_apply, hslots]
  rw [metricTraceFirstTwo_divPPerm_apply_orthonormal (I := I) g x basis horth
    (basis a) (basis b)]
  simp only [Tensor0SSpace.add_apply, Tensor0SSpace.sub_apply,
    Tensor0SSpace.smul_apply, smul_eq_mul]
  have hRicci := metricRicciIdentityAt (I := I) (M := M) g x
  have hstep (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      metricNabla2Ric (I := I) (M := M) g x
          (vec4 (basis i) (basis a) (basis b) (basis i)) -
        metricNabla2Ric (I := I) (M := M) g x
          (vec4 (basis a) (basis i) (basis b) (basis i)) =
      curvatureAction0SAt (I := I) (metricRm13 (I := I) (M := M) g)
        (metricRicciAt (I := I) (M := M) g x)
        (basis i) (basis a) (vec2 (basis b) (basis i)) := by
    have h := hRicci (basis i) (basis a) (vec2 (basis b) (basis i))
    have hinput₁ :
        metricTraceInput (I := I) (basis i) (basis a) (vec2 (basis b) (basis i)) =
          vec4 (basis i) (basis a) (basis b) (basis i) := by
      funext q
      fin_cases q <;> rfl
    have hinput₂ :
        metricTraceInput (I := I) (basis a) (basis i) (vec2 (basis b) (basis i)) =
          vec4 (basis a) (basis i) (basis b) (basis i) := by
      funext q
      fin_cases q <;> rfl
    simpa only [hinput₁, hinput₂] using h
  have hsum :
      (∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
        metricNabla2Ric (I := I) (M := M) g x
          (vec4 (basis i) (basis a) (basis b) (basis i))) =
        (∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
          metricNabla2Ric (I := I) (M := M) g x
            (vec4 (basis a) (basis i) (basis b) (basis i))) +
          ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
            curvatureAction0SAt (I := I) (metricRm13 (I := I) (M := M) g)
              (metricRicciAt (I := I) (M := M) g x)
              (basis i) (basis a) (vec2 (basis b) (basis i)) := by
    have h :
        (∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
          (metricNabla2Ric (I := I) (M := M) g x
              (vec4 (basis i) (basis a) (basis b) (basis i)) -
            metricNabla2Ric (I := I) (M := M) g x
              (vec4 (basis a) (basis i) (basis b) (basis i)))) =
          ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
            curvatureAction0SAt (I := I) (metricRm13 (I := I) (M := M) g)
              (metricRicciAt (I := I) (M := M) g x)
              (basis i) (basis a) (vec2 (basis b) (basis i)) :=
      Finset.sum_congr rfl fun i _ => hstep i
    rw [Finset.sum_sub_distrib] at h
    linarith
  have hsymm :
      (∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
        metricNabla2Ric (I := I) (M := M) g x
          (vec4 (basis a) (basis i) (basis b) (basis i))) =
        ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
          metricNabla2Ric (I := I) (M := M) g x
            (vec4 (basis a) (basis i) (basis i) (basis b)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [metricNabla2Ric_last_two_symm]
  have hhess := hessianTrace_eq_half_hessianScalar (I := I) g x basis horth
    (basis a) (basis b)
  have hcurv := curvatureAction_sum_eq_ricciSquare_sub_rmRicci (I := I) g x basis horth a b
  rw [hsum, hsymm, hhess, hcurv]
  ring

end DifferentialGeometry.Geometry.Curvature

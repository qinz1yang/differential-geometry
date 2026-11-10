module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Weitzenbock
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Bounds.CovariantTwoTensor.FrameExpansion
public import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.Commutator.GradientField
public import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.RicciTrace.Basic
import all DifferentialGeometry.Geometry.Connection.TensorNabla.Curvature.Tensor0S

@[expose] public section

open Bundle Manifold
open scoped ContDiff

local instance DifferentialGeometry.Geometry.Curvature.RoughLaplacian.MovingFrame.GradientSlotCurvatureDecomposition.leviCivitaConnection_isContMDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) ∞ :=
  DifferentialGeometry.Geometry.Connection.LeviCivita_isContMDiff (I := I) g

open DifferentialGeometry.TensorMetric
  (covariantTensorInnerPointwise
    tensorInnerPointwise_0s_eq_diag_sum_orthoFrame
    tensorInnerPointwise_0s_symm)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SNabla DifferentialGeometry.TensorRSNabla
    DifferentialGeometry.TensorMultilinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]


omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem baseSlotCurv_eq_riemannOp
    (g : SmoothRiemannianMetric I M)
    (X W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (u : TangentSpace I x) :
    baseSlotCurv (I := I) g X W x u =
      riemannOp (leviCivitaConnection (I := I) g) x (X x) (W x) u := by
  rw [baseSlotCurv]
  simp only [LeviCivita_eq_leviCivitaConnection]
  rw [riemannSec_eq_riemannOp_smooth (cov := leviCivitaConnection (I := I) g) X.contMDiff W.contMDiff
    (smoothExtensionTangent_contMDiff (I := I) x u)]
  rw [smoothExtensionTangent_eq (I := I) x u]

def gradSlotCurv (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    (X W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    Tensor0SSpace (s + 1) I x :=
  riemannSec (tensor0SCovariantDerivative I M (s + 1) (leviCivitaConnection (I := I) g))
    (fun b => X b) (fun b => W b) (unitGradFieldCovariantTensor (I := I) (M := M) g s S) x

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradSlotCurv_toModel_eq_baseSlot_sum
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    (X W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (x : M) (u : Fin (s + 1) → TangentSpace I x) :
    Tensor0SSpace.eval (gradSlotCurv (I := I) (M := M) g s S X W x) u =
      - ∑ k : Fin (s + 1),
          Tensor0SSpace.eval (unitGradFieldCovariantTensor (I := I) (M := M) g s S x)
            (Function.update u k (baseSlotCurv (I := I) g X W x (u k))) := by
  rw [gradSlotCurv]
  exact riemannSec_tensorCov_baseSlot_eval (I := I) (M := M) g (s + 1) X W
    (unitGradFieldCovariantTensor (I := I) (M := M) g s S)
    (contMDiff_unitGradFieldCovariantTensor (I := I) (M := M) g s S) x u

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradSlotCurv_toModel_eq_leading_add_tail
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    (X W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (x : M) (u : Fin (s + 1) → TangentSpace I x) :
    Tensor0SSpace.eval (gradSlotCurv (I := I) (M := M) g s S X W x) u =
      - (Tensor0SSpace.eval (unitGradFieldCovariantTensor (I := I) (M := M) g s S x)
            (Function.update u 0 (baseSlotCurv (I := I) g X W x (u 0))) +
          ∑ k : Fin s,
            Tensor0SSpace.eval (unitGradFieldCovariantTensor (I := I) (M := M) g s S x)
              (Function.update u k.succ
                (baseSlotCurv (I := I) g X W x (u k.succ)))) := by
  rw [gradSlotCurv_toModel_eq_baseSlot_sum, Fin.sum_univ_succ]

def orthoFrameSec (g : SmoothRiemannianMetric I M) (x : M)
    (i : Fin (Module.finrank ℝ E)) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
    (smoothOrthoFrame_smooth (I := I) g x i)

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
@[simp] lemma orthoFrameSec_apply (g : SmoothRiemannianMetric I M) (x : M)
    (i : Fin (Module.finrank ℝ E)) (b : M) :
    orthoFrameSec (I := I) (M := M) g x i b = smoothOrthoFrame (I := I) g x i b := rfl

omit [CompactSpace M] in
theorem gradSlotCurv_frameSum_toModel_eq
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (x : M) (u : Fin (s + 1) → TangentSpace I x) :
    (∑ i : Fin (Module.finrank ℝ E),
        Tensor0SSpace.eval
          (gradSlotCurv (I := I) (M := M) g s S (orthoFrameSec (I := I) (M := M) g x i) W x) u) =
      ∑ i : Fin (Module.finrank ℝ E),
        - (Tensor0SSpace.eval (unitGradFieldCovariantTensor (I := I) (M := M) g s S x)
              (Function.update u 0
                (riemannOp (leviCivitaConnection (I := I) g) x
                  (smoothOrthoFrame (I := I) g x i x) (W x) (u 0))) +
            ∑ k : Fin s,
              Tensor0SSpace.eval (unitGradFieldCovariantTensor (I := I) (M := M) g s S x)
                (Function.update u k.succ
                  (riemannOp (leviCivitaConnection (I := I) g) x
                    (smoothOrthoFrame (I := I) g x i x) (W x) (u k.succ)))) := by
  simp only [gradSlotCurv_toModel_eq_leading_add_tail,
    baseSlotCurv_eq_riemannOp, orthoFrameSec_apply]

omit [CompactSpace M] [I.Boundaryless] in
theorem ricEndoRaisedFib_inner_eq_frame_trace
    (g : SmoothRiemannianMetric I M) (x : M) (v w : TangentSpace I x) :
    g.inner x (ricEndoRaisedFib (I := I) g x v) w =
      ∑ i : Fin (Module.finrank ℝ E),
        g.inner x (riemannOp (leviCivitaConnection (I := I) g) x
          (smoothOrthoFrame (I := I) g x i x) v w)
          (smoothOrthoFrame (I := I) g x i x) := by
  rw [inner_ricEndoRaisedFib (I := I) (M := M) g x v w]
  have htrace := smoothOrthoFrame_riemannOp_trace_eq_ricci (I := I) (M := M) g x v w
  simpa only [LeviCivita_eq_leviCivitaConnection] using htrace.symm

omit [NeZero (Module.finrank ℝ E)] in
theorem ricTraceSection_apply_leadingSlot
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    (x : M) (v0 : TangentSpace I x) (vs : Fin s → TangentSpace I x) :
    Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (ricTraceSection (I := I) (M := M) g s S).toSection x)
          (unitZeroSec (I := I) (M := M) x)) (Fin.cons v0 vs) =
      Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (covGrad (I := I) (M := M) g 0 s S).toSection x)
          (unitZeroSec (I := I) (M := M) x))
        (Fin.cons (ricEndoRaisedFib (I := I) g x v0) vs) := by
  classical
  have hval : (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
        (ricTraceSection (I := I) (M := M) g s S).toSection x)
        (unitZeroSec (I := I) (M := M) x) =
      ricSlotOpFib (I := I) (M := M) g s x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (covGrad (I := I) (M := M) g 0 s S).toSection x)
          (unitZeroSec (I := I) (M := M) x)) := by
    rw [ricTraceSection_toSection, ricSlotOpField_toSection]
    rfl
  rw [hval]
  rw [ricSlotOpFib_apply_eval (I := I) (M := M) g s x
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
      (covGrad (I := I) (M := M) g 0 s S).toSection x)
      (unitZeroSec (I := I) (M := M) x)) v0 vs]
  rw [tensor0S_curry_apply_eval (I := I) (M := M) (n := s)
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
      (covGrad (I := I) (M := M) g 0 s S).toSection x)
      (unitZeroSec (I := I) (M := M) x)) (ricEndoRaisedFib (I := I) g x v0) vs]

private lemma slot_skew_cancel {n s : ℕ} (k : Fin (s + 1)) (Rmat : Fin n → Fin n → ℝ)
    (hskew : ∀ a c, Rmat a c + Rmat c a = 0)
    (P Q : (Fin (s + 1) → Fin n) → ℝ) :
    (∑ φ : Fin (s + 1) → Fin n, ∑ c : Fin n, Rmat (φ k) c * (P (Function.update φ k c) * Q φ))
      + (∑ φ : Fin (s + 1) → Fin n, ∑ c : Fin n,
          Rmat (φ k) c * (P φ * Q (Function.update φ k c))) = 0 := by
  classical
  rw [Fintype.sum_prod_type
        (f := fun p : (Fin (s + 1) → Fin n) × Fin n =>
          Rmat (p.1 k) p.2 * (P (Function.update p.1 k p.2) * Q p.1)) |>.symm,
      Fintype.sum_prod_type
        (f := fun p : (Fin (s + 1) → Fin n) × Fin n =>
          Rmat (p.1 k) p.2 * (P p.1 * Q (Function.update p.1 k p.2))) |>.symm]
  rw [show (∑ p : (Fin (s + 1) → Fin n) × Fin n,
        Rmat (p.1 k) p.2 * (P (Function.update p.1 k p.2) * Q p.1))
      = (∑ p : (Fin (s + 1) → Fin n) × Fin n,
          Rmat p.2 (p.1 k) * (P p.1 * Q (Function.update p.1 k p.2)))
    from by
      apply Finset.sum_nbij' (fun p => (Function.update p.1 k p.2, p.1 k))
        (fun p => (Function.update p.1 k p.2, p.1 k))
      · intro p _; exact Finset.mem_univ _
      · intro p _; exact Finset.mem_univ _
      · rintro ⟨φ, c⟩ _; simp [Function.update_idem]
      · rintro ⟨φ, c⟩ _; simp [Function.update_idem]
      · rintro ⟨φ, c⟩ _
        simp only [Function.update_self, Function.update_idem, Function.update_eq_self]]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  rintro ⟨φ, c⟩ _
  simp only
  have hs := hskew (φ k) c
  have hrw : Rmat c (φ k) * (P φ * Q (Function.update φ k c))
      + Rmat (φ k) c * (P φ * Q (Function.update φ k c))
      = (Rmat (φ k) c + Rmat c (φ k)) * (P φ * Q (Function.update φ k c)) := by ring
  rw [hrw, hs, zero_mul]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma curv_inner_left_reduce
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (X W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (T U : Π b : M, Tensor0SSpace (s + 1) I b)
    (hT : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel (s + 1) ℝ E)) ∞
      (fun b => TotalSpace.mk' (Tensor0SModel (s + 1) ℝ E)
        (E := fun z : M => Tensor0SSpace (s + 1) I z) b (T b)))
    (x : M)
    (bse : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (hbse_orth : ∀ a b, g.inner x (bse a) (bse b) = if a = b then 1 else 0)
    (hbse_exp : ∀ v : TangentSpace I x, v = ∑ c, g.inner x (bse c) v • bse c) :
    covariantTensorInnerPointwise (I := I) (M := M) (s + 1) g x
        (Tensor0SSpace.toModel
          (riemannSec (tensor0SCovariantDerivative I M (s + 1) (leviCivitaConnection (I := I) g))
            (fun b => X b) (fun b => W b) T x))
        (Tensor0SSpace.toModel (U x)) =
      - ∑ k : Fin (s + 1), ∑ φ : Fin (s + 1) → Fin (Module.finrank ℝ E),
          ∑ c : Fin (Module.finrank ℝ E),
          g.inner x (baseSlotCurv (I := I) g X W x (bse (φ k))) (bse c) *
            (Tensor0SSpace.eval (T x) (fun j => bse ((Function.update φ k c) j)) *
              Tensor0SSpace.eval (U x) (fun j => bse (φ j))) := by
  classical
  let F := ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) (s + 1) x)
    (T x)).toMultilinearMap
  let V (φ : Fin (s + 1) → Fin (Module.finrank ℝ E)) (j : Fin (s + 1)) := bse (φ j)
  let R (φ : Fin (s + 1) → Fin (Module.finrank ℝ E)) (k : Fin (s + 1)) :=
    baseSlotCurv (I := I) g X W x (bse (φ k))
  let Q (φ : Fin (s + 1) → Fin (Module.finrank ℝ E)) := Tensor0SSpace.eval (U x) (V φ)
  have hexp_slot (φ : Fin (s + 1) → Fin (Module.finrank ℝ E)) (k : Fin (s + 1)) :
      Tensor0SSpace.eval (T x) (Function.update (V φ) k (R φ k)) =
        ∑ c : Fin (Module.finrank ℝ E), g.inner x (R φ k) (bse c) *
          Tensor0SSpace.eval (T x) (V (Function.update φ k c)) := by
    change F (Function.update (V φ) k (R φ k)) =
      ∑ c : Fin (Module.finrank ℝ E), g.inner x (R φ k) (bse c) *
        F (V (Function.update φ k c))
    calc
      F (Function.update (V φ) k (R φ k)) =
          F (Function.update (V φ) k (∑ c, g.inner x (bse c) (R φ k) • bse c)) :=
        congrArg (fun v => F (Function.update (V φ) k v)) (hbse_exp (R φ k))
      _ = ∑ c, F (Function.update (V φ) k (g.inner x (bse c) (R φ k) • bse c)) :=
        F.map_update_sum (t := (Finset.univ : Finset (Fin (Module.finrank ℝ E))))
          (i := k) (g := fun c => g.inner x (bse c) (R φ k) • bse c) (m := V φ)
      _ = ∑ c, g.inner x (R φ k) (bse c) * F (V (Function.update φ k c)) := by
        refine Finset.sum_congr rfl (fun c _ => ?_)
        have hupd : Function.update (V φ) k (bse c) = V (Function.update φ k c) := by
          funext j
          change Function.update (fun j => bse (φ j)) k (bse c) j =
            bse (Function.update φ k c j)
          by_cases hjk : j = k
          · subst j; simp only [Function.update_self]
          · rw [Function.update_of_ne hjk, Function.update_of_ne hjk]
        rw [F.map_update_smul (m := V φ) (i := k)
          (c := g.inner x (bse c) (R φ k)) (x := bse c), smul_eq_mul,
          g.symm x (bse c) (R φ k), hupd]
  have hslot (φ : Fin (s + 1) → Fin (Module.finrank ℝ E)) :
      Tensor0SSpace.eval
          (riemannSec (tensor0SCovariantDerivative I M (s + 1) (leviCivitaConnection (I := I) g))
            (fun b => X b) (fun b => W b) T x) (V φ) =
        - ∑ k : Fin (s + 1), ∑ c : Fin (Module.finrank ℝ E),
          g.inner x (R φ k) (bse c) * Tensor0SSpace.eval (T x) (V (Function.update φ k c)) := by
    calc
      _ = - ∑ k : Fin (s + 1), Tensor0SSpace.eval (T x)
          (Function.update (V φ) k (R φ k)) :=
        riemannSec_tensorCov_baseSlot_eval (I := I) (M := M) g (s + 1) X W T hT x (V φ)
      _ = _ := congrArg Neg.neg (Finset.sum_congr rfl (fun k _ => hexp_slot φ k))
  rw [tensorInnerPointwise_0s_eq_diag_sum_orthoFrame (I := I) (M := M) g x (s + 1) bse hbse_orth]
  simp only [Tensor0SSpace.toModel_apply_tangent]
  change (∑ φ : Fin (s + 1) → Fin (Module.finrank ℝ E),
      Tensor0SSpace.eval
        (riemannSec (tensor0SCovariantDerivative I M (s + 1) (leviCivitaConnection (I := I) g))
          (fun b => X b) (fun b => W b) T x) (V φ) * Q φ) =
    - ∑ k : Fin (s + 1), ∑ φ : Fin (s + 1) → Fin (Module.finrank ℝ E),
      ∑ c : Fin (Module.finrank ℝ E), g.inner x (R φ k) (bse c) *
        (Tensor0SSpace.eval (T x) (V (Function.update φ k c)) * Q φ)
  calc
    _ = ∑ φ : Fin (s + 1) → Fin (Module.finrank ℝ E),
        (- ∑ k : Fin (s + 1), ∑ c : Fin (Module.finrank ℝ E),
          g.inner x (R φ k) (bse c) * Tensor0SSpace.eval (T x) (V (Function.update φ k c))) *
            Q φ :=
      Finset.sum_congr rfl (fun φ _ => congrArg (fun a : ℝ => a * Q φ) (hslot φ))
    _ = - ∑ φ : Fin (s + 1) → Fin (Module.finrank ℝ E), ∑ k : Fin (s + 1),
        ∑ c : Fin (Module.finrank ℝ E), g.inner x (R φ k) (bse c) *
          (Tensor0SSpace.eval (T x) (V (Function.update φ k c)) * Q φ) := by
      simp only [neg_mul, Finset.sum_mul, mul_assoc, Finset.sum_neg_distrib]
    _ = _ := by rw [Finset.sum_comm]

omit [CompactSpace M] in
theorem tensor0SCov_riemannSec_metric_skew_section
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (X W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (T U : Π b : M, Tensor0SSpace (s + 1) I b)
    (hT : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel (s + 1) ℝ E)) ∞
      (fun b => TotalSpace.mk' (Tensor0SModel (s + 1) ℝ E)
        (E := fun z : M => Tensor0SSpace (s + 1) I z) b (T b)))
    (hU : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel (s + 1) ℝ E)) ∞
      (fun b => TotalSpace.mk' (Tensor0SModel (s + 1) ℝ E)
        (E := fun z : M => Tensor0SSpace (s + 1) I z) b (U b)))
    (x : M) :
    covariantTensorInnerPointwise (I := I) (M := M) (s + 1) g x
        (Tensor0SSpace.toModel
          (riemannSec (tensor0SCovariantDerivative I M (s + 1) (leviCivitaConnection (I := I) g))
            (fun b => X b) (fun b => W b) T x))
        (Tensor0SSpace.toModel (U x))
      + covariantTensorInnerPointwise (I := I) (M := M) (s + 1) g x
        (Tensor0SSpace.toModel (T x))
        (Tensor0SSpace.toModel
          (riemannSec (tensor0SCovariantDerivative I M (s + 1) (leviCivitaConnection (I := I) g))
            (fun b => X b) (fun b => W b) U x)) = 0 := by
  classical
  obtain ⟨n, e, hn, horth, _hpar, hexp, _⟩ := tangent_frame_expansion (I := I) (M := M) g x
  have hn' : n = Module.finrank ℝ E := hn
  subst hn'
  have he_li : LinearIndependent ℝ e := by
    rw [linearIndependent_iff']
    intro fs c hsum k hk_mem
    have h_zero : g.inner x (e k) (∑ j ∈ fs, c j • e j) = 0 := by rw [hsum]; simp
    rw [map_sum] at h_zero
    have h_pull : ∀ j ∈ fs, g.inner x (e k) (c j • e j) = c j * (if k = j then (1 : ℝ) else 0) := by
      intro j _
      rw [(g.inner x (e k)).map_smul (c j) (e j), smul_eq_mul, horth k j]
    rw [Finset.sum_congr rfl h_pull, Finset.sum_eq_single_of_mem k hk_mem] at h_zero
    · rwa [ite_eq_left rfl, mul_one] at h_zero
    · intro j _ hjk; rw [ite_eq_right (fun h => hjk h.symm), mul_zero]
  have hcard : Fintype.card (Fin (Module.finrank ℝ E)) = Module.finrank ℝ E := Fintype.card_fin _
  set bse : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    basisOfLinearIndependentOfCardEqFinrank he_li hcard with hbse_def
  have hbse_eq : ∀ i, bse i = e i := fun i => by
    rw [hbse_def]; exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank he_li hcard) i
  have hbse_orth : ∀ a b, g.inner x (bse a) (bse b) = if a = b then 1 else 0 := fun a b => by
    rw [hbse_eq a, hbse_eq b]; exact horth a b
  have hbse_exp : ∀ v : TangentSpace I x, v = ∑ c, g.inner x (bse c) v • bse c := fun v => by
    conv_lhs => rw [hexp v]
    exact Finset.sum_congr rfl (fun c _ => by rw [hbse_eq c])
  let Rmat (a c : Fin (Module.finrank ℝ E)) :=
    g.inner x (baseSlotCurv (I := I) g X W x (bse a)) (bse c)
  let P (φ : Fin (s + 1) → Fin (Module.finrank ℝ E)) :=
    Tensor0SSpace.eval (T x) (fun j => bse (φ j))
  let Q (φ : Fin (s + 1) → Fin (Module.finrank ℝ E)) :=
    Tensor0SSpace.eval (U x) (fun j => bse (φ j))
  have hRmat_skew (a c : Fin (Module.finrank ℝ E)) :
      Rmat a c + Rmat c a = 0 := by
    dsimp only [Rmat]
    rw [baseSlotCurv_eq_riemannOp (I := I) g X W x (bse a),
        baseSlotCurv_eq_riemannOp (I := I) g X W x (bse c),
        g.symm x (riemannOp (leviCivitaConnection (I := I) g) x (X x) (W x) (bse c)) (bse a)]
    have hsk := riemannOp_metric_skew (I := I) g x (X x) (W x) (bse a) (bse c)
    simp only [LeviCivita_eq_leviCivitaConnection] at hsk
    linarith only [hsk]
  have hL := curv_inner_left_reduce (I := I) (M := M) g s X W T U hT x bse hbse_orth hbse_exp
  have hsymm := tensorInnerPointwise_0s_symm (I := I) (M := M) g x (s + 1)
    (Tensor0SSpace.toModel (T x))
    (Tensor0SSpace.toModel
      (riemannSec (tensor0SCovariantDerivative I M (s + 1) (leviCivitaConnection (I := I) g))
        (fun b => X b) (fun b => W b) U x))
  have hR := curv_inner_left_reduce (I := I) (M := M) g s X W U T hU x bse hbse_orth hbse_exp
  rw [hL, hsymm, hR]
  change (- ∑ k : Fin (s + 1), ∑ φ : Fin (s + 1) → Fin (Module.finrank ℝ E),
      ∑ c : Fin (Module.finrank ℝ E), Rmat (φ k) c * (P (Function.update φ k c) * Q φ))
    + (- ∑ k : Fin (s + 1), ∑ φ : Fin (s + 1) → Fin (Module.finrank ℝ E),
      ∑ c : Fin (Module.finrank ℝ E), Rmat (φ k) c * (Q (Function.update φ k c) * P φ)) = 0
  rw [← neg_add, neg_eq_zero, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro k _
  have hcomm :
      (∑ φ : Fin (s + 1) → Fin (Module.finrank ℝ E), ∑ c : Fin (Module.finrank ℝ E),
        Rmat (φ k) c * (Q (Function.update φ k c) * P φ)) =
      ∑ φ : Fin (s + 1) → Fin (Module.finrank ℝ E), ∑ c : Fin (Module.finrank ℝ E),
        Rmat (φ k) c * (P φ * Q (Function.update φ k c)) :=
    Finset.sum_congr rfl (fun φ _ => Finset.sum_congr rfl (fun c _ =>
      congrArg (fun z : ℝ => Rmat (φ k) c * z) (mul_comm _ _)))
  rw [hcomm]
  exact slot_skew_cancel k Rmat hRmat_skew P Q

omit [CompactSpace M] in
theorem tensor0SCov_riemannOp_metric_skew
    (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (v w : TangentSpace I x) (T U : Tensor0SSpace (s + 1) I x) :
    covariantTensorInnerPointwise (I := I) (M := M) (s + 1) g x
        (Tensor0SSpace.toModel
          (riemannOp (tensor0SCovariantDerivative I M (s + 1) (leviCivitaConnection (I := I) g)) x v w T))
        (Tensor0SSpace.toModel U)
      + covariantTensorInnerPointwise (I := I) (M := M) (s + 1) g x
        (Tensor0SSpace.toModel T)
        (Tensor0SSpace.toModel
          (riemannOp (tensor0SCovariantDerivative I M (s + 1) (leviCivitaConnection (I := I) g)) x v w U)) =
      0 := by
  classical
  set cov := tensor0SCovariantDerivative I M (s + 1) (leviCivitaConnection (I := I) g) with hcov
  set Xext : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ContMDiffSection.mk (fun b => smoothExtensionTangent (I := I) x v b)
      (smoothExtensionTangent_contMDiff (I := I) x v) with hXext
  set Wext : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ContMDiffSection.mk (fun b => smoothExtensionTangent (I := I) x w b)
      (smoothExtensionTangent_contMDiff (I := I) x w) with hWext
  set Text : Π b : M, Tensor0SSpace (s + 1) I b :=
    fun b => smoothExtensionFiber (I := I) (F := Tensor0SModel (s + 1) ℝ E)
      (V := fun b : M => Tensor0SSpace (s + 1) I b) x T b with hText
  set Uext : Π b : M, Tensor0SSpace (s + 1) I b :=
    fun b => smoothExtensionFiber (I := I) (F := Tensor0SModel (s + 1) ℝ E)
      (V := fun b : M => Tensor0SSpace (s + 1) I b) x U b with hUext
  have hXc : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun b => TotalSpace.mk' E
      (E := fun z : M => TangentSpace I z) b (Xext b)) := Xext.contMDiff
  have hWc : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun b => TotalSpace.mk' E
      (E := fun z : M => TangentSpace I z) b (Wext b)) := Wext.contMDiff
  have hTc : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel (s + 1) ℝ E)) ∞
      (fun b => TotalSpace.mk' (Tensor0SModel (s + 1) ℝ E)
        (E := fun z : M => Tensor0SSpace (s + 1) I z) b (Text b)) :=
    smoothExtensionFiber_contMDiff (I := I) (F := Tensor0SModel (s + 1) ℝ E)
      (V := fun b : M => Tensor0SSpace (s + 1) I b) x T
  have hUc : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel (s + 1) ℝ E)) ∞
      (fun b => TotalSpace.mk' (Tensor0SModel (s + 1) ℝ E)
        (E := fun z : M => Tensor0SSpace (s + 1) I z) b (Uext b)) :=
    smoothExtensionFiber_contMDiff (I := I) (F := Tensor0SModel (s + 1) ℝ E)
      (V := fun b : M => Tensor0SSpace (s + 1) I b) x U
  have hXx : Xext x = v := smoothExtensionTangent_eq (I := I) x v
  have hWx : Wext x = w := smoothExtensionTangent_eq (I := I) x w
  have hTx : Text x = T := smoothExtensionFiber_eq (I := I) (F := Tensor0SModel (s + 1) ℝ E)
    (V := fun b : M => Tensor0SSpace (s + 1) I b) x T
  have hUx : Uext x = U := smoothExtensionFiber_eq (I := I) (F := Tensor0SModel (s + 1) ℝ E)
    (V := fun b : M => Tensor0SSpace (s + 1) I b) x U
  have hRT : riemannOp cov x v w T = riemannSec cov (fun b => Xext b) (fun b => Wext b) Text x := by
    rw [← hXx, ← hWx, ← hTx]
    exact (riemannSec_eq_riemannOp_smooth (cov := cov) hXc hWc hTc).symm
  have hRU : riemannOp cov x v w U = riemannSec cov (fun b => Xext b) (fun b => Wext b) Uext x := by
    rw [← hXx, ← hWx, ← hUx]
    exact (riemannSec_eq_riemannOp_smooth (cov := cov) hXc hWc hUc).symm
  rw [hRT, hRU]
  rw [show T = Text x from hTx.symm, show U = Uext x from hUx.symm]
  exact tensor0SCov_riemannSec_metric_skew_section (I := I) (M := M) g s Xext Wext Text Uext
    hTc hUc x

omit [CompactSpace M] in
theorem gradSlotCurv_pairing_covGrad_eq_zero
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    (X W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    covariantTensorInnerPointwise (I := I) (M := M) (s + 1) g x
        (Tensor0SSpace.toModel (gradSlotCurv (I := I) (M := M) g s S X W x))
        (Tensor0SSpace.toModel (unitGradFieldCovariantTensor (I := I) (M := M) g s S x)) = 0 := by
  classical
  have hskew := tensor0SCov_riemannSec_metric_skew_section (I := I) (M := M) g s X W
    (unitGradFieldCovariantTensor (I := I) (M := M) g s S) (unitGradFieldCovariantTensor (I := I) (M := M) g s S)
    (contMDiff_unitGradFieldCovariantTensor (I := I) (M := M) g s S)
    (contMDiff_unitGradFieldCovariantTensor (I := I) (M := M) g s S) x
  rw [gradSlotCurv]
  have hsymm := tensorInnerPointwise_0s_symm (I := I) (M := M) g x (s + 1)
    (Tensor0SSpace.toModel
      (riemannSec (tensor0SCovariantDerivative I M (s + 1) (leviCivitaConnection (I := I) g))
        (fun b => X b) (fun b => W b) (unitGradFieldCovariantTensor (I := I) (M := M) g s S) x))
    (Tensor0SSpace.toModel (unitGradFieldCovariantTensor (I := I) (M := M) g s S x))
  rw [← hsymm] at hskew
  linarith [hskew]

end Curvature
end Geometry
end DifferentialGeometry

end

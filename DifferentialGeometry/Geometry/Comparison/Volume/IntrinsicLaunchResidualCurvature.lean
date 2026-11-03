module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJet

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

private def residualSlots3
    (x y z : DifferentialGeometry.CheegerGromovCompactness.CurvatureJetTerm) :
    Fin 3 → DifferentialGeometry.CheegerGromovCompactness.CurvatureJetTerm :=
  Fin.cons x (Fin.cons y (fun _ ↦ z))

private def residualSlots4
    (w x y z : DifferentialGeometry.CheegerGromovCompactness.CurvatureJetTerm) :
    Fin 4 → DifferentialGeometry.CheegerGromovCompactness.CurvatureJetTerm :=
  Fin.cons w (residualSlots3 x y z)

private def residualCorrTerm (n : ℕ) :
    DifferentialGeometry.CheegerGromovCompactness.CurvatureJetTerm :=
  let T := DifferentialGeometry.CheegerGromovCompactness.CurvatureJetTerm.atom
    DifferentialGeometry.CheegerGromovCompactness.IntrinsicJacobiJetAtom.pathT
  let dT := DifferentialGeometry.CheegerGromovCompactness.CurvatureJetTerm.atom
    DifferentialGeometry.CheegerGromovCompactness.IntrinsicJacobiJetAtom.pathDt
  let A := DifferentialGeometry.CheegerGromovCompactness.CurvatureJetTerm.atom
    (DifferentialGeometry.CheegerGromovCompactness.IntrinsicJacobiJetAtom.aJet 0)
  let dA := DifferentialGeometry.CheegerGromovCompactness.CurvatureJetTerm.atom
    (DifferentialGeometry.CheegerGromovCompactness.IntrinsicJacobiJetAtom.aTime 0)
  let B := DifferentialGeometry.CheegerGromovCompactness.CurvatureJetTerm.atom
    (DifferentialGeometry.CheegerGromovCompactness.IntrinsicJacobiJetAtom.bJet n)
  let dB := DifferentialGeometry.CheegerGromovCompactness.CurvatureJetTerm.atom
    (DifferentialGeometry.CheegerGromovCompactness.IntrinsicJacobiJetAtom.bTime n)
  DifferentialGeometry.CheegerGromovCompactness.CurvatureJetTerm.curv 1
      (residualSlots4 T A T B) +
    DifferentialGeometry.CheegerGromovCompactness.CurvatureJetTerm.curv 0
      (residualSlots3 dA T B) +
    DifferentialGeometry.CheegerGromovCompactness.CurvatureJetTerm.curv 0
      (residualSlots3 A dT B) +
    (2 : ℝ) • DifferentialGeometry.CheegerGromovCompactness.CurvatureJetTerm.curv 0
      (residualSlots3 A T dB) +
    DifferentialGeometry.CheegerGromovCompactness.CurvatureJetTerm.curv 1
      (residualSlots4 A B T T) +
    DifferentialGeometry.CheegerGromovCompactness.CurvatureJetTerm.curv 0
      (residualSlots3 B dA T) +
    DifferentialGeometry.CheegerGromovCompactness.CurvatureJetTerm.curv 0
      (residualSlots3 B T dA)

open DifferentialGeometry.CheegerGromovCompactness in
private theorem residualLaunch_zero :
    CurvatureJetTerm.zero.launchDeriv = CurvatureJetTerm.zero := rfl

open DifferentialGeometry.CheegerGromovCompactness in
private theorem residualLaunch_add (x y : CurvatureJetTerm) :
    (CurvatureJetTerm.add x y).launchDeriv =
      CurvatureJetTerm.add x.launchDeriv y.launchDeriv := rfl

open DifferentialGeometry.CheegerGromovCompactness in
private theorem residualLaunch_scale (c : ℝ) (x : CurvatureJetTerm) :
    (CurvatureJetTerm.scale c x).launchDeriv =
      CurvatureJetTerm.scale c x.launchDeriv := rfl

open DifferentialGeometry.CheegerGromovCompactness in
private theorem residualLaunch_pathT :
    (CurvatureJetTerm.atom IntrinsicJacobiJetAtom.pathT).launchDeriv =
      CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.aTime 0) := rfl

open DifferentialGeometry.CheegerGromovCompactness in
private theorem residualLaunch_pathDt :
    (CurvatureJetTerm.atom IntrinsicJacobiJetAtom.pathDt).launchDeriv =
      CurvatureJetTerm.zero := rfl

open DifferentialGeometry.CheegerGromovCompactness in
private theorem residualLaunch_aJet (n : ℕ) :
    (CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.aJet n)).launchDeriv =
      CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.aJet (n + 1)) := rfl

open DifferentialGeometry.CheegerGromovCompactness in
private theorem residualLaunch_aTime (n : ℕ) :
    (CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.aTime n)).launchDeriv =
      CurvatureJetTerm.add
        (CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.aTime (n + 1)))
        (CurvatureJetTerm.curv 0
          (residualSlots3
            (CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.aJet 0))
            (CurvatureJetTerm.atom IntrinsicJacobiJetAtom.pathT)
            (CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.aJet n)))) := rfl

open DifferentialGeometry.CheegerGromovCompactness in
private theorem residualLaunch_bJet (n : ℕ) :
    (CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.bJet n)).launchDeriv =
      CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.bJet (n + 1)) := rfl

open DifferentialGeometry.CheegerGromovCompactness in
private theorem residualLaunch_bTime (n : ℕ) :
    (CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.bTime n)).launchDeriv =
      CurvatureJetTerm.add
        (CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.bTime (n + 1)))
        (CurvatureJetTerm.curv 0
          (residualSlots3
            (CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.aJet 0))
            (CurvatureJetTerm.atom IntrinsicJacobiJetAtom.pathT)
            (CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.bJet n)))) := rfl

open DifferentialGeometry.CheegerGromovCompactness in
private theorem residualLaunch_curv (k : ℕ)
    (slots : Fin (k + 3) → CurvatureJetTerm) :
    (CurvatureJetTerm.curv k slots).launchDeriv =
      CurvatureJetTerm.add
        (CurvatureJetTerm.curv (k + 1)
          (Fin.cons (CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.aJet 0)) slots))
        (CurvatureJetTerm.finSum (fun i ↦
          CurvatureJetTerm.curv k
            (Function.update slots i (slots i).launchDeriv))) := rfl

open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M]
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
private theorem residualFinSum_eval
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) {n : ℕ}
    (terms : Fin n → DifferentialGeometry.CheegerGromovCompactness.CurvatureJetTerm)
    (q : ℝ × ℝ) :
    (DifferentialGeometry.CheegerGromovCompactness.CurvatureJetTerm.finSum terms).eval
        (I := I) g hEnorm p u a b q =
      ∑ i, (terms i).eval (I := I) g hEnorm p u a b q := by
  induction n with
  | zero =>
      rw [DifferentialGeometry.CheegerGromovCompactness.CurvatureJetTerm.finSum]
      change (0 : TangentSpace I
        (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2))) =
          ∑ i : Fin 0, (terms i).eval (I := I) g hEnorm p u a b q
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
  | succ n ih =>
      rw [DifferentialGeometry.CheegerGromovCompactness.CurvatureJetTerm.finSum]
      change
        (terms 0).eval (I := I) g hEnorm p u a b q +
            (DifferentialGeometry.CheegerGromovCompactness.CurvatureJetTerm.finSum
              (fun i ↦ terms i.succ)).eval (I := I) g hEnorm p u a b q =
          ∑ i, (terms i).eval (I := I) g hEnorm p u a b q
      rw [Fin.sum_univ_succ, ih]

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

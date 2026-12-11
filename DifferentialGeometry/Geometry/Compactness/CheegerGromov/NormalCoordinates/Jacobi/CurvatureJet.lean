module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.CurvatureOperator
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric.Instances
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.JacobiJets
public import Mathlib.Geometry.Manifold.Sheaf.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed
open DifferentialGeometry.Geometry.Comparison.Variation.Covariant.TwoParameterFields
open scoped Bundle Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi


inductive IntrinsicJacobiJetAtom
  | pathT
  | pathDt
  | aJet (n : Nat)
  | aTime (n : Nat)
  | bJet (n : Nat)
  | bTime (n : Nat)

inductive CurvatureJetTerm
  | zero
  | atom (a : IntrinsicJacobiJetAtom)
  | add (x y : CurvatureJetTerm)
  | scale (c : Real) (x : CurvatureJetTerm)
  | curv (k : Nat) (slots : Fin (k + 3) -> CurvatureJetTerm)

instance : Zero CurvatureJetTerm := ⟨CurvatureJetTerm.zero⟩
instance : Add CurvatureJetTerm := ⟨CurvatureJetTerm.add⟩
instance : SMul Real CurvatureJetTerm := ⟨CurvatureJetTerm.scale⟩

def slots3 (x y z : CurvatureJetTerm) : Fin 3 -> CurvatureJetTerm :=
  Fin.cons x (Fin.cons y (fun _ => z))

def slots4 (w x y z : CurvatureJetTerm) : Fin 4 -> CurvatureJetTerm :=
  Fin.cons w (slots3 x y z)

def intrinsicJacobiCorrectionTerm (n : Nat) : CurvatureJetTerm :=
  let T := CurvatureJetTerm.atom IntrinsicJacobiJetAtom.pathT
  let dT := CurvatureJetTerm.atom IntrinsicJacobiJetAtom.pathDt
  let A := CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.aJet 0)
  let dA := CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.aTime 0)
  let B := CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.bJet n)
  let dB := CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.bTime n)
  CurvatureJetTerm.curv 1 (slots4 T A T B) +
    CurvatureJetTerm.curv 0 (slots3 dA T B) +
    CurvatureJetTerm.curv 0 (slots3 A dT B) +
    (2 : Real) • CurvatureJetTerm.curv 0 (slots3 A T dB) +
    CurvatureJetTerm.curv 1 (slots4 A B T T) +
    CurvatureJetTerm.curv 0 (slots3 B dA T) +
    CurvatureJetTerm.curv 0 (slots3 B T dA)

def CurvatureJetTerm.finSum : {n : Nat} -> (Fin n -> CurvatureJetTerm) -> CurvatureJetTerm
  | 0, _ => 0
  | _ + 1, terms =>
      terms 0 + CurvatureJetTerm.finSum (fun i => terms i.succ)

def CurvatureJetTerm.launchDeriv : CurvatureJetTerm -> CurvatureJetTerm
  | .zero => 0
  | .atom .pathT => .atom (.aTime 0)
  | .atom .pathDt => 0
  | .atom (.aJet n) => .atom (.aJet (n + 1))
  | .atom (.aTime n) =>
      .atom (.aTime (n + 1)) +
        .curv 0 (slots3 (.atom (.aJet 0)) (.atom .pathT)
          (.atom (.aJet n)))
  | .atom (.bJet n) => .atom (.bJet (n + 1))
  | .atom (.bTime n) =>
      .atom (.bTime (n + 1)) +
        .curv 0 (slots3 (.atom (.aJet 0)) (.atom .pathT)
          (.atom (.bJet n)))
  | .add x y => x.launchDeriv + y.launchDeriv
  | .scale c x => c • x.launchDeriv
  | .curv k slots =>
      .curv (k + 1) (Fin.cons (.atom (.aJet 0)) slots) +
        CurvatureJetTerm.finSum (fun i =>
          .curv k (Function.update slots i (slots i).launchDeriv))

def CurvatureJetTerm.launchIter : Nat -> CurvatureJetTerm -> CurvatureJetTerm
  | 0, term => term
  | n + 1, term => (term.launchIter n).launchDeriv

def intrinsicJacobiResidualTerm : Nat -> CurvatureJetTerm
  | 0 => 0
  | n + 1 =>
      (intrinsicJacobiResidualTerm n).launchDeriv +
        (-1 : Real) • intrinsicJacobiCorrectionTerm n

def CurvatureJetTerm.majorant
    (C : Nat -> Real) (B : IntrinsicJacobiJetAtom -> Real) : CurvatureJetTerm -> Real
  | .zero => 0
  | .atom leaf => B leaf
  | .add x y => x.majorant C B + y.majorant C B
  | .scale c x => |c| * x.majorant C B
  | .curv k slots => C k * ∏ i, (slots i).majorant C B

theorem CurvatureJetTerm.majorant_nonneg
    (C : Nat -> Real) (B : IntrinsicJacobiJetAtom -> Real)
    (hC : forall k, 0 <= C k) (hB : forall atom, 0 <= B atom) :
    forall term : CurvatureJetTerm, 0 <= term.majorant C B := by
  intro term
  induction term with
  | zero =>
      exact le_rfl
  | atom leaf =>
      exact hB leaf
  | add x y ihx ihy =>
      exact add_nonneg ihx ihy
  | scale c x ih =>
      exact mul_nonneg (abs_nonneg c) ih
  | curv k slots ih =>
      exact mul_nonneg (hC k) (Finset.prod_nonneg fun i _ => ih i)

def CurvatureJetTerm.allAtoms : CurvatureJetTerm -> (IntrinsicJacobiJetAtom -> Prop) -> Prop
  | CurvatureJetTerm.zero, _ => True
  | CurvatureJetTerm.atom leaf, P => P leaf
  | CurvatureJetTerm.add x y, P => x.allAtoms P ∧ y.allAtoms P
  | CurvatureJetTerm.scale _ x, P => x.allAtoms P
  | CurvatureJetTerm.curv _ slots, P => forall i, (slots i).allAtoms P

def IntrinsicJacobiJetAtom.atMost : IntrinsicJacobiJetAtom -> Nat -> Prop
  | .pathT, _ => True
  | .pathDt, _ => True
  | .aJet k, n => k <= n
  | .aTime k, n => k <= n
  | .bJet k, n => k <= n
  | .bTime k, n => k <= n

theorem IntrinsicJacobiJetAtom.at_most_mono
    {atom : IntrinsicJacobiJetAtom} {m n : Nat} (hmn : m <= n) :
    atom.atMost m -> atom.atMost n := by
  cases atom with
  | pathT =>
      intro h
      trivial
  | pathDt =>
      intro h
      trivial
  | aJet k =>
      intro hk
      exact hk.trans hmn
  | aTime k =>
      intro hk
      exact hk.trans hmn
  | bJet k =>
      intro hk
      exact hk.trans hmn
  | bTime k =>
      intro hk
      exact hk.trans hmn

theorem CurvatureJetTerm.all_atoms_mono
    {P Q : IntrinsicJacobiJetAtom -> Prop}
    (hPQ : forall atom, P atom -> Q atom) :
    forall term : CurvatureJetTerm, term.allAtoms P -> term.allAtoms Q := by
  intro term
  induction term with
  | zero =>
      intro hterm
      trivial
  | atom leaf =>
      intro hterm
      exact hPQ leaf hterm
  | add x y ihx ihy =>
      intro hterm
      exact ⟨ihx hterm.1, ihy hterm.2⟩
  | scale c x ih =>
      intro hterm
      exact ih hterm
  | curv k slots ih =>
      intro hterm i
      exact ih i (hterm i)

theorem CurvatureJetTerm.fin_sum_atoms
    {P : IntrinsicJacobiJetAtom -> Prop} :
    forall {n : Nat} (terms : Fin n -> CurvatureJetTerm),
      (forall i, (terms i).allAtoms P) ->
        (CurvatureJetTerm.finSum terms).allAtoms P := by
  intro n
  induction n with
  | zero =>
      intro terms hterms
      trivial
  | succ n ih =>
      intro terms hterms
      exact ⟨hterms 0, ih (fun i => terms i.succ) (fun i => hterms i.succ)⟩

theorem CurvatureJetTerm.launch_deriv_all_atoms :
    forall (term : CurvatureJetTerm) (n : Nat),
      term.allAtoms (fun atom => atom.atMost n) ->
        term.launchDeriv.allAtoms (fun atom => atom.atMost (n + 1)) := by
  intro term
  induction term with
  | zero =>
      intro n hterm
      trivial
  | atom leaf =>
      intro n hterm
      cases leaf with
      | pathT =>
          exact Nat.zero_le _
      | pathDt =>
          trivial
      | aJet k =>
          exact Nat.add_le_add_right hterm 1
      | aTime k =>
          constructor
          · exact Nat.add_le_add_right hterm 1
          · intro i
            fin_cases i
            · exact Nat.zero_le _
            · trivial
            · exact hterm.trans (Nat.le_succ n)
      | bJet k =>
          exact Nat.add_le_add_right hterm 1
      | bTime k =>
          constructor
          · exact Nat.add_le_add_right hterm 1
          · intro i
            fin_cases i
            · exact Nat.zero_le _
            · trivial
            · exact hterm.trans (Nat.le_succ n)
  | add x y ihx ihy =>
      intro n hterm
      exact ⟨ihx n hterm.1, ihy n hterm.2⟩
  | scale c x ih =>
      intro n hterm
      exact ih n hterm
  | curv k slots ih =>
      intro n hterm
      constructor
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact Nat.zero_le _
        · exact CurvatureJetTerm.all_atoms_mono
            (fun atom hatom =>
              IntrinsicJacobiJetAtom.at_most_mono (Nat.le_succ n) hatom)
            (slots j) (hterm j)
      · apply CurvatureJetTerm.fin_sum_atoms
        intro i j
        by_cases hji : j = i
        · subst j
          rw [Function.update_self]
          exact ih i n (hterm i)
        · rw [Function.update_of_ne hji]
          exact CurvatureJetTerm.all_atoms_mono
            (fun atom hatom =>
              IntrinsicJacobiJetAtom.at_most_mono (Nat.le_succ n) hatom)
            (slots j) (hterm j)

private theorem slots3_atoms
    {P : IntrinsicJacobiJetAtom -> Prop} {x y z : CurvatureJetTerm}
    (hx : x.allAtoms P) (hy : y.allAtoms P) (hz : z.allAtoms P) :
    forall i, (slots3 x y z i).allAtoms P := by
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

private theorem slots4_atoms
    {P : IntrinsicJacobiJetAtom -> Prop} {w x y z : CurvatureJetTerm}
    (hw : w.allAtoms P) (hx : x.allAtoms P)
    (hy : y.allAtoms P) (hz : z.allAtoms P) :
    forall i, (slots4 w x y z i).allAtoms P := by
  intro i
  fin_cases i
  · exact hw
  · exact hx
  · exact hy
  · exact hz

theorem intrinsic_jacobi_correction_term_all_atoms (n : Nat) :
    (intrinsicJacobiCorrectionTerm n).allAtoms (fun atom => atom.atMost n) := by
  let P : IntrinsicJacobiJetAtom -> Prop := fun atom => atom.atMost n
  let T := CurvatureJetTerm.atom IntrinsicJacobiJetAtom.pathT
  let dT := CurvatureJetTerm.atom IntrinsicJacobiJetAtom.pathDt
  let A := CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.aJet 0)
  let dA := CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.aTime 0)
  let B := CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.bJet n)
  let dB := CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.bTime n)
  have hT : T.allAtoms P := trivial
  have hdT : dT.allAtoms P := trivial
  have hA : A.allAtoms P := Nat.zero_le n
  have hdA : dA.allAtoms P := Nat.zero_le n
  have hB : B.allAtoms P := le_rfl
  have hdB : dB.allAtoms P := le_rfl
  have h1 := slots4_atoms hT hA hT hB
  have h2 := slots3_atoms hdA hT hB
  have h3 := slots3_atoms hA hdT hB
  have h4 := slots3_atoms hA hT hdB
  have h5 := slots4_atoms hA hB hT hT
  have h6 := slots3_atoms hB hdA hT
  have h7 := slots3_atoms hB hT hdA
  exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩

theorem intrinsic_jacobi_residual_term_all_atoms :
    forall n : Nat,
      (intrinsicJacobiResidualTerm (n + 1)).allAtoms
        (fun atom => atom.atMost n) := by
  intro n
  induction n with
  | zero =>
      change
        ((intrinsicJacobiResidualTerm 0).launchDeriv +
          (-1 : Real) • intrinsicJacobiCorrectionTerm 0).allAtoms
            (fun atom => atom.atMost 0)
      exact ⟨trivial, intrinsic_jacobi_correction_term_all_atoms 0⟩
  | succ n ih =>
      change
        ((intrinsicJacobiResidualTerm (n + 1)).launchDeriv +
          (-1 : Real) • intrinsicJacobiCorrectionTerm (n + 1)).allAtoms
            (fun atom => atom.atMost (n + 1))
      exact
        ⟨CurvatureJetTerm.launch_deriv_all_atoms (intrinsicJacobiResidualTerm (n + 1)) n ih,
          intrinsic_jacobi_correction_term_all_atoms (n + 1)⟩

theorem CurvatureJetTerm.all_atoms_true :
    forall term : CurvatureJetTerm, term.allAtoms (fun _ => True) := by
  intro term
  induction term with
  | zero => trivial
  | atom leaf => trivial
  | add x y ihx ihy => exact ⟨ihx, ihy⟩
  | scale c x ih => exact ih
  | curv k slots ih => exact ih

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E] [CompleteSpace E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable [RiemannianBundle (fun x : M => TangentSpace I x)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
noncomputable def IntrinsicJacobiJetAtom.eval
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (atom : IntrinsicJacobiJetAtom) (q : Real × Real) :
    TangentSpace I
      (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2)) :=
  let f : Real -> Real -> M := fun r t =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), t)
  let A : forall r t : Real, TangentSpace I (f r t) := fun r t =>
    varFst (I := I) f r t
  let B : forall r t : Real, TangentSpace I (f r t) := fun r t =>
    intrinsicLaunchJ (I := I) g hEnorm p u a b (r, t)
  match atom with
  | .pathT => varSnd (I := I) f q.1 q.2
  | .pathDt =>
      covSnd (I := I) g f (fun r t => varSnd (I := I) f r t) q.1 q.2
  | .aJet n => Comparison.Variation.Covariant.covFstIter (I := I) g f n A q.1 q.2
  | .aTime n =>
      covSnd (I := I) g f
        (fun r t => Comparison.Variation.Covariant.covFstIter (I := I) g f n A r t) q.1 q.2
  | .bJet n => Comparison.Variation.Covariant.covFstIter (I := I) g f n B q.1 q.2
  | .bTime n =>
      covSnd (I := I) g f
        (fun r t => Comparison.Variation.Covariant.covFstIter (I := I) g f n B r t) q.1 q.2

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem IntrinsicJacobiJetAtom.path_dt_zero
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (r t : Real) :
    IntrinsicJacobiJetAtom.pathDt.eval (I := I) g hEnorm p u a b (r, t) = 0 := by
  let f : Real -> Real -> M := fun s v =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), v)
  let gamma : Real -> M := fun v => f r v
  have hgamma :
      ContMDiff (modelWithCornersSelf Real Real) I ∞ gamma := by
    have hincl :
        ContMDiff
          (modelWithCornersSelf Real Real)
          (((modelWithCornersSelf Real Real).prod
            (modelWithCornersSelf Real Real)).prod
              (modelWithCornersSelf Real Real))
          ∞ (fun v : Real => ((r, (0 : Real)), v)) :=
      (contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id
    simpa only [gamma, f, Function.comp_def] using
      (intrinsicLaunch3_smooth (I := I) g hEnorm p u a b).comp hincl
  have hgeo :
      DifferentialGeometry.Geometry.Geodesic.Equation.IsGeodesic
        (I := I) g gamma := by
    simpa only [gamma, f, intrinsicLaunch3, zero_smul, add_zero] using
      Exponential.Intrinsic.Geodesic.intrinsicGeodesic_isGeodesic (I := I) g hEnorm p
        (show TangentSpace I p from u + r • a)
  have hz :=
    (Connection.ParallelTransport.Derivative.covDerivAlong_velocity_eq_zero_iff_hasGeodesicEquationAt
      (I := I) g gamma t hgamma).2 (hgeo.hasGeodesicEquationAt t)
  simpa only [IntrinsicJacobiJetAtom.eval, f, gamma, covSnd, varSnd] using hz

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem IntrinsicJacobiJetAtom.a_jet_eq_self
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (n : Nat) (r t : Real) :
    (IntrinsicJacobiJetAtom.aJet n).eval (I := I) g hEnorm p u a b (r, t) =
      (IntrinsicJacobiJetAtom.bJet n).eval (I := I) g hEnorm p u a a (r, t) := by
  let fb : Real -> Real -> M := fun s v =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), v)
  let fa : Real -> Real -> M := fun s v =>
    intrinsicLaunch3 (I := I) g hEnorm p u a a ((s, 0), v)
  have hf : fb = fa := by
    funext s v
    simp only [fb, fa, intrinsicLaunch3, zero_smul, add_zero]
  change
    Comparison.Variation.Covariant.covFstIter (I := I) g fb n
        (fun s v => varFst (I := I) fb s v) r t =
      intrinsicLaunchJet (I := I) g hEnorm p u a a n (r, t)
  rw [hf]
  exact intrinsicAJet_self (I := I) g hEnorm p u a n (r, t)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem IntrinsicJacobiJetAtom.a_time_eq_self
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (n : Nat) (r t : Real) :
    (IntrinsicJacobiJetAtom.aTime n).eval (I := I) g hEnorm p u a b (r, t) =
      (IntrinsicJacobiJetAtom.bTime n).eval (I := I) g hEnorm p u a a (r, t) := by
  let fb : Real -> Real -> M := fun s v =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), v)
  let fa : Real -> Real -> M := fun s v =>
    intrinsicLaunch3 (I := I) g hEnorm p u a a ((s, 0), v)
  have hf : fb = fa := by
    funext s v
    simp only [fb, fa, intrinsicLaunch3, zero_smul, add_zero]
  change
    covSnd (I := I) g fb
        (fun s v =>
          Comparison.Variation.Covariant.covFstIter (I := I) g fb n
            (fun x y => varFst (I := I) fb x y) s v) r t =
      covSnd (I := I) g fa
        (fun s v =>
          intrinsicLaunchJet (I := I) g hEnorm p u a a n (s, v)) r t
  rw [hf]
  congr 1
  funext s v
  exact intrinsicAJet_self (I := I) g hEnorm p u a n (s, v)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem IntrinsicJacobiJetAtom.a_jet_time_zero
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (n : Nat) (r : Real) :
    (IntrinsicJacobiJetAtom.aJet n).eval (I := I) g hEnorm p u a b (r, 0) = 0 := by
  let f : Real -> Real -> M := fun s t =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), t)
  let A : forall s t : Real, TangentSpace I (f s t) := fun s t =>
    varFst (I := I) f s t
  change Comparison.Variation.Covariant.covFstIter (I := I) g f n A r 0 = 0
  have hzero : forall s, A s 0 = 0 := by
    intro s
    change varFst (I := I) f s 0 = 0
    unfold varFst
    have hconst : (fun x : Real => f x 0) = fun _ : Real => p := by
      funext x
      exact Exponential.Intrinsic.Geodesic.intrinsicGeodesic_zero (I := I) g hEnorm p _
    rw [hconst, mfderiv_const]
    rfl
  exact Comparison.Variation.Covariant.covFstIter_zero_of (I := I) g f A 0 hzero n r

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem IntrinsicJacobiJetAtom.b_jet_time_zero
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (n : Nat) (r : Real) :
    (IntrinsicJacobiJetAtom.bJet n).eval (I := I) g hEnorm p u a b (r, 0) = 0 := by
  change intrinsicLaunchJet (I := I) g hEnorm p u a b n (r, 0) = 0
  exact intrinsicLaunchJet_time0 (I := I) g hEnorm p u a b n r

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
noncomputable def CurvatureJetTerm.eval
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) :
    CurvatureJetTerm -> forall q : Real × Real,
      TangentSpace I
        (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2))
  | .zero, _ => 0
  | .atom x, q => x.eval (I := I) g hEnorm p u a b q
  | .add x y, q =>
      x.eval g hEnorm p u a b q +
        y.eval g hEnorm p u a b q
  | .scale c x, q => c • x.eval g hEnorm p u a b q
  | .curv k slots, q =>
      Curvature.CurvatureOperator.Derivatives.curvOpN (I := I) g k
        (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2))
        (fun i => (slots i).eval g hEnorm p u a b q)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem CurvatureJetTerm.eval_le_at
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E)
    (C : Nat -> Real) (hC : forall k, 0 <= C k)
    (B : IntrinsicJacobiJetAtom -> Real) (P : IntrinsicJacobiJetAtom -> Prop)
    (hcurv : forall (k : Nat) (x : M)
      (v : Fin (k + 3) -> TangentSpace I x),
      Real.sqrt
          (g.inner x (Curvature.CurvatureOperator.Derivatives.curvOpN (I := I) g k x v)
            (Curvature.CurvatureOperator.Derivatives.curvOpN (I := I) g k x v)) <=
        C k * ∏ i, Real.sqrt (g.inner x (v i) (v i)))
    (q : Real × Real)
    (hatom : forall (atom : IntrinsicJacobiJetAtom), P atom ->
        Real.sqrt
            (g.inner
              (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2))
              (atom.eval (I := I) g hEnorm p u a b q)
              (atom.eval (I := I) g hEnorm p u a b q)) <=
          B atom) :
    forall term : CurvatureJetTerm, term.allAtoms P ->
        Real.sqrt
            (g.inner
              (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2))
              (term.eval (I := I) g hEnorm p u a b q)
              (term.eval (I := I) g hEnorm p u a b q)) <=
          term.majorant C B := by
  intro term
  induction term with
  | zero =>
      intro hterm
      simp only [CurvatureJetTerm.eval, CurvatureJetTerm.majorant, map_zero,
        Real.sqrt_zero]
      exact le_rfl
  | atom atom =>
      intro hterm
      exact hatom atom hterm
  | add y z ihy ihz =>
      intro hterm
      let x :=
        intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2)
      calc
        Real.sqrt
            (g.inner x
              ((y + z).eval (I := I) g hEnorm p u a b q)
              ((y + z).eval (I := I) g hEnorm p u a b q)) <=
            Real.sqrt
                (g.inner x
                  (y.eval (I := I) g hEnorm p u a b q)
                  (y.eval (I := I) g hEnorm p u a b q)) +
              Real.sqrt
                (g.inner x
                  (z.eval (I := I) g hEnorm p u a b q)
                  (z.eval (I := I) g hEnorm p u a b q)) := by
          simpa only [CurvatureJetTerm.eval] using
            DifferentialGeometry.Geometry.Metric.Coordinates.sqrt_inner_add_le (I := I) g x
              (y.eval (I := I) g hEnorm p u a b q)
              (z.eval (I := I) g hEnorm p u a b q)
        _ <= y.majorant C B + z.majorant C B :=
          add_le_add (ihy hterm.1) (ihz hterm.2)
        _ = (y + z).majorant C B := rfl
  | scale c y ih =>
      intro hterm
      let x :=
        intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2)
      calc
        Real.sqrt
            (g.inner x
              ((c • y).eval (I := I) g hEnorm p u a b q)
              ((c • y).eval (I := I) g hEnorm p u a b q)) =
            |c| * Real.sqrt
              (g.inner x
                (y.eval (I := I) g hEnorm p u a b q)
                (y.eval (I := I) g hEnorm p u a b q)) := by
          rw [CurvatureJetTerm.eval.eq_def]
          exact DifferentialGeometry.Geometry.Metric.Coordinates.sqrt_inner_smul (I := I) g x c
            (y.eval (I := I) g hEnorm p u a b q)
        _ <= |c| * y.majorant C B :=
          mul_le_mul_of_nonneg_left (ih hterm) (abs_nonneg c)
        _ = (c • y).majorant C B := rfl
  | curv k slots ih =>
      intro hterm
      let x :=
        intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2)
      have hprod :
          (∏ i : Fin (k + 3),
              Real.sqrt
                (g.inner x
                  ((slots i).eval (I := I) g hEnorm p u a b q)
                  ((slots i).eval (I := I) g hEnorm p u a b q))) <=
            ∏ i : Fin (k + 3), (slots i).majorant C B := by
        apply Finset.prod_le_prod₀
        · intro i hi
          exact Real.sqrt_nonneg _
        · intro i hi
          exact ih i (hterm i)
      calc
        Real.sqrt
            (g.inner x
              ((CurvatureJetTerm.curv k slots).eval
                (I := I) g hEnorm p u a b q)
              ((CurvatureJetTerm.curv k slots).eval
                (I := I) g hEnorm p u a b q)) <=
            C k * ∏ i : Fin (k + 3),
              Real.sqrt
                (g.inner x
                  ((slots i).eval (I := I) g hEnorm p u a b q)
                  ((slots i).eval (I := I) g hEnorm p u a b q)) := by
          simpa only [CurvatureJetTerm.eval] using
            hcurv k x
              (fun i => (slots i).eval (I := I) g hEnorm p u a b q)
        _ <= C k * ∏ i : Fin (k + 3), (slots i).majorant C B :=
          mul_le_mul_of_nonneg_left hprod (hC k)
        _ = (CurvatureJetTerm.curv k slots).majorant C B := rfl

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem CurvatureJetTerm.eval_le_atoms
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E)
    (C : Nat -> Real) (hC : forall k, 0 <= C k)
    (B : IntrinsicJacobiJetAtom -> Real) (P : IntrinsicJacobiJetAtom -> Prop)
    (hcurv : forall (k : Nat) (x : M)
      (v : Fin (k + 3) -> TangentSpace I x),
      Real.sqrt
          (g.inner x (Curvature.CurvatureOperator.Derivatives.curvOpN (I := I) g k x v)
            (Curvature.CurvatureOperator.Derivatives.curvOpN (I := I) g k x v)) <=
        C k * ∏ i, Real.sqrt (g.inner x (v i) (v i)))
    (hatom : forall (atom : IntrinsicJacobiJetAtom), P atom ->
      forall q : Real × Real,
        Real.sqrt
            (g.inner
              (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2))
              (atom.eval (I := I) g hEnorm p u a b q)
              (atom.eval (I := I) g hEnorm p u a b q)) <=
          B atom) :
    forall term : CurvatureJetTerm, term.allAtoms P ->
      forall q : Real × Real,
        Real.sqrt
            (g.inner
              (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2))
              (term.eval (I := I) g hEnorm p u a b q)
              (term.eval (I := I) g hEnorm p u a b q)) <=
          term.majorant C B := by
  intro term hterm q
  exact CurvatureJetTerm.eval_le_at
    (I := I) g hEnorm p u a b C hC B P hcurv q
    (fun atom hatomP => hatom atom hatomP q) term hterm

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem CurvatureJetTerm.eval_le_of
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E)
    (C : Nat -> Real) (hC : forall k, 0 <= C k)
    (B : IntrinsicJacobiJetAtom -> Real)
    (hcurv : forall (k : Nat) (x : M)
      (v : Fin (k + 3) -> TangentSpace I x),
      Real.sqrt
          (g.inner x (Curvature.CurvatureOperator.Derivatives.curvOpN (I := I) g k x v)
            (Curvature.CurvatureOperator.Derivatives.curvOpN (I := I) g k x v)) <=
        C k * ∏ i, Real.sqrt (g.inner x (v i) (v i)))
    (hatom : forall (atom : IntrinsicJacobiJetAtom) (q : Real × Real),
      Real.sqrt
          (g.inner
            (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2))
            (atom.eval (I := I) g hEnorm p u a b q)
            (atom.eval (I := I) g hEnorm p u a b q)) <=
        B atom) :
    forall (term : CurvatureJetTerm) (q : Real × Real),
      Real.sqrt
          (g.inner
            (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2))
            (term.eval (I := I) g hEnorm p u a b q)
            (term.eval (I := I) g hEnorm p u a b q)) <=
        term.majorant C B := by
  intro term q
  exact CurvatureJetTerm.eval_le_atoms
    (I := I) g hEnorm p u a b C hC B (fun _ => True)
    hcurv (fun atom _ q => hatom atom q)
    term (CurvatureJetTerm.all_atoms_true term) q

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem CurvatureJetTerm.eval_le_geom
    (P : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : CheegerGromov.Pointed.MetricComplete (I := I) P)
    (hP : CheegerGromov.Pointed.Bounds.BoundedGeometry (I := I) P)
    (p : P.M) (u a b : E) (B : IntrinsicJacobiJetAtom -> Real) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    letI : T2Space (TangentBundle I P.M) := P.t2TangentBundle
    letI : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
      P.riemBundle (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun x : P.M => TangentSpace I x) :=
      P.riemBundle_cont (I := I)
    letI : EMetricSpace P.M := P.emetricSpace (I := I)
    letI : CompleteSpace P.M :=
      CheegerGromov.Pointed.MetricComplete.complete (I := I) P hcomplete
    let hEnorm : IsMetricNorm (I := I) (M := P.M) P.metric := by
      intro x v
      with_unfolding_all
        exact
          DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := I) P.metric x v
    (forall (atom : IntrinsicJacobiJetAtom) (q : Real × Real),
      Real.sqrt
          (P.metric.inner
            (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b
              ((q.1, 0), q.2))
            (atom.eval (I := I) P.metric hEnorm p u a b q)
            (atom.eval (I := I) P.metric hEnorm p u a b q)) <=
        B atom) ->
      forall (term : CurvatureJetTerm) (q : Real × Real),
        Real.sqrt
            (P.metric.inner
              (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b
                ((q.1, 0), q.2))
              (term.eval (I := I) P.metric hEnorm p u a b q)
              (term.eval (I := I) P.metric hEnorm p u a b q)) <=
          term.majorant hP.C B := by
  let _ : TopologicalSpace P.M := P.topology
  let _ : ChartedSpace H P.M := P.charted
  let _ : IsManifold I ∞ P.M := P.smooth
  let _ : SigmaCompactSpace P.M := P.sigmaCompact
  let _ : T2Space P.M := P.t2
  let _ : T2Space (TangentBundle I P.M) := P.t2TangentBundle
  let _ : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
    P.riemBundle (I := I)
  let _ : IsContinuousRiemannianBundle E
      (fun x : P.M => TangentSpace I x) :=
    P.riemBundle_cont (I := I)
  let _ : EMetricSpace P.M := P.emetricSpace (I := I)
  let _ : CompleteSpace P.M :=
    CheegerGromov.Pointed.MetricComplete.complete (I := I) P hcomplete
  let hEnorm : IsMetricNorm (I := I) (M := P.M) P.metric := by
    intro x v
    with_unfolding_all
      exact
        DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := I) P.metric x v
  dsimp only
  intro hatom term q
  apply CurvatureJetTerm.eval_le_of
    (I := I) P.metric hEnorm p u a b hP.C hP.nonneg B
  · intro k x v
    exact CheegerGromov.Pointed.Bounds.HasCurvDerivBound.curv_op_n_le (I := I) P (hP.bound k) x v
  · exact hatom

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
private theorem IntrinsicJacobiJetAtom.eval_smooth
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (atom : IntrinsicJacobiJetAtom) :
    ContMDiff
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent ∞
      (fun q : Real × Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2))
          (atom.eval (I := I) g hEnorm p u a b q) :
            TangentBundle I M)) := by
  let f : Real -> Real -> M := fun r t =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), t)
  let A : forall r t : Real, TangentSpace I (f r t) := fun r t =>
    varFst (I := I) f r t
  let B : forall r t : Real, TangentSpace I (f r t) := fun r t =>
    intrinsicLaunchJ (I := I) g hEnorm p u a b (r, t)
  have hA :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
            (f q.1 q.2) (A q.1 q.2) : TangentBundle I M)) := by
    have hdir :=
      intrinsicLaunchDir_smooth (I := I) g hEnorm p u a b
        (((1 : Real), (0 : Real)), (0 : Real))
    simpa only [f, A, intrinsicLaunchA_eq] using hdir
  have hT :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
            (f q.1 q.2) (varSnd (I := I) f q.1 q.2) :
              TangentBundle I M)) := by
    have hdir :=
      intrinsicLaunchDir_smooth (I := I) g hEnorm p u a b
        (((0 : Real), (0 : Real)), (1 : Real))
    simpa only [f, intrinsicLaunchT_eq] using hdir
  have hB :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
            (f q.1 q.2) (B q.1 q.2) : TangentBundle I M)) := by
    simpa only [f, B] using
      intrinsicLaunchJ_smooth (I := I) g hEnorm p u a b
  cases atom with
  | pathT =>
      simpa only [IntrinsicJacobiJetAtom.eval, f] using hT
  | pathDt =>
      have hdt :=
        Comparison.Variation.Covariant.cov_snd_smooth (I := I) g f
          (fun r t => varSnd (I := I) f r t) hT
      simpa only [IntrinsicJacobiJetAtom.eval, f, covSnd] using hdt
  | aJet n =>
      have hn := Comparison.Variation.Covariant.covFstIter_smooth (I := I) g f A hA n
      simpa only [IntrinsicJacobiJetAtom.eval, f, A] using hn
  | aTime n =>
      have hn := Comparison.Variation.Covariant.covFstIter_smooth (I := I) g f A hA n
      have hdn :=
        Comparison.Variation.Covariant.cov_snd_smooth (I := I) g f
          (fun r t => Comparison.Variation.Covariant.covFstIter (I := I) g f n A r t) hn
      simpa only [IntrinsicJacobiJetAtom.eval, f, A, covSnd] using hdn
  | bJet n =>
      have hn := Comparison.Variation.Covariant.covFstIter_smooth (I := I) g f B hB n
      simpa only [IntrinsicJacobiJetAtom.eval, f, B] using hn
  | bTime n =>
      have hn := Comparison.Variation.Covariant.covFstIter_smooth (I := I) g f B hB n
      have hdn :=
        Comparison.Variation.Covariant.cov_snd_smooth (I := I) g f
          (fun r t => Comparison.Variation.Covariant.covFstIter (I := I) g f n B r t) hn
      simpa only [IntrinsicJacobiJetAtom.eval, f, B, covSnd] using hdn

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
private theorem CurvatureJetTerm.fin_sum_eval
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) {n : Nat}
    (terms : Fin n -> CurvatureJetTerm) (q : Real × Real) :
    (CurvatureJetTerm.finSum terms).eval (I := I) g hEnorm p u a b q =
      ∑ i, (terms i).eval g hEnorm p u a b q := by
  induction n with
  | zero =>
      rw [CurvatureJetTerm.finSum]
      change (0 : TangentSpace I
        (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2))) =
          ∑ i : Fin 0, (terms i).eval g hEnorm p u a b q
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
  | succ n ih =>
      rw [CurvatureJetTerm.finSum]
      change
        (terms 0).eval g hEnorm p u a b q +
            (CurvatureJetTerm.finSum (fun i => terms i.succ)).eval
              g hEnorm p u a b q =
          ∑ i, (terms i).eval g hEnorm p u a b q
      rw [Fin.sum_univ_succ, ih]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
private theorem CurvatureJetTerm.eval_launch_smooth
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (term : CurvatureJetTerm) (t : Real) :
    ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
      (fun r : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), t))
          (term.eval (I := I) g hEnorm p u a b (r, t)) :
            TangentBundle I M)) := by
  let gamma : Real -> M := fun r =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), t)
  have hgamma : ContMDiff (modelWithCornersSelf Real Real) I ∞ gamma := by
    have hincl :
        ContMDiff
          (modelWithCornersSelf Real Real)
          (((modelWithCornersSelf Real Real).prod
            (modelWithCornersSelf Real Real)).prod
              (modelWithCornersSelf Real Real))
          ∞ (fun r : Real => ((r, (0 : Real)), t)) :=
      (contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const
    exact (intrinsicLaunch3_smooth (I := I) g hEnorm p u a b).comp hincl
  induction term with
  | zero =>
      let Z : ContMDiffSection I E (∞ : WithTop ℕ∞)
          (TangentSpace I : M -> Type _) := 0
      have hzero := Z.contMDiff.comp hgamma
      simpa only [CurvatureJetTerm.eval, gamma, Z, Function.comp_def,
        ContMDiffSection.coe_zero, Pi.zero_apply] using hzero
  | atom atom =>
      have hincl :
          ContMDiff
            (modelWithCornersSelf Real Real)
            ((modelWithCornersSelf Real Real).prod
              (modelWithCornersSelf Real Real))
            ∞ (fun r : Real => (r, t)) :=
        contMDiff_id.prodMk contMDiff_const
      have hatom :=
        (IntrinsicJacobiJetAtom.eval_smooth (I := I) g hEnorm p u a b atom).comp hincl
      simpa only [CurvatureJetTerm.eval, Function.comp_def] using hatom
  | add x y ihx ihy =>
      let fields : Fin 2 -> forall r : Real, TangentSpace I (gamma r) :=
        Fin.cons
          (fun r => x.eval (I := I) g hEnorm p u a b (r, t))
          (fun _ r => y.eval (I := I) g hEnorm p u a b (r, t))
      have hfields : forall i, ContMDiff
          (modelWithCornersSelf Real Real) I.tangent ∞
          (fun r : Real =>
            (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
              (gamma r) (fields i r) : TangentBundle I M)) := by
        intro i
        fin_cases i
        · convert ihx using 1; rfl
        · convert ihy using 1; rfl
      have hsum :=
        Connection.ParallelTransport.Derivative.contMDiff_sum_along (I := I)
          (Finset.univ : Finset (Fin 2)) gamma fields hgamma
          (fun i _ => hfields i)
      have hfun :
          (fun r : Real =>
            (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
              (intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), t))
              ((CurvatureJetTerm.add x y).eval
                (I := I) g hEnorm p u a b (r, t)) :
                TangentBundle I M)) =
            fun r : Real =>
              (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
                (gamma r) (∑ i, fields i r) : TangentBundle I M) := by
        funext r
        congr 1
        rw [CurvatureJetTerm.eval.eq_def]
        simp only [Fin.sum_univ_two, fields, Fin.cons_zero, Fin.cons_one]
      rw [hfun]
      exact hsum
  | scale c x ih =>
      have hc : ContMDiff (modelWithCornersSelf Real Real)
          (modelWithCornersSelf Real Real) ∞ (fun _ : Real => c) :=
        contMDiff_const
      convert
        Comparison.Variation.PerpendicularFrame.contMDiff_smul_bundleField_perp (I := I) hgamma hc ih using 1; rfl
  | curv k slots ih =>
      simpa only [CurvatureJetTerm.eval, gamma] using
        Curvature.CurvatureOperator.Derivatives.curvOpN_smoothAlong (I := I) g k gamma
          (fun i r => (slots i).eval g hEnorm p u a b (r, t))
          hgamma ih

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem IntrinsicJacobiJetAtom.launch_deriv_eval
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (atom : IntrinsicJacobiJetAtom) (r t : Real) :
    covFst (I := I) g
        (fun s v : Real =>
          intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), v))
        (fun s v : Real =>
          atom.eval (I := I) g hEnorm p u a b (s, v)) r t =
      (CurvatureJetTerm.atom atom).launchDeriv.eval
        (I := I) g hEnorm p u a b (r, t) := by
  let f : Real -> Real -> M := fun s v =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), v)
  let A : forall s v : Real, TangentSpace I (f s v) := fun s v =>
    varFst (I := I) f s v
  let B : forall s v : Real, TangentSpace I (f s v) := fun s v =>
    intrinsicLaunchJ (I := I) g hEnorm p u a b (s, v)
  have hfSmooth :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I ∞ (fun q : Real × Real => f q.1 q.2) := by
    have hincl :
        ContMDiff
          ((modelWithCornersSelf Real Real).prod
            (modelWithCornersSelf Real Real))
          (((modelWithCornersSelf Real Real).prod
            (modelWithCornersSelf Real Real)).prod
              (modelWithCornersSelf Real Real))
          ∞ (fun q : Real × Real => ((q.1, (0 : Real)), q.2)) :=
      (contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd
    exact (intrinsicLaunch3_smooth (I := I) g hEnorm p u a b).comp hincl
  have hf : Comparison.Variation.Coordinates.IsSmoothVariation (I := I) f :=
    hfSmooth.of_le ENat.LEInfty.out
  have hA :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
            (f q.1 q.2) (A q.1 q.2) : TangentBundle I M)) := by
    simpa only [f, A, IntrinsicJacobiJetAtom.eval, Comparison.Variation.Covariant.covFstIter_zero] using
      IntrinsicJacobiJetAtom.eval_smooth (I := I) g hEnorm p u a b (.aJet 0)
  have hB :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
            (f q.1 q.2) (B q.1 q.2) : TangentBundle I M)) := by
    simpa only [f, B, IntrinsicJacobiJetAtom.eval, Comparison.Variation.Covariant.covFstIter_zero] using
      IntrinsicJacobiJetAtom.eval_smooth (I := I) g hEnorm p u a b (.bJet 0)
  have hslots3 (x y z : CurvatureJetTerm) :
      (fun i =>
          (slots3 x y z i).eval (I := I) g hEnorm p u a b (r, t)) =
        DifferentialGeometry.Geometry.Curvature.vec3 (I := I)
          (x.eval g hEnorm p u a b (r, t))
          (y.eval g hEnorm p u a b (r, t))
          (z.eval g hEnorm p u a b (r, t)) := by
    funext i
    fin_cases i <;> rfl
  cases atom with
  | pathT =>
      have hcomm :=
        Comparison.Variation.Covariant.commute_ds_dt_intrinsic_shifted (I := I) g f hf t
      simpa only [CurvatureJetTerm.launchDeriv, CurvatureJetTerm.eval,
        IntrinsicJacobiJetAtom.eval, Comparison.Variation.Covariant.covFstIter_zero, f, A, covFst, covSnd,
        varFst, varSnd] using congrFun hcomm r
  | pathDt =>
      have hzero :
          (fun s : Real =>
            IntrinsicJacobiJetAtom.pathDt.eval (I := I) g hEnorm p u a b (s, t)) =
            fun s : Real => (0 : TangentSpace I (f s t)) := by
        funext s
        let gamma : Real -> M := fun v => f s v
        have hgamma :
            ContMDiff (modelWithCornersSelf Real Real) I ∞ gamma := by
          have hincl :
              ContMDiff
                (modelWithCornersSelf Real Real)
                ((modelWithCornersSelf Real Real).prod
                  (modelWithCornersSelf Real Real))
                ∞ (fun v : Real => (s, v)) :=
            contMDiff_const.prodMk contMDiff_id
          exact hfSmooth.comp hincl
        have hgeo :
            DifferentialGeometry.Geometry.Geodesic.Equation.IsGeodesic
              (I := I) g gamma := by
          simpa only [gamma, f, intrinsicLaunch3, zero_smul, add_zero] using
            Exponential.Intrinsic.Geodesic.intrinsicGeodesic_isGeodesic (I := I) g hEnorm p
              (show TangentSpace I p from u + s • a)
        have hz :=
          (Connection.ParallelTransport.Derivative.covDerivAlong_velocity_eq_zero_iff_hasGeodesicEquationAt
            (I := I) g gamma t hgamma).2
            (hgeo.hasGeodesicEquationAt t)
        simpa only [IntrinsicJacobiJetAtom.eval, f, gamma, covSnd, varSnd] using hz
      change
        covDerivAlong (I := I) g (fun s : Real => f s t)
            (fun s : Real =>
              IntrinsicJacobiJetAtom.pathDt.eval (I := I) g hEnorm p u a b (s, t)) r =
          0
      rw [hzero]
      exact Connection.ParallelTransport.Derivative.covDerivAlong_zero (I := I) g (fun s : Real => f s t) r
  | aJet n =>
      rfl
  | aTime n =>
      have hn := Comparison.Variation.Covariant.covFstIter_smooth (I := I) g f A hA n
      have hcomm :=
        Comparison.Variation.Covariant.cov_commute_global (I := I) g f hf
          (fun s v => Comparison.Variation.Covariant.covFstIter (I := I) g f n A s v) hn r t
      have hsum :
          covFst (I := I) g f
                (fun s v =>
                  covSnd (I := I) g f
                    (fun x y => Comparison.Variation.Covariant.covFstIter (I := I) g f n A x y) s v) r t =
            covSnd (I := I) g f
                (fun s v =>
                  covFst (I := I) g f
                    (fun x y => Comparison.Variation.Covariant.covFstIter (I := I) g f n A x y) s v) r t +
              varCurv (I := I) g f
                (fun s v => Comparison.Variation.Covariant.covFstIter (I := I) g f n A s v) r t := by
        calc
          _ = (covFst (I := I) g f
                  (fun s v =>
                    covSnd (I := I) g f
                      (fun x y => Comparison.Variation.Covariant.covFstIter (I := I) g f n A x y) s v) r t -
                covSnd (I := I) g f
                  (fun s v =>
                    covFst (I := I) g f
                      (fun x y => Comparison.Variation.Covariant.covFstIter (I := I) g f n A x y) s v) r t) +
              covSnd (I := I) g f
                (fun s v =>
                  covFst (I := I) g f
                    (fun x y => Comparison.Variation.Covariant.covFstIter (I := I) g f n A x y) s v) r t := by
                abel
          _ = _ := by
            rw [hcomm]
            abel
      refine hsum.trans ?_
      symm
      rw [CurvatureJetTerm.launchDeriv]
      change
        (CurvatureJetTerm.add
          (CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.aTime (n + 1)))
          (CurvatureJetTerm.curv 0
            (slots3 (CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.aJet 0))
              (CurvatureJetTerm.atom IntrinsicJacobiJetAtom.pathT)
              (CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.aJet n))))).eval
            (I := I) g hEnorm p u a b (r, t) = _
      rw [CurvatureJetTerm.eval.eq_def]
      simp only [CurvatureJetTerm.eval, IntrinsicJacobiJetAtom.eval, f, A,
        Comparison.Variation.Covariant.covFstIter_zero, Comparison.Variation.Covariant.covFstIter_succ, varCurv, Curvature.CurvatureOperator.Derivatives.curvAlong_eq_op0,
        hslots3]
  | bJet n =>
      rfl
  | bTime n =>
      have hn := Comparison.Variation.Covariant.covFstIter_smooth (I := I) g f B hB n
      have hcomm :=
        Comparison.Variation.Covariant.cov_commute_global (I := I) g f hf
          (fun s v => Comparison.Variation.Covariant.covFstIter (I := I) g f n B s v) hn r t
      have hsum :
          covFst (I := I) g f
                (fun s v =>
                  covSnd (I := I) g f
                    (fun x y => Comparison.Variation.Covariant.covFstIter (I := I) g f n B x y) s v) r t =
            covSnd (I := I) g f
                (fun s v =>
                  covFst (I := I) g f
                    (fun x y => Comparison.Variation.Covariant.covFstIter (I := I) g f n B x y) s v) r t +
              varCurv (I := I) g f
                (fun s v => Comparison.Variation.Covariant.covFstIter (I := I) g f n B s v) r t := by
        calc
          _ = (covFst (I := I) g f
                  (fun s v =>
                    covSnd (I := I) g f
                      (fun x y => Comparison.Variation.Covariant.covFstIter (I := I) g f n B x y) s v) r t -
                covSnd (I := I) g f
                  (fun s v =>
                    covFst (I := I) g f
                      (fun x y => Comparison.Variation.Covariant.covFstIter (I := I) g f n B x y) s v) r t) +
              covSnd (I := I) g f
                (fun s v =>
                  covFst (I := I) g f
                    (fun x y => Comparison.Variation.Covariant.covFstIter (I := I) g f n B x y) s v) r t := by
                abel
          _ = _ := by
            rw [hcomm]
            abel
      refine hsum.trans ?_
      symm
      rw [CurvatureJetTerm.launchDeriv]
      change
        (CurvatureJetTerm.add
          (CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.bTime (n + 1)))
          (CurvatureJetTerm.curv 0
            (slots3 (CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.aJet 0))
              (CurvatureJetTerm.atom IntrinsicJacobiJetAtom.pathT)
              (CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.bJet n))))).eval
            (I := I) g hEnorm p u a b (r, t) = _
      rw [CurvatureJetTerm.eval.eq_def]
      simp only [CurvatureJetTerm.eval, IntrinsicJacobiJetAtom.eval, f, B,
        Comparison.Variation.Covariant.covFstIter_zero, Comparison.Variation.Covariant.covFstIter_succ, varCurv, Curvature.CurvatureOperator.Derivatives.curvAlong_eq_op0,
        hslots3]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
private theorem IntrinsicJacobiJetAtom.cov_fst_time_zero_of_const
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b c : E) (atom : IntrinsicJacobiJetAtom)
    (hconst : forall s,
      atom.eval (I := I) g hEnorm p u a b (s, 0) = c)
    (r : Real) :
    covFst (I := I) g
        (fun s t : Real =>
          intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), t))
        (fun s t : Real => atom.eval (I := I) g hEnorm p u a b (s, t))
        r 0 = 0 := by
  let f : Real -> Real -> M := fun s t =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), t)
  let V : forall s t : Real, TangentSpace I (f s t) := fun s t =>
    atom.eval (I := I) g hEnorm p u a b (s, t)
  have hcurve : (fun s : Real => f s 0) =ᶠ[𝓝 r] fun _ : Real => p := by
    filter_upwards with s
    exact Exponential.Intrinsic.Geodesic.intrinsicGeodesic_zero (I := I) g hEnorm p _
  have hfield : ∀ᶠ s in 𝓝 r, (V s 0 : E) = c := by
    filter_upwards with s
    exact congrArg (fun z => (z : E)) (hconst s)
  have hcongr :=
    Connection.ParallelTransport.Derivative.covDerivAlong_congr_curve (I := I) g
      (fun s : Real => V s 0)
      (fun _ : Real => (show TangentSpace I p from c))
      hcurve hfield
  have hflat :=
    Connection.ParallelTransport.Derivative.covDerivAlong_const (I := I) g p
      (fun _ : Real => (show TangentSpace I p from c)) r (by fun_prop)
  change (covDerivAlong (I := I) g (fun s : Real => f s 0)
    (fun s : Real => V s 0) r : E) = 0
  have hzero : deriv (fun _ : Real => (c : E)) r = 0 :=
    deriv_const _ _
  exact hcongr.trans (hflat.trans hzero)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem IntrinsicJacobiJetAtom.a_time_zero
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (r : Real) :
    (IntrinsicJacobiJetAtom.aTime 0).eval (I := I) g hEnorm p u a b (r, 0) = a := by
  let f : Real -> Real -> M := fun s t =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), t)
  let fA : Real -> Real -> M := fun s t =>
    intrinsicLaunch3 (I := I) g hEnorm p u a a ((s, 0), t)
  let A : forall s t : Real, TangentSpace I (f s t) := fun s t =>
    varFst (I := I) f s t
  let B : forall s t : Real, TangentSpace I (f s t) := fun s t =>
    intrinsicLaunchJ (I := I) g hEnorm p u a a (s, t)
  have hf : f = fA := by
    funext s t
    simp only [f, fA, intrinsicLaunch3, zero_smul, add_zero]
  change covSnd (I := I) g f A r 0 = a
  have hAB : A = B := by
    funext s t
    change varFst (I := I) f s t =
      intrinsicLaunchJ (I := I) g hEnorm p u a a (s, t)
    rw [hf]
    exact intrinsicLaunchA_self (I := I) g hEnorm p u a s t
  rw [hAB]
  rw [hf]
  exact intrinsic_varSnd_initial_covariant_derivative (I := I) g hEnorm p u a a r

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem IntrinsicJacobiJetAtom.b_time_zero
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (r : Real) :
    (IntrinsicJacobiJetAtom.bTime 0).eval (I := I) g hEnorm p u a b (r, 0) = b := by
  simpa only [IntrinsicJacobiJetAtom.eval, Comparison.Variation.Covariant.covFstIter_zero] using
    intrinsic_varSnd_initial_covariant_derivative (I := I) g hEnorm p u a b r

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
private theorem IntrinsicJacobiJetAtom.time_curvature_time_zero
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (jet : IntrinsicJacobiJetAtom) (r : Real) :
    (CurvatureJetTerm.curv 0
        (slots3 (CurvatureJetTerm.atom (.aJet 0))
          (CurvatureJetTerm.atom .pathT) (CurvatureJetTerm.atom jet))).eval
        (I := I) g hEnorm p u a b (r, 0) = 0 := by
  change Curvature.CurvatureOperator.Derivatives.curvOpN (I := I) g 0
      (intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), 0))
      (fun i =>
        (slots3 (CurvatureJetTerm.atom (.aJet 0))
          (CurvatureJetTerm.atom .pathT) (CurvatureJetTerm.atom jet) i).eval
            (I := I) g hEnorm p u a b (r, 0)) = 0
  apply Curvature.CurvatureOperator.Derivatives.curvOpN_zero_at (I := I) g 0 _ _ (0 : Fin 3)
  change (IntrinsicJacobiJetAtom.aJet 0).eval
    (I := I) g hEnorm p u a b (r, 0) = 0
  exact IntrinsicJacobiJetAtom.a_jet_time_zero (I := I) g hEnorm p u a b 0 r

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem IntrinsicJacobiJetAtom.time_succ_zero
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b c : E) (time jet next : IntrinsicJacobiJetAtom)
    (hlaunch :
      (CurvatureJetTerm.atom time).launchDeriv =
        CurvatureJetTerm.atom next +
          CurvatureJetTerm.curv 0
            (slots3 (CurvatureJetTerm.atom (.aJet 0))
              (CurvatureJetTerm.atom .pathT) (CurvatureJetTerm.atom jet)))
    (hconst : forall s,
      time.eval (I := I) g hEnorm p u a b (s, 0) = c)
    (r : Real) :
    next.eval (I := I) g hEnorm p u a b (r, 0) = 0 := by
  have hstep :=
    IntrinsicJacobiJetAtom.launch_deriv_eval
      (I := I) g hEnorm p u a b time r 0
  have hleft :=
    IntrinsicJacobiJetAtom.cov_fst_time_zero_of_const
      (I := I) g hEnorm p u a b c time hconst r
  rw [hleft, hlaunch] at hstep
  simp only [CurvatureJetTerm.eval] at hstep
  have hcurv :=
    IntrinsicJacobiJetAtom.time_curvature_time_zero
      (I := I) g hEnorm p u a b jet r
  simp only [CurvatureJetTerm.eval] at hcurv
  rw [hcurv, add_zero] at hstep
  exact hstep.symm

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem IntrinsicJacobiJetAtom.a_time_succ_time_zero
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) :
    forall n r,
      (IntrinsicJacobiJetAtom.aTime (n + 1)).eval
        (I := I) g hEnorm p u a b (r, 0) = 0 := by
  intro n
  induction n with
  | zero =>
      intro r
      exact IntrinsicJacobiJetAtom.time_succ_zero
        (I := I) g hEnorm p u a b a
        (.aTime 0) (.aJet 0) (.aTime 1) rfl
        (IntrinsicJacobiJetAtom.a_time_zero (I := I) g hEnorm p u a b) r
  | succ n ih =>
      intro r
      exact IntrinsicJacobiJetAtom.time_succ_zero
        (I := I) g hEnorm p u a b 0
        (.aTime (n + 1)) (.aJet (n + 1)) (.aTime (n + 1 + 1)) rfl ih r

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem IntrinsicJacobiJetAtom.b_time_succ_time_zero
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) :
    forall n r,
      (IntrinsicJacobiJetAtom.bTime (n + 1)).eval
        (I := I) g hEnorm p u a b (r, 0) = 0 := by
  intro n
  induction n with
  | zero =>
      intro r
      exact IntrinsicJacobiJetAtom.time_succ_zero
        (I := I) g hEnorm p u a b b
        (.bTime 0) (.bJet 0) (.bTime 1) rfl
        (IntrinsicJacobiJetAtom.b_time_zero (I := I) g hEnorm p u a b) r
  | succ n ih =>
      intro r
      exact IntrinsicJacobiJetAtom.time_succ_zero
        (I := I) g hEnorm p u a b 0
        (.bTime (n + 1)) (.bJet (n + 1)) (.bTime (n + 1 + 1)) rfl ih r

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem CurvatureJetTerm.launch_deriv_eval
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (term : CurvatureJetTerm) (r t : Real) :
    covFst (I := I) g
        (fun s v : Real =>
          intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), v))
        (fun s v : Real =>
          term.eval (I := I) g hEnorm p u a b (s, v)) r t =
      term.launchDeriv.eval (I := I) g hEnorm p u a b (r, t) := by
  classical
  let f : Real -> Real -> M := fun s v =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), v)
  induction term with
  | zero =>
      change
        covDerivAlong (I := I) g (fun s : Real => f s t)
            (fun s : Real => (0 : TangentSpace I (f s t))) r = 0
      exact Connection.ParallelTransport.Derivative.covDerivAlong_zero (I := I) g (fun s : Real => f s t) r
  | atom atom =>
      exact IntrinsicJacobiJetAtom.launch_deriv_eval
        (I := I) g hEnorm p u a b atom r t
  | add x y ihx ihy =>
      let gamma : Real -> M := fun s => f s t
      let X : forall s : Real, TangentSpace I (gamma s) := fun s =>
        x.eval (I := I) g hEnorm p u a b (s, t)
      let Y : forall s : Real, TangentSpace I (gamma s) := fun s =>
        y.eval (I := I) g hEnorm p u a b (s, t)
      have hX := CurvatureJetTerm.eval_launch_smooth
        (I := I) g hEnorm p u a b x t
      have hY := CurvatureJetTerm.eval_launch_smooth
        (I := I) g hEnorm p u a b y t
      have hadd :=
        Connection.ParallelTransport.Derivative.covDerivAlong_add (I := I) g gamma X Y r
          (Connection.ParallelTransport.Derivative.chartRep_diff (I := I) gamma X hX r)
          (Connection.ParallelTransport.Derivative.chartRep_diff (I := I) gamma Y hY r)
      calc
        covFst (I := I) g f
            (fun s v =>
              (x + y).eval (I := I) g hEnorm p u a b (s, v)) r t =
            covFst (I := I) g f
                (fun s v => x.eval (I := I) g hEnorm p u a b (s, v)) r t +
              covFst (I := I) g f
                (fun s v => y.eval (I := I) g hEnorm p u a b (s, v)) r t := by
          simpa only [CurvatureJetTerm.eval, covFst, f, gamma, X, Y] using hadd
        _ = (x.launchDeriv + y.launchDeriv).eval
              (I := I) g hEnorm p u a b (r, t) := by
          rw [ihx, ihy]
          rfl
  | scale c x ih =>
      have hsmul :=
        Connection.ParallelTransport.Derivative.covDerivAlong_smul (I := I) g (fun s : Real => f s t) c
          (fun s : Real => x.eval (I := I) g hEnorm p u a b (s, t)) r
      calc
        covFst (I := I) g f
            (fun s v =>
              (c • x).eval (I := I) g hEnorm p u a b (s, v)) r t =
            c • covFst (I := I) g f
              (fun s v => x.eval (I := I) g hEnorm p u a b (s, v)) r t := by
          convert hsmul using 1 <;> rfl
        _ = (c • x.launchDeriv).eval
              (I := I) g hEnorm p u a b (r, t) := by
          rw [ih]
          rfl
  | curv k slots ih =>
      let gamma : Real -> M := fun s => f s t
      let Y : Fin (k + 3) -> forall s : Real, TangentSpace I (gamma s) :=
        fun i s => (slots i).eval (I := I) g hEnorm p u a b (s, t)
      have hgamma :
          ContMDiff (modelWithCornersSelf Real Real) I ∞ gamma := by
        have hincl :
            ContMDiff
              (modelWithCornersSelf Real Real)
              (((modelWithCornersSelf Real Real).prod
                (modelWithCornersSelf Real Real)).prod
                  (modelWithCornersSelf Real Real))
              ∞ (fun s : Real => ((s, (0 : Real)), t)) :=
          (contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const
        exact (intrinsicLaunch3_smooth (I := I) g hEnorm p u a b).comp hincl
      have hY : forall i, ContMDiff
          (modelWithCornersSelf Real Real) I.tangent ∞
          (fun s : Real =>
            (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
              (gamma s) (Y i s) : TangentBundle I M)) := by
        intro i
        simpa only [gamma, Y, f] using
          CurvatureJetTerm.eval_launch_smooth
            (I := I) g hEnorm p u a b (slots i) t
      have hcurv :=
        Curvature.CurvatureOperator.Derivatives.curvOpN_covAlong (I := I) g k gamma Y r hgamma hY
      have hvel :
          ((mfderiv (modelWithCornersSelf Real Real) I gamma r :
              Real →L[Real] TangentSpace I (gamma r)) (1 : Real)) =
            (CurvatureJetTerm.atom (.aJet 0)).eval
              (I := I) g hEnorm p u a b (r, t) := by
        rfl
      have hslot (i : Fin (k + 3)) :
          covDerivAlong (I := I) g gamma (Y i) r =
            (slots i).launchDeriv.eval
              (I := I) g hEnorm p u a b (r, t) := by
        simpa only [covFst, gamma, Y, f] using ih i
      have hlead :
          covDerivAlong (I := I) g gamma
              (fun s : Real =>
                Curvature.CurvatureOperator.Derivatives.curvOpN (I := I) g k (gamma s) (fun i => Y i s)) r =
            Curvature.CurvatureOperator.Derivatives.curvOpN (I := I) g (k + 1) (gamma r)
                (Fin.cons
                  ((mfderiv (modelWithCornersSelf Real Real) I gamma r :
                    Real →L[Real] TangentSpace I (gamma r)) (1 : Real))
                  (fun i => Y i r)) +
              ∑ i : Fin (k + 3),
                Curvature.CurvatureOperator.Derivatives.curvOpN (I := I) g k (gamma r)
                  (Function.update (fun j => Y j r) i
                    (covDerivAlong (I := I) g gamma (Y i) r)) := by
        calc
          _ = (covDerivAlong (I := I) g gamma
                  (fun s : Real =>
                    Curvature.CurvatureOperator.Derivatives.curvOpN (I := I) g k (gamma s) (fun i => Y i s)) r -
                ∑ i : Fin (k + 3),
                  Curvature.CurvatureOperator.Derivatives.curvOpN (I := I) g k (gamma r)
                    (Function.update (fun j => Y j r) i
                      (covDerivAlong (I := I) g gamma (Y i) r))) +
              ∑ i : Fin (k + 3),
                Curvature.CurvatureOperator.Derivatives.curvOpN (I := I) g k (gamma r)
                  (Function.update (fun j => Y j r) i
                    (covDerivAlong (I := I) g gamma (Y i) r)) := by
              abel
          _ = _ := by
            rw [show
              covDerivAlong (I := I) g gamma
                    (fun s : Real =>
                      Curvature.CurvatureOperator.Derivatives.curvOpN (I := I) g k (gamma s) (fun i => Y i s)) r -
                  ∑ i : Fin (k + 3),
                    Curvature.CurvatureOperator.Derivatives.curvOpN (I := I) g k (gamma r)
                      (Function.update (fun j => Y j r) i
                        (covDerivAlong (I := I) g gamma (Y i) r)) =
                Curvature.CurvatureOperator.Derivatives.curvOpN (I := I) g (k + 1) (gamma r)
                  (Fin.cons
                    ((mfderiv (modelWithCornersSelf Real Real) I gamma r :
                      Real →L[Real] TangentSpace I (gamma r)) (1 : Real))
                    (fun i => Y i r)) by
              simpa only [Curvature.CurvatureOperator.Derivatives.curvOpNDerivAlong] using hcurv]
      have hnext :
          Curvature.CurvatureOperator.Derivatives.curvOpN (I := I) g (k + 1) (gamma r)
              (Fin.cons
                ((mfderiv (modelWithCornersSelf Real Real) I gamma r :
                  Real →L[Real] TangentSpace I (gamma r)) (1 : Real))
                (fun i => Y i r)) =
            (CurvatureJetTerm.curv (k + 1)
              (Fin.cons (CurvatureJetTerm.atom (.aJet 0)) slots)).eval
                (I := I) g hEnorm p u a b (r, t) := by
        change Curvature.CurvatureOperator.Derivatives.curvOpN (I := I) g (k + 1) (gamma r) _ =
          Curvature.CurvatureOperator.Derivatives.curvOpN (I := I) g (k + 1) (gamma r) _
        congr 1
        funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · exact hvel
        · rfl
      have hupdate (i : Fin (k + 3)) :
          Curvature.CurvatureOperator.Derivatives.curvOpN (I := I) g k (gamma r)
              (Function.update (fun j => Y j r) i
                (covDerivAlong (I := I) g gamma (Y i) r)) =
            (CurvatureJetTerm.curv k
              (Function.update slots i (slots i).launchDeriv)).eval
                (I := I) g hEnorm p u a b (r, t) := by
        change Curvature.CurvatureOperator.Derivatives.curvOpN (I := I) g k (gamma r) _ =
          Curvature.CurvatureOperator.Derivatives.curvOpN (I := I) g k (gamma r) _
        congr 1
        funext j
        by_cases hji : j = i
        · subst j
          rw [Function.update_self, Function.update_self, hslot]
        · rw [Function.update_of_ne hji, Function.update_of_ne hji]
      have hsum :
          (∑ i : Fin (k + 3),
              Curvature.CurvatureOperator.Derivatives.curvOpN (I := I) g k (gamma r)
                (Function.update (fun j => Y j r) i
                  (covDerivAlong (I := I) g gamma (Y i) r))) =
            (CurvatureJetTerm.finSum (fun i =>
              CurvatureJetTerm.curv k
                (Function.update slots i (slots i).launchDeriv))).eval
                  (I := I) g hEnorm p u a b (r, t) := by
        rw [CurvatureJetTerm.fin_sum_eval]
        apply Finset.sum_congr rfl
        intro i hi
        exact hupdate i
      change
        covDerivAlong (I := I) g gamma
            (fun s : Real =>
              Curvature.CurvatureOperator.Derivatives.curvOpN (I := I) g k (gamma s) (fun i => Y i s)) r =
          (CurvatureJetTerm.curv (k + 1)
                (Fin.cons (CurvatureJetTerm.atom (.aJet 0)) slots)).eval
              (I := I) g hEnorm p u a b (r, t) +
            (CurvatureJetTerm.finSum (fun i =>
              CurvatureJetTerm.curv k
                (Function.update slots i (slots i).launchDeriv))).eval
                  (I := I) g hEnorm p u a b (r, t)
      rw [hlead, hnext, hsum]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem CurvatureJetTerm.launch_iter_eval
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (m : Nat) (term : CurvatureJetTerm) :
    Comparison.Variation.Covariant.covFstIter (I := I) g
        (fun s v : Real =>
          intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), v))
        m (fun s v : Real =>
          term.eval (I := I) g hEnorm p u a b (s, v)) =
      fun s v : Real =>
        (term.launchIter m).eval (I := I) g hEnorm p u a b (s, v) := by
  induction m with
  | zero =>
      rfl
  | succ m ih =>
      funext r t
      rw [Comparison.Variation.Covariant.covFstIter_succ, ih]
      exact CurvatureJetTerm.launch_deriv_eval
        (I := I) g hEnorm p u a b (term.launchIter m) r t

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsic_jacobi_correction_term_eval
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (n : Nat) (r t : Real) :
    intrinsicJetCorrection (I := I) g hEnorm p u a b n (r, t) =
      (intrinsicJacobiCorrectionTerm n).eval (I := I) g hEnorm p u a b (r, t) := by
  let f : Real -> Real -> M := fun s v =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), v)
  let A : forall s v : Real, TangentSpace I (f s v) := fun s v =>
    varFst (I := I) f s v
  let B : forall s v : Real, TangentSpace I (f s v) := fun s v =>
    intrinsicLaunchJ (I := I) g hEnorm p u a b (s, v)
  let W : forall s v : Real, TangentSpace I (f s v) := fun s v =>
    Comparison.Variation.Covariant.covFstIter (I := I) g f n B s v
  have hf :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I ∞ (fun q : Real × Real => f q.1 q.2) := by
    have hincl :
        ContMDiff
          ((modelWithCornersSelf Real Real).prod
            (modelWithCornersSelf Real Real))
          (((modelWithCornersSelf Real Real).prod
            (modelWithCornersSelf Real Real)).prod
              (modelWithCornersSelf Real Real))
          ∞ (fun q : Real × Real => ((q.1, (0 : Real)), q.2)) :=
      (contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd
    exact (intrinsicLaunch3_smooth (I := I) g hEnorm p u a b).comp hincl
  have hA :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
            (f q.1 q.2) (A q.1 q.2) : TangentBundle I M)) := by
    have hdir :=
      intrinsicLaunchDir_smooth (I := I) g hEnorm p u a b
        (((1 : Real), (0 : Real)), (0 : Real))
    simpa only [f, A, intrinsicLaunchA_eq] using hdir
  have hT :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
            (f q.1 q.2) (varSnd (I := I) f q.1 q.2) :
              TangentBundle I M)) := by
    have hdir :=
      intrinsicLaunchDir_smooth (I := I) g hEnorm p u a b
        (((0 : Real), (0 : Real)), (1 : Real))
    simpa only [f, intrinsicLaunchT_eq] using hdir
  have hW :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
            (f q.1 q.2) (W q.1 q.2) : TangentBundle I M)) := by
    simpa only [f, B, W, intrinsicLaunchJet] using
      intrinsicLaunchJet_smooth (I := I) g hEnorm p u a b n
  have htime : ContMDiff
      (modelWithCornersSelf Real Real)
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      ∞ (fun v : Real => (r, v)) :=
    contMDiff_const.prodMk contMDiff_id
  have hlaunch : ContMDiff
      (modelWithCornersSelf Real Real)
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      ∞ (fun s : Real => (s, t)) :=
    contMDiff_id.prodMk contMDiff_const
  have hgammaT : ContMDiff (modelWithCornersSelf Real Real) I ∞
      (fun v : Real => f r v) := by
    simpa only [Function.comp_def] using hf.comp htime
  have hgammaA : ContMDiff (modelWithCornersSelf Real Real) I ∞
      (fun s : Real => f s t) := by
    simpa only [Function.comp_def] using hf.comp hlaunch
  have hAT : ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
      (fun v : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (f r v) (A r v) : TangentBundle I M)) := by
    simpa only [Function.comp_def] using hA.comp htime
  have hAA : ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (f s t) (A s t) : TangentBundle I M)) := by
    simpa only [Function.comp_def] using hA.comp hlaunch
  have hTT : ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
      (fun v : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (f r v) (varSnd (I := I) f r v) : TangentBundle I M)) := by
    simpa only [Function.comp_def] using hT.comp htime
  have hTA : ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (f s t) (varSnd (I := I) f s t) : TangentBundle I M)) := by
    simpa only [Function.comp_def] using hT.comp hlaunch
  have hWT : ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
      (fun v : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (f r v) (W r v) : TangentBundle I M)) := by
    simpa only [Function.comp_def] using hW.comp htime
  have hWA : ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (f s t) (W s t) : TangentBundle I M)) := by
    simpa only [Function.comp_def] using hW.comp hlaunch
  have hderivT :
      curvDerivAlong (I := I) g (fun v : Real => f r v)
          (fun v => A r v)
          (fun v => varSnd (I := I) f r v)
          (fun v => W r v) t =
        Curvature.CurvatureOperator.Derivatives.curvOpN (I := I) g 1 (f r t)
          (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
            (varSnd (I := I) f r t) (A r t)
            (varSnd (I := I) f r t) (W r t)) := by
    simpa only [varSnd] using
      Curvature.CurvatureOperator.Derivatives.curvDeriv_eq_op1 (I := I) g (fun v : Real => f r v)
        (fun v => A r v) (fun v => varSnd (I := I) f r v)
        (fun v => W r v) t hgammaT hAT hTT hWT
  have hderivA :
      curvDerivAlong (I := I) g (fun s : Real => f s t)
          (fun s => W s t)
          (fun s => varSnd (I := I) f s t)
          (fun s => varSnd (I := I) f s t) r =
        Curvature.CurvatureOperator.Derivatives.curvOpN (I := I) g 1 (f r t)
          (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
            (A r t) (W r t)
            (varSnd (I := I) f r t)
            (varSnd (I := I) f r t)) := by
    simpa only [A, varFst] using
      Curvature.CurvatureOperator.Derivatives.curvDeriv_eq_op1 (I := I) g (fun s : Real => f s t)
        (fun s => W s t) (fun s => varSnd (I := I) f s t)
        (fun s => varSnd (I := I) f s t) r hgammaA hWA hTA hTA
  have hslots3 (x y z : CurvatureJetTerm) :
      (fun i =>
          (slots3 x y z i).eval (I := I) g hEnorm p u a b (r, t)) =
        DifferentialGeometry.Geometry.Curvature.vec3 (I := I)
          (x.eval g hEnorm p u a b (r, t))
          (y.eval g hEnorm p u a b (r, t))
          (z.eval g hEnorm p u a b (r, t)) := by
    funext i
    fin_cases i <;> rfl
  have hslots4 (w x y z : CurvatureJetTerm) :
      (fun i =>
          (slots4 w x y z i).eval (I := I) g hEnorm p u a b (r, t)) =
        DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
          (w.eval g hEnorm p u a b (r, t))
          (x.eval g hEnorm p u a b (r, t))
          (y.eval g hEnorm p u a b (r, t))
          (z.eval g hEnorm p u a b (r, t)) := by
    funext i
    fin_cases i <;> rfl
  have hfvar : Comparison.Variation.Coordinates.IsSmoothVariation (I := I) f :=
    hf.of_le ENat.LEInfty.out
  have hmix :
      covFst (I := I) g f
          (fun s v => varSnd (I := I) f s v) r t =
        covSnd (I := I) g f
          (fun s v => varFst (I := I) f s v) r t := by
    have hcomm :=
      Comparison.Variation.Covariant.commute_ds_dt_intrinsic_shifted (I := I) g f hfvar t
    simpa only [covFst, covSnd, varFst, varSnd] using
      congrFun hcomm r
  have hevalScale (c : Real) (term : CurvatureJetTerm) :
      (c • term).eval (I := I) g hEnorm p u a b (r, t) =
        c • term.eval (I := I) g hEnorm p u a b (r, t) := by
    change c • term.eval (I := I) g hEnorm p u a b (r, t) = _
    rfl
  change Comparison.Variation.Covariant.jacobianStepCorrection (I := I) g f W r t =
    (intrinsicJacobiCorrectionTerm n).eval (I := I) g hEnorm p u a b (r, t)
  unfold Comparison.Variation.Covariant.jacobianStepCorrection
  rw [hderivT, hderivA]
  simp only [Curvature.CurvatureOperator.Derivatives.curvAlong_eq_op0]
  rw [hmix]
  simp only [intrinsicJacobiCorrectionTerm, CurvatureJetTerm.eval, hevalScale, hslots3,
    hslots4, IntrinsicJacobiJetAtom.eval, Comparison.Variation.Covariant.covFstIter_zero, varCurv,
    Curvature.CurvatureOperator.Derivatives.curvAlong_eq_op0, f, A, B, W]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsic_jacobi_residual_term_eval
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (n : Nat) :
    (fun r t : Real =>
      intrinsicJetResidual (I := I) g hEnorm p u a b n (r, t)) =
        fun r t : Real =>
          (intrinsicJacobiResidualTerm n).eval
            (I := I) g hEnorm p u a b (r, t) := by
  have hevalScale (c : Real) (term : CurvatureJetTerm) (q : Real × Real) :
      (c • term).eval (I := I) g hEnorm p u a b q =
        c • term.eval (I := I) g hEnorm p u a b q := by
    change c • term.eval (I := I) g hEnorm p u a b q = _
    rfl
  induction n with
  | zero =>
      funext r t
      rw [intrinsicJetResidual_zero]
      rfl
  | succ n ih =>
      funext r t
      rw [intrinsicJetResidual_succ]
      rw [ih]
      rw [CurvatureJetTerm.launch_deriv_eval
        (I := I) g hEnorm p u a b (intrinsicJacobiResidualTerm n) r t]
      rw [intrinsic_jacobi_correction_term_eval (I := I) g hEnorm p u a b n r t]
      simp only [intrinsicJacobiResidualTerm, CurvatureJetTerm.eval, hevalScale,
        sub_eq_add_neg, neg_one_smul]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsic_jacobi_correction_iter_eval
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (m n : Nat) :
    Comparison.Variation.Covariant.covFstIter (I := I) g
        (fun s v : Real =>
          intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), v))
        m (fun s v : Real =>
          intrinsicJetCorrection (I := I) g hEnorm p u a b n (s, v)) =
      fun s v : Real =>
        ((intrinsicJacobiCorrectionTerm n).launchIter m).eval
          (I := I) g hEnorm p u a b (s, v) := by
  have hcorr :
      (fun s v : Real =>
        intrinsicJetCorrection (I := I) g hEnorm p u a b n (s, v)) =
        fun s v : Real =>
          (intrinsicJacobiCorrectionTerm n).eval (I := I) g hEnorm p u a b (s, v) := by
    funext s v
    exact intrinsic_jacobi_correction_term_eval (I := I) g hEnorm p u a b n s v
  rw [hcorr]
  exact CurvatureJetTerm.launch_iter_eval
    (I := I) g hEnorm p u a b m (intrinsicJacobiCorrectionTerm n)


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi

module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.SourceDomain
public import DifferentialGeometry.Geometry.Metric.Construction.BumpExtension
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Continuity
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Arity
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen
public import DifferentialGeometry.Analysis.InnerProductSpace.PositiveForm
public import DifferentialGeometry.Topology.PartitionOfUnity.CompactExhaustion

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

open Set Function Filter Bundle Manifold TopologicalSpace
open scoped Manifold Topology ContDiff BigOperators

open DifferentialGeometry.Geometry.Metric.SolutionBasic (SolutionFamily)
open DifferentialGeometry.RicciFlow (IsSolutionOn)

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

section ConvergenceField

variable {X : Foundations.PointedFlowSeq (I := I)}
variable {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
variable {subseq : Nat -> Nat}
variable (Φ : Foundations.PointedCGHMaps (I := I) X P subseq)

def SourceIsSigmaCompact : Prop :=
  forall k : Nat, letI : TopologicalSpace P.M := P.topology; IsSigmaCompact (Φ.source k)

def TargetIsSigmaCompact : Prop :=
  forall k : Nat,
    letI : TopologicalSpace (X.term (subseq k)).M := (X.term (subseq k)).topology
    IsSigmaCompact (Φ.target k)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem SourceIsSigmaCompact.compSubseq (hsrc : SourceIsSigmaCompact Φ)
    (ρ : Nat -> Nat) (hρ : StrictMono ρ) :
    SourceIsSigmaCompact (Φ.compSubseq ρ hρ) :=
  fun k => hsrc (ρ k)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem TargetIsSigmaCompact.compSubseq (htgt : TargetIsSigmaCompact Φ)
    (ρ : Nat -> Nat) (hρ : StrictMono ρ) :
    TargetIsSigmaCompact (Φ.compSubseq ρ hρ) :=
  fun k => htgt (ρ k)

noncomputable def sourceMetric (k : Nat) :
    letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
    letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
    letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
    Real -> SmoothRiemannianMetric I (Foundations.SourceDomain (I := I) Φ k) :=
  letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
  letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
  letI : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
  letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
  letI : IsManifold I 1 (Foundations.SourceDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := Foundations.SourceDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) (Foundations.SourceDomain (I := I) Φ k) := by
    change IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k); infer_instance
  fun t => (Solutions.sourceFlow (I := I) Φ k).metric t

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
@[simp] theorem sourceMetric_compSubseq
    (ρ : Nat -> Nat) (hρ : StrictMono ρ) (k : Nat) :
    sourceMetric (I := I) (Φ.compSubseq ρ hρ)
        k =
      sourceMetric (I := I) Φ (ρ k) :=
  rfl

noncomputable def sourceMetricRestriction (R : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (k : Nat) :
    letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
    letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
    letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
    SmoothRiemannianMetric I (Foundations.SourceDomain (I := I) Φ k) :=
  letI : TopologicalSpace P.M := P.topology
  letI : ChartedSpace H P.M := P.charted
  letI : T2Space P.M := P.t2
  letI : IsManifold I ∞ P.M := P.smooth
  letI : SigmaCompactSpace P.M := P.sigmaCompact
  let sourceT2 : T2Space ↥(Foundations.sourceOpen (I := I) Φ k) := by
    change T2Space (Foundations.SourceDomain (I := I) Φ k)
    exact Foundations.sourceDomT2 (I := I) Φ k
  @SmoothRiemannianMetric.restrictOpen E inferInstance inferInstance H inferInstance I
    P.M P.topology P.charted P.smooth inferInstance
    R (Foundations.sourceOpen (I := I) Φ k) sourceT2

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
@[simp] theorem refRes_compSubseq
    (R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (ρ : Nat -> Nat) (hρ : StrictMono ρ) (k : Nat) :
    sourceMetricRestriction (I := I) (Φ.compSubseq ρ hρ) R k =
      sourceMetricRestriction (I := I) Φ R (ρ k) :=
  rfl

structure BumpFamily where
  grow : Nat -> Set P.M
  grow_compact : forall k : Nat,
    letI : TopologicalSpace P.M := P.topology
    IsCompact (grow k)
  grow_subset : forall k : Nat,
    letI : TopologicalSpace P.M := P.topology
    grow k ⊆ Φ.source k
  grow_cover : forall K : Set P.M,
    letI : TopologicalSpace P.M := P.topology
    IsCompact K -> exists k0 : Nat, forall k : Nat, k0 <= k -> K ⊆ grow k
  chi : Nat -> P.M -> Real
  chi_smooth : forall k : Nat,
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi k)
  chi_mem_Icc : forall (k : Nat) (x : P.M), chi k x ∈ Set.Icc (0 : Real) 1
  chi_support : forall k : Nat,
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    tsupport (chi k) ⊆ Φ.source k
  chi_one : forall k : Nat,
    letI : TopologicalSpace P.M := P.topology
    exists W : Set P.M, IsOpen W /\ grow k ⊆ W /\ forall x : P.M, x ∈ W -> chi k x = 1

def BumpFamily.compSubseq (bf : BumpFamily (I := I) Φ)
    (ρ : Nat -> Nat) (hρ : StrictMono ρ) :
    BumpFamily (I := I) (Φ.compSubseq ρ hρ) where
  grow k := bf.grow (ρ k)
  grow_compact k := bf.grow_compact (ρ k)
  grow_subset k := bf.grow_subset (ρ k)
  grow_cover K hK := by
    obtain ⟨k0, hk0⟩ := bf.grow_cover K hK
    exact ⟨k0, fun k hk => hk0 (ρ k) (hk.trans (hρ.id_le k))⟩
  chi k := bf.chi (ρ k)
  chi_smooth k := bf.chi_smooth (ρ k)
  chi_mem_Icc k x := bf.chi_mem_Icc (ρ k) x
  chi_support k := bf.chi_support (ρ k)
  chi_one k := bf.chi_one (ρ k)

noncomputable def gSeqExt (R : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ)
    (k : Nat) (t : Real) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    SmoothRiemannianMetric I P.M :=
  letI : TopologicalSpace P.M := P.topology
  letI : ChartedSpace H P.M := P.charted
  letI : T2Space P.M := P.t2
  letI : IsManifold I ∞ P.M := P.smooth
  letI : SigmaCompactSpace P.M := P.sigmaCompact
  letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
  letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
  letI : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
  letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
  letI : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
  let sourceSigma : SigmaCompactSpace ↥(Foundations.sourceOpen (I := I) Φ k) := by
    change SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k)
    exact Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
  let sourceT2 : T2Space ↥(Foundations.sourceOpen (I := I) Φ k) := by
    change T2Space (Foundations.SourceDomain (I := I) Φ k)
    exact Foundations.sourceDomT2 (I := I) Φ k
  @SmoothRiemannianMetric.bumpExtendOpen E _ _ _ H _ I P.M _ _ _ R
    (Foundations.sourceOpen (I := I) Φ k) sourceSigma sourceT2
    (sourceMetric (I := I) Φ k t)
    (bf.chi k) (bf.chi_smooth k) (bf.chi_mem_Icc k) (bf.chi_support k)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
@[simp] theorem gSeqExt_compSubseq
    (R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ)
    (ρ : Nat -> Nat) (hρ : StrictMono ρ) (k : Nat) (t : Real) :
    gSeqExt (I := I) (Φ.compSubseq ρ hρ) R
        (BumpFamily.compSubseq (I := I) Φ bf ρ hρ)
        (SourceIsSigmaCompact.compSubseq (I := I) Φ hsrc ρ hρ)
        k t =
      gSeqExt (I := I) Φ R bf hsrc (ρ k) t :=
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem nonempty_bumpFamily : Nonempty (BumpFamily (I := I) Φ) := by
  classical
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : IsManifold I ∞ P.M := P.smooth
  let : T2Space P.M := P.t2
  let : SigmaCompactSpace P.M := P.sigmaCompact
  have : LocallyCompactSpace E := inferInstance
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace P.M := ChartedSpace.locallyCompactSpace H P.M
  have : WeaklyLocallyCompactSpace P.M := inferInstance
  have : NormalSpace P.M := inferInstance
  obtain ⟨K, chi, hKc, hKU, hchi_smooth, hchi01, hchi_support, hchi_one, hKcover⟩ :=
    DifferentialGeometry.Topology.exists_compactExhaustion_cutoff_of_eventually_contains
      (I := I) (M := P.M) (U := fun n => Φ.source n)
      (fun n => Φ.source_open n) (fun K hK => Φ.source_subset (K := K) hK)
  exact ⟨{
    grow := K
    grow_compact := hKc
    grow_subset := hKU
    grow_cover := hKcover
    chi := chi
    chi_smooth := hchi_smooth
    chi_mem_Icc := hchi01
    chi_support := hchi_support
    chi_one := hchi_one }⟩

section Eval

variable (R : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
  (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem gSeqExt_inner_of_mem (k : Nat) (t : Real)
    (x : P.M) (hx : letI : TopologicalSpace P.M := P.topology; x ∈ Φ.source k)
    (v w : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; TangentSpace I x) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
    letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
    letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
    (gSeqExt (I := I) Φ R bf hsrc k t).inner x v w =
      bf.chi k x • (sourceMetric (I := I) Φ k t).inner ⟨x, hx⟩ v w
        + (1 - bf.chi k x) • R.inner x v w := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
  let : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
  let : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
  let : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
  let : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
  let sourceSigma : SigmaCompactSpace ↥(Foundations.sourceOpen (I := I) Φ k) := by
    change SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k); exact Foundations.sourceDomSigmaOf (I := I) Φ k
      (hsrc k)
  let sourceT2 : T2Space ↥(Foundations.sourceOpen (I := I) Φ k) := by
    change T2Space (Foundations.SourceDomain (I := I) Φ k); exact Foundations.sourceDomT2 (I := I) Φ k
  exact @bumpExtendOpen_inner_of_mem E _ _ _ H _ I P.M _ _ _ R
    (Foundations.sourceOpen (I := I) Φ k) sourceSigma sourceT2
    (sourceMetric (I := I) Φ k t) (bf.chi k) (bf.chi_smooth k) (bf.chi_mem_Icc k)
    (bf.chi_support k) x hx v w

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem gSeqExt_inner_of_notMem (k : Nat) (t : Real)
    (x : P.M) (hx : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      x ∉ tsupport (bf.chi k))
    (v w : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; TangentSpace I x) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    (gSeqExt (I := I) Φ R bf hsrc k t).inner x v w = R.inner x v w := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
  let sourceSigma : SigmaCompactSpace ↥(Foundations.sourceOpen (I := I) Φ k) := by
    change SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k); exact Foundations.sourceDomSigmaOf (I := I) Φ k
      (hsrc k)
  let sourceT2 : T2Space ↥(Foundations.sourceOpen (I := I) Φ k) := by
    change T2Space (Foundations.SourceDomain (I := I) Φ k); exact Foundations.sourceDomT2 (I := I) Φ k
  exact @bumpExtendOpen_inner_of_notMem_tsupport E _ _ _ H _ I P.M _ _ _ R
    (Foundations.sourceOpen (I := I) Φ k) sourceSigma sourceT2
    (sourceMetric (I := I) Φ k t) (bf.chi k) (bf.chi_smooth k) (bf.chi_mem_Icc k)
    (bf.chi_support k) x hx v w

include htgt in
omit [NeZero (Module.finrank ℝ E)] in
theorem gSeqExt_gram_cont (k : Nat) (x₀ : P.M)
    (i j : Fin (Module.finrank ℝ E)) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    ContinuousOn
      (fun p : ℝ × P.M =>
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I)
          (gSeqExt (I := I) Φ R bf hsrc k p.1) x₀ p.2 i j)
      (X.D.carrier ×ˢ
        (trivializationAt E (TangentSpace I) x₀).baseSet) := by
  classical
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
  let : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
  let : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
  let : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
  let : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) :=
    Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
  let : IsManifold I 1 (Foundations.SourceDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := Foundations.SourceDomain (I := I) Φ k)
      (n := (∞ : WithTop ℕ∞)) (by decide)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) (Foundations.SourceDomain (I := I) Φ k) := by
    change IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k)
    infer_instance
  let baseSet :=
    (trivializationAt E (TangentSpace I) x₀).baseSet
  let s : Set (ℝ × P.M) := X.D.carrier ×ˢ baseSet
  let sU : Set (ℝ × P.M) := X.D.carrier ×ˢ (baseSet ∩ Φ.source k)
  let b : ↥sU → Foundations.SourceDomain (I := I) Φ k :=
    fun q => ⟨q.1.2, q.2.2.2⟩
  have hb₀ : Continuous (fun q : ↥sU => q.1.2) :=
    continuous_snd.comp continuous_subtype_val
  have hb : Continuous b := by
    exact hb₀.subtype_mk _
  have chartVec_sub_at
      (a : Fin (Module.finrank ℝ E)) {x : P.M}
      (hxb : x ∈ baseSet) (hxU : x ∈ Φ.source k) :
      ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
        (fun z : Foundations.SourceDomain (I := I) Φ k =>
          TotalSpace.mk' E
            (E := fun z : Foundations.SourceDomain (I := I) Φ k => TangentSpace I z) z
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ a (z : P.M)))
        ⟨x, hxU⟩ := by
    have hf' :
        (mfderiv I I
          (Subtype.val : Foundations.SourceDomain (I := I) Φ k → P.M) ⟨x, hxU⟩).IsInvertible := by
      have hmf :
          mfderiv I I
              (Subtype.val : Foundations.SourceDomain (I := I) Φ k → P.M) ⟨x, hxU⟩ =
            ContinuousLinearMap.id ℝ E := by
        simpa only using
          mfderiv_subtype_val (I := I) (Foundations.sourceOpen (I := I) Φ k) ⟨x, hxU⟩
      rw [hmf]
      change (ContinuousLinearMap.id ℝ E).IsInvertible
      exact ContinuousLinearMap.isInvertible_equiv
        (f := ContinuousLinearEquiv.refl ℝ E)
    have hpull :
        ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
          (T% (VectorField.mpullback I I
            (Subtype.val : Foundations.SourceDomain (I := I) Φ k → P.M)
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ a)))
          (⟨x, hxU⟩ : Foundations.SourceDomain (I := I) Φ k) :=
      ContMDiffAt.mpullback_vectorField_preimage
        (I := I) (I' := I)
        (f := (Subtype.val : Foundations.SourceDomain (I := I) Φ k → P.M))
        (V := DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ a)
        (x₀ := ⟨x, hxU⟩) (m := ∞) (n := ∞)
        ((DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVec_contMDiffOn (I := I) x₀ a).contMDiffAt
          ((trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds hxb))
        (contMDiff_subtype_val (I := I)
          (U := Foundations.sourceOpen (I := I) Φ k)).contMDiffAt
        hf' (by simp)
    refine hpull.congr_of_eventuallyEq ?_
    filter_upwards with z
    change TotalSpace.mk' E
        (E := fun z : Foundations.SourceDomain (I := I) Φ k => TangentSpace I z) z _ =
      TotalSpace.mk' E
        (E := fun z : Foundations.SourceDomain (I := I) Φ k => TangentSpace I z) z _
    congr 1
    have hfz :
        (mfderiv I I
          (Subtype.val : Foundations.SourceDomain (I := I) Φ k → P.M) z).IsInvertible := by
      have hmf :
          mfderiv I I
              (Subtype.val : Foundations.SourceDomain (I := I) Φ k → P.M) z =
            ContinuousLinearMap.id ℝ E := by
        simpa only using
          mfderiv_subtype_val (I := I) (Foundations.sourceOpen (I := I) Φ k) z
      rw [hmf]
      change (ContinuousLinearMap.id ℝ E).IsInvertible
      exact ContinuousLinearMap.isInvertible_equiv
        (f := ContinuousLinearEquiv.refl ℝ E)
    rw [VectorField.mpullback_apply]
    refine ((ContinuousLinearMap.IsInvertible.inverse_apply_eq hfz).mpr ?_).symm
    simpa only using
      (mfderiv_subtype_val_apply (I := I) (Foundations.sourceOpen (I := I) Φ k) z
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ a (z : P.M))).symm
  let v : Fin 2 → (q : ↥sU) → TangentSpace I (b q) :=
    fun a q =>
      DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀
        (if a = 0 then i else j) q.1.2
  have hτ : Continuous (fun q : ↥sU => q.1.1) :=
    continuous_fst.comp continuous_subtype_val
  have hτK : ∀ q : ↥sU, q.1.1 ∈ X.D.carrier :=
    fun q => q.2.1
  have hv : ∀ a : Fin 2, Continuous (fun q : ↥sU =>
      TotalSpace.mk' E
        (E := fun z : Foundations.SourceDomain (I := I) Φ k => TangentSpace I z)
        (b q) (v a q)) := by
    intro a
    rw [continuous_iff_continuousAt]
    intro q
    have ha :=
      (chartVec_sub_at (if a = 0 then i else j) q.2.2.1 q.2.2.2).continuousAt
    exact ContinuousAt.comp
      (g := fun z : Foundations.SourceDomain (I := I) Φ k =>
        TotalSpace.mk' E
          (E := fun z : Foundations.SourceDomain (I := I) Φ k => TangentSpace I z) z
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀
            (if a = 0 then i else j) (z : P.M)))
      ha hb.continuousAt
  have hS :=
    Solutions.isSolutionOn_sourceFlow (I := I) Φ k (hsrc k) (htgt k)
  have heval :=
    hS.smoothMetric.metricTensor_cont.eval_continuous
      (P := ↥sU) (τ := fun q => q.1.1) (b := b)
      hτ hτK hb hv
  have hsrcC : Continuous (fun q : ↥sU =>
      (sourceMetric (I := I) Φ k q.1.1).inner (b q)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ i q.1.2)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ j q.1.2)) := by
    refine heval.congr ?_
    intro q
    rw [MetricCompatibility.Tensor.metricTensorField_apply]
    simp [v, sourceMetric]
  have hχ : Continuous (fun q : ↥sU => bf.chi k q.1.2) :=
    (bf.chi_smooth k).continuous.comp
      (continuous_snd.comp continuous_subtype_val)
  have hRsrc : Continuous (fun q : ↥sU =>
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) R x₀ q.1.2 i j) :=
    (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_entry_contMDiffOn
      (I := I) R x₀ i j).continuousOn.comp_continuous
        (continuous_snd.comp continuous_subtype_val) (fun q => q.2.2.1)
  have hblend : Continuous (fun q : ↥sU =>
      bf.chi k q.1.2 *
          (sourceMetric (I := I) Φ k q.1.1).inner (b q)
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ i q.1.2)
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ j q.1.2)
        + (1 - bf.chi k q.1.2) *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) R x₀ q.1.2 i j) :=
    (hχ.mul hsrcC).add ((continuous_const.sub hχ).mul hRsrc)
  have hinside : Continuous (fun q : ↥sU =>
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I)
        (gSeqExt (I := I) Φ R bf hsrc k q.1.1) x₀ q.1.2 i j) := by
    refine hblend.congr ?_
    intro q
    simp only [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply]
    rw [
      gSeqExt_inner_of_mem (I := I) Φ R bf hsrc k q.1.1
        q.1.2 q.2.2.2]
    simp only [smul_eq_mul, b]
  have hinsideOn : ContinuousOn
      (fun p : ℝ × P.M =>
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I)
          (gSeqExt (I := I) Φ R bf hsrc k p.1) x₀ p.2 i j) sU := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hinside
  have hROn : ContinuousOn
      (fun p : ℝ × P.M =>
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) R x₀ p.2 i j) s := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_entry_contMDiffOn
        (I := I) R x₀ i j).continuousOn.comp_continuous
          (continuous_snd.comp continuous_subtype_val) (fun q => q.2.2)
  intro p hp
  by_cases hxU : p.2 ∈ Φ.source k
  · have hpU : p ∈ sU := by
      exact ⟨hp.1, hp.2, hxU⟩
    have hopen :
        {q : ℝ × P.M | q.2 ∈ Φ.source k} ∈ 𝓝 p :=
      ((Φ.source_open k).preimage continuous_snd).mem_nhds hxU
    have hmem₀ :=
      inter_mem_nhdsWithin s (a := p) hopen
    have hset :
        s ∩ {q : ℝ × P.M | q.2 ∈ Φ.source k} = sU := by
      ext q
      simp only [s, sU, mem_inter_iff, mem_prod, mem_ofPred_eq]
      tauto
    have hmem : sU ∈ 𝓝[s] p := by
      rwa [hset] at hmem₀
    exact (hinsideOn p hpU).mono_of_mem_nhdsWithin hmem
  · have hxNotSupport : p.2 ∉ tsupport (bf.chi k) :=
      fun hx => hxU (bf.chi_support k hx)
    have hopen :
        {q : ℝ × P.M | q.2 ∈ (tsupport (bf.chi k))ᶜ} ∈ 𝓝 p :=
      (((isClosed_tsupport (bf.chi k)).isOpen_compl.preimage
        continuous_snd).mem_nhds hxNotSupport)
    have heq :
        (fun q : ℝ × P.M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I)
            (gSeqExt (I := I) Φ R bf hsrc k q.1) x₀ q.2 i j)
          =ᶠ[𝓝[s] p]
        (fun q : ℝ × P.M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) R x₀ q.2 i j) := by
      filter_upwards [nhdsWithin_le_nhds hopen] with q hq
      simp only [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply]
      rw [
        gSeqExt_inner_of_notMem (I := I) Φ R bf hsrc k q.1 q.2 hq]
    refine (hROn p hp).congr_of_eventuallyEq heq ?_
    simp only [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply]
    rw [
      gSeqExt_inner_of_notMem (I := I) Φ R bf hsrc k p.1 p.2 hxNotSupport]

end Eval

section Low

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem gSeqExt_lower
    (R : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ)
    (cLow β ψ : Real) (hcLow : 0 < cLow)
    (hbound : letI : TopologicalSpace P.M := P.topology;
        letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      forall (k : Nat) (t : Real), t ∈ Set.Icc β ψ ->
        forall (y : Foundations.SourceDomain (I := I) Φ k)
          (v : letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k;
            letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k;
            TangentSpace I y),
          cLow * R.inner (y : P.M) v v <=
            letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
            letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
            (sourceMetric (I := I) Φ k t).inner y v v) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    forall (k : Nat) (t : Real), t ∈ Set.Icc β ψ ->
      forall (x : P.M) (v : TangentSpace I x),
        min cLow 1 * R.inner x v v <=
          (gSeqExt (I := I) Φ R bf hsrc k t).inner x v v := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  intro k t ht x v
  have hminpos : 0 < min cLow 1 := lt_min hcLow one_pos
  by_cases hx : x ∈ Φ.source k
  · let : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
    let : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
    let : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
    rw [gSeqExt_inner_of_mem (I := I) Φ R bf hsrc k t x hx v v]
    have h := DifferentialGeometry.Analysis.InnerProductSpace.min_mul_inner_le_convexCombination
      (S := fun (a b : TangentSpace I x) =>
        (sourceMetric (I := I) Φ k t).inner (⟨x, hx⟩ : Foundations.SourceDomain (I := I) Φ k) a b)
      (R := fun (a b : TangentSpace I x) => R.inner x a b)
      (c := cLow) (χ := bf.chi k x)
      (fun a => metric_inner_self_nonneg R x a)
      (fun a => hbound k t ht ⟨x, hx⟩ a)
      (bf.chi_mem_Icc k x).1 (bf.chi_mem_Icc k x).2 v
    simpa only [smul_eq_mul] using h
  · have hxsupp : x ∉ tsupport (bf.chi k) := fun h => hx (bf.chi_support k h)
    rw [gSeqExt_inner_of_notMem (I := I) Φ R bf hsrc k t x hxsupp v v]
    exact mul_le_of_le_one_left (metric_inner_self_nonneg R x v) (min_le_right _ _)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem hlow_gSeqExt
    (R : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ)
    (cLow β ψ : Real) (hcLow : 0 < cLow)
    (hbound : letI : TopologicalSpace P.M := P.topology;
        letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      forall (k : Nat) (t : Real), t ∈ Set.Icc β ψ ->
        forall (y : Foundations.SourceDomain (I := I) Φ k)
          (v : letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k;
            letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k;
            TangentSpace I y),
          cLow * R.inner (y : P.M) v v <=
            letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
            letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
            (sourceMetric (I := I) Φ k t).inner y v v) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    forall rho : Nat -> Nat, forall t, t ∈ Set.Icc β ψ ->
      exists c : Real, 0 < c /\ forall (k : Nat) (x : P.M) (v : TangentSpace I x),
        c * R.inner x v v <= (gSeqExt (I := I) Φ R bf hsrc (rho k) t).inner x v v := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  intro rho t ht
  refine ⟨min cLow 1, lt_min hcLow one_pos, fun k x v => ?_⟩
  exact gSeqExt_lower (I := I) Φ R bf hsrc cLow β ψ hcLow hbound (rho k) t ht x v

end Low

section Bdd

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem hbdd_gSeqExt
    (R : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ)
    (β ψ : Real)
    (hcovTail : letI : TopologicalSpace P.M := P.topology;
        letI : ChartedSpace H P.M := P.charted; letI : T2Space P.M := P.t2;
        letI : IsManifold I ∞ P.M := P.smooth; letI : SigmaCompactSpace P.M := P.sigmaCompact;
      forall q : Nat, exists C : Real, forall (k : Nat) (t : Real), t ∈ Set.Icc β ψ ->
        forall z : P.M, z ∈ bf.grow k ->
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q (gSeqExt (I := I) Φ R bf hsrc k t) R z <= C) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    forall rho : Nat -> Nat, StrictMono rho -> forall t, t ∈ Set.Icc β ψ ->
      forall q : Nat, forall K' : Set P.M, IsCompact K' -> exists C : Real,
        forall (k : Nat) (z : P.M), z ∈ K' ->
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q (gSeqExt (I := I) Φ R bf hsrc (rho k) t) R z <= C := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  intro rho hrho t ht q K' hK'
  obtain ⟨Ctail, hCtail⟩ := hcovTail q
  obtain ⟨k0, hk0⟩ := bf.grow_cover K' hK'
  have hhead : forall k : Nat, exists Ck : Real, forall z : P.M, z ∈ K' ->
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q (gSeqExt (I := I) Φ R bf hsrc (rho k) t) R z <= Ck := by
    intro k
    exact DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivNorm_bddOn (I := I) hK' q
      (gSeqExt (I := I) Φ R bf hsrc (rho k) t) R
  choose Chead hChead using hhead
  have hne : (Finset.range (k0 + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos k0)⟩
  refine ⟨max Ctail ((Finset.range (k0 + 1)).sup' hne Chead), fun k z hz => ?_⟩
  by_cases hk : k0 <= k
  · have hk' : k0 <= rho k := le_trans hk (hrho.id_le k)
    exact le_trans (hCtail (rho k) t ht z (hk0 (rho k) hk' hz)) (le_max_left _ _)
  · have hklt : k < k0 := Nat.lt_of_not_le hk
    refine le_trans (hChead k z hz) (le_trans ?_ (le_max_right _ _))
    exact Finset.le_sup' Chead (Finset.mem_range.2 (by omega))

end Bdd

section Lip

open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem hgLip_gSeqExt
    (R : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ)
    (β ψ : Real)
    (hlipTail : letI : TopologicalSpace P.M := P.topology;
        letI : ChartedSpace H P.M := P.charted; letI : T2Space P.M := P.t2;
        letI : IsManifold I ∞ P.M := P.smooth; letI : SigmaCompactSpace P.M := P.sigmaCompact;
      forall p : Nat, exists Lt : Real, 0 <= Lt /\
        forall (k : Nat) (s t : Real), s ∈ Set.Icc β ψ -> t ∈ Set.Icc β ψ ->
          forall a : Nat, a <= p -> forall z : P.M, z ∈ bf.grow k ->
            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a (gSeqExt (I := I) Φ R bf hsrc k s)
              (gSeqExt (I := I) Φ R bf hsrc k t) R z <= Lt * |s - t|)
    (hlipSource : letI : TopologicalSpace P.M := P.topology;
        letI : ChartedSpace H P.M := P.charted; letI : T2Space P.M := P.t2;
        letI : IsManifold I ∞ P.M := P.smooth; letI : SigmaCompactSpace P.M := P.sigmaCompact;
      forall k : Nat,
        letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
        letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
        letI : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
        letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
        letI : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) :=
          Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
        letI : SigmaCompactSpace ↥(Foundations.sourceOpen (I := I) Φ k) :=
          Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
        letI : T2Space ↥(Foundations.sourceOpen (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
        forall C : Set (Foundations.SourceDomain (I := I) Φ k), IsCompact C -> forall p : Nat,
          exists Ls : Real, 0 <= Ls /\
            forall (s t : Real), s ∈ Set.Icc β ψ -> t ∈ Set.Icc β ψ ->
              forall b : Nat, b <= p -> forall y : Foundations.SourceDomain (I := I) Φ k, y ∈ C ->
                DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) b (sourceMetric (I := I) Φ k s)
                  (sourceMetric (I := I) Φ k t)
                  (sourceMetricRestriction (I := I) Φ R k) y <= Ls * |s - t|) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    forall K' : Set P.M, IsCompact K' -> forall p : Nat,
      exists Lp : Real, 0 <= Lp /\
        forall k : Nat, forall s, s ∈ Set.Icc β ψ -> forall t, t ∈ Set.Icc β ψ ->
          forall a : Nat, a <= p -> forall x, x ∈ K' ->
            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a (gSeqExt (I := I) Φ R bf hsrc k s)
              (gSeqExt (I := I) Φ R bf hsrc k t) R x <= Lp * |s - t| := by
  classical
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  intro K' hK' p
  obtain ⟨Lt, hLt0, hLt⟩ := hlipTail p
  obtain ⟨k0, hk0⟩ := bf.grow_cover K' hK'
  have hhead : forall k : Nat, exists Lk : Real, 0 <= Lk /\
      forall s, s ∈ Set.Icc β ψ -> forall t, t ∈ Set.Icc β ψ ->
        forall a : Nat, a <= p -> forall x, x ∈ K' ->
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a (gSeqExt (I := I) Φ R bf hsrc k s)
            (gSeqExt (I := I) Φ R bf hsrc k t) R x <= Lk * |s - t| := by
    as_aux_lemma =>
      intro k
      let : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomTop (I := I) Φ k
      let : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomCharted (I := I) Φ k
      let : T2Space (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
      let : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
      let : SigmaCompactSpace (Foundations.SourceDomain (I := I) Φ k) := Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
      let : IsManifold I 1 (Foundations.SourceDomain (I := I) Φ k) :=
        IsManifold.of_le (I := I) (M := Foundations.SourceDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
          (by decide : (1 : WithTop ℕ∞) <= ∞)
      let : IsManifold I 2 (Foundations.SourceDomain (I := I) Φ k) :=
        IsManifold.of_le (I := I) (M := Foundations.SourceDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
          (by decide : (2 : WithTop ℕ∞) <= ∞)
      let : IsManifold I ((∞ : WithTop ℕ∞) + 1) (Foundations.SourceDomain (I := I) Φ k) := by
        change IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k); infer_instance
      let : SigmaCompactSpace ↥(Foundations.sourceOpen (I := I) Φ k) := Foundations.sourceDomSigmaOf (I := I) Φ k (hsrc k)
      let : T2Space ↥(Foundations.sourceOpen (I := I) Φ k) := Foundations.sourceDomT2 (I := I) Φ k
      let : IsManifold I ∞ ↥(Foundations.sourceOpen (I := I) Φ k) := Foundations.sourceDomSmooth (I := I) Φ k
      let : IsManifold I 1 ↥(Foundations.sourceOpen (I := I) Φ k) :=
        IsManifold.of_le (I := I) (M := ↥(Foundations.sourceOpen (I := I) Φ k)) (n := (∞ : WithTop ℕ∞))
          (by decide : (1 : WithTop ℕ∞) <= ∞)
      let : IsManifold I 2 ↥(Foundations.sourceOpen (I := I) Φ k) :=
        IsManifold.of_le (I := I) (M := ↥(Foundations.sourceOpen (I := I) Φ k)) (n := (∞ : WithTop ℕ∞))
          (by decide : (2 : WithTop ℕ∞) <= ∞)
      let : IsManifold I ((∞ : WithTop ℕ∞) + 1) ↥(Foundations.sourceOpen (I := I) Φ k) := by
        change IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k); infer_instance
      have hKTc : IsCompact (K' ∩ tsupport (bf.chi k)) :=
        hK'.inter_right (isClosed_tsupport (bf.chi k))
      have hKTsub : K' ∩ tsupport (bf.chi k) ⊆ Φ.source k := fun z hz => bf.chi_support k hz.2
      have hCc : IsCompact (Foundations.sourceCompactSet (I := I) Φ k (K' ∩ tsupport (bf.chi k))) :=
        Foundations.sourceCompactSet_isCompact (I := I) Φ k hKTc hKTsub
      obtain ⟨Ls, hLs0, hLs⟩ :=
        hlipSource k (Foundations.sourceCompactSet (I := I) Φ k (K' ∩ tsupport (bf.chi k))) hCc p
      set χ' : Foundations.SourceDomain (I := I) Φ k -> Real :=
        fun y => bf.chi k (y : P.M) with hχ'def
      have hχ' : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ' :=
        (bf.chi_smooth k).comp (contMDiff_subtype_val (I := I) (U := Foundations.sourceOpen (I := I) Φ k))
      have hχB : forall c : Nat, exists Cc : Real, 0 <= Cc /\
          forall y, y ∈ Foundations.sourceCompactSet (I := I) Φ k (K' ∩ tsupport (bf.chi k)) ->
            Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I)
              (sourceMetricRestriction (I := I) Φ R k) y (0 + c)
              (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) (sourceMetricRestriction (I := I) Φ R k) 0
                (TensorField.Coordinates.Field.Tensor0SField.fromScalarField (𝕜 := Real) (E := E) (H := H) (I := I)
                  (M := Foundations.SourceDomain (I := I) Φ k) (∞ : WithTop ℕ∞) χ' hχ') c y)) <= Cc :=
        fun c => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.sqrtNormSq0S_bddOn (I := I) hCc (0 + c)
          (sourceMetricRestriction (I := I) Φ R k)
          (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) (sourceMetricRestriction (I := I) Φ R k) 0
            (TensorField.Coordinates.Field.Tensor0SField.fromScalarField (𝕜 := Real) (E := E) (H := H) (I := I)
              (M := Foundations.SourceDomain (I := I) Φ k) (∞ : WithTop ℕ∞) χ' hχ') c)
      choose Cχ hCχ0 hCχ using hχB
      have hrange : (Finset.range (p + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos p)⟩
      set Cx : Real := (Finset.range (p + 1)).sup' hrange Cχ with hCxdef
      have hCx0 : 0 <= Cx :=
        le_trans (hCχ0 0) (Finset.le_sup' Cχ (Finset.mem_range.2 (Nat.succ_pos p)))
      have hCxge : forall c : Nat, c <= p -> Cχ c <= Cx := fun c hc =>
        Finset.le_sup' Cχ (Finset.mem_range.2 (Nat.lt_succ_of_le hc))
      refine ⟨2 ^ p * Cx * Ls,
        mul_nonneg (mul_nonneg (by positivity) hCx0) hLs0, fun s hs t ht a ha x hx => ?_⟩
      by_cases hxsupp : x ∈ tsupport (bf.chi k)
      · have hxU : x ∈ Φ.source k := bf.chi_support k hxsupp
        have hyC : (⟨x, hxU⟩ : Foundations.SourceDomain (I := I) Φ k) ∈
            Foundations.sourceCompactSet (I := I) Φ k (K' ∩ tsupport (bf.chi k)) := ⟨hx, hxsupp⟩
        obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I)
          (sourceMetricRestriction (I := I) Φ R k)
          (⟨x, hxU⟩ : Foundations.SourceDomain (I := I) Φ k)
        have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I)
            (sourceMetricRestriction (I := I) Φ R k)
            (⟨x, hxU⟩ : Foundations.SourceDomain (I := I) Φ k) basis
            (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank Real
              (TangentSpace I (⟨x, hxU⟩ : Foundations.SourceDomain (I := I) Φ k))))) := by
          have h' := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I)
            (sourceMetricRestriction (I := I) Φ R k) basis hON
          intro i j
          simpa [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric] using h' i j
        have hsmul : metricTensorField (I := I)
              ((gSeqExt (I := I) Φ R bf hsrc k s).restrictOpen (I := I)
                (Foundations.sourceOpen (I := I) Φ k))
            - metricTensorField (I := I)
              ((gSeqExt (I := I) Φ R bf hsrc k t).restrictOpen (I := I)
                (Foundations.sourceOpen (I := I) Φ k))
            = TensorField.Coordinates.tensor0SFieldSmulByFun (𝕜 := Real) (E := E) (H := H) (I := I)
                (M := Foundations.SourceDomain (I := I) Φ k) (∞ : WithTop ℕ∞) χ' hχ'
                (metricTensorField (I := I) (sourceMetric (I := I) Φ k s)
                  - metricTensorField (I := I) (sourceMetric (I := I) Φ k t)) := by
          refine DFunLike.ext _ _ (fun y => ?_)
          refine ContinuousMultilinearMap.ext (fun v => ?_)
          change (metricTensorField (I := I)
                ((gSeqExt (I := I) Φ R bf hsrc k s).restrictOpen (I := I)
                  (Foundations.sourceOpen (I := I) Φ k)) y
              - metricTensorField (I := I)
                ((gSeqExt (I := I) Φ R bf hsrc k t).restrictOpen (I := I)
                  (Foundations.sourceOpen (I := I) Φ k)) y) v
            = (χ' y • (metricTensorField (I := I) (sourceMetric (I := I) Φ k s) y
                - metricTensorField (I := I) (sourceMetric (I := I) Φ k t) y)) v
          rw [sub_apply, smul_apply,
            sub_apply]
          rw [metricTensorField_apply, metricTensorField_apply,
            metricTensorField_apply, metricTensorField_apply]
          rw [SmoothRiemannianMetric.restrictOpen_inner,
            SmoothRiemannianMetric.restrictOpen_inner]
          rw [gSeqExt_inner_of_mem (I := I) Φ R bf hsrc k s (y : P.M) y.2 (v 0) (v 1),
            gSeqExt_inner_of_mem (I := I) Φ R bf hsrc k t (y : P.M) y.2 (v 0) (v 1)]
          simp only [hχ'def, smul_eq_mul]
          ring
        have hres : DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a
              ((gSeqExt (I := I) Φ R bf hsrc k s).restrictOpen (I := I)
                (Foundations.sourceOpen (I := I) Φ k))
              ((gSeqExt (I := I) Φ R bf hsrc k t).restrictOpen (I := I)
                (Foundations.sourceOpen (I := I) Φ k))
              (sourceMetricRestriction (I := I) Φ R k)
              (⟨x, hxU⟩ : Foundations.SourceDomain (I := I) Φ k)
            = DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a (gSeqExt (I := I) Φ R bf hsrc k s)
              (gSeqExt (I := I) Φ R bf hsrc k t) R x :=
          DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction.metricDerivNorm_restrictOpen (I := I) _ _ _ (Foundations.sourceOpen (I := I) Φ k) a ⟨x, hxU⟩
        rw [← hres,
          DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.metricDerivNorm_eq_iterCov (I := I)
            ((gSeqExt (I := I) Φ R bf hsrc k s).restrictOpen (I := I)
              (Foundations.sourceOpen (I := I) Φ k))
            ((gSeqExt (I := I) Φ R bf hsrc k t).restrictOpen (I := I)
              (Foundations.sourceOpen (I := I) Φ k))
            (sourceMetricRestriction (I := I) Φ R k) a basis hinv,
          hsmul]
        refine le_trans (DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.iterCov_smulF_le (I := I)
          (sourceMetricRestriction (I := I) Φ R k)
          (⟨x, hxU⟩ : Foundations.SourceDomain (I := I) Φ k) basis hinv a χ' hχ'
          (metricTensorField (I := I) (sourceMetric (I := I) Φ k s)
            - metricTensorField (I := I) (sourceMetric (I := I) Φ k t))) ?_
        have hterm : forall c : Nat, c ∈ Finset.range (a + 1) ->
            (a.choose c : Real) *
              Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I)
                (sourceMetricRestriction (I := I) Φ R k) (⟨x, hxU⟩ :
                  Foundations.SourceDomain (I := I) Φ k) (0 + c)
                (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) (sourceMetricRestriction (I := I) Φ R k) 0
                  (TensorField.Coordinates.Field.Tensor0SField.fromScalarField (𝕜 := Real) (E := E) (H := H) (I := I)
                    (M := Foundations.SourceDomain (I := I) Φ k) (∞ : WithTop ℕ∞) χ' hχ') c ⟨x, hxU⟩)) *
              Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I)
                (sourceMetricRestriction (I := I) Φ R k) (⟨x, hxU⟩ :
                  Foundations.SourceDomain (I := I) Φ k) (2 + (a - c))
                (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) (sourceMetricRestriction (I := I) Φ R k) 2
                  (metricTensorField (I := I) (sourceMetric (I := I) Φ k s)
                    - metricTensorField (I := I) (sourceMetric (I := I) Φ k t))
                  (a - c) ⟨x, hxU⟩))
            <= (a.choose c : Real) * Cx * (Ls * |s - t|) := by
          intro c hc
          have hcp : c <= p := le_trans (Nat.le_of_lt_succ (Finset.mem_range.1 hc)) ha
          have hχle : Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I)
              (sourceMetricRestriction (I := I) Φ R k) (⟨x, hxU⟩ :
                Foundations.SourceDomain (I := I) Φ k) (0 + c)
              (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) (sourceMetricRestriction (I := I) Φ R k) 0
                (TensorField.Coordinates.Field.Tensor0SField.fromScalarField (𝕜 := Real) (E := E) (H := H) (I := I)
                  (M := Foundations.SourceDomain (I := I) Φ k) (∞ : WithTop ℕ∞) χ' hχ') c ⟨x, hxU⟩))
              <= Cx := le_trans (hCχ c ⟨x, hxU⟩ hyC) (hCxge c hcp)
          have hsle : Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I)
              (sourceMetricRestriction (I := I) Φ R k) (⟨x, hxU⟩ :
                Foundations.SourceDomain (I := I) Φ k) (2 + (a - c))
              (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) (sourceMetricRestriction (I := I) Φ R k) 2
                (metricTensorField (I := I) (sourceMetric (I := I) Φ k s)
                  - metricTensorField (I := I) (sourceMetric (I := I) Φ k t))
                (a - c) ⟨x, hxU⟩)) <= Ls * |s - t| := by
            rw [← DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.metricDerivNorm_eq_iterCov (I := I) (sourceMetric (I := I) Φ k s)
              (sourceMetric (I := I) Φ k t)
              (sourceMetricRestriction (I := I) Φ R k) (a - c) basis hinv]
            exact hLs s t hs ht (a - c) (le_trans (Nat.sub_le a c) ha) ⟨x, hxU⟩ hyC
          calc (a.choose c : Real) *
                Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I)
                  (sourceMetricRestriction (I := I) Φ R k) (⟨x, hxU⟩ :
                    Foundations.SourceDomain (I := I) Φ k) (0 + c)
                  (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) (sourceMetricRestriction (I := I) Φ R k) 0
                    (TensorField.Coordinates.Field.Tensor0SField.fromScalarField (𝕜 := Real) (E := E) (H := H) (I := I)
                      (M := Foundations.SourceDomain (I := I) Φ k) (∞ : WithTop ℕ∞) χ' hχ') c ⟨x, hxU⟩)) *
                Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I)
                  (sourceMetricRestriction (I := I) Φ R k) (⟨x, hxU⟩ :
                    Foundations.SourceDomain (I := I) Φ k) (2 + (a - c))
                  (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) (sourceMetricRestriction (I := I) Φ R k) 2
                    (metricTensorField (I := I) (sourceMetric (I := I) Φ k s)
                      - metricTensorField (I := I) (sourceMetric (I := I) Φ k t))
                    (a - c) ⟨x, hxU⟩))
              <= (a.choose c : Real) * Cx *
                Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I)
                  (sourceMetricRestriction (I := I) Φ R k) (⟨x, hxU⟩ :
                    Foundations.SourceDomain (I := I) Φ k) (2 + (a - c))
                  (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) (sourceMetricRestriction (I := I) Φ R k) 2
                    (metricTensorField (I := I) (sourceMetric (I := I) Φ k s)
                      - metricTensorField (I := I) (sourceMetric (I := I) Φ k t))
                    (a - c) ⟨x, hxU⟩)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hχle (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
            _ <= (a.choose c : Real) * Cx * (Ls * |s - t|) :=
                mul_le_mul_of_nonneg_left hsle (mul_nonneg (Nat.cast_nonneg _) hCx0)
        refine le_trans (Finset.sum_le_sum hterm) ?_
        have hsum : (∑ c ∈ Finset.range (a + 1), (a.choose c : Real) * Cx * (Ls * |s - t|))
            = (2 : Real) ^ a * Cx * (Ls * |s - t|) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
          push_cast
          ring
        rw [hsum]
        have h2 : (2 : Real) ^ a <= (2 : Real) ^ p := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 <= 2) ha
        have hnn : 0 <= Cx * (Ls * |s - t|) :=
          mul_nonneg hCx0 (mul_nonneg hLs0 (abs_nonneg _))
        calc (2 : Real) ^ a * Cx * (Ls * |s - t|)
            = (2 : Real) ^ a * (Cx * (Ls * |s - t|)) := by ring
          _ <= (2 : Real) ^ p * (Cx * (Ls * |s - t|)) := mul_le_mul_of_nonneg_right h2 hnn
          _ = 2 ^ p * Cx * Ls * |s - t| := by ring
      · set U₀ : TopologicalSpace.Opens P.M :=
          ⟨(tsupport (bf.chi k))ᶜ, (isClosed_tsupport (bf.chi k)).isOpen_compl⟩ with hU₀def
        let : ChartedSpace H ↥U₀ :=
          TopologicalSpace.Opens.instChartedSpace (H := H) (M := P.M) (s := U₀)
        let : IsManifold I ∞ ↥U₀ := { U₀.instHasGroupoid (contDiffGroupoid ∞ I) with }
        let : SigmaCompactSpace ↥U₀ := isSigmaCompact_iff_sigmaCompactSpace.mp
          (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I U₀.isOpen)
        let : IsManifold I 1 ↥U₀ :=
          IsManifold.of_le (I := I) (M := ↥U₀) (n := (∞ : WithTop ℕ∞))
            (by decide : (1 : WithTop ℕ∞) <= ∞)
        let : IsManifold I 2 ↥U₀ :=
          IsManifold.of_le (I := I) (M := ↥U₀) (n := (∞ : WithTop ℕ∞))
            (by decide : (2 : WithTop ℕ∞) <= ∞)
        let : IsManifold I ((∞ : WithTop ℕ∞) + 1) ↥U₀ := by
          change IsManifold I ∞ ↥U₀; infer_instance
        have hx0 : x ∈ U₀ := hxsupp
        have hres : DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a
              ((gSeqExt (I := I) Φ R bf hsrc k s).restrictOpen (I := I) U₀)
              ((gSeqExt (I := I) Φ R bf hsrc k t).restrictOpen (I := I) U₀)
              (R.restrictOpen (I := I) U₀) (⟨x, hx0⟩ : ↥U₀)
            = DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a (gSeqExt (I := I) Φ R bf hsrc k s)
              (gSeqExt (I := I) Φ R bf hsrc k t) R x :=
          DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction.metricDerivNorm_restrictOpen (I := I) _ _ _ U₀ a ⟨x, hx0⟩
        have hmTF : metricTensorField (I := I)
              ((gSeqExt (I := I) Φ R bf hsrc k s).restrictOpen (I := I) U₀)
            = metricTensorField (I := I)
              ((gSeqExt (I := I) Φ R bf hsrc k t).restrictOpen (I := I) U₀) := by
          refine DFunLike.ext _ _ (fun y => ?_)
          refine ContinuousMultilinearMap.ext (fun v => ?_)
          calc
            metricTensorField (I := I)
                ((gSeqExt (I := I) Φ R bf hsrc k s).restrictOpen (I := I) U₀) y v =
              ((gSeqExt (I := I) Φ R bf hsrc k s).restrictOpen (I := I) U₀).inner
                y (v 0) (v 1) := metricTensorField_apply _ _ _
            _ = (gSeqExt (I := I) Φ R bf hsrc k s).inner
                (y : P.M) (v 0) (v 1) := by
              rw [SmoothRiemannianMetric.restrictOpen_inner]
            _ = R.inner (y : P.M) (v 0) (v 1) :=
              gSeqExt_inner_of_notMem (I := I) Φ R bf hsrc k s
                (y : P.M) y.2 (v 0) (v 1)
            _ = (gSeqExt (I := I) Φ R bf hsrc k t).inner
                (y : P.M) (v 0) (v 1) :=
              (gSeqExt_inner_of_notMem (I := I) Φ R bf hsrc k t
                (y : P.M) y.2 (v 0) (v 1)).symm
            _ = ((gSeqExt (I := I) Φ R bf hsrc k t).restrictOpen (I := I) U₀).inner
                y (v 0) (v 1) := by
              rw [SmoothRiemannianMetric.restrictOpen_inner]
            _ = metricTensorField (I := I)
                ((gSeqExt (I := I) Φ R bf hsrc k t).restrictOpen (I := I) U₀) y v :=
              (metricTensorField_apply _ _ _).symm
        have hswap : DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a
              ((gSeqExt (I := I) Φ R bf hsrc k s).restrictOpen (I := I) U₀)
              ((gSeqExt (I := I) Φ R bf hsrc k t).restrictOpen (I := I) U₀)
              (R.restrictOpen (I := I) U₀) (⟨x, hx0⟩ : ↥U₀)
            = DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a
              ((gSeqExt (I := I) Φ R bf hsrc k t).restrictOpen (I := I) U₀)
              ((gSeqExt (I := I) Φ R bf hsrc k t).restrictOpen (I := I) U₀)
              (R.restrictOpen (I := I) U₀) (⟨x, hx0⟩ : ↥U₀) := by
          unfold DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm DifferentialGeometry.Geometry.Metric.Convergence.metricDiffCovDerivAt
          rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv_eq_covDerivOfField (I := I)
              ((gSeqExt (I := I) Φ R bf hsrc k s).restrictOpen (I := I) U₀)
              (R.restrictOpen (I := I) U₀) a,
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv_eq_covDerivOfField (I := I)
              ((gSeqExt (I := I) Φ R bf hsrc k t).restrictOpen (I := I) U₀)
              (R.restrictOpen (I := I) U₀) a,
            hmTF]
        rw [← hres, hswap, DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.metricDerivNorm_self]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hCx0) hLs0) (abs_nonneg _)
  choose Lk hLk0 hLk using hhead
  have hne : (Finset.range (k0 + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos k0)⟩
  refine ⟨max Lt ((Finset.range (k0 + 1)).sup' hne Lk),
    le_trans hLt0 (le_max_left _ _), fun k s hs t ht a ha x hx => ?_⟩
  by_cases hk : k0 <= k
  · exact le_trans (hLt k s t hs ht a ha x (hk0 k hk hx))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · refine le_trans (hLk k s hs t ht a ha x hx)
      (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    exact le_trans (Finset.le_sup' Lk (Finset.mem_range.2 (by omega)))
      (le_max_right _ _)

end Lip

end ConvergenceField


end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields

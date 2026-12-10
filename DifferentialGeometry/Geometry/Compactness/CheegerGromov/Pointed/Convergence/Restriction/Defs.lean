module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Defs
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Restriction
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Opens
public import DifferentialGeometry.Topology.Manifold.OpenTarget

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Restriction

section OpenTarget

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

def liftPartialDiffeomorphTarget {U : TopologicalSpace.Opens N} [Nonempty U]
    (Φ : PartialDiffeomorph I J M U (∞ : WithTop ℕ∞)) :
    PartialDiffeomorph I J M N (∞ : WithTop ℕ∞) := by
  let inclusion := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.liftTargetOpen
    (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := J) U) rfl
  let Ψ := Φ.trans inclusion
  have hs : Ψ.source = Φ.source := by
    change Φ.source ∩ Φ ⁻¹' Set.univ = Φ.source
    simp
  exact {
    toPartialEquiv := Ψ.toPartialEquiv.copy Ψ rfl Ψ.symm rfl Φ.source hs Ψ.target rfl
    open_source := Φ.open_source
    open_target := Ψ.open_target
    contMDiffOn_toFun := by
      change ContMDiffOn I J ∞ (Ψ : M → N) Φ.source
      rw [← hs]
      exact Ψ.contMDiffOn_toFun
    contMDiffOn_invFun := Ψ.contMDiffOn_invFun }

end OpenTarget

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : PointedRiemannianSeq I} {L : PointedRiemannianManifold I} {subseq : ℕ → ℕ}

local instance : TopologicalSpace L.M := L.topology
local instance : ChartedSpace H L.M := L.charted
local instance (i : ℕ) : TopologicalSpace (S.obj i).M := (S.obj i).topology
local instance (i : ℕ) : ChartedSpace H (S.obj i).M := (S.obj i).charted

variable (U : ∀ i, TopologicalSpace.Opens (S.obj i).M)
  (hp : ∀ i, (S.obj i).basepoint ∈ U i)

def _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps.liftTargetOpen
    (Φ : PointedRiemannianConvergenceMaps (S.restrictOpen U hp) L subseq) :
    PointedRiemannianConvergenceMaps S L subseq where
  partialDiffeomorph k := by
    let : Nonempty (U (subseq k)) := ⟨⟨(S.obj (subseq k)).basepoint, hp (subseq k)⟩⟩
    exact liftPartialDiffeomorphTarget (Φ.partialDiffeomorph k)
  source_exhausts := Φ.source_exhausts
  base_mem := Φ.base_mem
  basepoint_map k := congrArg Subtype.val (Φ.basepoint_map k)

def _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceData.liftTargetOpen
    {Φ : PointedRiemannianConvergenceMaps (S.restrictOpen U hp) L subseq}
    {k : ℕ} (D : MetricSourceData Φ k) : MetricSourceData (Φ.liftTargetOpen U hp) k where
  topology := D.topology
  charted := D.charted
  t2 := D.t2
  smooth := D.smooth
  sigmaCompact := D.sigmaCompact
  limitMetric := D.limitMetric
  pullbackMetric := D.pullbackMetric
  referenceMetric := D.referenceMetric
  compact_preimage := D.compact_preimage
  limit_inner := D.limit_inner
  pullback_inner := by
    let : TopologicalSpace (MetricSourceDomain Φ k) := D.topology
    let : ChartedSpace H (MetricSourceDomain Φ k) := D.charted
    let : IsManifold I ∞ (S.obj (subseq k)).M := (S.obj (subseq k)).smooth
    intro x v w
    let f : MetricSourceDomain Φ k → U (subseq k) := fun y => Φ.map k (y : L.M)
    have hd := mfderiv_subtypeVal_comp (I := I) (J := I) f x
    have hv := congrArg (fun A => A v) hd
    have hw := congrArg (fun A => A w) hd
    refine (D.pullback_inner x v w).trans ?_
    change (S.obj (subseq k)).metric.inner (f x : (S.obj (subseq k)).M)
        (mfderiv I I f x v) (mfderiv I I f x w) =
      (S.obj (subseq k)).metric.inner (f x : (S.obj (subseq k)).M)
        (mfderiv I I (fun y => (f y : (S.obj (subseq k)).M)) x v)
        (mfderiv I I (fun y => (f y : (S.obj (subseq k)).M)) x w)
    exact congrArg₂ (fun (a b : TangentSpace I (f x : (S.obj (subseq k)).M)) =>
      (S.obj (subseq k)).metric.inner (f x : (S.obj (subseq k)).M) a b)
      hv.symm hw.symm

def _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData.liftTargetOpen
    {Φ : PointedRiemannianConvergenceMaps (S.restrictOpen U hp) L subseq}
    (C : MetricConvergenceData Φ) : MetricConvergenceData (Φ.liftTargetOpen U hp) where
  domain k := (C.domain k).liftTargetOpen U hp
  converges := C.converges

def _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConverges.liftTargetOpen
    {Φ : PointedRiemannianConvergenceMaps (S.restrictOpen U hp) L subseq}
    (C : PointedRiemannianConverges (S.restrictOpen U hp) L subseq Φ) :
    PointedRiemannianConverges S L subseq (Φ.liftTargetOpen U hp) where
  metrics := C.metrics.liftTargetOpen U hp

end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Restriction

end

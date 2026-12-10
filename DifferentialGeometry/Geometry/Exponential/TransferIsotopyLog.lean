module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import DifferentialGeometry.Geometry.Exponential.TransferIsotopyInverse

@[expose] public section

open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

set_option autoImplicit false

noncomputable section
open scoped Manifold ContDiff Topology ENNReal
open Set Function Bundle Filter Metric

namespace DifferentialGeometry.Geometry.Exponential

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g)

def minimizingLog (z : M × M) : TangentBundle I M :=
  ⟨z.1, if h : Manifold.riemannianEDist I z.1 z.2 ≠ ⊤ then
    Classical.choose (minExp_of_ne_top g hEnorm z.1 z.2 h)
    else 0⟩

theorem minimizingLog_proj (z : M × M) : (minimizingLog g hEnorm z).proj = z.1 := rfl

theorem minimizingLog_exp {z : M × M}
    (h : Manifold.riemannianEDist I z.1 z.2 ≠ ⊤) :
    expMapIntrinsic g hEnorm z.1 (minimizingLog g hEnorm z).snd = z.2 := by
  simp only [minimizingLog, dite_eq_left h]
  exact (Classical.choose_spec (minExp_of_ne_top g hEnorm z.1 z.2 h)).1

theorem minimizingLog_norm {z : M × M}
    (h : Manifold.riemannianEDist I z.1 z.2 ≠ ⊤) :
    Real.sqrt (g.inner z.1 (minimizingLog g hEnorm z).snd
      (minimizingLog g hEnorm z).snd) =
      (Manifold.riemannianEDist I z.1 z.2).toReal := by
  simp only [minimizingLog, dite_eq_left h]
  exact (Classical.choose_spec (minExp_of_ne_top g hEnorm z.1 z.2 h)).2

theorem minimizingLog_self (p : M) :
    minimizingLog g hEnorm (p, p) = (⟨p, (0 : TangentSpace I p)⟩ : TangentBundle I M) := by
  have hlen := minimizingLog_norm (g := g) (hEnorm := hEnorm) (z := (p, p))
    (by simp [Manifold.riemannianEDist_self])
  have hv : (minimizingLog g hEnorm (p, p)).snd = 0 := by
    by_contra hn
    have hp := Real.sqrt_pos.mpr (g.pos p _ hn)
    rw [hlen, Manifold.riemannianEDist_self, ENNReal.toReal_zero] at hp
    exact lt_irrefl 0 hp
  exact TotalSpace.ext rfl (heq_of_eq hv)

variable [LocallyCompactSpace M]

theorem exists_contMDiffOn_minimizing_log_diagonal :
    ∃ N : Set (M × M), IsOpen N ∧ (∀ p : M, (p, p) ∈ N) ∧
      ContMDiffOn (I.prod I) I.tangent ∞ (minimizingLog g hEnorm) N ∧
      ∀ z ∈ N, ∀ w : TangentSpace I z.1,
        expMapIntrinsic g hEnorm z.1 w = z.2 →
        Real.sqrt (g.inner z.1 w w) = (Manifold.riemannianEDist I z.1 z.2).toReal →
        minimizingLog g hEnorm z = (⟨z.1, w⟩ : TangentBundle I M) := by
  classical
  let B : ∀ p : M, DiagonalExponential.DiagonalInverseBranch g hEnorm p :=
    fun p => DiagonalExponential.standardDiagonalInverseBranch g hEnorm p
  have htube : ∀ p : M, ∃ W ∈ 𝓝 p, ∃ r : ℝ, 0 < r ∧
      ∀ u : TangentBundle I M, u.proj ∈ W →
        tanLen g u < r → u ∈ (B p).hom.source :=
    fun p => exists_short_vectors_subset g
      (B p).hom.open_source (B p).zero_mem
  choose W hW r hr htube using htube
  let V : M → Set (M × M) := fun p =>
    {z | z.1 ∈ interior (W p) ∧ Manifold.riemannianEDist I z.1 z.2 < ENNReal.ofReal (r p)}
  have hdist : Continuous (fun z : M × M => Manifold.riemannianEDist I z.1 z.2) := by
    let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
    exact continuous_fst.edist continuous_snd
  have hV : ∀ p, IsOpen (V p) := fun p =>
    (isOpen_interior.preimage continuous_fst).inter (isOpen_lt hdist continuous_const)
  have hdiag : ∀ p, (p, p) ∈ V p := fun p =>
    ⟨mem_interior_iff_mem_nhds.mpr (hW p), by
      simpa only [Manifold.riemannianEDist_self, ENNReal.ofReal_pos] using hr p⟩
  have hagree : ∀ p, ∀ z ∈ V p,
      minimizingLog g hEnorm z = (B p).inv z ∧ z ∈ (B p).dom := by
    intro p z hz
    have hfin : Manifold.riemannianEDist I z.1 z.2 ≠ ⊤ :=
      ne_of_lt (hz.2.trans ENNReal.ofReal_lt_top)
    have hexp := minimizingLog_exp (g := g) (hEnorm := hEnorm) (z := z) hfin
    have hlen := minimizingLog_norm (g := g) (hEnorm := hEnorm) (z := z) hfin
    have hs : minimizingLog g hEnorm z ∈ (B p).hom.source :=
      htube p _ (interior_subset hz.1) (by
        change Real.sqrt (g.inner z.1 (minimizingLog g hEnorm z).snd
          (minimizingLog g hEnorm z).snd) < r p
        rw [hlen]
        exact (ENNReal.lt_ofReal_iff_toReal_lt hfin).mp hz.2)
    have heq := (B p).inv_eq_of_exp hs hexp
    have hmap := (B p).hom.map_source hs
    have hhom : (B p).hom (minimizingLog g hEnorm z) =
        Variation.Smoothness.diagExp g hEnorm (minimizingLog g hEnorm z) := (B p).hom_eq hs
    rw [hhom] at hmap
    have hd : Variation.Smoothness.diagExp g hEnorm (minimizingLog g hEnorm z) = z := by
      exact Prod.ext rfl hexp
    rw [hd] at hmap
    exact ⟨heq.symm, hmap⟩
  refine ⟨⋃ p, V p, isOpen_iUnion hV, fun p => mem_iUnion.mpr ⟨p, hdiag p⟩, ?_, ?_⟩
  · apply contMDiffOn_of_locally_contMDiffOn
    intro z hz
    obtain ⟨p, hp⟩ := mem_iUnion.mp hz
    refine ⟨V p, hV p, hp, ?_⟩
    exact ((B p).inv_contMDiffOn.mono (fun y hy => by exact (hagree p y hy.2).2)).congr
      (fun y hy => (hagree p y hy.2).1)
  · intro z hz w hexp hlen
    obtain ⟨p, hp⟩ := mem_iUnion.mp hz
    have hfin : Manifold.riemannianEDist I z.1 z.2 ≠ ⊤ :=
      ne_of_lt (hp.2.trans ENNReal.ofReal_lt_top)
    have hs : (⟨z.1, w⟩ : TangentBundle I M) ∈ (B p).hom.source :=
      htube p _ (interior_subset hp.1) (by
        change Real.sqrt (g.inner z.1 w w) < r p
        rw [hlen]
        exact (ENNReal.lt_ofReal_iff_toReal_lt hfin).mp hp.2)
    exact (hagree p z hp).1.trans ((B p).inv_eq_of_exp hs hexp)

end DifferentialGeometry.Geometry.Exponential

namespace DifferentialGeometry.Geometry.Exponential

open DifferentialGeometry DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
  DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)

def transferLog (z : M × M) : TangentBundle I M :=
  minimizingLog g hEnorm z

theorem transferLog_eq_minimizingLog (z : M × M) :
    transferLog g hEnorm z = minimizingLog g hEnorm z := rfl

theorem transferLog_proj (z : M × M) : (transferLog g hEnorm z).proj = z.1 := by
  simpa only [transferLog] using minimizingLog_proj g hEnorm z

theorem transferLog_spec {z : M × M} (h : Manifold.riemannianEDist I z.1 z.2 ≠ ⊤) :
    expMapIntrinsic g hEnorm z.1 (transferLog g hEnorm z).snd = z.2 ∧
      tanLen g (transferLog g hEnorm z) =
        (Manifold.riemannianEDist I z.1 z.2).toReal := by
  rw [transferLog]
  refine ⟨minimizingLog_exp g hEnorm h, ?_⟩
  change Real.sqrt (g.inner z.1 (minimizingLog g hEnorm z).snd
    (minimizingLog g hEnorm z).snd) =
    (Manifold.riemannianEDist I z.1 z.2).toReal
  exact minimizingLog_norm g hEnorm h

theorem transferLog_zero (p : M) :
    transferLog g hEnorm (p, p) = (⟨p, (0 : TangentSpace I p)⟩ : TangentBundle I M) := by
  simpa only [transferLog] using minimizingLog_self g hEnorm p

variable [LocallyCompactSpace M]

theorem exists_transferLog_domain :
    ∃ N : Set (M × M), IsOpen N ∧ (∀ p : M, (p, p) ∈ N) ∧
      ContMDiffOn (I.prod I) I.tangent ∞ (transferLog g hEnorm) N ∧
      ∀ z ∈ N, ∀ w : TangentSpace I z.1,
        expMapIntrinsic g hEnorm z.1 w = z.2 →
        Real.sqrt (g.inner z.1 w w) = (Manifold.riemannianEDist I z.1 z.2).toReal →
        transferLog g hEnorm z = (⟨z.1, w⟩ : TangentBundle I M) := by
  obtain ⟨N, hN, hdiag, hsm, huniq⟩ :=
    exists_contMDiffOn_minimizing_log_diagonal (I := I) (M := M) g hEnorm
  exact ⟨N, hN, hdiag, hsm, fun z hz w hexp hlen => huniq z hz w hexp hlen⟩

end DifferentialGeometry.Geometry.Exponential

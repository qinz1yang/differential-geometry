module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Geometry.Manifold.BumpFunction
public import DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.L2
public import DifferentialGeometry.Analysis.Integration.Measure.SmoothDenseLp

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter BoundedContinuousFunction
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace BoundedContinuousFunction

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

protected def SmoothScalar.toContinuousMap {g : SmoothRiemannianMetric I M}
    (f : SmoothScalar g) : C(M, ℝ) :=
  ⟨f.toFun, f.smooth.continuous⟩

omit [Module.Finite ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
@[simp] lemma SmoothScalar.toContinuousMap_apply {g : SmoothRiemannianMetric I M}
    (f : SmoothScalar g) (x : M) :
    f.toContinuousMap x = f.toFun x := rfl

omit [Module.Finite ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
@[simp] lemma SmoothScalar.toContinuousMap_zero {g : SmoothRiemannianMetric I M} :
    (0 : SmoothScalar g).toContinuousMap = (0 : C(M, ℝ)) := by
  ext x
  rfl

omit [Module.Finite ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
@[simp] lemma SmoothScalar.toContinuousMap_add {g : SmoothRiemannianMetric I M}
    (f h : SmoothScalar g) :
    (f + h).toContinuousMap = f.toContinuousMap + h.toContinuousMap := by
  ext x
  rfl

omit [Module.Finite ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
@[simp] lemma SmoothScalar.toContinuousMap_smul {g : SmoothRiemannianMetric I M}
    (c : ℝ) (f : SmoothScalar g) :
    (c • f).toContinuousMap = c • f.toContinuousMap := by
  ext x
  rfl

def SmoothScalar.one (g : SmoothRiemannianMetric I M) : SmoothScalar g where
  toFun := fun _ => (1 : ℝ)
  smooth := contMDiff_const

omit [Module.Finite ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
@[simp] lemma SmoothScalar.one_toFun (g : SmoothRiemannianMetric I M) :
    (SmoothScalar.one g).toFun = fun _ : M => (1 : ℝ) := rfl

def SmoothScalar.mul {g : SmoothRiemannianMetric I M} (f h : SmoothScalar g) :
    SmoothScalar g where
  toFun := fun x => f.toFun x * h.toFun x
  smooth := f.smooth.mul h.smooth

omit [Module.Finite ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
@[simp] lemma SmoothScalar.mul_toFun {g : SmoothRiemannianMetric I M}
    (f h : SmoothScalar g) :
    (SmoothScalar.mul f h).toFun = fun x => f.toFun x * h.toFun x := rfl

def SmoothScalar.imageInContinuousMap (g : SmoothRiemannianMetric I M) :
    Set C(M, ℝ) :=
  { φ : C(M, ℝ) | ∃ f : SmoothScalar g, f.toContinuousMap = φ }

def smoothScalarSubalgebra (g : SmoothRiemannianMetric I M) :
    Subalgebra ℝ C(M, ℝ) where
  carrier := SmoothScalar.imageInContinuousMap g
  mul_mem' := by
    rintro φ ψ ⟨f, hf⟩ ⟨h, hh⟩
    refine ⟨SmoothScalar.mul f h, ?_⟩
    ext x
    have h1 : φ x = f.toFun x := by rw [← hf]; rfl
    have h2 : ψ x = h.toFun x := by rw [← hh]; rfl
    change f.toFun x * h.toFun x = (φ * ψ) x
    rw [ContinuousMap.mul_apply, h1, h2]
  one_mem' := ⟨SmoothScalar.one g, by ext x; rfl⟩
  add_mem' := by
    rintro φ ψ ⟨f, hf⟩ ⟨h, hh⟩
    refine ⟨f + h, ?_⟩
    ext x
    have h1 : φ x = f.toFun x := by rw [← hf]; rfl
    have h2 : ψ x = h.toFun x := by rw [← hh]; rfl
    change f.toFun x + h.toFun x = (φ + ψ) x
    rw [ContinuousMap.add_apply, h1, h2]
  zero_mem' := ⟨(0 : SmoothScalar g), by ext x; rfl⟩
  algebraMap_mem' c := by
    refine ⟨c • SmoothScalar.one g, ?_⟩
    apply ContinuousMap.ext
    intro x
    change c * (1 : ℝ) = (algebraMap ℝ C(M, ℝ) c) x
    rw [mul_one, Algebra.algebraMap_eq_smul_one]
    change c = (c • (1 : C(M, ℝ))) x
    rw [ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]

omit [Module.Finite ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
@[simp] lemma mem_smoothScalarSubalgebra_iff {g : SmoothRiemannianMetric I M}
    {φ : C(M, ℝ)} :
    φ ∈ smoothScalarSubalgebra (I := I) (M := M) g ↔
      ∃ f : SmoothScalar g, f.toContinuousMap = φ := Iff.rfl

omit [I.Boundaryless] [CompactSpace M] in
theorem smoothScalarSubalgebra_separatesPoints (g : SmoothRiemannianMetric I M) :
    (smoothScalarSubalgebra (I := I) (M := M) g).SeparatesPoints := by
  refine Subalgebra.separatesPoints_monotone ?_
    (DifferentialGeometry.Analysis.Integration.Measure.contMDiffSubalgebra_separatesPoints
      (I := I) (M := M))
  rintro φ ⟨f, rfl⟩
  exact ⟨⟨f, f.contMDiff⟩, rfl⟩

omit [I.Boundaryless] in
theorem exists_smoothScalar_sup_close (g : SmoothRiemannianMetric I M)
    (φ : C(M, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : SmoothScalar g, ‖f.toContinuousMap - φ‖ < ε := by
  obtain ⟨g', hg'_lt⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      (smoothScalarSubalgebra (I := I) (M := M) g)
      (smoothScalarSubalgebra_separatesPoints (I := I) (M := M) g) φ ε hε
  obtain ⟨f, hf⟩ := g'.2
  refine ⟨f, ?_⟩
  rw [hf]
  exact hg'_lt

private lemma smoothToLp_eq_contMDiffToLp (g : SmoothRiemannianMetric I M)
    [IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g)]
    (f : SmoothScalar g) :
    smoothToLp (I := I) (M := M) g f =
      ContinuousMap.toLp 2 (riemannianVolumeMeasure (I := I) (M := M) g) ℝ
        (⟨f.toContMDiffMap, f.toContMDiffMap.contMDiff.continuous⟩ : C(M, ℝ)) := by
  apply Lp.ext
  have h1 : (smoothToLp (I := I) (M := M) g f : M → ℝ) =ᵐ[
      riemannianVolumeMeasure (I := I) (M := M) g] f.toFun := by
    simpa only [smoothToLp_apply] using
      MemLp.coeFn_toLp (μ := riemannianVolumeMeasure (I := I) (M := M) g) f.memLp_two
  have h2 : (ContinuousMap.toLp 2 (riemannianVolumeMeasure (I := I) (M := M) g) ℝ
        (⟨f.toContMDiffMap, f.toContMDiffMap.contMDiff.continuous⟩ : C(M, ℝ)) : M → ℝ) =ᵐ[
      riemannianVolumeMeasure (I := I) (M := M) g] f.toFun := by
    simpa only [SmoothScalar.coe_toContMDiffMap, ContinuousMap.coe_mk] using
      ContinuousMap.coeFn_toLp
        (μ := riemannianVolumeMeasure (I := I) (M := M) g)
        (𝕜 := ℝ) (p := 2) (E := ℝ)
        (⟨f.toContMDiffMap, f.toContMDiffMap.contMDiff.continuous⟩ : C(M, ℝ))
  exact h1.trans h2.symm

theorem denseRange_smoothToLp (g : SmoothRiemannianMetric I M) :
    DenseRange (smoothToLp (I := I) (M := M) g) := by
  classical
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have : (riemannianVolumeMeasure (I := I) (M := M) g).WeaklyRegular :=
    (riemannianVolumeMeasure_regular (I := I) (M := M) g).weaklyRegular
  have hgen := DifferentialGeometry.Analysis.Integration.Measure.denseRange_contMDiff_toLp
    (I := I) (M := M) (riemannianVolumeMeasure (I := I) (M := M) g)
  have hrange : Set.range (smoothToLp (I := I) (M := M) g) =
      Set.range (fun f : C^∞⟮I, M; ℝ⟯ =>
        ContinuousMap.toLp 2 (riemannianVolumeMeasure (I := I) (M := M) g) ℝ
          (⟨f, f.contMDiff.continuous⟩ : C(M, ℝ))) := by
    ext v
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨f.toContMDiffMap, smoothToLp_eq_contMDiffToLp (I := I) (M := M) g f⟩
    · rintro ⟨f, rfl⟩
      exact ⟨⟨f, f.contMDiff⟩,
        (smoothToLp_eq_contMDiffToLp (I := I) (M := M) g ⟨f, f.contMDiff⟩).symm⟩
  simpa only [DenseRange, hrange] using hgen

theorem denseRange (g : SmoothRiemannianMetric I M) :
    DenseRange (H1ComplToLp (I := I) (M := M) g) := by
  refine Dense.mono ?_ (denseRange_smoothToLp (I := I) (M := M) g)
  rintro y ⟨u, hu⟩
  refine ⟨smoothToH1Compl (I := I) (M := M) g u, ?_⟩
  rw [H1ComplToLp_smoothToH1Compl]
  exact hu

end Laplacian
end Analysis
end DifferentialGeometry

end

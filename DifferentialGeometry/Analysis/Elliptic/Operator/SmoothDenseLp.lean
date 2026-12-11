module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.L2

@[expose] public section

section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Elliptic

namespace Operator


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def contMDiffSubalgebra : Subalgebra ℝ C(M, ℝ) where
  carrier := Set.range fun f : C^∞⟮I, M; ℝ⟯ => (⟨f, f.contMDiff.continuous⟩ : C(M, ℝ))
  zero_mem' := ⟨ContMDiffMap.const 0, by ext x; rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    refine ⟨⟨fun x => f x + g x, f.contMDiff.add g.contMDiff⟩, ?_⟩
    ext x
    rfl
  mul_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    refine ⟨⟨fun x => f x * g x, f.contMDiff.mul g.contMDiff⟩, ?_⟩
    ext x
    rfl
  algebraMap_mem' := by
    intro c
    refine ⟨ContMDiffMap.const c, ?_⟩
    ext x
    rfl

private lemma exists_smooth_separating [T2Space M]
    (x y : M) (hxy : x ≠ y) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ f x = 1 ∧ f y = 0 := by
  classical
  have h_compl_open : IsOpen ({y}ᶜ : Set M) := isOpen_compl_singleton
  have h_x_in_compl : x ∈ ({y}ᶜ : Set M) := by
    intro hx
    rw [Set.mem_singleton_iff] at hx
    exact hxy hx
  have h_compl_mem : ({y}ᶜ : Set M) ∈ 𝓝 x :=
    h_compl_open.mem_nhds h_x_in_compl
  have hbasis := SmoothBumpFunction.nhds_basis_support (I := I) h_compl_mem
  obtain ⟨φ, hφ_tsupp⟩ := hbasis.ex_mem
  refine ⟨(φ : M → ℝ), φ.contMDiff, ?_, ?_⟩
  · exact φ.eq_one
  · by_contra hy
    have hy_support : y ∈ tsupport (φ : M → ℝ) := subset_tsupport _ hy
    have hy_in_compl : y ∈ ({y}ᶜ : Set M) := hφ_tsupp hy_support
    exact hy_in_compl rfl

theorem contMDiffSubalgebra_separatesPoints [T2Space M] :
    (contMDiffSubalgebra (I := I) (M := M)).SeparatesPoints := by
  intro x y hxy
  obtain ⟨f, hf, hfx, hfy⟩ := exists_smooth_separating (I := I) (M := M) x y hxy
  let F : C^∞⟮I, M; ℝ⟯ := ⟨f, hf⟩
  refine ⟨f, ?_, ?_⟩
  · exact ⟨⟨F, F.contMDiff.continuous⟩, ⟨F, rfl⟩, rfl⟩
  · rw [hfx, hfy]
    exact one_ne_zero

variable [MeasurableSpace M] [BorelSpace M]

theorem denseRange_contMDiff_toLp [T2Space M] [CompactSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] [μ.WeaklyRegular] :
    DenseRange (fun f : C^∞⟮I, M; ℝ⟯ =>
      ContinuousMap.toLp 2 μ ℝ (⟨f, f.contMDiff.continuous⟩ : C(M, ℝ))) := by
  have htop : (contMDiffSubalgebra (I := I) (M := M)).topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
      (contMDiffSubalgebra (I := I) (M := M))
      (contMDiffSubalgebra_separatesPoints (I := I) (M := M))
  have hdense : Dense ((contMDiffSubalgebra (I := I) (M := M) : Set C(M, ℝ))) := by
    rw [dense_iff_closure_eq, ← Subalgebra.topologicalClosure_coe, htop]
    rfl
  have hcont : DenseRange (fun f : C^∞⟮I, M; ℝ⟯ =>
      (⟨f, f.contMDiff.continuous⟩ : C(M, ℝ))) := by
    change Dense (Set.range (fun f : C^∞⟮I, M; ℝ⟯ =>
      (⟨f, f.contMDiff.continuous⟩ : C(M, ℝ))))
    exact hdense
  have htoLp : DenseRange (ContinuousMap.toLp 2 μ ℝ : C(M, ℝ) → Lp ℝ 2 μ) :=
    ContinuousMap.toLp_denseRange (p := 2) (𝕜 := ℝ) (E := ℝ) (μ := μ) (by norm_num)
  simpa only [Function.comp_def] using
    htoLp.comp hcont (ContinuousMap.toLp 2 μ ℝ).continuous


end Operator

end DifferentialGeometry.Analysis.Elliptic

end

end

noncomputable section

open Bundle Manifold MeasureTheory Set Filter BoundedContinuousFunction
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace BoundedContinuousFunction

namespace DifferentialGeometry.Analysis.Elliptic

namespace Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

protected def _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothScalar.toContinuousMap {g : SmoothRiemannianMetric I M}
    (f : Regularity.SmoothScalar g) : C(M, ℝ) :=
  ⟨f.toFun, f.smooth.continuous⟩

omit [Module.Finite ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
@[simp] lemma _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothScalar.toContinuousMap_apply {g : SmoothRiemannianMetric I M}
    (f : Regularity.SmoothScalar g) (x : M) :
    f.toContinuousMap x = f.toFun x := rfl

omit [Module.Finite ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
@[simp] lemma _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothScalar.toContinuousMap_zero {g : SmoothRiemannianMetric I M} :
    (0 : Regularity.SmoothScalar g).toContinuousMap = (0 : C(M, ℝ)) := by
  ext x
  rfl

omit [Module.Finite ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
@[simp] lemma _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothScalar.toContinuousMap_add {g : SmoothRiemannianMetric I M}
    (f h : Regularity.SmoothScalar g) :
    (f + h).toContinuousMap = f.toContinuousMap + h.toContinuousMap := by
  ext x
  rfl

omit [Module.Finite ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
@[simp] lemma _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothScalar.toContinuousMap_smul {g : SmoothRiemannianMetric I M}
    (c : ℝ) (f : Regularity.SmoothScalar g) :
    (c • f).toContinuousMap = c • f.toContinuousMap := by
  ext x
  rfl

def _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothScalar.one (g : SmoothRiemannianMetric I M) : Regularity.SmoothScalar g where
  toFun := fun _ => (1 : ℝ)
  smooth := contMDiff_const

omit [Module.Finite ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
@[simp] lemma _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothScalar.one_toFun (g : SmoothRiemannianMetric I M) :
    (Regularity.SmoothScalar.one g).toFun = fun _ : M => (1 : ℝ) := rfl

def _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothScalar.mul {g : SmoothRiemannianMetric I M} (f h : Regularity.SmoothScalar g) :
    Regularity.SmoothScalar g where
  toFun := fun x => f.toFun x * h.toFun x
  smooth := f.smooth.mul h.smooth

omit [Module.Finite ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
@[simp] lemma _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothScalar.mul_toFun {g : SmoothRiemannianMetric I M}
    (f h : Regularity.SmoothScalar g) :
    (Regularity.SmoothScalar.mul f h).toFun = fun x => f.toFun x * h.toFun x := rfl

def _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothScalar.imageInContinuousMap (g : SmoothRiemannianMetric I M) :
    Set C(M, ℝ) :=
  { φ : C(M, ℝ) | ∃ f : Regularity.SmoothScalar g, f.toContinuousMap = φ }

def smoothScalarSubalgebra (g : SmoothRiemannianMetric I M) :
    Subalgebra ℝ C(M, ℝ) where
  carrier := Regularity.SmoothScalar.imageInContinuousMap g
  mul_mem' := by
    rintro φ ψ ⟨f, hf⟩ ⟨h, hh⟩
    refine ⟨Regularity.SmoothScalar.mul f h, ?_⟩
    ext x
    have h1 : φ x = f.toFun x := by rw [← hf]; rfl
    have h2 : ψ x = h.toFun x := by rw [← hh]; rfl
    change f.toFun x * h.toFun x = (φ * ψ) x
    rw [ContinuousMap.mul_apply, h1, h2]
  one_mem' := ⟨Regularity.SmoothScalar.one g, by ext x; rfl⟩
  add_mem' := by
    rintro φ ψ ⟨f, hf⟩ ⟨h, hh⟩
    refine ⟨f + h, ?_⟩
    ext x
    have h1 : φ x = f.toFun x := by rw [← hf]; rfl
    have h2 : ψ x = h.toFun x := by rw [← hh]; rfl
    change f.toFun x + h.toFun x = (φ + ψ) x
    rw [ContinuousMap.add_apply, h1, h2]
  zero_mem' := ⟨(0 : Regularity.SmoothScalar g), by ext x; rfl⟩
  algebraMap_mem' c := by
    refine ⟨c • Regularity.SmoothScalar.one g, ?_⟩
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
      ∃ f : Regularity.SmoothScalar g, f.toContinuousMap = φ := Iff.rfl

omit [I.Boundaryless] [CompactSpace M] in
theorem smoothScalarSubalgebra_separatesPoints (g : SmoothRiemannianMetric I M) :
    (smoothScalarSubalgebra (I := I) (M := M) g).SeparatesPoints := by
  refine Subalgebra.separatesPoints_monotone ?_
    (DifferentialGeometry.Analysis.Elliptic.Operator.contMDiffSubalgebra_separatesPoints
      (I := I) (M := M))
  rintro φ ⟨f, rfl⟩
  exact ⟨⟨f, f.contMDiff⟩, rfl⟩

omit [I.Boundaryless] in
theorem exists_smoothScalar_sup_close (g : SmoothRiemannianMetric I M)
    (φ : C(M, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Regularity.SmoothScalar g, ‖f.toContinuousMap - φ‖ < ε := by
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
    (f : Regularity.SmoothScalar g) :
    Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g f =
      ContinuousMap.toLp 2 (riemannianVolumeMeasure (I := I) (M := M) g) ℝ
        (⟨f.toContMDiffMap, f.toContMDiffMap.contMDiff.continuous⟩ : C(M, ℝ)) := by
  apply Lp.ext
  have h1 : (Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g f : M → ℝ) =ᵐ[
      riemannianVolumeMeasure (I := I) (M := M) g] f.toFun := by
    simpa only [Regularity.LaplacianDomain.smoothToLp_apply] using
      MemLp.coeFn_toLp (μ := riemannianVolumeMeasure (I := I) (M := M) g) f.memLp_two
  have h2 : (ContinuousMap.toLp 2 (riemannianVolumeMeasure (I := I) (M := M) g) ℝ
        (⟨f.toContMDiffMap, f.toContMDiffMap.contMDiff.continuous⟩ : C(M, ℝ)) : M → ℝ) =ᵐ[
      riemannianVolumeMeasure (I := I) (M := M) g] f.toFun := by
    simpa only [Regularity.SmoothScalar.coe_toContMDiffMap, ContinuousMap.coe_mk] using
      ContinuousMap.coeFn_toLp
        (μ := riemannianVolumeMeasure (I := I) (M := M) g)
        (𝕜 := ℝ) (p := 2) (E := ℝ)
        (⟨f.toContMDiffMap, f.toContMDiffMap.contMDiff.continuous⟩ : C(M, ℝ))
  exact h1.trans h2.symm

theorem denseRange_smoothToLp (g : SmoothRiemannianMetric I M) :
    DenseRange (Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g) := by
  classical
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have : (riemannianVolumeMeasure (I := I) (M := M) g).WeaklyRegular :=
    (riemannianVolumeMeasure_regular (I := I) (M := M) g).weaklyRegular
  have hgen := DifferentialGeometry.Analysis.Elliptic.Operator.denseRange_contMDiff_toLp
    (I := I) (M := M) (riemannianVolumeMeasure (I := I) (M := M) g)
  have hrange : Set.range (Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g) =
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
    DenseRange (Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g) := by
  refine Dense.mono ?_ (denseRange_smoothToLp (I := I) (M := M) g)
  rintro y ⟨u, hu⟩
  refine ⟨Regularity.smoothToH1Compl (I := I) (M := M) g u, ?_⟩
  rw [Regularity.LaplacianDomain.H1ComplToLp_smoothToH1Compl]
  exact hu

end Operator

end DifferentialGeometry.Analysis.Elliptic

end

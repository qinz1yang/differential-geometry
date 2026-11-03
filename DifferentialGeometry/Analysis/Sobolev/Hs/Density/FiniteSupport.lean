module

public import DifferentialGeometry.Analysis.Sobolev.Hs.Defs

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Hs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Laplacian.Spectral

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

namespace ScalarHs

variable {g : SmoothRiemannianMetric I M} {σ : ℝ}

def ofFiniteSupport (g : SmoothRiemannianMetric I M) (σ : ℝ)
    (f : EigenIdx (I := I) (M := M) g → ℝ)
    (hf : (Function.support f).Finite) :
    ScalarHs (I := I) (M := M) g σ where
  coeff := f
  weighted_summable := by
    apply summable_of_hasFiniteSupport
    apply Set.Finite.subset hf
    intro i hi
    simp only [Function.mem_support] at hi ⊢
    intro hfi
    apply hi
    rw [hfi]
    ring

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma ofFiniteSupport_coeff (g : SmoothRiemannianMetric I M)
    (σ : ℝ) (f : EigenIdx (I := I) (M := M) g → ℝ)
    (hf : (Function.support f).Finite) :
    (ofFiniteSupport (I := I) (M := M) g σ f hf).coeff = f := rfl

open scoped Classical in
def basisVec (g : SmoothRiemannianMetric I M) (σ : ℝ)
    (i : EigenIdx (I := I) (M := M) g) :
    ScalarHs (I := I) (M := M) g σ :=
  ofFiniteSupport (I := I) (M := M) g σ
    (fun j => if j = i then (1 : ℝ) else 0)
    (by
      apply Set.Finite.subset (Set.finite_singleton i)
      intro j hj
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff,
        one_ne_zero, imp_false, not_not] at hj
      simpa using hj)

open scoped Classical in
omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma basisVec_coeff (g : SmoothRiemannianMetric I M) (σ : ℝ)
    (i j : EigenIdx (I := I) (M := M) g) :
    (basisVec (I := I) (M := M) g σ i).coeff j =
      (if j = i then (1 : ℝ) else 0) := rfl

def finiteSupportSubmodule (g : SmoothRiemannianMetric I M) (σ : ℝ) :
    Submodule ℝ (ScalarHs (I := I) (M := M) g σ) where
  carrier := {T | (Function.support T.coeff).Finite}
  add_mem' := by
    intro S T hS hT
    refine Set.Finite.subset (hS.union hT) ?_
    intro i hi
    simp only [Function.mem_support, add_coeff, ne_eq] at hi
    by_contra hcon
    simp only [Set.mem_union, Function.mem_support, ne_eq, not_or,
      not_not] at hcon
    exact hi (by rw [hcon.1, hcon.2, add_zero])
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, zero_coeff]
    refine Set.finite_empty.subset ?_
    intro i hi
    simp only [Function.mem_support, ne_eq, not_true_eq_false] at hi
  smul_mem' := by
    intro c T hT
    refine Set.Finite.subset hT ?_
    intro i hi
    simp only [Function.mem_support, smul_coeff, ne_eq] at hi
    simp only [Function.mem_support, ne_eq]
    intro hcon
    exact hi (by rw [hcon, mul_zero])

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma mem_finiteSupportSubmodule
    (T : ScalarHs (I := I) (M := M) g σ) :
    T ∈ finiteSupportSubmodule (I := I) (M := M) g σ ↔
      (Function.support T.coeff).Finite := Iff.rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma weightedL2IsometryEquiv_basisVec
    (i : EigenIdx (I := I) (M := M) g) :
    weightedL2IsometryEquiv (I := I) (M := M) (g := g) (σ := σ)
        (basisVec (I := I) (M := M) g σ i) =
      _root_.DifferentialGeometry.Analysis.WeightedL2.basisVec
        (fun j : EigenIdx (I := I) (M := M) g =>
          scalarSobolevWeight (I := I) (M := M) j σ) i := by
  ext j
  change (basisVec (I := I) (M := M) g σ i).coeff j =
    (_root_.DifferentialGeometry.Analysis.WeightedL2.basisVec
      (fun j : EigenIdx (I := I) (M := M) g =>
        scalarSobolevWeight (I := I) (M := M) j σ) i).coeff j
  rw [basisVec_coeff,
    _root_.DifferentialGeometry.Analysis.WeightedL2.basisVec_coeff]
  by_cases h : j = i <;> simp [h]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem hasSum_smul_basisVec_of_finite
    (T : ScalarHs (I := I) (M := M) g σ)
    (hT : T ∈ finiteSupportSubmodule (I := I) (M := M) g σ) :
    T = ∑ i ∈ ((mem_finiteSupportSubmodule (I := I) (M := M) T).mp hT).toFinset,
      T.coeff i • basisVec (I := I) (M := M) g σ i := by
  classical
  set hT' := (mem_finiteSupportSubmodule (I := I) (M := M) T).mp hT
  refine ScalarHs.ext ?_
  funext j
  have h_sum : (∑ i ∈ hT'.toFinset,
        T.coeff i • basisVec (I := I) (M := M) g σ i).coeff j =
      ∑ i ∈ hT'.toFinset,
        (if j = i then T.coeff i else 0) := by
    induction hT'.toFinset using Finset.induction with
    | empty => simp
    | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih,
          ScalarHs.add_coeff]
        simp only [ScalarHs.smul_coeff, basisVec_coeff,
          mul_ite, mul_one, mul_zero]
  rw [h_sum]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Ne.symm hij]
  · intro hj
    have hzero : T.coeff j = 0 := by
      by_contra hne
      exact hj (hT'.mem_toFinset.mpr (Function.mem_support.mpr hne))
    simp [hzero]

open scoped Classical in
omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma rescaleEquivL2_smul_basisVec
    (T : ScalarHs (I := I) (M := M) g σ)
    (i : EigenIdx (I := I) (M := M) g) :
    rescaleEquivL2 (I := I) (M := M) (g := g) (σ := σ)
        (T.coeff i • basisVec (I := I) (M := M) g σ i) =
      lp.single 2 i
        (Real.sqrt (scalarSobolevWeight (I := I) (M := M) i σ) *
          T.coeff i) := by
  classical
  apply lp.ext
  funext j
  rw [rescaleEquivL2_apply, lp.single_apply]
  simp only [smul_coeff, basisVec_coeff]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem hasSum_smul_basisVec
    (T : ScalarHs (I := I) (M := M) g σ) :
    HasSum (fun i : EigenIdx (I := I) (M := M) g =>
      T.coeff i • basisVec (I := I) (M := M) g σ i) T := by
  let e := weightedL2IsometryEquiv (I := I) (M := M) (g := g) (σ := σ)
  have hgen := _root_.DifferentialGeometry.Analysis.WeightedL2.hasSum_smul_basisVec
    (fun i : EigenIdx (I := I) (M := M) g =>
      scalarSobolevWeight (I := I) (M := M) i σ)
    (fun i => scalarSobolevWeight_pos (I := I) (M := M) i σ) (e T)
  have hmap : HasSum
      (fun i : EigenIdx (I := I) (M := M) g =>
        e (T.coeff i • basisVec (I := I) (M := M) g σ i)) (e T) := by
    refine hgen.congr_fun (fun i => ?_)
    rw [LinearIsometryEquiv.map_smul (e := e),
      weightedL2IsometryEquiv_basisVec]
    rfl
  exact (e.toContinuousLinearEquiv.hasSum').mp hmap

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem mem_closure_finiteSupportSubmodule
    (T : ScalarHs (I := I) (M := M) g σ) :
    T ∈ closure
      (finiteSupportSubmodule (I := I) (M := M) g σ :
        Set (ScalarHs (I := I) (M := M) g σ)) := by
  classical
  refine mem_closure_of_tendsto
    (hasSum_smul_basisVec (I := I) (M := M) T) ?_
  refine Filter.Eventually.of_forall (fun u => ?_)
  refine Submodule.sum_mem _ (fun i _ => ?_)
  refine Submodule.smul_mem _ _ ?_
  rw [mem_finiteSupportSubmodule]
  refine Set.Finite.subset (Set.finite_singleton i) ?_
  intro j hj
  simp only [Function.mem_support, basisVec_coeff, ne_eq,
    ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hj
  simpa using hj

end ScalarHs

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma finiteSupportSubmodule_dense_of_generic
    {g : SmoothRiemannianMetric I M} {σ : ℝ} :
    Dense (ScalarHs.finiteSupportSubmodule (I := I) (M := M) g σ :
      Set (ScalarHs (I := I) (M := M) g σ)) := by
  have h := _root_.DifferentialGeometry.Analysis.WeightedL2.dense_finiteSupport
    (fun i : EigenIdx (I := I) (M := M) g =>
      scalarSobolevWeight (I := I) (M := M) (g := g) i σ)
    (fun i => scalarSobolevWeight_pos (I := I) (M := M) i σ)
  let e := ScalarHs.weightedL2IsometryEquiv (I := I) (M := M) (g := g) (σ := σ)
  have hd : Dense (e ⁻¹'
      (_root_.DifferentialGeometry.Analysis.WeightedL2.finiteSupportSubmodule
        (fun i : EigenIdx (I := I) (M := M) g =>
          scalarSobolevWeight (I := I) (M := M) (g := g) i σ) :
        Set (_root_.DifferentialGeometry.Analysis.WeightedL2
          (fun i : EigenIdx (I := I) (M := M) g =>
            scalarSobolevWeight (I := I) (M := M) (g := g) i σ)))) :=
    h.preimage e.toContinuousLinearEquiv.isOpenMap
  convert hd using 1
  ext T
  change T ∈ ScalarHs.finiteSupportSubmodule g σ ↔
    e T ∈ _root_.DifferentialGeometry.Analysis.WeightedL2.finiteSupportSubmodule
      (fun i : EigenIdx (I := I) (M := M) g =>
        scalarSobolevWeight (I := I) (M := M) (g := g) i σ)
  rw [ScalarHs.mem_finiteSupportSubmodule,
    _root_.DifferentialGeometry.Analysis.WeightedL2.mem_finiteSupportSubmodule]
  rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem ScalarHs.finiteSupportSubmodule_topologicalClosure_eq_top
    {g : SmoothRiemannianMetric I M} {σ : ℝ} :
    (ScalarHs.finiteSupportSubmodule (I := I) (M := M)
        g σ).topologicalClosure = ⊤ :=
  (Submodule.dense_iff_topologicalClosure_eq_top).mp
    (finiteSupportSubmodule_dense_of_generic (I := I) (M := M) (g := g) (σ := σ))

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem ScalarHs.finiteSupportSubmodule_dense
    {g : SmoothRiemannianMetric I M} {σ : ℝ} :
    Dense (ScalarHs.finiteSupportSubmodule (I := I) (M := M) g σ :
      Set (ScalarHs (I := I) (M := M) g σ)) :=
  finiteSupportSubmodule_dense_of_generic
    (I := I) (M := M) (g := g) (σ := σ)

end Hs
end Sobolev
end Analysis
end DifferentialGeometry

end

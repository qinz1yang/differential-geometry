module

public import DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolevQuant
public import DifferentialGeometry.Analysis.Sobolev.Tensor.Chart.Wkp.Compatibility
public import DifferentialGeometry.Analysis.Sobolev.Tensor.Chart.Wkp.HigherOrderBounds

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Tensor

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private lemma ae_sum
    {X ι A : Type*} [MeasurableSpace X] [AddCommMonoid A]
    {μ : Measure X} (t : Finset ι) (f h : ι → X → A)
    (heq : ∀ i ∈ t, f i =ᵐ[μ] h i) :
    (fun x => ∑ i ∈ t, f i x) =ᵐ[μ]
      (fun x => ∑ i ∈ t, h i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      exact (heq i (Finset.mem_insert_self i t)).add
        (ih (fun j hj => heq j (Finset.mem_insert_of_mem hj)))

private lemma memWkp_sum
    {d k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {ι : Type*} (t : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ∀ i ∈ t, MemWkp (d := d) k p (f i) Ω) :
    MemWkp (d := d) k p (fun x => ∑ i ∈ t, f i x) Ω := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact MemWkp_zero_fun (d := d) hp hΩ
  | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      exact MemWkp.add (d := d) hp hΩ
        (hf i (Finset.mem_insert_self i t))
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private lemma wkpNorm_sum_le
    {d k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {ι : Type*} (t : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ∀ i ∈ t, MemWkp (d := d) k p (f i) Ω) :
    iteratedWeakSobolevNorm (d := d) k p (fun x => ∑ i ∈ t, f i x) Ω ≤
      ∑ i ∈ t, iteratedWeakSobolevNorm (d := d) k p (f i) Ω := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      rw [wkpNorm_zero_fun_zero (d := d) hp hΩ]
  | @insert i t hi ih =>
      have htail_mem :
          MemWkp (d := d) k p (fun x => ∑ j ∈ t, f j x) Ω :=
        memWkp_sum (d := d) hp hΩ t f
          (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      have hadd :
          iteratedWeakSobolevNorm (d := d) k p
              (fun x => f i x + ∑ j ∈ t, f j x) Ω ≤
            iteratedWeakSobolevNorm (d := d) k p (f i) Ω +
              iteratedWeakSobolevNorm (d := d) k p
                (fun x => ∑ j ∈ t, f j x) Ω :=
        wkpNorm_add_le (d := d) hp hΩ
        (hf i (Finset.mem_insert_self i t))
        htail_mem
      have htail :
          iteratedWeakSobolevNorm (d := d) k p
              (fun x => ∑ j ∈ t, f j x) Ω ≤
            ∑ j ∈ t, iteratedWeakSobolevNorm (d := d) k p (f j) Ω :=
        ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      simpa only [Finset.sum_insert hi] using
        hadd.trans (add_le_add_right htail
          (iteratedWeakSobolevNorm (d := d) k p (f i) Ω))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma secComp_sum
    {r s : ℕ} {ι : Type*} (t : Finset ι)
    (F : ι → RSTensorSection I M r s) (α : M)
    (P : TensorCompIdx (E := E) r s) :
    secChartComp (I := I) (M := M) r s (∑ i ∈ t, F i) α P.1 P.2 =
      fun y => ∑ i ∈ t,
        secChartComp (I := I) (M := M) r s (F i) α P.1 P.2 y := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      rw [secChartComp_zero (I := I) (M := M)]
      rfl
  | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      rw [secChartComp_add (I := I) (M := M), ih]
      rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma secTerm_sub
    (r s : ℕ) (β α : M)
    (P Q : TensorCompIdx (E := E) r s) (v w : EuclN → ℝ) :
    secTransTerm (I := I) (M := M) r s β α P Q (fun y => v y - w y) =
      fun y => secTransTerm (I := I) (M := M) r s β α P Q v y -
        secTransTerm (I := I) (M := M) r s β α P Q w y := by
  classical
  funext y
  unfold secTransTerm chartPushed
  set x : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  by_cases hx : x ∈ (chartAt H β).source
  · rw [chartPullback_apply_of_mem (I := I) (M := M) β _ hx,
      chartPullback_apply_of_mem (I := I) (M := M) β _ hx,
      chartPullback_apply_of_mem (I := I) (M := M) β _ hx]
    ring
  · rw [chartPullback_apply_of_notMem (I := I) (M := M) β _ hx,
      chartPullback_apply_of_notMem (I := I) (M := M) β _ hx,
      chartPullback_apply_of_notMem (I := I) (M := M) β _ hx]
    ring

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem secComp_support
    (r s : ℕ) (S : RSTensorSection I M r s) (α : M)
    (P : TensorCompIdx (E := E) r s) :
    tsupport (secChartComp (I := I) (M := M) r s S α P.1 P.2) ⊆
      chartImagePOUTsupport (I := I) (M := M) α := by
  refine closure_minimal ?_
    (chartImagePOUTsupport_isCompact (I := I) (M := M) α).isClosed
  intro y hy
  by_contra hyK
  have hzero : secChartComp (I := I) (M := M) r s S α P.1 P.2 y = 0 := by
    by_cases hyΩ : y ∈ chartTargetEuclid (I := I) (M := M) α
    · exact secComp_zero_kernel (I := I) (M := M) r s S α P.1 P.2 hyΩ hyK
    · exact secComp_apply_off (I := I) (M := M) r s S α P.1 P.2 hyΩ
  exact hy hzero

def secCompErr
    (r s k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (u : ℕ → WkpTensor (I := I) (M := M) r s k p hp)
    (h_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      wkpTensorNorm (I := I) (M := M) k p
        ((u m).1 - (u n).1) ≤ ENNReal.ofReal ε)
    (n : ℕ) (β : M) (Q : TensorCompIdx (E := E) r s) : EuclN → ℝ :=
  fun y => secChartComp (I := I) (M := M) r s (u n).1 β Q.1 Q.2 y -
    secCompRep (I := I) (M := M) r s k hp u
      h_cauchy β Q.1 Q.2 y

omit [NeZero (Module.finrank ℝ E)] in
theorem secCompErr_mem
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞))
    (u : ℕ → WkpTensor (I := I) (M := M) r s k p hp)
    (h_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      wkpTensorNorm (I := I) (M := M) k p
        ((u m).1 - (u n).1) ≤ ENNReal.ofReal ε)
    (n : ℕ) (β : M) (Q : TensorCompIdx (E := E) r s) :
    MemWkp (d := Module.finrank ℝ E) k p
      (secCompErr (I := I) (M := M) r s k hp u h_cauchy n β Q)
      (chartTargetEuclid (I := I) (M := M) β) := by
  exact MemWkp.sub (d := Module.finrank ℝ E) hp
    (chartTargetEuclid_isOpen (I := I) (M := M) β)
    ((u n).2 β Q.1 Q.2)
    (secCompRep_mem (I := I) (M := M) r s k hp hp_top u
      h_cauchy β Q.1 Q.2)

omit [NeZero (Module.finrank ℝ E)] in
theorem secCompErr_support
    (r s k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (u : ℕ → WkpTensor (I := I) (M := M) r s k p hp)
    (h_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      wkpTensorNorm (I := I) (M := M) k p
        ((u m).1 - (u n).1) ≤ ENNReal.ofReal ε)
    (n : ℕ) (β : M) (Q : TensorCompIdx (E := E) r s) :
    tsupport
        (secCompErr (I := I) (M := M) r s k hp u h_cauchy n β Q) ⊆
      chartImagePOUTsupport (I := I) (M := M) β := by
  refine closure_minimal ?_
    (chartImagePOUTsupport_isCompact (I := I) (M := M) β).isClosed
  intro y hy
  by_contra hyK
  have hleft : secChartComp (I := I) (M := M) r s (u n).1 β Q.1 Q.2 y = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun hs => hyK (secComp_support (I := I) (M := M) r s (u n).1 β Q hs))
  have hright : secCompRep (I := I) (M := M) r s k hp u
      h_cauchy β Q.1 Q.2 y = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun hs => hyK (secCompRep_support (I := I) (M := M) r s k hp u
        h_cauchy β Q.1 Q.2 hs))
  exact hy (by simp only [secCompErr, hleft, hright, sub_zero])

omit [NeZero (Module.finrank ℝ E)] in
theorem secCompErr_tendsto
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞))
    (u : ℕ → WkpTensor (I := I) (M := M) r s k p hp)
    (h_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      wkpTensorNorm (I := I) (M := M) k p
        ((u m).1 - (u n).1) ≤ ENNReal.ofReal ε)
    (β : M) (Q : TensorCompIdx (E := E) r s) :
    Tendsto
      (fun n => iteratedWeakSobolevNorm (d := Module.finrank ℝ E) k p
        (secCompErr (I := I) (M := M) r s k hp u h_cauchy n β Q)
        (chartTargetEuclid (I := I) (M := M) β))
      atTop (nhds 0) := by
  unfold secCompErr
  exact secCompRep_tendsto (I := I) (M := M) r s k hp hp_top u
    h_cauchy β Q.1 Q.2

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorLimit_comp
    (r s k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (u : ℕ → WkpTensor (I := I) (M := M) r s k p hp)
    (h_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      wkpTensorNorm (I := I) (M := M) k p
        ((u m).1 - (u n).1) ≤ ENNReal.ofReal ε)
    (α : M) (P : TensorCompIdx (E := E) r s) :
    secChartComp (I := I) (M := M) r s
        (tensorLimitSec (I := I) (M := M) r s k hp u h_cauchy)
        α P.1 P.2 =ᵐ[
      (volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)]
      (fun y => ∑ β ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∑ Q : TensorCompIdx (E := E) r s,
          secTransTerm (I := I) (M := M) r s β α P Q
            (secCompRep (I := I) (M := M) r s k hp u
              h_cauchy β Q.1 Q.2) y) := by
  classical
  let Sf := chartAtlasPOUFinset (I := I) (M := M)
  let F : M → RSTensorSection I M r s := fun β =>
    secModelPull (I := I) (M := M) r s β
      (secModelLimit (I := I) (M := M) r s k hp u h_cauchy β)
  have hlimit : tensorLimitSec (I := I) (M := M) r s k hp u h_cauchy =
      ∑ β ∈ Sf, F β := by
    funext x
    simp only [tensorLimitSec, Sf, F, Finset.sum_apply]
  rw [hlimit, secComp_sum (I := I) (M := M) Sf F α P]
  exact ae_sum Sf
    (fun β => secChartComp (I := I) (M := M) r s (F β) α P.1 P.2)
    (fun β y => ∑ Q : TensorCompIdx (E := E) r s,
      secTransTerm (I := I) (M := M) r s β α P Q
        (secCompRep (I := I) (M := M) r s k hp u
          h_cauchy β Q.1 Q.2) y)
    (fun β _ => secPullLimitEq (I := I) (M := M) r s k hp u
      h_cauchy β α P)

theorem tensorLimit_mem
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞))
    (u : ℕ → WkpTensor (I := I) (M := M) r s k p hp)
    (h_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      wkpTensorNorm (I := I) (M := M) k p
        ((u m).1 - (u n).1) ≤ ENNReal.ofReal ε) :
    MemWkpTensor (I := I) (M := M) k p
      (tensorLimitSec (I := I) (M := M) r s k hp u h_cauchy) := by
  classical
  intro α Idx Jdx
  let Sf := chartAtlasPOUFinset (I := I) (M := M)
  let P : TensorCompIdx (E := E) r s := ⟨Idx, Jdx⟩
  let q : M → TensorCompIdx (E := E) r s → EuclN → ℝ := fun β Q =>
    secTransTerm (I := I) (M := M) r s β α P Q
      (secCompRep (I := I) (M := M) r s k hp u
        h_cauchy β Q.1 Q.2)
  have hq_mem : ∀ β Q, MemWkp (d := Module.finrank ℝ E) k p (q β Q)
      (chartTargetEuclid (I := I) (M := M) α) := by
    intro β Q
    have htransport :=
      (secTermJointK (I := I) (M := M) r s k hp hp_top β α P Q).choose_spec.2
      (secCompRep_mem (I := I) (M := M) r s k hp hp_top u
        h_cauchy β Q.1 Q.2)
      (secCompRep_support (I := I) (M := M) r s k hp u
        h_cauchy β Q.1 Q.2)
    exact htransport.1
  have hinner : ∀ β, MemWkp (d := Module.finrank ℝ E) k p
      (fun y => ∑ Q : TensorCompIdx (E := E) r s, q β Q y)
      (chartTargetEuclid (I := I) (M := M) α) := fun β =>
    memWkp_sum (d := Module.finrank ℝ E) hp
      (chartTargetEuclid_isOpen (I := I) (M := M) α) Finset.univ (q β)
      (fun Q _ => hq_mem β Q)
  have hsum : MemWkp (d := Module.finrank ℝ E) k p
      (fun y => ∑ β ∈ Sf, ∑ Q : TensorCompIdx (E := E) r s, q β Q y)
      (chartTargetEuclid (I := I) (M := M) α) :=
    memWkp_sum (d := Module.finrank ℝ E) hp
      (chartTargetEuclid_isOpen (I := I) (M := M) α) Sf
      (fun β y => ∑ Q : TensorCompIdx (E := E) r s, q β Q y)
      (fun β _ => hinner β)
  exact (MemWkp_congr_ae (d := Module.finrank ℝ E) hp
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    (tensorLimit_comp (I := I) (M := M) r s k hp u
      h_cauchy α P)).mpr hsum

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorErr_comp
    (r s k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (u : ℕ → WkpTensor (I := I) (M := M) r s k p hp)
    (h_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      wkpTensorNorm (I := I) (M := M) k p
        ((u m).1 - (u n).1) ≤ ENNReal.ofReal ε)
    (n : ℕ) (α : M) (P : TensorCompIdx (E := E) r s) :
    secChartComp (I := I) (M := M) r s
        ((u n).1 -
          tensorLimitSec (I := I) (M := M) r s k hp u h_cauchy)
        α P.1 P.2 =ᵐ[
      (volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)]
      (fun y => ∑ β ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∑ Q : TensorCompIdx (E := E) r s,
          secTransTerm (I := I) (M := M) r s β α P Q
            (secCompErr (I := I) (M := M) r s k hp u
              h_cauchy n β Q) y) := by
  classical
  rw [secChartComp_sub (I := I) (M := M)]
  filter_upwards
    [secCompDecomp (I := I) (M := M) r s (u n).1 α P,
      tensorLimit_comp (I := I) (M := M) r s k hp u
        h_cauchy α P] with y hyu hyv
  simp only [Pi.sub_apply]
  rw [hyu, hyv, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro β _
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro Q _
  unfold secCompErr
  exact (congrFun (secTerm_sub (I := I) (M := M) r s β α P Q
    (secChartComp (I := I) (M := M) r s (u n).1 β Q.1 Q.2)
    (secCompRep (I := I) (M := M) r s k hp u
      h_cauchy β Q.1 Q.2)) y).symm

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorNorm_eq_sum
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (S : RSTensorSection I M r s) :
    wkpTensorNorm (I := I) (M := M) k p S =
      ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
          ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) k p
              (secChartComp (I := I) (M := M) r s S α Idx Jdx)
              (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold wkpTensorNorm
  rw [tsum_eq_sum (s := chartAtlasPOUFinset (I := I) (M := M))]
  intro α hα
  refine Finset.sum_eq_zero ?_
  intro Idx _
  refine Finset.sum_eq_zero ?_
  intro Jdx _
  rw [secComp_zero_off (I := I) (M := M) r s S hα Idx Jdx]
  exact wkpNorm_zero_fun_zero (d := Module.finrank ℝ E) hp
    (chartTargetEuclid_isOpen (I := I) (M := M) α)

private lemma tendsto_zero_of_le_sum_mul
    {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (C : ι → κ → ℝ) (e : ℕ → ι → κ → ℝ≥0∞) (g : ℕ → ℝ≥0∞)
    (he : ∀ i ∈ s, ∀ j ∈ t, Tendsto (fun n => e n i j) atTop (nhds 0))
    (hg : ∀ n, g n ≤ ∑ i ∈ s, ∑ j ∈ t, ENNReal.ofReal (C i j) * e n i j) :
    Tendsto g atTop (nhds 0) := by
  have hmul : ∀ i ∈ s, ∀ j ∈ t,
      Tendsto (fun n => ENNReal.ofReal (C i j) * e n i j) atTop (nhds 0) := by
    intro i hi j hj
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul
      (a := ENNReal.ofReal (C i j)) (b := 0) (he i hi j hj)
      (Or.inr ENNReal.ofReal_ne_top)
  have hinner : ∀ i ∈ s,
      Tendsto (fun n => ∑ j ∈ t, ENNReal.ofReal (C i j) * e n i j)
        atTop (nhds 0) := by
    intro i hi
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum t (hmul i hi)
  have hsum : Tendsto
      (fun n => ∑ i ∈ s, ∑ j ∈ t, ENNReal.ofReal (C i j) * e n i j)
      atTop (nhds 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum s hinner
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hsum
    (Filter.Eventually.of_forall (fun _ => zero_le))
    (Filter.Eventually.of_forall hg)

private lemma wkpNorm_sum_sum_le
    {d k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (f : ι → κ → EuclideanSpace ℝ (Fin d) → ℝ) (B : ι → κ → ℝ≥0∞)
    (hf : ∀ i ∈ s, ∀ j ∈ t,
      MemWkp (d := d) k p (f i j) Ω ∧
        iteratedWeakSobolevNorm (d := d) k p (f i j) Ω ≤ B i j) :
    iteratedWeakSobolevNorm (d := d) k p
        (fun x => ∑ i ∈ s, ∑ j ∈ t, f i j x) Ω ≤
      ∑ i ∈ s, ∑ j ∈ t, B i j := by
  refine (wkpNorm_sum_le hp hΩ s
    (fun i x => ∑ j ∈ t, f i j x) ?_).trans ?_
  · intro i hi
    exact memWkp_sum hp hΩ t (f i) (fun j hj => (hf i hi j hj).1)
  · exact Finset.sum_le_sum (fun i hi =>
      (wkpNorm_sum_le hp hΩ t (f i) (fun j hj => (hf i hi j hj).1)).trans
        (Finset.sum_le_sum (fun j hj => (hf i hi j hj).2)))

theorem targetErr_tendsto
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞))
    (u : ℕ → WkpTensor (I := I) (M := M) r s k p hp)
    (h_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      wkpTensorNorm (I := I) (M := M) k p
        ((u m).1 - (u n).1) ≤ ENNReal.ofReal ε)
    (α : M) (P : TensorCompIdx (E := E) r s) :
    Tendsto
      (fun n => iteratedWeakSobolevNorm (d := Module.finrank ℝ E) k p
        (secChartComp (I := I) (M := M) r s
          ((u n).1 -
            tensorLimitSec (I := I) (M := M) r s k hp u h_cauchy)
          α P.1 P.2)
        (chartTargetEuclid (I := I) (M := M) α))
      atTop (nhds 0) := by
  classical
  let Sf := chartAtlasPOUFinset (I := I) (M := M)
  let C : M → TensorCompIdx (E := E) r s → ℝ := fun β Q =>
    (secTermJointK (I := I) (M := M) r s k hp hp_top β α P Q).choose
  let q : ℕ → M → TensorCompIdx (E := E) r s → EuclN → ℝ :=
    fun n β Q => secTransTerm (I := I) (M := M) r s β α P Q
      (secCompErr (I := I) (M := M) r s k hp u
        h_cauchy n β Q)
  have hq : ∀ n β Q,
      MemWkp (d := Module.finrank ℝ E) k p (q n β Q)
          (chartTargetEuclid (I := I) (M := M) α) ∧
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) k p (q n β Q)
            (chartTargetEuclid (I := I) (M := M) α) ≤
          ENNReal.ofReal (C β Q) *
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) k p
              (secCompErr (I := I) (M := M) r s k hp u
                h_cauchy n β Q)
              (chartTargetEuclid (I := I) (M := M) β) := by
    intro n β Q
    exact (secTermJointK (I := I) (M := M) r s k hp hp_top
      β α P Q).choose_spec.2
        (secCompErr_mem (I := I) (M := M) r s k hp hp_top u
          h_cauchy n β Q)
        (secCompErr_support (I := I) (M := M) r s k hp u
          h_cauchy n β Q)
  have h_bound : ∀ n,
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) k p
          (secChartComp (I := I) (M := M) r s
            ((u n).1 -
              tensorLimitSec (I := I) (M := M) r s k hp u h_cauchy)
            α P.1 P.2)
          (chartTargetEuclid (I := I) (M := M) α) ≤
        ∑ β ∈ Sf, ∑ Q : TensorCompIdx (E := E) r s,
          ENNReal.ofReal (C β Q) *
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) k p
              (secCompErr (I := I) (M := M) r s k hp u
                h_cauchy n β Q)
              (chartTargetEuclid (I := I) (M := M) β) := by
    intro n
    rw [wkpNorm_congr_ae (d := Module.finrank ℝ E) hp
      (chartTargetEuclid_isOpen (I := I) (M := M) α)
      (tensorErr_comp (I := I) (M := M) r s k hp u
        h_cauchy n α P)]
    refine (wkpNorm_sum_le (d := Module.finrank ℝ E) hp
      (chartTargetEuclid_isOpen (I := I) (M := M) α) Sf
      (fun β y => ∑ Q : TensorCompIdx (E := E) r s, q n β Q y)
      ?_).trans ?_
    · intro β _
      exact memWkp_sum (d := Module.finrank ℝ E) hp
        (chartTargetEuclid_isOpen (I := I) (M := M) α) Finset.univ
        (q n β) (fun Q _ => (hq n β Q).1)
    · refine Finset.sum_le_sum ?_
      intro β _
      exact (wkpNorm_sum_le (d := Module.finrank ℝ E) hp
        (chartTargetEuclid_isOpen (I := I) (M := M) α) Finset.univ
        (q n β) (fun Q _ => (hq n β Q).1)).trans
          (Finset.sum_le_sum (fun Q _ => (hq n β Q).2))
  exact tendsto_zero_of_le_sum_mul Sf Finset.univ C
    (fun n β Q => iteratedWeakSobolevNorm (d := Module.finrank ℝ E) k p
      (secCompErr (I := I) (M := M) r s k hp u h_cauchy n β Q)
      (chartTargetEuclid (I := I) (M := M) β))
    (fun n => iteratedWeakSobolevNorm (d := Module.finrank ℝ E) k p
      (secChartComp (I := I) (M := M) r s
        ((u n).1 - tensorLimitSec (I := I) (M := M) r s k hp u h_cauchy)
        α P.1 P.2)
      (chartTargetEuclid (I := I) (M := M) α))
    (fun β _ Q _ => secCompErr_tendsto (I := I) (M := M) r s k hp hp_top u
      h_cauchy β Q)
    h_bound

theorem tensorLimit_tendsto
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞))
    (u : ℕ → WkpTensor (I := I) (M := M) r s k p hp)
    (h_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      wkpTensorNorm (I := I) (M := M) k p
        ((u m).1 - (u n).1) ≤ ENNReal.ofReal ε) :
    Tendsto
      (fun n => wkpTensorNorm (I := I) (M := M) k p
        ((u n).1 -
          tensorLimitSec (I := I) (M := M) r s k hp u h_cauchy))
      atTop (nhds 0) := by
  classical
  let Sf := chartAtlasPOUFinset (I := I) (M := M)
  have hcomp : ∀ α ∈ Sf,
      ∀ Idx : Fin r → Fin (Module.finrank ℝ E),
      ∀ Jdx : Fin s → Fin (Module.finrank ℝ E),
      Tendsto
        (fun n => iteratedWeakSobolevNorm (d := Module.finrank ℝ E) k p
          (secChartComp (I := I) (M := M) r s
            ((u n).1 - tensorLimitSec (I := I) (M := M)
              r s k hp u h_cauchy) α Idx Jdx)
          (chartTargetEuclid (I := I) (M := M) α))
        atTop (nhds 0) := by
    intro α _ Idx Jdx
    exact targetErr_tendsto (I := I) (M := M) r s k hp hp_top u
      h_cauchy α ⟨Idx, Jdx⟩
  have hJ : ∀ α ∈ Sf,
      ∀ Idx : Fin r → Fin (Module.finrank ℝ E),
      Tendsto
        (fun n => ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) k p
            (secChartComp (I := I) (M := M) r s
              ((u n).1 - tensorLimitSec (I := I) (M := M)
                r s k hp u h_cauchy) α Idx Jdx)
            (chartTargetEuclid (I := I) (M := M) α))
        atTop (nhds 0) := by
    intro α hα Idx
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
      (fun Jdx _ => hcomp α hα Idx Jdx)
  have hIdx : ∀ α ∈ Sf,
      Tendsto
        (fun n => ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
          ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) k p
              (secChartComp (I := I) (M := M) r s
                ((u n).1 - tensorLimitSec (I := I) (M := M)
                  r s k hp u h_cauchy) α Idx Jdx)
              (chartTargetEuclid (I := I) (M := M) α))
        atTop (nhds 0) := by
    intro α hα
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
      (fun Idx _ => hJ α hα Idx)
  have htotal : Tendsto
      (fun n => ∑ α ∈ Sf,
        ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
          ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) k p
              (secChartComp (I := I) (M := M) r s
                ((u n).1 - tensorLimitSec (I := I) (M := M)
                  r s k hp u h_cauchy) α Idx Jdx)
              (chartTargetEuclid (I := I) (M := M) α))
      atTop (nhds 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Sf hIdx
  simpa only [tensorNorm_eq_sum (I := I) (M := M) r s k hp] using htotal

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qadd_rel
    {r s k : ℕ}
    {p : ℝ≥0∞} {hp : 1 ≤ p}
    {S₁ S₂ T₁ T₂ : WkpTensor (I := I) (M := M) r s k p hp}
    (hS : TensorAEEq (I := I) (M := M) S₁.1 S₂.1)
    (hT : TensorAEEq (I := I) (M := M) T₁.1 T₂.1) :
    TensorAEEq (I := I) (M := M) (S₁ + T₁).1 (S₂ + T₂).1 := by
  change TensorAEEq (I := I) (M := M) (S₁.1 + T₁.1) (S₂.1 + T₂.1)
  exact hS.add hT

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qneg_rel
    {r s k : ℕ}
    {p : ℝ≥0∞} {hp : 1 ≤ p}
    {S T : WkpTensor (I := I) (M := M) r s k p hp}
    (h : TensorAEEq (I := I) (M := M) S.1 T.1) :
    TensorAEEq (I := I) (M := M) (-S).1 (-T).1 := by
  change TensorAEEq (I := I) (M := M) (-S.1) (-T.1)
  exact h.neg

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qsmul_rel
    {r s k : ℕ}
    {p : ℝ≥0∞} {hp : 1 ≤ p} (c : ℝ)
    {S T : WkpTensor (I := I) (M := M) r s k p hp}
    (h : TensorAEEq (I := I) (M := M) S.1 T.1) :
    TensorAEEq (I := I) (M := M) (c • S).1 (c • T).1 := by
  change TensorAEEq (I := I) (M := M) (c • S.1) (c • T.1)
  exact h.smul c

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qsub_rel
    {r s k : ℕ}
    {p : ℝ≥0∞} {hp : 1 ≤ p}
    {S₁ S₂ T₁ T₂ : WkpTensor (I := I) (M := M) r s k p hp}
    (hS : TensorAEEq (I := I) (M := M) S₁.1 S₂.1)
    (hT : TensorAEEq (I := I) (M := M) T₁.1 T₂.1) :
    TensorAEEq (I := I) (M := M) (S₁ - T₁).1 (S₂ - T₂).1 :=
  show TensorAEEq (I := I) (M := M) (S₁.1 - T₁.1) (S₂.1 - T₂.1) from
    hS.sub hT

def qzero
    (r s k : ℕ)
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    WkpTensorQuot (I := I) (M := M) r s k p hp :=
  Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp)
    (0 : WkpTensor (I := I) (M := M) r s k p hp)

def qadd
    (r s k : ℕ)
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    WkpTensorQuot (I := I) (M := M) r s k p hp →
      WkpTensorQuot (I := I) (M := M) r s k p hp →
        WkpTensorQuot (I := I) (M := M) r s k p hp :=
  Quotient.map₂ (fun S T => S + T) (by
    intro S₁ S₂ hS T₁ T₂ hT
    change TensorAEEq (I := I) (M := M) S₁.1 S₂.1 at hS
    change TensorAEEq (I := I) (M := M) T₁.1 T₂.1 at hT
    change TensorAEEq (I := I) (M := M)
      (S₁.1 + T₁.1) (S₂.1 + T₂.1)
    exact hS.add hT)

def qneg
    (r s k : ℕ)
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    WkpTensorQuot (I := I) (M := M) r s k p hp →
      WkpTensorQuot (I := I) (M := M) r s k p hp :=
  Quotient.map (fun S => -S) (by
    intro S T h
    change TensorAEEq (I := I) (M := M) S.1 T.1 at h
    change TensorAEEq (I := I) (M := M) (-S.1) (-T.1)
    exact h.neg)

def qsmul
    (r s k : ℕ)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (c : ℝ) :
    WkpTensorQuot (I := I) (M := M) r s k p hp →
      WkpTensorQuot (I := I) (M := M) r s k p hp :=
  Quotient.map (fun S => c • S) (by
    intro S T h
    change TensorAEEq (I := I) (M := M) S.1 T.1 at h
    change TensorAEEq (I := I) (M := M) (c • S.1) (c • T.1)
    exact h.smul c)

def qsub
    (r s k : ℕ)
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    WkpTensorQuot (I := I) (M := M) r s k p hp →
      WkpTensorQuot (I := I) (M := M) r s k p hp →
        WkpTensorQuot (I := I) (M := M) r s k p hp :=
  Quotient.map₂ (fun S T => S - T) (by
    intro S₁ S₂ hS T₁ T₂ hT
    change TensorAEEq (I := I) (M := M) S₁.1 S₂.1 at hS
    change TensorAEEq (I := I) (M := M) T₁.1 T₂.1 at hT
    change TensorAEEq (I := I) (M := M)
      (S₁.1 - T₁.1) (S₂.1 - T₂.1)
    exact hS.sub hT)

noncomputable def qrep
    (r s k : ℕ)
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (a : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    WkpTensor (I := I) (M := M) r s k p hp :=
  Quotient.out a

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qmk_qrep
    (r s k : ℕ)
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (a : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp)
        (qrep (I := I) (M := M) r s k p hp a) = a :=
  Quotient.out_eq a

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
@[simp] theorem qadd_mk
    (r s k : ℕ)
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (S T : WkpTensor (I := I) (M := M) r s k p hp) :
    qadd (I := I) (M := M) r s k p hp
        (Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp) S)
        (Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp) T) =
      Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp) (S + T) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
@[simp] theorem qneg_mk
    (r s k : ℕ)
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (S : WkpTensor (I := I) (M := M) r s k p hp) :
    qneg (I := I) (M := M) r s k p hp
        (Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp) S) =
      Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp) (-S) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
@[simp] theorem qsmul_mk
    (r s k : ℕ)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (c : ℝ)
    (S : WkpTensor (I := I) (M := M) r s k p hp) :
    qsmul (I := I) (M := M) r s k p hp c
        (Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp) S) =
      Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp) (c • S) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
@[simp] theorem qsub_mk
    (r s k : ℕ)
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (S T : WkpTensor (I := I) (M := M) r s k p hp) :
    qsub (I := I) (M := M) r s k p hp
        (Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp) S)
        (Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp) T) =
      Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp) (S - T) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qadd_zero
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    qadd (I := I) (M := M) r s k p hp a
      (qzero (I := I) (M := M) r s k p hp) = a := by
  refine Quotient.inductionOn a ?_
  intro S
  change Quotient.mk
      (tensorChartSetoid (I := I) (M := M) r s k p hp) (S + 0) =
    Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp) S
  rw [add_zero]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qzero_add
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    qadd (I := I) (M := M) r s k p hp
      (qzero (I := I) (M := M) r s k p hp) a = a := by
  refine Quotient.inductionOn a ?_
  intro S
  change Quotient.mk
      (tensorChartSetoid (I := I) (M := M) r s k p hp) (0 + S) =
    Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp) S
  rw [zero_add]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qadd_assoc
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a b c : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    qadd (I := I) (M := M) r s k p hp
        (qadd (I := I) (M := M) r s k p hp a b) c =
      qadd (I := I) (M := M) r s k p hp a
        (qadd (I := I) (M := M) r s k p hp b c) := by
  refine Quotient.inductionOn₃ a b c ?_
  intro S T U
  change Quotient.mk
      (tensorChartSetoid (I := I) (M := M) r s k p hp) ((S + T) + U) =
    Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp)
      (S + (T + U))
  rw [add_assoc]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qadd_comm
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a b : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    qadd (I := I) (M := M) r s k p hp a b =
      qadd (I := I) (M := M) r s k p hp b a := by
  refine Quotient.inductionOn₂ a b ?_
  intro S T
  change Quotient.mk
      (tensorChartSetoid (I := I) (M := M) r s k p hp) (S + T) =
    Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp) (T + S)
  rw [add_comm]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qneg_zero
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    qneg (I := I) (M := M) r s k p hp
      (qzero (I := I) (M := M) r s k p hp) =
        qzero (I := I) (M := M) r s k p hp := by
  change Quotient.mk
      (tensorChartSetoid (I := I) (M := M) r s k p hp)
        (-(0 : WkpTensor (I := I) (M := M) r s k p hp)) =
    Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp) 0
  rw [neg_zero]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qneg_neg
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    qneg (I := I) (M := M) r s k p hp
      (qneg (I := I) (M := M) r s k p hp a) = a := by
  refine Quotient.inductionOn a ?_
  intro S
  change Quotient.mk
      (tensorChartSetoid (I := I) (M := M) r s k p hp) (-(-S)) =
    Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp) S
  rw [neg_neg]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qadd_neg_self
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    qadd (I := I) (M := M) r s k p hp a
      (qneg (I := I) (M := M) r s k p hp a) =
        qzero (I := I) (M := M) r s k p hp := by
  refine Quotient.inductionOn a ?_
  intro S
  change Quotient.mk
      (tensorChartSetoid (I := I) (M := M) r s k p hp) (S + -S) =
    Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp) 0
  rw [add_neg_cancel]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qneg_add_self
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    qadd (I := I) (M := M) r s k p hp
      (qneg (I := I) (M := M) r s k p hp a) a =
        qzero (I := I) (M := M) r s k p hp := by
  rw [qadd_comm (I := I) (M := M) r s k hp]
  exact qadd_neg_self (I := I) (M := M) r s k hp a

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qneg_eq_smul
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    qneg (I := I) (M := M) r s k p hp a =
      qsmul (I := I) (M := M) r s k p hp (-1) a := by
  refine Quotient.inductionOn a ?_
  intro S
  change Quotient.mk
      (tensorChartSetoid (I := I) (M := M) r s k p hp) (-S) =
    Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp) ((-1) • S)
  rw [neg_one_smul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qsub_eq_add_neg
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a b : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    qsub (I := I) (M := M) r s k p hp a b =
      qadd (I := I) (M := M) r s k p hp a
        (qneg (I := I) (M := M) r s k p hp b) := by
  refine Quotient.inductionOn₂ a b ?_
  intro S T
  change Quotient.mk
      (tensorChartSetoid (I := I) (M := M) r s k p hp) (S - T) =
    Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp) (S + -T)
  rw [sub_eq_add_neg]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qsub_self
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    qsub (I := I) (M := M) r s k p hp a a =
      qzero (I := I) (M := M) r s k p hp := by
  refine Quotient.inductionOn a ?_
  intro S
  change Quotient.mk
      (tensorChartSetoid (I := I) (M := M) r s k p hp) (S - S) =
    Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp) 0
  rw [sub_self]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qsub_zero
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    qsub (I := I) (M := M) r s k p hp a
      (qzero (I := I) (M := M) r s k p hp) = a := by
  refine Quotient.inductionOn a ?_
  intro S
  change Quotient.mk
      (tensorChartSetoid (I := I) (M := M) r s k p hp) (S - 0) =
    Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp) S
  rw [sub_zero]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qzero_sub
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    qsub (I := I) (M := M) r s k p hp
      (qzero (I := I) (M := M) r s k p hp) a =
        qneg (I := I) (M := M) r s k p hp a := by
  refine Quotient.inductionOn a ?_
  intro S
  change Quotient.mk
      (tensorChartSetoid (I := I) (M := M) r s k p hp) (0 - S) =
    Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp) (-S)
  rw [zero_sub]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qsub_rev
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a b : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    qsub (I := I) (M := M) r s k p hp b a =
      qneg (I := I) (M := M) r s k p hp
        (qsub (I := I) (M := M) r s k p hp a b) := by
  refine Quotient.inductionOn₂ a b ?_
  intro S T
  change Quotient.mk
      (tensorChartSetoid (I := I) (M := M) r s k p hp) (T - S) =
    Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp) (-(S - T))
  rw [neg_sub]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qsub_chain
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a b c : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    qsub (I := I) (M := M) r s k p hp a c =
      qadd (I := I) (M := M) r s k p hp
        (qsub (I := I) (M := M) r s k p hp a b)
        (qsub (I := I) (M := M) r s k p hp b c) := by
  refine Quotient.inductionOn₃ a b c ?_
  intro S T U
  change Quotient.mk
      (tensorChartSetoid (I := I) (M := M) r s k p hp) (S - U) =
    Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp)
      ((S - T) + (T - U))
  have h : S - U = (S - T) + (T - U) := by abel
  rw [h]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qsub_eq_zero
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a b : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    qsub (I := I) (M := M) r s k p hp a b =
        qzero (I := I) (M := M) r s k p hp ↔
      a = b := by
  refine Quotient.inductionOn₂ a b ?_
  intro S T
  constructor
  · intro hzero
    change Quotient.mk
        (tensorChartSetoid (I := I) (M := M) r s k p hp) (S - T) =
      Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp) 0
        at hzero
    have hdiff : TensorAEEq (I := I) (M := M) (S - T).1
        (0 : RSTensorSection I M r s) := Quotient.exact hzero
    have hST : TensorAEEq (I := I) (M := M) S.1 T.1 := by
      change TensorAEEq (I := I) (M := M) (S.1 - T.1)
        (0 : RSTensorSection I M r s) at hdiff
      intro α Idx Jdx
      have hcomp := hdiff α Idx Jdx
      rw [secChartComp_sub (I := I) (M := M),
        secChartComp_zero (I := I) (M := M)] at hcomp
      filter_upwards [hcomp] with y hy
      simpa only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] using hy
    exact Quotient.sound hST
  · intro heq
    have hST : TensorAEEq (I := I) (M := M) S.1 T.1 :=
      Quotient.exact heq
    have hdiff : TensorAEEq (I := I) (M := M) (S - T).1
        (0 : RSTensorSection I M r s) := by
      change TensorAEEq (I := I) (M := M) (S.1 - T.1)
        (0 : RSTensorSection I M r s)
      intro α Idx Jdx
      rw [secChartComp_sub (I := I) (M := M),
        secChartComp_zero (I := I) (M := M)]
      filter_upwards [hST α Idx Jdx] with y hy
      simp only [Pi.sub_apply, Pi.zero_apply, hy, sub_self]
    change Quotient.mk
        (tensorChartSetoid (I := I) (M := M) r s k p hp) (S - T) =
      Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp) 0
    exact Quotient.sound hdiff

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qnorm_zero
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    wkpTensorQNorm (I := I) (M := M) r s k p hp
      (qzero (I := I) (M := M) r s k p hp) = 0 := by
  change wkpTensorNorm (I := I) (M := M) k p
    (0 : RSTensorSection I M r s) = 0
  exact wkpTensorNorm_zero (I := I) (M := M) r s k hp

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qnorm_add_le
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a b : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    wkpTensorQNorm (I := I) (M := M) r s k p hp
        (qadd (I := I) (M := M) r s k p hp a b) ≤
      wkpTensorQNorm (I := I) (M := M) r s k p hp a +
        wkpTensorQNorm (I := I) (M := M) r s k p hp b := by
  refine Quotient.inductionOn₂ a b ?_
  intro S T
  change wkpTensorNorm (I := I) (M := M) k p (S.1 + T.1) ≤
    wkpTensorNorm (I := I) (M := M) k p S.1 +
      wkpTensorNorm (I := I) (M := M) k p T.1
  exact wkpTensorNorm_add_le (I := I) (M := M) hp S.2 T.2

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qnorm_smul
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (c : ℝ)
    (a : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    wkpTensorQNorm (I := I) (M := M) r s k p hp
        (qsmul (I := I) (M := M) r s k p hp c a) =
      ‖c‖₊ * wkpTensorQNorm (I := I) (M := M) r s k p hp a := by
  refine Quotient.inductionOn a ?_
  intro S
  change wkpTensorNorm (I := I) (M := M) k p (c • S.1) =
    ‖c‖₊ * wkpTensorNorm (I := I) (M := M) k p S.1
  exact wkpTensorNorm_smul (I := I) (M := M) hp c S.2

omit [NeZero (Module.finrank ℝ E)] in
theorem qnorm_lt_top
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    wkpTensorQNorm (I := I) (M := M) r s k p hp a < ⊤ := by
  refine Quotient.inductionOn a ?_
  intro S
  change wkpTensorNorm (I := I) (M := M) k p S.1 < ⊤
  exact wkpTensorNorm_lt_top (I := I) (M := M) hp S.2

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qnorm_eq_zero
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    wkpTensorQNorm (I := I) (M := M) r s k p hp a = 0 ↔
      a = qzero (I := I) (M := M) r s k p hp := by
  refine Quotient.inductionOn a ?_
  intro S
  constructor
  · intro hzero
    change wkpTensorNorm (I := I) (M := M) k p S.1 = 0 at hzero
    have hp_zero : p ≠ 0 := by
      exact ne_of_gt (lt_of_lt_of_le (by norm_num) hp)
    have hrel : TensorAEEq (I := I) (M := M) S.1
        (0 : RSTensorSection I M r s) := by
      intro α Idx Jdx
      have hcomp_le := wkpNorm_secComp_le (I := I) (M := M) k p
        S.1 α Idx Jdx
      rw [hzero] at hcomp_le
      have hcomp : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) k p
          (secChartComp (I := I) (M := M) r s S.1 α Idx Jdx)
          (chartTargetEuclid (I := I) (M := M) α) = 0 :=
        le_antisymm hcomp_le (zero_le)
      have heLp_le := eLpNorm_le_wkpNorm (d := Module.finrank ℝ E) k p
        (chartTargetEuclid (I := I) (M := M) α)
        (secChartComp (I := I) (M := M) r s S.1 α Idx Jdx)
      rw [hcomp] at heLp_le
      have heLp : eLpNorm
          (secChartComp (I := I) (M := M) r s S.1 α Idx Jdx) p
          ((volume : Measure (EuclideanSpace ℝ
            (Fin (Module.finrank ℝ E)))).restrict
              (chartTargetEuclid (I := I) (M := M) α)) = 0 :=
        le_antisymm heLp_le (zero_le)
      have hae : secChartComp (I := I) (M := M) r s S.1 α Idx Jdx
          =ᵐ[(volume : Measure (EuclideanSpace ℝ
            (Fin (Module.finrank ℝ E)))).restrict
              (chartTargetEuclid (I := I) (M := M) α)] 0 :=
        (eLpNorm_eq_zero_iff hp_zero).mp heLp
      rw [secChartComp_zero (I := I) (M := M)]
      exact hae
    change Quotient.mk
        (tensorChartSetoid (I := I) (M := M) r s k p hp) S =
      Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp)
        (0 : WkpTensor (I := I) (M := M) r s k p hp)
    exact Quotient.sound hrel
  · intro heq
    rw [heq]
    exact qnorm_zero (I := I) (M := M) r s k hp

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qnorm_neg
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    wkpTensorQNorm (I := I) (M := M) r s k p hp
        (qneg (I := I) (M := M) r s k p hp a) =
      wkpTensorQNorm (I := I) (M := M) r s k p hp a := by
  rw [qneg_eq_smul (I := I) (M := M) r s k hp,
    qnorm_smul (I := I) (M := M) r s k hp]
  norm_num

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qnorm_sub_symm
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a b : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    wkpTensorQNorm (I := I) (M := M) r s k p hp
        (qsub (I := I) (M := M) r s k p hp a b) =
      wkpTensorQNorm (I := I) (M := M) r s k p hp
        (qsub (I := I) (M := M) r s k p hp b a) := by
  rw [qsub_rev (I := I) (M := M) r s k hp a b,
    qnorm_neg (I := I) (M := M) r s k hp]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qnorm_sub_triangle
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a b c : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    wkpTensorQNorm (I := I) (M := M) r s k p hp
        (qsub (I := I) (M := M) r s k p hp a c) ≤
      wkpTensorQNorm (I := I) (M := M) r s k p hp
          (qsub (I := I) (M := M) r s k p hp a b) +
        wkpTensorQNorm (I := I) (M := M) r s k p hp
          (qsub (I := I) (M := M) r s k p hp b c) := by
  rw [qsub_chain (I := I) (M := M) r s k hp a b c]
  exact qnorm_add_le (I := I) (M := M) r s k hp _ _

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qnorm_sub_sep
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a b : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    wkpTensorQNorm (I := I) (M := M) r s k p hp
        (qsub (I := I) (M := M) r s k p hp a b) = 0 ↔
      a = b := by
  rw [qnorm_eq_zero (I := I) (M := M) r s k hp,
    qsub_eq_zero (I := I) (M := M) r s k hp]

def qdist
    (r s k : ℕ)
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (a b : WkpTensorQuot (I := I) (M := M) r s k p hp) : ℝ :=
  (wkpTensorQNorm (I := I) (M := M) r s k p hp
    (qsub (I := I) (M := M) r s k p hp a b)).toReal

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qdist_nonneg
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a b : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    0 ≤ qdist (I := I) (M := M) r s k p hp a b :=
  ENNReal.toReal_nonneg

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qdist_symm
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a b : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    qdist (I := I) (M := M) r s k p hp a b =
      qdist (I := I) (M := M) r s k p hp b a := by
  unfold qdist
  rw [qnorm_sub_symm (I := I) (M := M) r s k hp]

omit [NeZero (Module.finrank ℝ E)] in
theorem qdist_eq_zero
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a b : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    qdist (I := I) (M := M) r s k p hp a b = 0 ↔ a = b := by
  unfold qdist
  constructor
  · intro hzero
    rcases (ENNReal.toReal_eq_zero_iff _).mp hzero with hqzero | hqtop
    · exact (qnorm_sub_sep (I := I) (M := M) r s k hp a b).mp hqzero
    · exact ((qnorm_lt_top (I := I) (M := M) r s k hp
        (qsub (I := I) (M := M) r s k p hp a b)).ne hqtop).elim
  · intro hab
    apply (ENNReal.toReal_eq_zero_iff _).mpr
    exact Or.inl ((qnorm_sub_sep (I := I) (M := M) r s k hp a b).mpr hab)

omit [NeZero (Module.finrank ℝ E)] in
theorem qdist_self
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    qdist (I := I) (M := M) r s k p hp a a = 0 :=
  (qdist_eq_zero (I := I) (M := M) r s k hp a a).mpr rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem qdist_triangle
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a b c : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    qdist (I := I) (M := M) r s k p hp a c ≤
      qdist (I := I) (M := M) r s k p hp a b +
        qdist (I := I) (M := M) r s k p hp b c := by
  unfold qdist
  have hab_ne : wkpTensorQNorm (I := I) (M := M) r s k p hp
      (qsub (I := I) (M := M) r s k p hp a b) ≠ ⊤ :=
    (qnorm_lt_top (I := I) (M := M) r s k hp
      (qsub (I := I) (M := M) r s k p hp a b)).ne
  have hbc_ne : wkpTensorQNorm (I := I) (M := M) r s k p hp
      (qsub (I := I) (M := M) r s k p hp b c) ≠ ⊤ :=
    (qnorm_lt_top (I := I) (M := M) r s k hp
      (qsub (I := I) (M := M) r s k p hp b c)).ne
  have hq := qnorm_sub_triangle (I := I) (M := M) r s k hp a b c
  exact (ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hab_ne, hbc_ne⟩) hq).trans
      ENNReal.toReal_add_le

theorem exists_tendsto_wkpTensorNorm_sub_of_cauchy
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞))
    (u : ℕ → WkpTensor (I := I) (M := M) r s k p hp)
    (h_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      wkpTensorNorm (I := I) (M := M) k p
        ((u m).1 - (u n).1) ≤ ENNReal.ofReal ε) :
    ∃ v : WkpTensor (I := I) (M := M) r s k p hp,
      Tendsto
        (fun n => wkpTensorNorm (I := I) (M := M) k p
          ((u n).1 - v.1))
        atTop (nhds 0) := by
  refine ⟨⟨tensorLimitSec (I := I) (M := M) r s k hp u h_cauchy,
    tensorLimit_mem (I := I) (M := M) r s k hp hp_top u h_cauchy⟩, ?_⟩
  exact tensorLimit_tendsto (I := I) (M := M) r s k hp hp_top u h_cauchy

theorem exists_tendsto_wkpTensorQNorm_sub_of_cauchy
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞))
    (u : ℕ → WkpTensorQuot (I := I) (M := M) r s k p hp)
    (h_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      wkpTensorQNorm (I := I) (M := M) r s k p hp
        (qsub (I := I) (M := M) r s k p hp (u m) (u n)) <
          ENNReal.ofReal ε) :
    ∃ v : WkpTensorQuot (I := I) (M := M) r s k p hp,
      Tendsto
        (fun n => wkpTensorQNorm (I := I) (M := M) r s k p hp
          (qsub (I := I) (M := M) r s k p hp (u n) v))
        atTop (𝓝 0) := by
  let rep : ℕ → WkpTensor (I := I) (M := M) r s k p hp := fun n =>
    qrep (I := I) (M := M) r s k p hp (u n)
  have hrep_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      wkpTensorNorm (I := I) (M := M) k p
        ((rep m).1 - (rep n).1) < ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := h_cauchy ε hε
    refine ⟨N, ?_⟩
    intro m n hm hn
    have hq := hN m n hm hn
    rw [← qmk_qrep (I := I) (M := M) r s k p hp (u m),
      ← qmk_qrep (I := I) (M := M) r s k p hp (u n)] at hq
    change wkpTensorNorm (I := I) (M := M) k p
      ((rep m).1 - (rep n).1) < ENNReal.ofReal ε at hq
    exact hq
  obtain ⟨v, hv⟩ :=
    exists_tendsto_wkpTensorNorm_sub_of_cauchy (I := I) (M := M) r s k hp hp_top rep
      (fun ε hε => (hrep_cauchy ε hε).imp (fun N hN m n hm hn => (hN m n hm hn).le))
  refine ⟨Quotient.mk
    (tensorChartSetoid (I := I) (M := M) r s k p hp) v, ?_⟩
  have heq :
      (fun n => wkpTensorQNorm (I := I) (M := M) r s k p hp
        (qsub (I := I) (M := M) r s k p hp (u n)
          (Quotient.mk
            (tensorChartSetoid (I := I) (M := M) r s k p hp) v))) =
        (fun n => wkpTensorNorm (I := I) (M := M) k p
          ((rep n).1 - v.1)) := by
    funext n
    rw [← qmk_qrep (I := I) (M := M) r s k p hp (u n)]
    rfl
  rw [heq]
  exact hv

private theorem tendsto_nhds_of_tendsto_edist_zero
    {α : Type*} [PseudoEMetricSpace α] {u : ℕ → α} {a : α}
    (hfin : ∀ n, edist (u n) a ≠ ⊤)
    (h : Tendsto (fun n => edist (u n) a) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 a) := by
  rw [EMetric.tendsto_atTop]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | htop
  · exact ⟨0, fun n _ => lt_top_iff_ne_top.mpr (hfin n)⟩
  · rw [ENNReal.tendsto_nhds_zero] at h
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h (ε / 2) (ENNReal.half_pos hε.ne'))
    exact ⟨N, fun n hn =>
      lt_of_le_of_lt (hN n hn) (ENNReal.half_lt_self hε.ne' htop)⟩

noncomputable instance instPseudoEMetricSpaceWkpTensorQuot
    (r s k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    PseudoEMetricSpace (WkpTensorQuot (I := I) (M := M) r s k p hp) where
  edist a b := wkpTensorQNorm (I := I) (M := M) r s k p hp
    (qsub (I := I) (M := M) r s k p hp a b)
  edist_self a := (qnorm_sub_sep (I := I) (M := M) r s k hp a a).mpr rfl
  edist_comm a b := qnorm_sub_symm (I := I) (M := M) r s k hp a b
  edist_triangle a b c := qnorm_sub_triangle (I := I) (M := M) r s k hp a b c

noncomputable instance instEMetricSpaceWkpTensorQuot
    (r s k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    EMetricSpace (WkpTensorQuot (I := I) (M := M) r s k p hp) :=
  { instPseudoEMetricSpaceWkpTensorQuot (I := I) (M := M) r s k hp with
    eq_of_edist_eq_zero := fun {a b} h =>
      (qnorm_sub_sep (I := I) (M := M) r s k hp a b).mp h }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
private lemma edist_wkpTensorQuot_eq
    (r s k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a b : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    edist a b = wkpTensorQNorm (I := I) (M := M) r s k p hp
      (qsub (I := I) (M := M) r s k p hp a b) := rfl

theorem completeSpace_wkpTensorQuot
    (r s k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞)) :
    CompleteSpace (WkpTensorQuot (I := I) (M := M) r s k p hp) := by
  classical
  apply EMetric.complete_of_cauchySeq_tendsto
  intro u hu
  have hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      wkpTensorQNorm (I := I) (M := M) r s k p hp
        (qsub (I := I) (M := M) r s k p hp (u m) (u n)) <
          ENNReal.ofReal ε := by
    intro ε hε
    have h := (EMetric.cauchySeq_iff.mp hu) (ENNReal.ofReal ε)
      (ENNReal.ofReal_pos.mpr hε)
    simp only [edist_wkpTensorQuot_eq] at h
    rcases h with ⟨N, hN⟩
    exact ⟨N, fun m n hm hn => hN m hm n hn⟩
  obtain ⟨v, hv⟩ := exists_tendsto_wkpTensorQNorm_sub_of_cauchy
    (I := I) (M := M) r s k hp hp_top u hc
  exact ⟨v, tendsto_nhds_of_tendsto_edist_zero
    (fun n => (qnorm_lt_top (I := I) (M := M) r s k hp
      (qsub (I := I) (M := M) r s k p hp (u n) v)).ne) hv⟩

end Tensor
end Sobolev
end Analysis
end DifferentialGeometry

end

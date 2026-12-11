module

public import DifferentialGeometry.Analysis.Sobolev.Chart.CrossChartBounds.CrossChartAe
public import DifferentialGeometry.Analysis.Sobolev.Tensor.Chart.Wkp.Basic

@[expose] public section


noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Tensor

open DifferentialGeometry.Analysis.Integration.Measure.Family
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Geometry.Coordinates.Tensor.Components

private theorem component_le_chart_sum {A B C : Type*} [Fintype B] [Fintype C]
    (f : A → B → C → ℝ≥0∞) (a : A) (b : B) (c : C) :
    f a b c ≤ ∑' a', ∑ b', ∑ c', f a' b' c' := by
  have hc : f a b c ≤ ∑ c', f a b c' :=
    Finset.single_le_sum (f := f a b)
      (fun _ _ => zero_le) (Finset.mem_univ c)
  have hb : (∑ c', f a b c') ≤ ∑ b', ∑ c', f a b' c' :=
    Finset.single_le_sum (f := fun b' => ∑ c', f a b' c')
      (fun _ _ => zero_le) (Finset.mem_univ b)
  exact hc.trans (hb.trans (le_tsum
    (f := fun a' => ∑ b', ∑ c', f a' b' c') a))

private theorem linearMap_sum_smul_basis_eq
    {N : Type*} [AddCommMonoid N] [Module ℝ N]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (φ : N →ₗ[ℝ] ℝ)
    (b : ι → κ → N) (c : ι → κ → ℝ)
    (i₀ : ι) (j₀ : κ)
    (horth : ∀ i' j', φ (b i' j') =
      (if i₀ = i' then (1 : ℝ) else 0) * (if j' = j₀ then (1 : ℝ) else 0)) :
    φ (∑ i, ∑ j, c i j • b i j) = c i₀ j₀ := by
  classical
  rw [map_sum, Finset.sum_eq_single i₀]
  · rw [map_sum, Finset.sum_eq_single j₀]
    · rw [map_smul, smul_eq_mul, horth i₀ j₀,
        ite_eq_left rfl, ite_eq_left rfl, mul_one, mul_one]
    · intro j' _ hj'
      rw [map_smul, smul_eq_mul, horth i₀ j',
        ite_eq_left rfl, ite_eq_right hj', mul_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ j₀) h
  · intro i' _ hi'
    rw [map_sum]
    refine Finset.sum_eq_zero ?_
    intro j' _
    rw [map_smul, smul_eq_mul, horth i' j',
      ite_eq_right (Ne.symm hi'), zero_mul, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i₀) h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem wkpNorm_secComp_le
    {r s : ℕ} (k : ℕ) (p : ℝ≥0∞)
    (S : RSTensorSection I M r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) k p
        (secChartComp (I := I) (M := M) r s S α Idx Jdx)
        (chartTargetEuclid (I := I) (M := M) α) ≤
      wkpTensorNorm (I := I) (M := M) k p S := by
  exact component_le_chart_sum
    (fun β Idx' Jdx' =>
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) k p
        (secChartComp (I := I) (M := M) r s S β Idx' Jdx')
        (chartTargetEuclid (I := I) (M := M) β)) α Idx Jdx

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem secComp_cauchy
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (u : ℕ → WkpTensor (I := I) (M := M) r s k p hp)
    (h_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      wkpTensorNorm (I := I) (M := M) k p
        ((u m).1 - (u n).1) ≤ ENNReal.ofReal ε)
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) k p
        (fun y =>
          secChartComp (I := I) (M := M) r s (u m).1 α Idx Jdx y -
            secChartComp (I := I) (M := M) r s (u n).1 α Idx Jdx y)
        (chartTargetEuclid (I := I) (M := M) α) ≤ ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := h_cauchy ε hε
  refine ⟨N, ?_⟩
  intro m n hm hn
  have hcomp := wkpNorm_secComp_le (I := I) (M := M) k p
    ((u m).1 - (u n).1) α Idx Jdx
  have hle := hcomp.trans (hN m n hm hn)
  rw [secChartComp_sub (I := I) (M := M)] at hle
  exact hle

omit [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] in
theorem exists_secComp_lim
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (u : ℕ → WkpTensor (I := I) (M := M) r s k p hp)
    (h_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      wkpTensorNorm (I := I) (M := M) k p
        ((u m).1 - (u n).1) ≤ ENNReal.ofReal ε)
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ∃ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ,
      MemWkp (d := Module.finrank ℝ E) k p v
          (chartTargetEuclid (I := I) (M := M) α) ∧
        Tendsto
          (fun n => iteratedWeakSobolevNorm (d := Module.finrank ℝ E) k p
            (fun y =>
              secChartComp (I := I) (M := M) r s (u n).1 α Idx Jdx y -
                v y)
            (chartTargetEuclid (I := I) (M := M) α))
          atTop (𝓝 0) := by
  exact MemWkp.exists_limit_of_wkpNorm_cauchy
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    k p hp (fun n => (u n).2 α Idx Jdx)
    (secComp_cauchy (I := I) (M := M) r s k hp u h_cauchy α Idx Jdx)

noncomputable def secCompLimit
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (u : ℕ → WkpTensor (I := I) (M := M) r s k p hp)
    (h_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      wkpTensorNorm (I := I) (M := M) k p
        ((u m).1 - (u n).1) ≤ ENNReal.ofReal ε)
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  (exists_secComp_lim (I := I) (M := M) r s k hp u
    h_cauchy α Idx Jdx).choose

omit [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] in
theorem secCompLimit_mem
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (u : ℕ → WkpTensor (I := I) (M := M) r s k p hp)
    (h_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      wkpTensorNorm (I := I) (M := M) k p
        ((u m).1 - (u n).1) ≤ ENNReal.ofReal ε)
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    MemWkp (d := Module.finrank ℝ E) k p
      (secCompLimit (I := I) (M := M) r s k hp u
        h_cauchy α Idx Jdx)
      (chartTargetEuclid (I := I) (M := M) α) :=
  (exists_secComp_lim (I := I) (M := M) r s k hp u
    h_cauchy α Idx Jdx).choose_spec.1

omit [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] in
theorem secCompLimit_tendsto
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (u : ℕ → WkpTensor (I := I) (M := M) r s k p hp)
    (h_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      wkpTensorNorm (I := I) (M := M) k p
        ((u m).1 - (u n).1) ≤ ENNReal.ofReal ε)
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    Tendsto
      (fun n => iteratedWeakSobolevNorm (d := Module.finrank ℝ E) k p
        (fun y =>
          secChartComp (I := I) (M := M) r s (u n).1 α Idx Jdx y -
            secCompLimit (I := I) (M := M) r s k hp u
              h_cauchy α Idx Jdx y)
        (chartTargetEuclid (I := I) (M := M) α))
      atTop (𝓝 0) :=
  (exists_secComp_lim (I := I) (M := M) r s k hp u
    h_cauchy α Idx Jdx).choose_spec.2

noncomputable def secCompRep
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (u : ℕ → WkpTensor (I := I) (M := M) r s k p hp)
    (h_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      wkpTensorNorm (I := I) (M := M) k p
        ((u m).1 - (u n).1) ≤ ENNReal.ofReal ε)
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  compactRep (Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α)
    (secCompLimit (I := I) (M := M) r s k hp u
      h_cauchy α Idx Jdx)

noncomputable def secModelLimit
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (u : ℕ → WkpTensor (I := I) (M := M) r s k p hp)
    (h_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      wkpTensorNorm (I := I) (M := M) k p
        ((u m).1 - (u n).1) ≤ ENNReal.ofReal ε)
    (α : M) (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    TensorRSModel r s ℝ E :=
  ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
    ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
      secCompRep (I := I) (M := M) r s k hp u
          h_cauchy α Idx Jdx y •
        tensorChartBasisElement (E := E) r s Idx Jdx

omit [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] in
theorem secModelLimit_proj
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (u : ℕ → WkpTensor (I := I) (M := M) r s k p hp)
    (h_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      wkpTensorNorm (I := I) (M := M) k p
        ((u m).1 - (u n).1) ≤ ENNReal.ofReal ε)
    (α : M) (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    tensorChartComponentProjection (E := E) r s Idx Jdx
        (secModelLimit (I := I) (M := M) r s k hp u
          h_cauchy α y) =
      secCompRep (I := I) (M := M) r s k hp u
        h_cauchy α Idx Jdx y := by
  classical
  rw [secModelLimit]
  exact linearMap_sum_smul_basis_eq
    (φ := (tensorChartComponentProjection (E := E) r s Idx Jdx).toLinearMap)
    (b := fun i j => tensorChartBasisElement (E := E) r s i j)
    (c := fun i j =>
      secCompRep (I := I) (M := M) r s k hp u h_cauchy α i j y)
    (i₀ := Idx) (j₀ := Jdx)
    (fun i' j' =>
      DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponentProjection_basisElement (E := E) r s Idx i' Jdx j')

noncomputable def secModelPull (r s : ℕ) (α : M)
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
      TensorRSModel r s ℝ E) : RSTensorSection I M r s :=
  by
  classical
  exact fun x =>
    if hx : x ∈ (chartAt H α).source then
      (trivializationAt (TensorRSModel r s ℝ E)
        (fun z : M => TensorRSSpace r s I z) α).symmL ℝ x
          (v (toEuclidean (extChartAt I α x)))
    else 0

noncomputable def tensorLimitSec
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (u : ℕ → WkpTensor (I := I) (M := M) r s k p hp)
    (h_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      wkpTensorNorm (I := I) (M := M) k p
        ((u m).1 - (u n).1) ≤ ENNReal.ofReal ε) :
    RSTensorSection I M r s :=
  fun x =>
    ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      secModelPull (I := I) (M := M) r s α
        (secModelLimit (I := I) (M := M) r s k hp u
          h_cauchy α) x

end Tensor
end Sobolev
end Analysis
end DifferentialGeometry

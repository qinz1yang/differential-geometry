module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

@[expose] public section

open Set Filter Topology
open scoped ContDiff Manifold BigOperators

namespace DifferentialGeometry.Topology.Manifold

variable {ι E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

private theorem sum_differentiable_derivative (s : Finset ι) {f : ι → M → ℝ} {x : M}
    (hf : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ) (f i) x) :
    MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ∑ i ∈ s, f i y) x ∧
      mvfderiv I (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, mvfderiv I (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using And.intro mdifferentiableAt_const (mvfderiv_const (I := I) (0 : ℝ))
  | insert i s hi ih =>
    obtain ⟨hd, he⟩ := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    have hi' := hf i (Finset.mem_insert_self i s)
    constructor
    · convert! hi'.add hd using 1
      funext y
      simp only [Finset.sum_insert hi, Pi.add_apply]
    · simp only [Finset.sum_insert hi]
      rw [mvfderiv_fun_add hi' hd, he]

private theorem weighted_differentiable_derivative
    (ρ : SmoothPartitionOfUnity ι I M) (g : ι → M → ℝ) (i : ι) (x : M)
    (hg : x ∈ tsupport (ρ i) → MDifferentiableAt I 𝓘(ℝ) (g i) x) :
    MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ρ i y * g i y) x ∧
    ∀ v : TangentSpace I x,
      mvfderiv I (fun y ↦ ρ i y * g i y) x v =
        ρ i x * mvfderiv I (g i) x v + g i x * mvfderiv I (ρ i) x v := by
  by_cases hx : x ∈ tsupport (ρ i)
  · have hρ := (ρ i).contMDiff.mdifferentiable (by simp) x
    refine ⟨hρ.mul (hg hx), ?_⟩
    intro v
    rw [mvfderiv_fun_mul hρ (hg hx)]
    simp
  · have hρzero := notMem_tsupport_iff_eventuallyEq.mp hx
    have hprod : (fun y ↦ ρ i y * g i y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hρzero] with y hy
      simp only [hy, Pi.zero_apply, zero_mul]
    have hzero (f : M → ℝ) (hf : f =ᶠ[𝓝 x] fun _ ↦ 0) : mvfderiv I f x = 0 := by
      ext v
      change (show ℝ from mfderiv I 𝓘(ℝ) f x v) = 0
      rw [hf.mfderiv_eq, mfderiv_const]
      rfl
    refine ⟨mdifferentiableAt_const.congr_of_eventuallyEq hprod, ?_⟩
    intro v
    rw [hzero (fun y ↦ ρ i y * g i y) hprod,
      hzero (fun y ↦ ρ i y) hρzero, image_eq_zero_of_notMem_tsupport hx]
    simp

theorem mvfderiv_partition_finsum
    (ρ : SmoothPartitionOfUnity ι I M) (g : ι → M → ℝ) (x : M)
    (hg : ∀ i, x ∈ tsupport (ρ i) → MDifferentiableAt I 𝓘(ℝ) (g i) x)
    (v : TangentSpace I x) (c : ℝ) :
    mvfderiv I (fun y ↦ ∑ᶠ i, ρ i y * g i y) x v =
      (∑ᶠ i, ρ i x * mvfderiv I (g i) x v) +
      ∑ᶠ i, mvfderiv I (ρ i) x v * (g i x - c) := by
  classical
  let t := ρ.fintsupport x
  have hρ (i : ι) : MDifferentiableAt I 𝓘(ℝ) (ρ i) x :=
    (ρ i).contMDiff.mdifferentiable (by simp) x
  have heq : (fun y ↦ ∑ᶠ i, ρ i y * g i y) =ᶠ[𝓝 x]
      (fun y ↦ ∑ i ∈ t, ρ i y * g i y) := by
    filter_upwards [ρ.eventually_fintsupport_subset x] with y hy
    apply finsum_eq_sum_of_support_subset
    intro i hi
    apply hy
    rw [ρ.mem_fintsupport_iff]
    exact subset_tsupport (ρ i) (mul_ne_zero_iff.mp hi).1
  have hsum : (fun y ↦ ∑ i ∈ t, ρ i y) =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [ρ.eventually_finsupport_subset x] with y hy
    exact ρ.sum_finsupport' y (mem_univ y) hy
  have hcancel : ∑ i ∈ t, mvfderiv I (ρ i) x v = 0 := by
    have h := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L v)
      (sum_differentiable_derivative t (fun i _ ↦ hρ i)).2
    have hz : mvfderiv I (fun y ↦ ∑ i ∈ t, ρ i y) x v = 0 := by
      change (show ℝ from mfderiv I 𝓘(ℝ) (fun y ↦ ∑ i ∈ t, ρ i y) x v) = 0
      rw [hsum.mfderiv_eq, mfderiv_const]
      rfl
    simpa only [hz, sum_apply] using h.symm
  have hmain : Function.support (fun i ↦ ρ i x * mvfderiv I (g i) x v) ⊆ t := by
    intro i hi
    change i ∈ ρ.fintsupport x
    rw [ρ.mem_fintsupport_iff]
    exact subset_tsupport (ρ i) (mul_ne_zero_iff.mp hi).1
  have herror : Function.support (fun i ↦ mvfderiv I (ρ i) x v * (g i x - c)) ⊆ t := by
    intro i hi
    by_contra hit
    have hx : x ∉ tsupport (ρ i) := by
      change i ∉ ρ.fintsupport x at hit
      rw [ρ.mem_fintsupport_iff] at hit
      exact hit
    have hzero (f : M → ℝ) (hf : f =ᶠ[𝓝 x] fun _ ↦ 0) : mvfderiv I f x = 0 := by
      ext v
      change (show ℝ from mfderiv I 𝓘(ℝ) f x v) = 0
      rw [hf.mfderiv_eq, mfderiv_const]
      rfl
    have hz := hzero (fun y ↦ ρ i y) (notMem_tsupport_iff_eventuallyEq.mp hx)
    exact hi (by simp only [hz, zero_apply, zero_mul])
  have hderiv : mvfderiv I (fun y ↦ ∑ᶠ i, ρ i y * g i y) x =
      mvfderiv I (fun y ↦ ∑ i ∈ t, ρ i y * g i y) x := by
    ext w
    change (show ℝ from mfderiv I 𝓘(ℝ) (fun y ↦ ∑ᶠ i, ρ i y * g i y) x w) = _
    rw [heq.mfderiv_eq]
    rfl
  rw [hderiv, (sum_differentiable_derivative t
    (fun i _ ↦ (weighted_differentiable_derivative ρ g i x (hg i)).1)).2,
    sum_apply]
  simp_rw [(weighted_differentiable_derivative ρ g _ x (hg _)).2 v]
  rw [finsum_eq_sum_of_support_subset _ hmain, finsum_eq_sum_of_support_subset _ herror,
    Finset.sum_add_distrib]
  congr 1
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hcancel, zero_mul, sub_zero]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem abs_mvfderiv_partition_finsum_le
    (ρ : SmoothPartitionOfUnity ι I M) (g : ι → M → ℝ) (x : M)
    (hg : ∀ i, x ∈ tsupport (ρ i) → MDifferentiableAt I 𝓘(ℝ) (g i) x)
    (v : TangentSpace I x) (c L : ℝ)
    (hbound : ∀ i, ρ i x ≠ 0 → |mvfderiv I (g i) x v| ≤ L) :
    |mvfderiv I (fun y ↦ ∑ᶠ i, ρ i y * g i y) x v| ≤ L +
      ∑ i ∈ ρ.fintsupport x, |mvfderiv I (ρ i) x v| * |g i x - c| := by
  classical
  let t := ρ.fintsupport x
  have hweights : ∑ i ∈ t, ρ i x = 1 :=
    ρ.sum_finsupport' x (mem_univ x) (ρ.finsupport_subset_fintsupport x)
  have hmain : Function.support (fun i ↦ ρ i x * mvfderiv I (g i) x v) ⊆ t := by
    intro i hi
    change i ∈ ρ.fintsupport x
    rw [ρ.mem_fintsupport_iff]
    exact subset_tsupport (ρ i) (mul_ne_zero_iff.mp hi).1
  have herror : Function.support (fun i ↦ mvfderiv I (ρ i) x v * (g i x - c)) ⊆ t := by
    intro i hi
    by_contra hit
    have hx : x ∉ tsupport (ρ i) := by
      change i ∉ ρ.fintsupport x at hit
      rw [ρ.mem_fintsupport_iff] at hit
      exact hit
    have hzero (f : M → ℝ) (hf : f =ᶠ[𝓝 x] fun _ ↦ 0) : mvfderiv I f x = 0 := by
      ext v
      change (show ℝ from mfderiv I 𝓘(ℝ) f x v) = 0
      rw [hf.mfderiv_eq, mfderiv_const]
      rfl
    have hz := hzero (fun y ↦ ρ i y) (notMem_tsupport_iff_eventuallyEq.mp hx)
    exact hi (by simp only [hz, zero_apply, zero_mul])
  have hmainBound : |∑ᶠ i, ρ i x * mvfderiv I (g i) x v| ≤ L := by
    rw [finsum_eq_sum_of_support_subset _ hmain]
    calc
      _ ≤ ∑ i ∈ t, |ρ i x * mvfderiv I (g i) x v| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ t, ρ i x * L := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, abs_of_nonneg (ρ.nonneg i x)]
        by_cases hz : ρ i x = 0
        · simp only [hz, zero_mul, le_refl]
        · exact mul_le_mul_of_nonneg_left (hbound i hz) (ρ.nonneg i x)
      _ = L := by rw [← Finset.sum_mul, hweights, one_mul]
  have herrorBound : |∑ᶠ i, mvfderiv I (ρ i) x v * (g i x - c)| ≤
      ∑ i ∈ t, |mvfderiv I (ρ i) x v| * |g i x - c| := by
    rw [finsum_eq_sum_of_support_subset _ herror]
    simpa only [abs_mul] using
      Finset.abs_sum_le_sum_abs (fun i ↦ mvfderiv I (ρ i) x v * (g i x - c)) t
  rw [mvfderiv_partition_finsum ρ g x hg v c]
  exact (abs_add_le _ _).trans (add_le_add hmainBound herrorBound)

theorem mvfderiv_partition_sum [Fintype ι]
    (ρ : SmoothPartitionOfUnity ι I M) (g : ι → M → ℝ) (x : M)
    (hg : ∀ i, x ∈ tsupport (ρ i) → MDifferentiableAt I 𝓘(ℝ) (g i) x)
    (v : TangentSpace I x) (c : ℝ) :
    mvfderiv I (fun y ↦ ∑ i, ρ i y * g i y) x v =
      (∑ i, ρ i x * mvfderiv I (g i) x v) +
      ∑ i, mvfderiv I (ρ i) x v * (g i x - c) := by
  simpa only [finsum_eq_sum_of_fintype] using mvfderiv_partition_finsum ρ g x hg v c

theorem mvfderiv_partition_sum_pos_of_error_lt [Fintype ι]
    (ρ : SmoothPartitionOfUnity ι I M) (g : ι → M → ℝ) (x : M)
    (hg : ∀ i, x ∈ tsupport (ρ i) → MDifferentiableAt I 𝓘(ℝ) (g i) x)
    (v : TangentSpace I x) (c κ : ℝ)
    (hmain : ∀ i, ρ i x ≠ 0 → κ ≤ mvfderiv I (g i) x v)
    (herror : (∑ i, |mvfderiv I (ρ i) x v| * |g i x - c|) < κ) :
    0 < mvfderiv I (fun y ↦ ∑ i, ρ i y * g i y) x v := by
  have hsum : ∑ i, ρ i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)
  have hmain' : κ ≤ ∑ i, ρ i x * mvfderiv I (g i) x v := by
    calc
      κ = (∑ i, ρ i x) * κ := by rw [hsum, one_mul]
      _ = ∑ i, ρ i x * κ := Finset.sum_mul ..
      _ ≤ _ := Finset.sum_le_sum (by
        intro i _
        by_cases hi : ρ i x = 0
        · simp only [hi, zero_mul, le_refl]
        · exact mul_le_mul_of_nonneg_left (hmain i hi) (ρ.nonneg i x))
  have herr : |∑ i, mvfderiv I (ρ i) x v * (g i x - c)| ≤
      ∑ i, |mvfderiv I (ρ i) x v| * |g i x - c| := by
    simpa only [abs_mul] using
      Finset.abs_sum_le_sum_abs (fun i ↦ mvfderiv I (ρ i) x v * (g i x - c)) Finset.univ
  rw [mvfderiv_partition_sum ρ g x hg v c]
  have h := neg_abs_le (∑ i, mvfderiv I (ρ i) x v * (g i x - c))
  linarith

theorem mfderiv_partition_sum_ne_zero_of_error_lt [Fintype ι]
    (ρ : SmoothPartitionOfUnity ι I M) (g : ι → M → ℝ) (x : M)
    (hg : ∀ i, x ∈ tsupport (ρ i) → MDifferentiableAt I 𝓘(ℝ) (g i) x)
    (v : TangentSpace I x) (c κ : ℝ)
    (hmain : ∀ i, ρ i x ≠ 0 → κ ≤ mvfderiv I (g i) x v)
    (herror : (∑ i, |mvfderiv I (ρ i) x v| * |g i x - c|) < κ) :
    mfderiv I 𝓘(ℝ) (fun y ↦ ∑ i, ρ i y * g i y) x ≠ 0 := by
  intro hzero
  have hpos := mvfderiv_partition_sum_pos_of_error_lt ρ g x hg v c κ hmain herror
  simp [mvfderiv, hzero] at hpos

end DifferentialGeometry.Topology.Manifold

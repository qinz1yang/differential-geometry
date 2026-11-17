module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis

theorem exists_contMDiff_regularLevel_extension {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [NormalSpace M]
    [SigmaCompactSpace M] (U : TopologicalSpace.Opens M)
    (_hU : (U : Set M) ⊆ I.interior M) (f : M → ℝ) (c : ℝ)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hreg : ∀ x ∈ U, f x = c → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0)
    (hK : IsCompact {x | x ∈ U ∧ f x ≤ c}) :
    ∃ F, ContMDiff I 𝓘(ℝ, ℝ) ∞ F ∧
      (∀ x, F x = c → mfderiv I 𝓘(ℝ, ℝ) F x ≠ 0) ∧
      (∀ x, F x ≤ c ↔ x ∈ U ∧ f x ≤ c) ∧
      (∀ x, x ∈ U → f x ≤ c → F =ᶠ[𝓝 x] f) := by
  have hd : Disjoint (U : Set M)ᶜ {x | x ∈ U ∧ f x ≤ c} :=
    disjoint_left.mpr fun x hx hx' => hx hx'.1
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I (n := ⊤)
    U.isOpen.isClosed_compl hK.isClosed hd
  let F : M → ℝ := fun x => χ x * f x + (1 - χ x) * (c + 1)
  have hχK : ∀ x, x ∈ U → f x ≤ c → ∀ᶠ y in 𝓝 x, χ y = 1 := fun x hxU hfx =>
    hχ1.filter_mono (nhds_le_nhdsSet (show x ∈ {x | x ∈ U ∧ f x ≤ c} from ⟨hxU, hfx⟩))
  have hFK : ∀ x, x ∈ U → f x ≤ c → F =ᶠ[𝓝 x] f := fun x hxU hfx =>
    (hχK x hxU hfx).mono fun y hy => by simp only [F, hy, one_mul, sub_self, zero_mul, add_zero]
  have hFeqK : ∀ x, x ∈ U → f x ≤ c → F x = f x := fun x hxU hfx => (hFK x hxU hfx).self_of_nhds
  have hmemK : ∀ x, F x ≤ c → x ∈ U ∧ f x ≤ c := by
    intro x hx
    by_contra h
    apply (not_lt.mpr hx)
    by_cases hxU : x ∈ U
    · have hfx : c < f x := lt_of_not_ge fun h' => h ⟨hxU, h'⟩
      obtain ⟨h0, h1⟩ := hχI x
      rcases h1.lt_or_eq with hlt | heq
      · nlinarith [mul_nonneg h0 (sub_nonneg.mpr hfx.le)]
      · simp only [F, heq, one_mul, sub_self, zero_mul, add_zero]
        exact hfx
    · have h0 : χ x = 0 := hχ0.self_of_nhdsSet x hxU
      simp only [F, h0, zero_mul, sub_zero, one_mul, zero_add]
      linarith
  have hle : ∀ x, F x ≤ c ↔ (x ∈ U ∧ f x ≤ c) := fun x =>
    ⟨hmemK x, fun h => (hFeqK x h.1 h.2).symm ▸ h.2⟩
  have hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => χ x * f x) := by
    intro x
    by_cases hxU : x ∈ U
    · exact (χ.contMDiff x).mul (hf.contMDiffAt (U.isOpen.mem_nhds hxU))
    · have hloc : (fun _ : M => (0 : ℝ)) =ᶠ[𝓝 x] fun y => χ y * f y :=
        (hχ0.filter_mono (nhds_le_nhdsSet hxU)).mono fun y hy => by
          simp only [hy, zero_mul]
      exact contMDiffAt_const.congr_of_eventuallyEq hloc.symm
  have hFs : ContMDiff I 𝓘(ℝ, ℝ) ∞ F :=
    hsm.add ((contMDiff_const.sub χ.contMDiff).mul contMDiff_const)
  refine ⟨F, hFs, ?_, hle, hFK⟩
  · intro x hx
    obtain ⟨hxU, hfx⟩ := hmemK x hx.le
    rw [(hFK x hxU hfx).mfderiv_eq]
    exact hreg x hxU ((hFeqK x hxU hfx).symm.trans hx)

section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

theorem contMDiff_indicator_of_eq_zero {O T : Set M} {f : M → ℝ} (hO : IsOpen O)
    (hT : IsClosed T) (hTO : T ⊆ O) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hzero : ∀ x ∈ O, x ∉ T → f x = 0) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (O.indicator f) := by
  have hsupp : tsupport (O.indicator f) ⊆ T := by
    apply closure_minimal _ hT
    intro x hx
    by_contra hxT
    by_cases hxO : x ∈ O
    · exact hx (by rw [indicator_of_mem hxO]; exact hzero x hxO hxT)
    · exact hx (indicator_of_notMem hxO _)
  apply contMDiff_of_tsupport
  intro x hx
  have hxO : x ∈ O := hTO (hsupp hx)
  apply (hf x).congr_of_eventuallyEq
  filter_upwards [hO.mem_nhds hxO] with y hy
  exact indicator_of_mem hy _

end

end DifferentialGeometry.Analysis

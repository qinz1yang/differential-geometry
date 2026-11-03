module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.Algebra.Structures

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Integration
namespace Measure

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

end Measure
end Integration
end Analysis
end DifferentialGeometry

end

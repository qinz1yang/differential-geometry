module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Real
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Tactic.Linarith
public import DifferentialGeometry.Topology.Manifold.RegularLevel.HalfSpaceSliceCharts
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphTrans
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [CompactSpace M] [T2Space M]

omit [T2Space M] in
theorem exists_boundaryPoint_mem_component_of_sublevel
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (_hnonneg : ∀ x, 0 ≤ f x) (_h0 : ∀ x, f x = 0 ↔ I.IsBoundaryPoint x)
    {ℓ : ℝ} (_hℓ : 0 < ℓ)
    (hreg : ∀ x, I.IsInteriorPoint x → f x ≤ ℓ →
      mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0)
    (x : M) (hx : f x ≤ ℓ) :
    ∃ y ∈ connectedComponentIn {x | f x ≤ ℓ} x, I.IsBoundaryPoint y := by
  let S : Set M := {z | f z ≤ ℓ}
  let C : Set M := connectedComponentIn S x
  have hxS : x ∈ S := hx
  have hxC : x ∈ C := mem_connectedComponentIn hxS
  have hCS : C ⊆ S := connectedComponentIn_subset S x
  have hSclosed : IsClosed S := isClosed_le hf.continuous continuous_const
  have hCclosed : IsClosed C := by
    change IsClosed (connectedComponentIn S x)
    rw [connectedComponentIn_eq_image hxS]
    exact hSclosed.isClosedMap_subtype_val _ isClosed_connectedComponent
  have hCcompact : IsCompact C := hCclosed.isCompact
  obtain ⟨y, hyC, hymin⟩ := hCcompact.exists_isMinOn ⟨x, hxC⟩ hf.continuous.continuousOn
  have hyle : f y ≤ ℓ := hCS hyC
  by_contra hb
  have hyb : ¬ I.IsBoundaryPoint y := fun h => hb ⟨y, hyC, h⟩
  have hyint : I.IsInteriorPoint y := (I.isInteriorPoint_iff_not_isBoundaryPoint y).mpr hyb
  have hderiv : mfderiv I 𝓘(ℝ, ℝ) f y ≠ 0 := hreg y hyint hyle
  have hex : ∃ v, mfderiv I 𝓘(ℝ, ℝ) f y v ≠ 0 := by
    by_contra h
    apply hderiv
    ext v
    by_contra hv
    exact h ⟨v, hv⟩
  obtain ⟨v, hv⟩ := hex
  let F := NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) (f y)
  let c : ℝ := F (mfderiv I 𝓘(ℝ, ℝ) f y v)
  have hc : c ≠ 0 := by
    intro h
    apply hv
    exact F.injective (by simpa [c, F] using h)
  have hsurj : Function.Surjective (mfderiv I 𝓘(ℝ, ℝ) f y) := by
    intro b
    let b' : ℝ := F b
    refine ⟨(b' / c) • v, ?_⟩
    apply F.injective
    rw [map_smul, map_smul, smul_eq_mul, div_mul_cancel₀ b' hc]
  obtain ⟨θ, hyθ, hθfirst, hθy⟩ :=
    DifferentialGeometry.Manifold.RegularLevel.exists_interior_submersion_coordinates
      (I := I) (Q := f) hf hyint hsurj
  obtain ⟨ε, hε, hεball⟩ := Metric.isOpen_iff.mp θ.open_target (θ y) (θ.map_source hyθ)
  let z₀ : ℝ × (Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ) → ℝ) := (f y - ε / 2, 0)
  let B : Set (ℝ × (Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ) → ℝ)) :=
    Metric.ball (θ y) ε ∩ {z | z.1 ≤ ℓ}
  have hz₀ball : z₀ ∈ Metric.ball (θ y) ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hθy1 : (θ y).1 = f y := hθfirst y hyθ
    have hsub : z₀ - θ y = (-(ε / 2), 0) := by
      ext <;> simp [z₀, hθy1, hθy]
    have hnorm : ‖z₀ - θ y‖ = ε / 2 := by
      rw [hsub, Prod.norm_def, norm_zero, max_eq_left (by positivity)]
      rw [Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : 0 < ε / 2)]
    rw [hnorm]
    linarith
  have hz₀le : z₀.1 ≤ ℓ := by
    change f y - ε / 2 ≤ ℓ
    linarith
  have hθyB : θ y ∈ B := by
    refine ⟨Metric.mem_ball_self hε, ?_⟩
    simpa [hθfirst y hyθ] using hyle
  have hBconv : Convex ℝ B := by
    refine (convex_ball (θ y) ε).inter ?_
    have hlin : IsLinearMap ℝ (fun z : ℝ × (Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ) → ℝ) => z.1) :=
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    exact convex_halfSpace_le hlin ℓ
  have hBpre : IsPreconnected (θ.symm '' B) :=
    hBconv.isPreconnected.image _
      (θ.symm.toOpenPartialHomeomorph.continuousOn.mono fun z hz => hεball hz.1)
  have hBsub : θ.symm '' B ⊆ S := by
    rintro _ ⟨z, hzB, rfl⟩
    have hzt : z ∈ θ.target := hεball hzB.1
    have hzsrc : θ.symm z ∈ θ.source := θ.map_target hzt
    change f (θ.symm z) ≤ ℓ
    rw [← hθfirst _ hzsrc, PartialDiffeomorph.apply_symm_apply θ hzt]
    exact hzB.2
  have hyImg : y ∈ θ.symm '' B := ⟨θ y, hθyB, PartialDiffeomorph.symm_apply_apply θ hyθ⟩
  have hsubC : θ.symm '' B ⊆ C := by
    rw [show C = connectedComponentIn S y from connectedComponentIn_eq hyC]
    exact hBpre.subset_connectedComponentIn hyImg hBsub
  have hz₀C : θ.symm z₀ ∈ C := hsubC ⟨z₀, ⟨hz₀ball, hz₀le⟩, rfl⟩
  have hz₀t : z₀ ∈ θ.target := hεball hz₀ball
  have hz₀src : θ.symm z₀ ∈ θ.source := θ.map_target hz₀t
  have hz₀f : f (θ.symm z₀) = z₀.1 := by
    rw [← hθfirst _ hz₀src]
    exact congrArg Prod.fst (PartialDiffeomorph.apply_symm_apply θ hz₀t)
  have hlt : f (θ.symm z₀) < f y := by
    rw [hz₀f]
    change f y - ε / 2 < f y
    linarith
  exact (not_lt_of_ge (hymin (a := θ.symm z₀) hz₀C)) hlt

end DifferentialGeometry.Topology.Manifold

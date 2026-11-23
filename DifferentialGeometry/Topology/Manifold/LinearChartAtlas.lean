module

public import DifferentialGeometry.Topology.Manifold.LinearChartSubmanifold

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.Manifold

variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {ι : Type*}

theorem linearChart_mem_maximalAtlas (W : Set H) (κ : ι → H →L[ℝ] E) (φ : ι → E → H)
    (O : ι → Set H) (r : ℝ) (hO : ∀ i, IsOpen (O i)) (hφs : ∀ i, ContDiffOn ℝ ∞ (φ i) (ball 0 r))
    (hφ : ∀ i, ∀ b ∈ ball (0 : E) r, φ i b ∈ W ∩ O i ∧ κ i (φ i b) = b)
    (hκ : ∀ i, ∀ y ∈ W ∩ O i, κ i y ∈ ball (0 : E) r ∧ φ i (κ i y) = y)
    (hcov : W ⊆ ⋃ i, O i) (i : ι) (y₀ : W) :
    let _ := continuousLinearChartedSpace W κ φ O r hO hφs hφ hκ hcov
    continuousLinearChart W (κ i) (φ i) (O i) r (hO i) (hφs i).continuousOn (hφ i) (hκ i) y₀ ∈
      IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ W := by
  dsimp only
  let _ := continuousLinearChartedSpace W κ φ O r hO hφs hφ hκ hcov
  rw [IsManifold.mem_maximalAtlas_iff]
  intro e' he'
  change e' ∈ range (continuousLinearChartAt W κ φ O r hO hφs hφ hκ hcov) at he'
  obtain ⟨y, rfl⟩ := he'
  have aux : ∀ (j i' : ι) (z y₁ : W),
      ContDiffOn ℝ ∞ (⇑((continuousLinearChart W (κ j) (φ j) (O j) r (hO j) (hφs j).continuousOn
          (hφ j) (hκ j) z).symm ≫ₕ continuousLinearChart W (κ i') (φ i') (O i') r (hO i')
          (hφs i').continuousOn (hφ i') (hκ i') y₁))
        ((continuousLinearChart W (κ j) (φ j) (O j) r (hO j) (hφs j).continuousOn
          (hφ j) (hκ j) z).symm ≫ₕ continuousLinearChart W (κ i') (φ i') (O i') r (hO i')
          (hφs i').continuousOn (hφ i') (hκ i') y₁).source := by
    intro j i' z y₁
    refine ((κ i').contDiff.comp_contDiffOn
      ((hφs j).mono fun b hb => ?_)).congr fun b hb => ?_
    · exact hb.1
    · have hb' : b ∈ ball (0 : E) r := hb.1
      change κ i' (((continuousLinearChart W (κ j) (φ j) (O j) r (hO j) (hφs j).continuousOn
        (hφ j) (hκ j) z).symm b : W) : H) = κ i' (φ j b)
      exact congrArg (κ i') (show ((continuousLinearChart W (κ j) (φ j) (O j) r (hO j)
          (hφs j).continuousOn (hφ j) (hκ j) z).symm b : H) = φ j b from by
        classical
        change ((if hb : b ∈ ball (0 : E) r then
          (⟨φ j b, (hφ j b hb).1.1⟩ : W) else z) : W).1 = φ j b
        rw [dite_eq_left hb'])
  have hprop : ∀ (f : OpenPartialHomeomorph E E),
      ContDiffOn ℝ ∞ (⇑f) f.source → (contDiffPregroupoid ∞ 𝓘(ℝ, E)).property f f.source := by
    intro f hf
    change ContDiffOn ℝ ∞ (𝓘(ℝ, E) ∘ f ∘ (𝓘(ℝ, E)).symm) _
    simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
      Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ] using hf
  have hmem : ∀ (j i' : ι) (z y₁ : W),
      ((continuousLinearChart W (κ j) (φ j) (O j) r (hO j) (hφs j).continuousOn
          (hφ j) (hκ j) z).symm ≫ₕ continuousLinearChart W (κ i') (φ i') (O i') r (hO i')
          (hφs i').continuousOn (hφ i') (hκ i') y₁) ∈ contDiffGroupoid ∞ 𝓘(ℝ, E) := by
    intro j i' z y₁
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    refine ⟨hprop _ (aux j i' z y₁), ?_⟩
    have hs : ((continuousLinearChart W (κ j) (φ j) (O j) r (hO j) (hφs j).continuousOn
          (hφ j) (hκ j) z).symm ≫ₕ continuousLinearChart W (κ i') (φ i') (O i') r (hO i')
          (hφs i').continuousOn (hφ i') (hκ i') y₁).symm =
        ((continuousLinearChart W (κ i') (φ i') (O i') r (hO i')
          (hφs i').continuousOn (hφ i') (hκ i') y₁).symm ≫ₕ continuousLinearChart W (κ j) (φ j) (O j)
          r (hO j) (hφs j).continuousOn (hφ j) (hκ j) z) := by
      rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
    refine hprop _ ?_
    rw [hs]
    exact aux i' j y₁ z
  exact ⟨hmem i _ y₀ y, hmem _ i y y₀⟩

section Maps

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M]

theorem contMDiffAt_of_val (W : Set H) (κ : ι → H →L[ℝ] E) (φ : ι → E → H) (O : ι → Set H)
    (r : ℝ) (hO : ∀ i, IsOpen (O i)) (hφs : ∀ i, ContDiffOn ℝ ∞ (φ i) (ball 0 r))
    (hφ : ∀ i, ∀ b ∈ ball (0 : E) r, φ i b ∈ W ∩ O i ∧ κ i (φ i b) = b)
    (hκ : ∀ i, ∀ y ∈ W ∩ O i, κ i y ∈ ball (0 : E) r ∧ φ i (κ i y) = y)
    (hcov : W ⊆ ⋃ i, O i) (F : M → W) (x : M) (hc : ContinuousAt F x)
    (hF : ContMDiffAt I 𝓘(ℝ, H) ∞ (fun z => (F z : H)) x) :
    let _ := continuousLinearChartedSpace W κ φ O r hO hφs hφ hκ hcov
    ContMDiffAt I 𝓘(ℝ, E) ∞ F x := by
  dsimp only
  let _ := continuousLinearChartedSpace W κ φ O r hO hφs hφ hκ hcov
  rw [contMDiffAt_iff_target]
  refine ⟨hc, ?_⟩
  have h1 : ContMDiffAt I 𝓘(ℝ, E) ∞
      (fun z => κ (continuousLinearChartIndex W O hcov (F x)) (F z : H)) x :=
    ((κ (continuousLinearChartIndex W O hcov (F x))).contDiff.contMDiff.contMDiffAt).comp x hF
  exact h1

theorem contMDiff_of_val (W : Set H) (κ : ι → H →L[ℝ] E) (φ : ι → E → H) (O : ι → Set H)
    (r : ℝ) (hO : ∀ i, IsOpen (O i)) (hφs : ∀ i, ContDiffOn ℝ ∞ (φ i) (ball 0 r))
    (hφ : ∀ i, ∀ b ∈ ball (0 : E) r, φ i b ∈ W ∩ O i ∧ κ i (φ i b) = b)
    (hκ : ∀ i, ∀ y ∈ W ∩ O i, κ i y ∈ ball (0 : E) r ∧ φ i (κ i y) = y)
    (hcov : W ⊆ ⋃ i, O i) (F : M → W) (hF : ContMDiff I 𝓘(ℝ, H) ∞ (fun z => (F z : H))) :
    let _ := continuousLinearChartedSpace W κ φ O r hO hφs hφ hκ hcov
    ContMDiff I 𝓘(ℝ, E) ∞ F := by
  dsimp only
  let _ := continuousLinearChartedSpace W κ φ O r hO hφs hφ hκ hcov
  have hc : Continuous F :=
    Topology.IsInducing.subtypeVal.continuous_iff.mpr hF.continuous
  exact fun x => contMDiffAt_of_val W κ φ O r hO hφs hφ hκ hcov F x hc.continuousAt (hF x)

theorem surjective_mfderiv_of_chart (W : Set H) (κ : ι → H →L[ℝ] E) (φ : ι → E → H)
    (O : ι → Set H) (r : ℝ) (hO : ∀ i, IsOpen (O i)) (hφs : ∀ i, ContDiffOn ℝ ∞ (φ i) (ball 0 r))
    (hφ : ∀ i, ∀ b ∈ ball (0 : E) r, φ i b ∈ W ∩ O i ∧ κ i (φ i b) = b)
    (hκ : ∀ i, ∀ y ∈ W ∩ O i, κ i y ∈ ball (0 : E) r ∧ φ i (κ i y) = y)
    (hcov : W ⊆ ⋃ i, O i) (F : M → W) (x : M) (i : ι) (hx : (F x : H) ∈ O i)
    (hFs : let _ := continuousLinearChartedSpace W κ φ O r hO hφs hφ hκ hcov
      ContMDiffAt I 𝓘(ℝ, E) ∞ F x)
    (hsur : Function.Surjective (mfderiv I 𝓘(ℝ, E) (fun z => κ i (F z : H)) x)) :
    let _ := continuousLinearChartedSpace W κ φ O r hO hφs hφ hκ hcov
    Function.Surjective (mfderiv I 𝓘(ℝ, E) F x) := by
  dsimp only at hFs ⊢
  let _ := continuousLinearChartedSpace W κ φ O r hO hφs hφ hκ hcov
  let _ : IsManifold 𝓘(ℝ, E) ∞ W := continuousLinearIsManifold W κ φ O r hO hφs hφ hκ hcov
  let c := continuousLinearChart W (κ i) (φ i) (O i) r (hO i) (hφs i).continuousOn (hφ i) (hκ i) (F x)
  have hmax := linearChart_mem_maximalAtlas W κ φ O r hO hφs hφ hκ hcov i (F x)
  dsimp only at hmax
  have hcd : c.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hmax).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hmax).mdifferentiableOn (by simp)⟩
  have hxs : F x ∈ c.source := hx
  have hbij := hcd.mfderiv_bijective hxs
  have hcF : (fun z => κ i (F z : H)) = c ∘ F := rfl
  have hdc : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c (F x) := hcd.mdifferentiableAt hxs
  have hd : mfderiv I 𝓘(ℝ, E) (c ∘ F) x =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (F x)).comp (mfderiv I 𝓘(ℝ, E) F x) :=
    mfderiv_comp x hdc (hFs.mdifferentiableAt (by simp))
  rw [hcF, hd] at hsur
  intro t
  obtain ⟨u, hu⟩ := hsur (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (F x) t)
  exact ⟨u, hbij.1 hu⟩


theorem contMDiffAt_of_linear_charts {E H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H' M] {H E₁ : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {W : Set H}
    [ChartedSpace E₁ W] (hchart : ∀ y : W, ∃ k : H →L[ℝ] E₁, ∀ z : W, chartAt E₁ y z = k z.1)
    {F : M → W} {x : M} (hc : ContinuousAt F x)
    (hv : ContMDiffAt I 𝓘(ℝ, H) ∞ (fun q => (F q : H)) x) :
    ContMDiffAt I 𝓘(ℝ, E₁) ∞ F x := by
  rw [contMDiffAt_iff_target]
  refine ⟨hc, ?_⟩
  obtain ⟨k, hk⟩ := hchart (F x)
  have h : (extChartAt 𝓘(ℝ, E₁) (F x)) ∘ F = fun q => k (F q).1 := by
    funext q
    simp [extChartAt, hk]
  rw [h]
  exact k.contMDiff.contMDiffAt.comp x hv

end Maps

end DifferentialGeometry.Topology.Manifold

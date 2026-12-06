module

public import DifferentialGeometry.Analysis.InnerProductSpace.BilinearConormalStability
public import DifferentialGeometry.Geometry.Metric.Comparison.BufferedEmbedding

public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Metric.Comparison

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T3Space N]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]


omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [CompleteSpace M]
  [T3Space N] [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem transverse_core_outward (gN : SmoothRiemannianMetric I N)
    (g : SmoothRiemannianMetric I M) (j : PartialDiffeomorph I I N M ∞) {DN : Set N}
    (hDNsrc : DN ⊆ j.source) {x : N} (hxs : x ∈ j.source) {U : Set N} (hU : IsOpen U)
    (hxU : x ∈ U) {v : N → ℝ} (hv : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ v U)
    (hdef : DN ∩ U = {z | v z ≤ 0} ∩ U) {η : M → ℝ}
    (hη : MDifferentiableAt I 𝓘(ℝ, ℝ) η (j x)) {δ σ m : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hlowδ : ∀ w : TangentSpace I x, (1 - δ) * gN.inner x w w ≤
      g.inner (j x) (mfderiv I I (j : N → M) x w) (mfderiv I I (j : N → M) x w))
    (hupδ : ∀ w : TangentSpace I x,
      g.inner (j x) (mfderiv I I (j : N → M) x w) (mfderiv I I (j : N → M) x w) ≤
        (1 + δ) * gN.inner x w w)
    (hmpos : 0 < m) (hmv : m ≤ √(gN.inner x (gradientFun (I := I) gN v x)
      (gradientFun (I := I) gN v x)))
    (herror : ∀ w : TangentSpace I x,
      |mvfderiv (I := I) (fun z => η (j z)) x w - mvfderiv (I := I) v x w| ≤
        σ * √(gN.inner x w w))
    (hbudget : σ < (1 - δ) / (1 + δ) * m) :
    ∃ U' : Set M, IsOpen U' ∧ j x ∈ U' ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => v (j.symm y)) U' ∧
      ((j : N → M) '' DN) ∩ U' = {y | v (j.symm y) ≤ 0} ∩ U' ∧
      0 < mvfderiv (I := I) (fun y => v (j.symm y)) (j x) (gradientFun (I := I) g η (j x)) := by
  set U' : Set M := (j : N → M) '' (U ∩ j.source) with hU'def
  have hU'o : IsOpen U' :=
    j.toOpenPartialHomeomorph.isOpen_image_of_subset_source (hU.inter j.open_source)
      inter_subset_right
  have hU'tgt : U' ⊆ j.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact j.map_source' hz.2
  have hjx : j x ∈ U' := ⟨x, ⟨hxU, hxs⟩, rfl⟩
  have hli : ∀ z ∈ j.source, (j.symm : M → N) (j z) = z := fun z hz => j.left_inv hz
  have hsymmU : ∀ y ∈ U', j.symm y ∈ U ∧ j.symm y ∈ j.source := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hli z hz.2]
    exact hz
  have hsm : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => v (j.symm y)) U' := by
    intro y hy
    have hyt := hU'tgt hy
    have h1 : ContMDiffAt I I ∞ (j.symm : M → N) y :=
      (j.contMDiffOn_invFun y hyt).contMDiffAt (j.open_target.mem_nhds hyt)
    have h2 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ v (j.symm y) :=
      hv.contMDiffAt (hU.mem_nhds (hsymmU y hy).1)
    exact (h2.comp y h1).contMDiffWithinAt
  have hset : ((j : N → M) '' DN) ∩ U' = {y | v (j.symm y) ≤ 0} ∩ U' := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      have hzU : z ∈ U := by
        obtain ⟨z', hz', hz'eq⟩ := hy
        have := j.injOn hz'.2 (hDNsrc hz) hz'eq
        rw [← this]; exact hz'.1
      refine ⟨?_, hy⟩
      change v (j.symm (j z)) ≤ 0
      rw [hli z (hDNsrc hz)]
      have hmem : z ∈ {z | v z ≤ 0} ∩ U := by rw [← hdef]; exact ⟨hz, hzU⟩
      exact hmem.1
    · rintro ⟨hy, hyU⟩
      obtain ⟨hzU, hzs⟩ := hsymmU y hyU
      have hzD : j.symm y ∈ DN := by
        have hmem : j.symm y ∈ DN ∩ U := by rw [hdef]; exact ⟨hy, hzU⟩
        exact hmem.1
      exact ⟨⟨j.symm y, hzD, j.right_inv (hU'tgt hyU)⟩, hyU⟩
  refine ⟨U', hU'o, hjx, hsm, hset, ?_⟩
  have hjxt : j x ∈ j.target := j.map_source' hxs
  have hjd : MDifferentiableAt I I (j : N → M) x :=
    ((j.contMDiffOn_toFun x hxs).contMDiffAt (j.open_source.mem_nhds hxs)).mdifferentiableAt
      (by simp)
  have hjsd : MDifferentiableAt I I (j.symm : M → N) (j x) :=
    ((j.contMDiffOn_invFun (j x) hjxt).contMDiffAt
      (j.open_target.mem_nhds hjxt)).mdifferentiableAt (by simp)
  have hvd : MDifferentiableAt I 𝓘(ℝ, ℝ) v x :=
    (hv.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)
  have hjsx : j.symm (j x) = x := j.left_inv hxs
  set G := gradientFun (I := I) g η (j x) with hGdef
  set w : TangentSpace I x := mfderiv I I (j.symm : M → N) (j x) G with hwdef
  have hchain0 : mfderiv I I (j : N → M) (j.symm (j x))
      (mfderiv I I (j.symm : M → N) (j x) G) = G := by
    have heq : (j : N → M) ∘ (j.symm : M → N) =ᶠ[𝓝 (j x)] id := by
      filter_upwards [j.open_target.mem_nhds hjxt] with q hq
      exact j.right_inv hq
    have hh := (mfderiv_comp (j x) (by rw [hjsx]; exact hjd) hjsd).symm.trans heq.mfderiv_eq
    have hw := DFunLike.congr_fun hh G
    simp only [mfderiv_id] at hw
    exact hw
  have hchain : mfderiv I I (j : N → M) x w = G := by
    have h0 := hchain0
    rwa [hjsx] at h0
  let β : TangentSpace I x →L[ℝ] ℝ := mvfderiv (I := I) v x
  let ξ : TangentSpace I x →L[ℝ] ℝ := mvfderiv (I := I) (fun z => η (j z)) x
  let Hf : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    ((g.inner (j x) : E →L[ℝ] E →L[ℝ] ℝ).bilinearComp
      (mfderiv I I (j : N → M) x : E →L[ℝ] E) (mfderiv I I (j : N → M) x : E →L[ℝ] E) :
      E →L[ℝ] E →L[ℝ] ℝ)
  have hHf : ∀ a c, Hf a c =
      g.inner (j x) (mfderiv I I (j : N → M) x a) (mfderiv I I (j : N → M) x c) := fun _ _ => rfl
  have hξ : ∀ c, ξ c = mvfderiv (I := I) η (j x) (mfderiv I I (j : N → M) x c) := by
    intro c
    change NormedSpace.fromTangentSpace (η (j x)) (mfderiv I 𝓘(ℝ, ℝ) (η ∘ (j : N → M)) x c) =
      NormedSpace.fromTangentSpace (η (j x)) (mfderiv I 𝓘(ℝ, ℝ) η (j x)
        (mfderiv I I (j : N → M) x c))
    rw [mfderiv_comp x hη hjd]
    rfl
  have hw : Hf w = ξ := by
    ext c
    rw [hHf, hchain, hξ, hGdef, inner_gradientFun]
  have hb : gN.inner x (gradientFun (I := I) gN v x) = β := by
    ext c
    exact inner_gradientFun (I := I) gN v x c
  have hpos := SmoothRiemannianMetric.conormal_apply_pos gN x Hf
    (fun a c => by rw [hHf, hHf, g.symm]) hδ hδ1 (fun c => by rw [hHf]; exact hlowδ c)
    (fun c => by rw [hHf]; exact hupδ c) β ξ hb hw hmpos hmv (fun c => herror c) hbudget
  have hfinal : mvfderiv (I := I) (fun y => v (j.symm y)) (j x) G = β w := by
    change NormedSpace.fromTangentSpace (v (j.symm (j x)))
        (mfderiv I 𝓘(ℝ, ℝ) (v ∘ (j.symm : M → N)) (j x) G) =
      NormedSpace.fromTangentSpace (v x) (mfderiv I 𝓘(ℝ, ℝ) v x w)
    rw [mfderiv_comp (j x) (by rw [hjsx]; exact hvd) hjsd]
    have key : ∀ y : N, y = x → ∀ L : TangentSpace I (j x) →L[ℝ] TangentSpace I y,
        NormedSpace.fromTangentSpace (v y) (((mfderiv I 𝓘(ℝ, ℝ) v y).comp L) G) =
          NormedSpace.fromTangentSpace (v x) (mfderiv I 𝓘(ℝ, ℝ) v x (L G)) := by
      intro y hy L
      subst hy
      rfl
    exact key _ hjsx _
  rw [hfinal]
  exact hpos

end DifferentialGeometry.Geometry.Metric.Comparison

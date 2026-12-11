module

public import DifferentialGeometry.Geometry.Exponential.FiniteMetric.SmoothAgreement
public import DifferentialGeometry.Geometry.Metric.SmoothTangentScaling
public import DifferentialGeometry.Geometry.Metric.ParameterTangentMap
public import Mathlib.Analysis.CStarAlgebra.Classes

public section

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [T2Space M] [IsManifold J ∞ N] in
private theorem mfderiv_parameter_time_general
    {A : ℝ × N → M} {t : ℝ} {x : N}
    (hA : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) I A (t, x)) (v : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I (fun r => A (r, x)) t v =
      mfderiv (𝓘(ℝ, ℝ).prod J) I A (t, x) (v, 0) := by
  have h := mfderiv_comp t hA
    (mdifferentiableAt_id.prodMk mdifferentiableAt_const :
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) (fun r : ℝ => (r, x)) t)
  dsimp only [id] at h
  rw [mfderiv_prod_left] at h
  exact congrArg (fun L => L v) h

omit [NeZero (Module.finrank ℝ E)] [IsManifold J ∞ N] in
theorem exists_normalGeodesicFamily_of_contMDiff
    (g : SmoothRiemannianMetric I M) (U : N → M)
    (ν : ∀ q : N, TangentSpace I (U q))
    (hν : ContMDiff J I.tangent ∞
      (fun q : N => (⟨U q, ν q⟩ : TangentBundle I M)))
    (φ : N → ℝ) (hφ : ContMDiff J 𝓘(ℝ, ℝ) ∞ φ) :
    ∃ (F : ℝ × N → M) (V : Set (ℝ × N)), IsOpen V ∧
      (∀ q : N, ((0 : ℝ), q) ∈ V) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod J) I ∞ F V ∧
      (∀ q : N, F (0, q) = U q) ∧
      (∀ q : N,
        (mfderiv (𝓘(ℝ, ℝ).prod J) I F (0, q) (1, 0) : E) =
          φ q • (ν q : E)) ∧
      (∀ q : N, covDerivAlong g (fun s : ℝ => F (s, q))
        (fun s => mfderiv 𝓘(ℝ, ℝ) I (fun r : ℝ => F (r, q)) s (1 : ℝ)) 0 = 0) ∧
      (∀ q : N, φ q = 0 → ∀ t : ℝ, (t, q) ∈ V ∧ F (t, q) = U q) := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let w : (q : N) → TangentSpace I (U q) := fun q => φ q • ν q
  let Ψ : ℝ × N → TangentBundle I M := fun p => ⟨U p.2, p.1 • w p.2⟩
  let V : Set (ℝ × N) := Ψ ⁻¹' g.expDomain
  have hΨ : ContMDiff (𝓘(ℝ, ℝ).prod J) I.tangent ∞ Ψ := by
    have hpair : ContMDiff (𝓘(ℝ, ℝ).prod J)
        (𝓘(ℝ, ℝ).prod I.tangent) ∞
        (fun p : ℝ × N => (p.1 * φ p.2, (⟨U p.2, ν p.2⟩ : TangentBundle I M))) :=
      (contMDiff_fst.mul (hφ.comp contMDiff_snd)).prodMk (hν.comp contMDiff_snd)
    have h := (contMDiff_tangent_scaling (I := I) (M := M) (n := ∞)).comp hpair
    refine h.congr ?_
    intro p
    simp only [Function.comp_apply, Ψ]
    rw [mul_smul]
  have hV : IsOpen V :=
    hΨ.continuous.isOpen_preimage _ (g.isOpen_expDomain (r := ⊤) le_top)
  have hFV (p : ℝ × N) (hp : p ∈ V) :
      DifferentialGeometry.Geometry.Exponential.expMap g (U p.2) (p.1 • w p.2) =
        g.expMap (Ψ p) :=
    (Bundle.ContMDiffRiemannianMetric.expMap_eq_smooth_expMap g (U p.2)
      (p.1 • w p.2) hp).symm
  let F : ℝ × N → M := fun p =>
    DifferentialGeometry.Geometry.Exponential.expMap g (U p.2) (p.1 • w p.2)
  have hexp : ContMDiffOn I.tangent I ∞ g.expMap g.expDomain :=
    g.contMDiffOn_expMap (r := ⊤) le_top
  have hF : ContMDiffOn (𝓘(ℝ, ℝ).prod J) I ∞ F V := by
    have h := hexp.comp (hΨ.contMDiffOn.mono (subset_univ V))
      (fun p hp => hp)
    exact h.congr (fun p hp => hFV p hp)
  have h0V (q : N) : ((0 : ℝ), q) ∈ V := by
    change (⟨U q, (0 : ℝ) • w q⟩ : TangentBundle I M) ∈ g.expDomain
    rw [zero_smul]
    exact g.zero_mem_expDomain (U q)
  have hF0 (q : N) : F (0, q) = U q := by
    change DifferentialGeometry.Geometry.Exponential.expMap g (U q) ((0 : ℝ) • w q) = U q
    rw [zero_smul]
    exact DifferentialGeometry.Geometry.Exponential.expMap_zero g (U q)
  have hvel (q : N) :
      (mfderiv (𝓘(ℝ, ℝ).prod J) I F (0, q) (1, 0) : E) = φ q • (ν q : E) := by
    have hFd : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) I F (0, q) :=
      ((hF (0, q) (h0V q)).contMDiffAt (hV.mem_nhds (h0V q))).mdifferentiableAt (by simp)
    rw [← mfderiv_parameter_time_general (A := F) (x := q) hFd 1]
    change (mfderiv 𝓘(ℝ, ℝ) I
      (fun r : ℝ => DifferentialGeometry.Geometry.Exponential.expMap g (U q) (r • w q)) 0 (1 : ℝ) : E) =
        φ q • (ν q : E)
    have hzero : (show TangentSpace I (U q) from (0 : ℝ) • (w q : E)) ∈
        DifferentialGeometry.Geometry.Exponential.expDomain g (U q) := by
      rw [zero_smul]
      exact DifferentialGeometry.Geometry.Exponential.zero_mem_expDomain g (U q)
    have h1 := Exponential.Smoothness.mfderiv_expMap_smul g (U q) (w q : E) 0 hzero
    have h2 := Exponential.Smoothness.AtZero.mfderiv_expMap_at_zero g (U q)
    have key : ∀ x : E, x = 0 →
        (mfderiv 𝓘(ℝ, E) I (fun b : E =>
          (DifferentialGeometry.Geometry.Exponential.expMap g (U q) (show TangentSpace I (U q) from b) : M))
            x) (w q : E) = (w q : E) := by
      intro x hx
      subst hx
      rw [h2]
      rfl
    exact (h1.trans (key _ (zero_smul ℝ _))).trans rfl
  have hacc (q : N) : covDerivAlong g (fun s : ℝ => F (s, q))
      (fun s => mfderiv 𝓘(ℝ, ℝ) I (fun r : ℝ => F (r, q)) s (1 : ℝ)) 0 = 0 := by
    change covDerivAlong g
      (fun s : ℝ => DifferentialGeometry.Geometry.Exponential.expMap g (U q) (s • w q))
      (fun s => mfderiv 𝓘(ℝ, ℝ) I
        (fun r : ℝ => DifferentialGeometry.Geometry.Exponential.expMap g (U q) (r • w q)) s (1 : ℝ)) 0 = 0
    exact DifferentialGeometry.Geometry.Exponential.exp_radial_d2_zero g (U q) (w q)
  have htriv (q : N) (hq : φ q = 0) : ∀ t : ℝ, (t, q) ∈ V ∧ F (t, q) = U q := by
    have hw0 : w q = 0 := by simp only [w, hq, zero_smul]
    intro t
    refine ⟨?_, ?_⟩
    · change (⟨U q, t • w q⟩ : TangentBundle I M) ∈ g.expDomain
      rw [hw0, smul_zero]
      exact g.zero_mem_expDomain (U q)
    · change DifferentialGeometry.Geometry.Exponential.expMap g (U q) (t • w q) = U q
      rw [hw0, smul_zero]
      exact DifferentialGeometry.Geometry.Exponential.expMap_zero g (U q)
  exact ⟨F, V, hV, h0V, hF, hF0, hvel, hacc, htriv⟩


section OpensComplex

variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace E₂ M₂]
  [IsManifold 𝓘(ℝ, E₂) ∞ M₂] [T2Space M₂]

omit [FiniteDimensional ℝ E₂] [T2Space M₂] in
private theorem contMDiff_tangent_smul_opens :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E₂).prod 𝓘(ℝ, E₂))) (𝓘(ℝ, E₂).prod 𝓘(ℝ, E₂)) ∞
      (fun z : ℝ × TangentBundle 𝓘(ℝ, E₂) M₂ =>
        (⟨z.2.proj, z.1 • z.2.snd⟩ : TangentBundle 𝓘(ℝ, E₂) M₂)) := by
  intro z
  have hs : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E₂).prod 𝓘(ℝ, E₂)))
      (𝓘(ℝ, E₂).prod 𝓘(ℝ, E₂)) ∞
      (Prod.snd : ℝ × TangentBundle 𝓘(ℝ, E₂) M₂ → TangentBundle 𝓘(ℝ, E₂) M₂) z :=
    contMDiffAt_snd
  obtain ⟨hb, hv⟩ := Bundle.contMDiffAt_totalSpace_iff.mp hs
  apply Bundle.contMDiffAt_totalSpace_iff.mpr
  refine ⟨hb, (contMDiffAt_fst.smul hv).congr_of_eventuallyEq ?_⟩
  let e := trivializationAt E₂ (TangentSpace 𝓘(ℝ, E₂)) z.2.proj
  have he : ∀ᶠ y : ℝ × TangentBundle 𝓘(ℝ, E₂) M₂ in 𝓝 z, y.2.proj ∈ e.baseSet :=
    hb.continuousAt (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E₂ _ z.2.proj))
  filter_upwards [he] with y hy
  exact (e.linear ℝ hy).map_smul y.1 y.2.snd

theorem exists_normalGeodesicFamily_of_contMDiff_opens
    (g : SmoothRiemannianMetric 𝓘(ℝ, E₂) M₂) (N : TopologicalSpace.Opens ℂ) (U : ℂ → M₂)
    (ν : ∀ q : N, TangentSpace 𝓘(ℝ, E₂) (U q))
    (hν : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, E₂).tangent) ∞
      (fun q : N => (⟨U q, ν q⟩ : TangentBundle 𝓘(ℝ, E₂) M₂)))
    (φ : N → ℝ) (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ φ) :
    ∃ (F : ℝ × ℂ → M₂) (V : Set (ℝ × ℂ)), IsOpen V ∧ (∀ p ∈ V, p.2 ∈ N) ∧
      (∀ z ∈ N, ((0 : ℝ), z) ∈ V) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, E₂) ∞ F V ∧ (∀ z ∈ N, F (0, z) = U z) ∧
      (∀ (z : ℂ) (hz : z ∈ N),
        (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, E₂) F (0, z) (1, 0) : E₂) =
          φ ⟨z, hz⟩ • (ν ⟨z, hz⟩ : E₂)) ∧
      (∀ z ∈ N, covDerivAlong g (fun s : ℝ => F (s, z))
        (fun s => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E₂) (fun r : ℝ => F (r, z)) s (1 : ℝ)) 0 = 0) ∧
      (∀ (z : ℂ) (hz : z ∈ N), φ ⟨z, hz⟩ = 0 → ∀ t : ℝ, (t, z) ∈ V ∧ F (t, z) = U z) := by
  classical
  have : CompleteSpace E₂ := FiniteDimensional.completeSpace ℝ E₂
  let w : ∀ z : ℂ, TangentSpace 𝓘(ℝ, E₂) (U z) := fun z =>
    if h : z ∈ N then (φ ⟨z, h⟩ • ν ⟨z, h⟩ : TangentSpace 𝓘(ℝ, E₂) (U z)) else 0
  let F : ℝ × ℂ → M₂ := fun p => DifferentialGeometry.Geometry.Exponential.expMap g (U p.2) (p.1 • w p.2)
  let Ψ : ℝ × ℂ → TangentBundle 𝓘(ℝ, E₂) M₂ := fun p => ⟨U p.2, p.1 • w p.2⟩
  let S : Set (ℝ × ℂ) := univ ×ˢ (N : Set ℂ)
  let V : Set (ℝ × ℂ) := S ∩ Ψ ⁻¹' g.expDomain
  have hS : IsOpen S := isOpen_univ.prod N.isOpen
  have hwN (z : ℂ) (hz : z ∈ N) : w z = φ ⟨z, hz⟩ • ν ⟨z, hz⟩ := by
    simp only [w, hz, ↓reduceDIte]
  have hwsub : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, E₂).prod 𝓘(ℝ, E₂)) ∞
      (fun q : N => (⟨U q, w q⟩ : TangentBundle 𝓘(ℝ, E₂) M₂)) := by
    have h := (contMDiff_tangent_smul_opens (E₂ := E₂) (M₂ := M₂)).comp (hφ.prodMk hν)
    refine h.congr ?_
    intro q
    simp only [Function.comp_apply, w, q.property, ↓reduceDIte]
  have hwon : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, E₂).prod 𝓘(ℝ, E₂)) ∞
      (fun z : ℂ => (⟨U z, w z⟩ : TangentBundle 𝓘(ℝ, E₂) M₂)) (N : Set ℂ) := by
    intro z hz
    exact (contMDiffAt_subtype_iff (U := N)
      (f := fun z : ℂ => (⟨U z, w z⟩ : TangentBundle 𝓘(ℝ, E₂) M₂))
      |>.mp (hwsub.contMDiffAt (x := (⟨z, hz⟩ : N)))).contMDiffWithinAt
  have hΨ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, E₂).prod 𝓘(ℝ, E₂)) ∞ Ψ S := by
    have h := (contMDiff_tangent_smul_opens (E₂ := E₂) (M₂ := M₂)).comp_contMDiffOn
      (contMDiffOn_fst.prodMk (hwon.comp contMDiffOn_snd (fun p hp => (hp : p ∈ S).2)))
    exact h
  have hV : IsOpen V :=
    hΨ.continuousOn.isOpen_inter_preimage hS (g.isOpen_expDomain (r := ⊤) le_top)
  have hVN (p : ℝ × ℂ) (hp : p ∈ V) : p.2 ∈ N := hp.1.2
  have hFV (p : ℝ × ℂ) (hp : p ∈ V) : F p = g.expMap (Ψ p) :=
    (Bundle.ContMDiffRiemannianMetric.expMap_eq_smooth_expMap g (U p.2) (p.1 • w p.2) hp.2).symm
  have h0V (z : ℂ) (hz : z ∈ N) : ((0 : ℝ), z) ∈ V := by
    refine ⟨⟨mem_univ _, hz⟩, ?_⟩
    change (⟨U z, (0 : ℝ) • w z⟩ : TangentBundle 𝓘(ℝ, E₂) M₂) ∈ g.expDomain
    rw [zero_smul]
    exact g.zero_mem_expDomain (U z)
  have hexp : ContMDiffOn (𝓘(ℝ, E₂).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₂) ∞ g.expMap g.expDomain :=
    g.contMDiffOn_expMap (r := ⊤) le_top
  have hFsm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E₂) ∞ F V := by
    have h := hexp.comp (hΨ.mono inter_subset_left) (fun p hp => hp.2)
    exact h.congr (fun p hp => hFV p hp)
  have hFd (z : ℂ) (hz : z ∈ N) :
      MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E₂) F (0, z) :=
    ((hFsm (0, z) (h0V z hz)).contMDiffAt (hV.mem_nhds (h0V z hz))).mdifferentiableAt (by simp)
  have hvel (z : ℂ) (hz : z ∈ N) :
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E₂) F (0, z) (1, 0) : E₂) = (w z : E₂) := by
    have h := mfderiv_parameter_time (hFd z hz) 1
    rw [← h]
    have hzero : (show TangentSpace 𝓘(ℝ, E₂) (U z) from (0 : ℝ) • (w z : E₂)) ∈
        DifferentialGeometry.Geometry.Exponential.expDomain g (U z) := by
      rw [zero_smul]
      exact DifferentialGeometry.Geometry.Exponential.zero_mem_expDomain g (U z)
    have h1 := Exponential.Smoothness.mfderiv_expMap_smul g (U z) (w z : E₂) 0 hzero
    have h2 := Exponential.Smoothness.AtZero.mfderiv_expMap_at_zero g (U z)
    have key : ∀ x : E₂, x = 0 →
        (mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, E₂) (fun b : E₂ =>
          (DifferentialGeometry.Geometry.Exponential.expMap g (U z) (show TangentSpace 𝓘(ℝ, E₂) (U z) from b) : M₂))
            x) (w z : E₂) = (w z : E₂) := by
      intro x hx
      subst hx
      rw [h2]
      rfl
    exact h1.trans (key _ (zero_smul ℝ _))
  refine ⟨F, V, hV, hVN, h0V, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hFsm
  · intro z _
    change DifferentialGeometry.Geometry.Exponential.expMap g (U z) ((0 : ℝ) • w z) = U z
    rw [zero_smul]
    exact DifferentialGeometry.Geometry.Exponential.expMap_zero g (U z)
  · intro z hz
    have h := hvel z hz
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    rw [h, hwN z hz]
  · intro z _
    exact DifferentialGeometry.Geometry.Exponential.exp_radial_d2_zero g (U z) (w z)
  · intro z hz h0 t
    have hw0 : w z = 0 := by rw [hwN z hz, h0, zero_smul]
    refine ⟨⟨⟨mem_univ _, hz⟩, ?_⟩, ?_⟩
    · change (⟨U z, t • w z⟩ : TangentBundle 𝓘(ℝ, E₂) M₂) ∈ g.expDomain
      rw [hw0, smul_zero]
      exact g.zero_mem_expDomain (U z)
    · change DifferentialGeometry.Geometry.Exponential.expMap g (U z) (t • w z) = U z
      rw [hw0, smul_zero]
      exact DifferentialGeometry.Geometry.Exponential.expMap_zero g (U z)


end OpensComplex

end DifferentialGeometry.Geometry

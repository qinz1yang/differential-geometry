import DifferentialGeometry.Geometry.Exponential.FiniteMetric.SmoothAgreement
import DifferentialGeometry.Geometry.Exponential.RadialGeodesic
import DifferentialGeometry.Geometry.Exponential.Smoothness.AtZero.Derivative
import DifferentialGeometry.Geometry.Exponential.Smoothness.Domain
import DifferentialGeometry.Geometry.Metric.ParameterTangentMap

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry

open Riemannian.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem contMDiff_tangent_smul_WS :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E))) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun z : ℝ × TangentBundle 𝓘(ℝ, E) M =>
        (⟨z.2.proj, z.1 • z.2.snd⟩ : TangentBundle 𝓘(ℝ, E) M)) := by
  intro z
  have hs : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E))) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (Prod.snd : ℝ × TangentBundle 𝓘(ℝ, E) M → TangentBundle 𝓘(ℝ, E) M) z := contMDiffAt_snd
  obtain ⟨hb, hv⟩ := Bundle.contMDiffAt_totalSpace.mp hs
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨hb, (contMDiffAt_fst.smul hv).congr_of_eventuallyEq ?_⟩
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) z.2.proj
  have he : ∀ᶠ y : ℝ × TangentBundle 𝓘(ℝ, E) M in 𝓝 z, y.2.proj ∈ e.baseSet :=
    hb.continuousAt (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ z.2.proj))
  filter_upwards [he] with y hy
  exact (e.linear ℝ hy).map_smul y.1 y.2.snd

theorem exists_normalGeodesicFamily_WS [T2Space M] (hdim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (N : TopologicalSpace.Opens ℂ) (U : ℂ → M)
    (ν : ∀ q : N, TangentSpace 𝓘(ℝ, E) (U q))
    (hν : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, E).tangent) ∞
      (fun q : N => (⟨U q, ν q⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (φ : N → ℝ) (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ φ) :
    ∃ (F : ℝ × ℂ → M) (V : Set (ℝ × ℂ)), IsOpen V ∧ (∀ p ∈ V, p.2 ∈ N) ∧
      (∀ z ∈ N, ((0 : ℝ), z) ∈ V) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, E) ∞ F V ∧ (∀ z ∈ N, F (0, z) = U z) ∧
      (∀ (z : ℂ) (hz : z ∈ N),
        (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, E) F (0, z) (1, 0) : E) =
          φ ⟨z, hz⟩ • (ν ⟨z, hz⟩ : E)) ∧
      (∀ z ∈ N, covDerivAlong g (fun s : ℝ => F (s, z))
        (fun s => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r : ℝ => F (r, z)) s (1 : ℝ)) 0 = 0) ∧
      (∀ (z : ℂ) (hz : z ∈ N), φ ⟨z, hz⟩ = 0 → ∀ t : ℝ, (t, z) ∈ V ∧ F (t, z) = U z) := by
  classical
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let w : ∀ z : ℂ, TangentSpace 𝓘(ℝ, E) (U z) := fun z =>
    if h : z ∈ N then (φ ⟨z, h⟩ • ν ⟨z, h⟩ : TangentSpace 𝓘(ℝ, E) (U z)) else 0
  let F : ℝ × ℂ → M := fun p => Riemannian.Exponential.expMap g (U p.2) (p.1 • w p.2)
  let Ψ : ℝ × ℂ → TangentBundle 𝓘(ℝ, E) M := fun p => ⟨U p.2, p.1 • w p.2⟩
  let S : Set (ℝ × ℂ) := univ ×ˢ (N : Set ℂ)
  let V : Set (ℝ × ℂ) := S ∩ Ψ ⁻¹' g.expDomain
  have hS : IsOpen S := isOpen_univ.prod N.isOpen
  have hwN (z : ℂ) (hz : z ∈ N) : w z = φ ⟨z, hz⟩ • ν ⟨z, hz⟩ := by
    simp only [w, hz, ↓reduceDIte]
  have hwsub : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun q : N => (⟨U q, w q⟩ : TangentBundle 𝓘(ℝ, E) M)) := by
    have h := (contMDiff_tangent_smul_WS (E := E) (M := M)).comp (hφ.prodMk hν)
    refine h.congr ?_
    intro q
    simp only [Function.comp_apply, w, q.property, ↓reduceDIte]
  have hwon : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun z : ℂ => (⟨U z, w z⟩ : TangentBundle 𝓘(ℝ, E) M)) (N : Set ℂ) := by
    intro z hz
    exact (contMDiffAt_subtype_iff (U := N)
      (f := fun z : ℂ => (⟨U z, w z⟩ : TangentBundle 𝓘(ℝ, E) M))
      |>.mp (hwsub.contMDiffAt (x := (⟨z, hz⟩ : N)))).contMDiffWithinAt
  have hΨ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ Ψ S := by
    have h := (contMDiff_tangent_smul_WS (E := E) (M := M)).comp_contMDiffOn
      (contMDiffOn_fst.prodMk (hwon.comp contMDiffOn_snd (fun p hp => (hp : p ∈ S).2)))
    exact h
  have hV : IsOpen V :=
    hΨ.continuousOn.isOpen_inter_preimage hS (g.isOpen_expDomain (r := ⊤) le_top)
  have hVN (p : ℝ × ℂ) (hp : p ∈ V) : p.2 ∈ N := hp.1.2
  have hFV (p : ℝ × ℂ) (hp : p ∈ V) : F p = g.expMap (Ψ p) :=
    (Bundle.ContMDiffRiemannianMetric.expMap_eq_smooth_expMap g (U p.2) (p.1 • w p.2) hp.2).symm
  have h0V (z : ℂ) (hz : z ∈ N) : ((0 : ℝ), z) ∈ V := by
    refine ⟨⟨mem_univ _, hz⟩, ?_⟩
    change (⟨U z, (0 : ℝ) • w z⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain
    rw [zero_smul]
    exact g.zero_mem_expDomain (U z)
  have hexp : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ g.expMap g.expDomain :=
    g.contMDiffOn_expMap (r := ⊤) le_top
  have hFsm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) ∞ F V := by
    have h := hexp.comp (hΨ.mono inter_subset_left) (fun p hp => hp.2)
    exact h.congr (fun p hp => hFV p hp)
  have hFd (z : ℂ) (hz : z ∈ N) :
      MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) F (0, z) :=
    ((hFsm (0, z) (h0V z hz)).contMDiffAt (hV.mem_nhds (h0V z hz))).mdifferentiableAt (by simp)
  have hvel (z : ℂ) (hz : z ∈ N) :
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) F (0, z) (1, 0) : E) = (w z : E) := by
    have h := mfderiv_parameter_time (hFd z hz) 1
    rw [← h]
    have hzero : (show TangentSpace 𝓘(ℝ, E) (U z) from (0 : ℝ) • (w z : E)) ∈
        Riemannian.Exponential.expDomain g (U z) := by
      rw [zero_smul]
      exact Riemannian.Exponential.zero_mem_expDomain g (U z)
    have h1 := Riemannian.Exponential.mfderiv_expMap_smul g (U z) (w z : E) 0 hzero
    have h2 := Riemannian.Exponential.mfderiv_expMap_at_zero g (U z)
    have key : ∀ x : E, x = 0 →
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun b : E =>
          (Riemannian.Exponential.expMap g (U z) (show TangentSpace 𝓘(ℝ, E) (U z) from b) : M))
            x) (w z : E) = (w z : E) := by
      intro x hx
      subst hx
      rw [h2]
      rfl
    exact h1.trans (key _ (zero_smul ℝ _))
  refine ⟨F, V, hV, hVN, h0V, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hFsm
  · intro z _
    change Riemannian.Exponential.expMap g (U z) ((0 : ℝ) • w z) = U z
    rw [zero_smul]
    exact Riemannian.Exponential.expMap_zero g (U z)
  · intro z hz
    have h := hvel z hz
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    rw [h, hwN z hz]
  · intro z _
    exact Riemannian.Exponential.exp_radial_d2_zero g (U z) (w z)
  · intro z hz h0 t
    have hw0 : w z = 0 := by rw [hwN z hz, h0, zero_smul]
    refine ⟨⟨⟨mem_univ _, hz⟩, ?_⟩, ?_⟩
    · change (⟨U z, t • w z⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain
      rw [hw0, smul_zero]
      exact g.zero_mem_expDomain (U z)
    · change Riemannian.Exponential.expMap g (U z) (t • w z) = U z
      rw [hw0, smul_zero]
      exact Riemannian.Exponential.expMap_zero g (U z)

end DifferentialGeometry.Geometry

module

public import DifferentialGeometry.Geometry.Hyperbolic.CkMetricImmersion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PatchCore
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PersistentHyperbolicCores

public section

set_option autoImplicit false

noncomputable section
open Set Filter Topology DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.Manifold
open Manifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem ball_mapsTo_of_supp (H : FiniteVolumeHyperbolicModel.{u}) (ρ : ℝ)
    (e : H.Carrier → H.Carrier) (hinj : Function.Injective e)
    (hsupp : ∀ p, p ∉ riemannianBallOf H.metric H.basepoint ρ → e p = p) :
    ∀ p ∈ riemannianBallOf H.metric H.basepoint ρ, e p ∈ riemannianBallOf H.metric H.basepoint ρ := by
  intro p hp
  by_contra h
  have h1 : e (e p) = e p := hsupp _ h
  exact h (by rw [hinj h1]; exact hp)

theorem smoothedMap_embedding (H : FiniteVolumeHyperbolicModel.{u}) {N : Type u}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (g' : SmoothRiemannianMetric (𝓡 3) N) (c : ℝ) (f : H.Carrier → N) (e : H.Carrier → H.Carrier)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (he : ContMDiff (𝓡 3) (𝓡 3) ∞ e) (hbij : Function.Bijective e)
    (hsupp : ∀ p, p ∉ riemannianBallOf H.metric H.basepoint ρ → e p = p)
    (he0 : ∀ p ∈ riemannianBallOf H.metric H.basepoint ρ, Geometry.Hyperbolic.ckErr H H.metric 1 e 0 p < 1)
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f (riemannianBallOf H.metric H.basepoint (4 * ρ)))
    (hfinj : Set.InjOn f (riemannianBallOf H.metric H.basepoint (4 * ρ)))
    (hf0 : ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * ρ), Geometry.Hyperbolic.ckErr H g' c f 0 p < 1)
    (U : TopologicalSpace.Opens H.Carrier) (hU : (U : Set H.Carrier) ⊆ riemannianBallOf H.metric H.basepoint ρ) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun x => f (e x)) U ∧
      IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f (e x)) := by
  have hmaps := ball_mapsTo_of_supp H ρ e hbij.1 hsupp
  have hsub : riemannianBallOf H.metric H.basepoint ρ ⊆ riemannianBallOf H.metric H.basepoint (4 * ρ) :=
    riemannianBallOf_mono _ _ (by linarith)
  have hopen : IsOpen (riemannianBallOf H.metric H.basepoint (4 * ρ)) := Geometry.Metric.isOpen_riemannianBallOf H.metric H.basepoint (4 * ρ)
  have hUe : ∀ x ∈ (U : Set H.Carrier), e x ∈ riemannianBallOf H.metric H.basepoint (4 * ρ) :=
    fun x hx => hsub (hmaps x (hU hx))
  have hsm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun x => f (e x)) U :=
    hf.comp he.contMDiffOn hUe
  refine ⟨hsm, ?_⟩
  have hcm : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun x : U => f (e x)) :=
    (hf.comp_contMDiff (g := f) (f := fun x : U => e x.val)
      (he.comp contMDiff_subtype_val) (fun x => hUe x.val x.2))
  have hinj : Function.Injective (fun x : U => f (e x)) := by
    intro x y hxy
    have hx := hsub (hmaps x.val (hU x.2))
    have hy := hsub (hmaps y.val (hU y.2))
    exact Subtype.ext (hbij.1 (hfinj hx hy hxy))
  refine isSmoothEmbedding_of_injective_mfderiv hcm hinj ?_ rfl
  intro x
  have hxB := hU x.2
  have hmdf : MDifferentiableAt (𝓡 3) (𝓡 3) f (e x.val) :=
    (hf.mdifferentiableOn (by simp) _ (hUe x.val x.2)).mdifferentiableAt (hopen.mem_nhds (hUe x.val x.2))
  have hmde : MDifferentiableAt (𝓡 3) (𝓡 3) e x.val := he.mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : U → H.Carrier) x :=
    (hasMFDerivAt_subtype_val (I := 𝓡 3) U x).mdifferentiableAt
  have hevl : MDifferentiableAt (𝓡 3) (𝓡 3) (e ∘ (Subtype.val : U → H.Carrier)) x :=
    MDifferentiableAt.comp x hmde hval
  have h1 : mfderiv (𝓡 3) (𝓡 3) (f ∘ (e ∘ (Subtype.val : U → H.Carrier))) x =
      (mfderiv (𝓡 3) (𝓡 3) f (e x.val)).comp (mfderiv (𝓡 3) (𝓡 3) (e ∘ (Subtype.val : U → H.Carrier)) x) :=
    mfderiv_comp x hmdf hevl
  have h2 : mfderiv (𝓡 3) (𝓡 3) (e ∘ (Subtype.val : U → H.Carrier)) x =
      (mfderiv (𝓡 3) (𝓡 3) e x.val).comp (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → H.Carrier) x) :=
    mfderiv_comp x hmde hval
  have hI1 := (ckErr0_immersion H g' c f (e x.val) (hf0 _ (hUe x.val x.2))).2
  have hI2 := (ckErr0_immersion H H.metric 1 e x.val (he0 _ hxB)).2
  change Function.Injective (mfderiv (𝓡 3) (𝓡 3) (f ∘ (e ∘ (Subtype.val : U → H.Carrier))) x)
  rw [h1, h2]
  intro u v huv
  simp only [ContinuousLinearMap.comp_apply, mfderiv_subtype_val_apply] at huv
  exact hI2 (hI1 huv)

theorem isSmoothEmbedding_comp_of_support (H : FiniteVolumeHyperbolicModel.{u}) {N : Type u}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (g' : SmoothRiemannianMetric (𝓡 3) N) (c : ℝ) (f : H.Carrier → N) (e : H.Carrier → H.Carrier)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (he : ContMDiff (𝓡 3) (𝓡 3) ∞ e) (hbij : Function.Bijective e)
    (hsupp : ∀ p, p ∉ riemannianBallOf H.metric H.basepoint (4 * ρ) → e p = p)
    (he0 : ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * ρ), Geometry.Hyperbolic.ckErr H H.metric 1 e 0 p < 1)
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f (riemannianBallOf H.metric H.basepoint (4 * ρ)))
    (hfinj : Set.InjOn f (riemannianBallOf H.metric H.basepoint (4 * ρ)))
    (hf0 : ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * ρ), Geometry.Hyperbolic.ckErr H g' c f 0 p < 1)
    (U : TopologicalSpace.Opens H.Carrier) (hU : (U : Set H.Carrier) ⊆ riemannianBallOf H.metric H.basepoint ρ) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun x => f (e x)) U ∧
      IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f (e x)) := by
  have hmaps := ball_mapsTo_of_supp H (4 * ρ) e hbij.1 hsupp
  have hsub : riemannianBallOf H.metric H.basepoint ρ ⊆ riemannianBallOf H.metric H.basepoint (4 * ρ) :=
    riemannianBallOf_mono _ _ (by linarith)
  have hopen : IsOpen (riemannianBallOf H.metric H.basepoint (4 * ρ)) := Geometry.Metric.isOpen_riemannianBallOf H.metric H.basepoint (4 * ρ)
  have hUe : ∀ x ∈ (U : Set H.Carrier), e x ∈ riemannianBallOf H.metric H.basepoint (4 * ρ) :=
    fun x hx => hmaps x (hsub (hU hx))
  have hsm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun x => f (e x)) U :=
    hf.comp he.contMDiffOn hUe
  refine ⟨hsm, ?_⟩
  have hcm : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun x : U => f (e x)) :=
    (hf.comp_contMDiff (g := f) (f := fun x : U => e x.val)
      (he.comp contMDiff_subtype_val) (fun x => hUe x.val x.2))
  have hinj : Function.Injective (fun x : U => f (e x)) := by
    intro x y hxy
    have hx := hUe x.val x.2
    have hy := hUe y.val y.2
    exact Subtype.ext (hbij.1 (hfinj hx hy hxy))
  refine isSmoothEmbedding_of_injective_mfderiv hcm hinj ?_ rfl
  intro x
  have hxB := hsub (hU x.2)
  have hmdf : MDifferentiableAt (𝓡 3) (𝓡 3) f (e x.val) :=
    (hf.mdifferentiableOn (by simp) _ (hUe x.val x.2)).mdifferentiableAt (hopen.mem_nhds (hUe x.val x.2))
  have hmde : MDifferentiableAt (𝓡 3) (𝓡 3) e x.val := he.mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : U → H.Carrier) x :=
    (hasMFDerivAt_subtype_val (I := 𝓡 3) U x).mdifferentiableAt
  have hevl : MDifferentiableAt (𝓡 3) (𝓡 3) (e ∘ (Subtype.val : U → H.Carrier)) x :=
    MDifferentiableAt.comp x hmde hval
  have h1 : mfderiv (𝓡 3) (𝓡 3) (f ∘ (e ∘ (Subtype.val : U → H.Carrier))) x =
      (mfderiv (𝓡 3) (𝓡 3) f (e x.val)).comp (mfderiv (𝓡 3) (𝓡 3) (e ∘ (Subtype.val : U → H.Carrier)) x) :=
    mfderiv_comp x hmdf hevl
  have h2 : mfderiv (𝓡 3) (𝓡 3) (e ∘ (Subtype.val : U → H.Carrier)) x =
      (mfderiv (𝓡 3) (𝓡 3) e x.val).comp (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → H.Carrier) x) :=
    mfderiv_comp x hmde hval
  have hI1 := (ckErr0_immersion H g' c f (e x.val) (hf0 _ (hUe x.val x.2))).2
  have hI2 := (ckErr0_immersion H H.metric 1 e x.val (he0 _ hxB)).2
  change Function.Injective (mfderiv (𝓡 3) (𝓡 3) (f ∘ (e ∘ (Subtype.val : U → H.Carrier))) x)
  rw [h1, h2]
  intro u v huv
  simp only [ContinuousLinearMap.comp_apply, mfderiv_subtype_val_apply] at huv
  exact hI2 (hI1 huv)

theorem patch_mono {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {H : FiniteVolumeHyperbolicModel.{u}} {T T' : ℝ} {α α' : ℝ → ℝ}
    (hTT' : T ≤ T') (hα0 : ∀ t, T' ≤ t → 0 ≤ α t) (hαα' : ∀ t, T' ≤ t → α t ≤ α' t)
    {domain : ℝ → TopologicalSpace.Opens H.Carrier}
    {m : (t : ℝ) → T ≤ t → H.Carrier → (postStage F.observation t).Carrier} {t₀ : ℝ} {x₀ : H.Carrier}
    (Pt : PersistentModelPatch F H T α domain m t₀ x₀) :
    Nonempty (PersistentModelPatch F H T' α' domain (fun t ht => m t (hTT'.trans ht)) t₀ x₀) := by
  refine ⟨{ Pt with
    in_domain := fun t ht hT => Pt.in_domain t ht (hTT'.trans hT)
    agrees := fun t ht hT x hx => Pt.agrees t ht (hTT'.trans hT) x hx
    speed := fun t ht hT x hx => ?_ }⟩
  have h := Pt.speed t ht (hTT'.trans hT) x hx
  refine lt_of_lt_of_le h ?_
  have h0 := hα0 t hT
  have h1 := hαα' t hT
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
  exact div_le_div_of_nonneg_right (by nlinarith) ht0

end DifferentialGeometry.RicciFlow.LongTime

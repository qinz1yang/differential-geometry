module

public import DifferentialGeometry.Geometry.Hyperbolic.CoverCkErr
public import DifferentialGeometry.Geometry.Metric.LogBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.FlowlineUnique
public import DifferentialGeometry.Analysis.Calculus.LocalCurve
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PatchCore
public import DifferentialGeometry.Analysis.Calculus.DyadicSmoothing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ExteriorWindowBasic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StageLift

@[expose] public section
section x_descaf_design_110_25

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section
open Set Filter Topology DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Manifold DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

private theorem inner_mfderiv_transport {X : Type u} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    {A B : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (h : A = B) (mA : A.Metric) (mB : B.Metric) (hm : HEq mA mB)
    (fA : X → A.Carrier) (fB : X → B.Carrier) (N : Set X) (hN : IsOpen N)
    (hf : ∀ x ∈ N, HEq (fA x) (fB x)) {x : X} (hx : x ∈ N) (u : TangentSpace (𝓡 3) x) :
    mA.inner (fA x) (mfderiv (𝓡 3) (𝓡 3) fA x u) (mfderiv (𝓡 3) (𝓡 3) fA x u) =
      mB.inner (fB x) (mfderiv (𝓡 3) (𝓡 3) fB x u) (mfderiv (𝓡 3) (𝓡 3) fB x u) := by
  subst h
  have hm' := eq_of_heq hm
  subst hm'
  have hev : fA =ᶠ[nhds x] fB :=
    Filter.eventually_of_mem (hN.mem_nhds hx) (fun y hy => eq_of_heq (hf y hy))
  have hfx : fA x = fB x := eq_of_heq (hf x hx)
  rw [hev.mfderiv_eq]
  exact congrArg (fun q => mA.inner q (mfderiv (𝓡 3) (𝓡 3) fB x u) (mfderiv (𝓡 3) (𝓡 3) fB x u)) hfx

section Patch

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {Hold : FiniteVolumeHyperbolicModel.{u}} {start : ℝ} {α : ℝ → ℝ}
  {Ω : TopologicalSpace.Opens (ℝ × Hold.Carrier)}
  {mold : ∀ t : ℝ, start ≤ t → Hold.Carrier → (postStage F.observation t).Carrier}
  {t₀ : ℝ} {x₀ : Hold.Carrier}

def track (p : PersistentModelPatch F Hold start α (sourceSlice Ω) mold t₀ x₀)
    (τ : Icc (0 : ℝ) (F.tower.history p.n).horizon) (hτ : (τ : ℝ) ∈ Ioo p.a p.b) :
    ℝ × Hold.Carrier → ((F.tower.history p.n).toHistory.stage
      ((F.tower.history p.n).toHistory.activeStage τ)).Carrier :=
  (F.tower.history p.n).toHistory.backwardSurvivorMap p.first p.last p.ordered
    ((F.tower.history p.n).toHistory.activeStage τ) (p.stages τ hτ).1 (p.stages τ hτ).2 ∘ p.map

theorem track_contMDiffAt (p : PersistentModelPatch F Hold start α (sourceSlice Ω) mold t₀ x₀)
    (τ : Icc (0 : ℝ) (F.tower.history p.n).horizon) (hτ : (τ : ℝ) ∈ Ioo p.a p.b)
    {σ : ℝ} {x : Hold.Carrier} (hσ : σ ∈ Ioo p.a p.b) (hx : x ∈ p.neighborhood) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (track p τ hτ) (σ, x) :=
  (contMDiff_survivorMap (F.tower.history p.n).toHistory p.first p.last p.ordered _ _ _
    ).contMDiffAt.comp (σ, x)
    (p.smooth.contMDiffAt ((isOpen_Ioo.prod p.neighborhood.isOpen).mem_nhds ⟨hσ, hx⟩))

theorem inner_mfderiv_track_eq_inner_mfderiv_mold (p : PersistentModelPatch F Hold start α (sourceSlice Ω) mold t₀ x₀)
    (τ : Icc (0 : ℝ) (F.tower.history p.n).horizon) (hτ : (τ : ℝ) ∈ Ioo p.a p.b)
    (hT : start ≤ (τ : ℝ)) {x : Hold.Carrier} (hx : x ∈ p.neighborhood) (u : TangentSpace (𝓡 3) x) :
    ((F.tower.history p.n).toHistory.stageMetric ((F.tower.history p.n).toHistory.activeStage τ) τ).inner
      (track p τ hτ (τ, x))
      (mfderiv (𝓡 3) (𝓡 3) (fun x' => track p τ hτ ((τ : ℝ), x')) x u)
      (mfderiv (𝓡 3) (𝓡 3) (fun x' => track p τ hτ ((τ : ℝ), x')) x u) =
    (postMetric F.observation τ).inner (mold τ hT x)
      (mfderiv (𝓡 3) (𝓡 3) (mold τ hT) x u) (mfderiv (𝓡 3) (𝓡 3) (mold τ hT) x u) :=
  inner_mfderiv_transport (postStage_eq_stage_active F.observation p.n τ).symm _ _
    (postMetric_heq_stageMetric F.observation p.n τ).symm _ _ (p.neighborhood : Set Hold.Carrier)
    p.neighborhood.isOpen (fun x' hx' => p.agrees τ hτ hT x' hx') hx u

theorem patch_inj (p : PersistentModelPatch F Hold start α (sourceSlice Ω) mold t₀ x₀)
    (τ : Icc (0 : ℝ) (F.tower.history p.n).horizon) (hτ : (τ : ℝ) ∈ Ioo p.a p.b)
    (hT : start ≤ (τ : ℝ)) {x : Hold.Carrier} (hx : x ∈ p.neighborhood) (hα : α τ < 1)
    (hlow : ∀ w : TangentSpace (𝓡 3) x, (1 - α τ) * Hold.metric.inner x w w ≤
      (τ : ℝ)⁻¹ * (postMetric F.observation τ).inner (mold τ hT x)
        (mfderiv (𝓡 3) (𝓡 3) (mold τ hT) x w) (mfderiv (𝓡 3) (𝓡 3) (mold τ hT) x w)) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) (fun x' => p.map ((τ : ℝ), x')) x) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hτ0 : 0 < (τ : ℝ) := lt_of_le_of_lt p.a_nonneg hτ.1
  have hmap : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ p.map ((τ : ℝ), x) :=
    p.smooth.contMDiffAt ((isOpen_Ioo.prod p.neighborhood.isOpen).mem_nhds ⟨hτ, hx⟩)
  have hD : MDifferentiableAt (𝓡 3) (𝓡 3) (fun x' => p.map ((τ : ℝ), x')) x :=
    (hmap.mdifferentiableAt (by simp)).comp x
      (f := fun x' : Hold.Carrier => ((τ : ℝ), x')) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hbs : MDifferentiableAt (𝓡 3) (𝓡 3) ((F.tower.history p.n).toHistory.backwardSurvivorMap p.first p.last
      p.ordered ((F.tower.history p.n).toHistory.activeStage τ) (p.stages τ hτ).1 (p.stages τ hτ).2)
      (p.map ((τ : ℝ), x)) :=
    (contMDiff_survivorMap (F.tower.history p.n).toHistory p.first p.last p.ordered _ _ _
      ).contMDiffAt.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp x hbs hD
  have h0 : mfderiv (𝓡 3) (𝓡 3) (fun x' => track p τ hτ ((τ : ℝ), x')) x u = 0 := by
    change mfderiv (𝓡 3) (𝓡 3) ((F.tower.history p.n).toHistory.backwardSurvivorMap p.first p.last
      p.ordered ((F.tower.history p.n).toHistory.activeStage τ) (p.stages τ hτ).1 (p.stages τ hτ).2 ∘
        fun x' => p.map ((τ : ℝ), x')) x u = 0
    rw [hcomp]
    change mfderiv (𝓡 3) (𝓡 3) _ (p.map ((τ : ℝ), x)) (mfderiv (𝓡 3) (𝓡 3) (fun x' => p.map ((τ : ℝ), x')) x u) = 0
    rw [hu]
    exact map_zero _
  have htr := inner_mfderiv_track_eq_inner_mfderiv_mold p τ hτ hT hx u
  rw [h0] at htr
  simp only [map_zero] at htr
  have hl := hlow u
  by_contra hne
  have hpos := Hold.metric.pos x u hne
  have h1 : 0 < 1 - α τ := by linarith
  have := mul_pos h1 hpos
  rw [← htr] at hl
  simp at hl
  linarith

theorem patch_speed (p : PersistentModelPatch F Hold start α (sourceSlice Ω) mold t₀ x₀)
    (τ : Icc (0 : ℝ) (F.tower.history p.n).horizon) (hτ : (τ : ℝ) ∈ Ioo p.a p.b)
    (hT : start ≤ (τ : ℝ)) (c : ℝ → Hold.Carrier) (hcN : c τ ∈ p.neighborhood)
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c τ)
    (y : (F.tower.history p.n).toHistory.backwardSurvivorDomain p.first p.last p.ordered)
    (hy : ∀ᶠ σ in nhds (τ : ℝ), p.map (σ, c σ) = y)
    (hlow : ∀ w : TangentSpace (𝓡 3) (c τ), (1 - α τ) * Hold.metric.inner (c τ) w w ≤
      (τ : ℝ)⁻¹ * (postMetric F.observation τ).inner (mold τ hT (c τ))
        (mfderiv (𝓡 3) (𝓡 3) (mold τ hT) (c τ) w) (mfderiv (𝓡 3) (𝓡 3) (mold τ hT) (c τ) w)) :
    (1 - α τ) * Hold.metric.inner (c τ) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c τ 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c τ 1) <
      α τ ^ 2 / (τ : ℝ) ^ 2 := by
  have hτ0 : 0 < (τ : ℝ) := lt_of_le_of_lt p.a_nonneg hτ.1
  have hD : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (track p τ hτ) ((τ : ℝ), c τ) :=
    (track_contMDiffAt p τ hτ hτ hcN).mdifferentiableAt (by simp)
  have hpair : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun σ : ℝ => (σ, c σ)) (τ : ℝ) :=
    mdifferentiableAt_id.prodMk hc
  have hG : (fun σ : ℝ => track p τ hτ (σ, c σ)) =ᶠ[nhds (τ : ℝ)]
      fun _ => (F.tower.history p.n).toHistory.backwardSurvivorMap p.first p.last p.ordered
        ((F.tower.history p.n).toHistory.activeStage τ) (p.stages τ hτ).1 (p.stages τ hτ).2 y := by
    filter_upwards [hy] with σ hσ
    simp only [track, Function.comp, hσ]
  have h0 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun σ : ℝ => track p τ hτ (σ, c σ)) (τ : ℝ) = 0 := by
    rw [hG.mfderiv_eq, mfderiv_const]
    exact ContinuousLinearMap.comp_zero _
  have hcomp : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun σ : ℝ => track p τ hτ (σ, c σ)) (τ : ℝ) =
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (track p τ hτ) ((τ : ℝ), c τ)).comp
        (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun σ : ℝ => (σ, c σ)) (τ : ℝ)) :=
    mfderiv_comp (τ : ℝ) hD hpair
  set e : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c (τ : ℝ) 1 with he
  set dT := mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (track p τ hτ) ((τ : ℝ), c τ) with hdT
  have hpd : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun σ : ℝ => (σ, c σ)) (τ : ℝ) 1 = ((1 : ℝ), e) := by
    change mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun σ : ℝ => (id σ, c σ)) (τ : ℝ) 1 = _
    rw [mfderiv_prodMk mdifferentiableAt_id hc, mfderiv_id]
    rfl
  have hv0 : dT ((1 : ℝ), e) = 0 := by
    have h1 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun σ : ℝ => track p τ hτ (σ, c σ)) (τ : ℝ)) 1 = 0 := by
      rw [h0]; rfl
    rw [hcomp] at h1
    change dT (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun σ : ℝ => (σ, c σ)) (τ : ℝ) 1) = 0 at h1
    rw [hpd] at h1
    exact h1
  have hι : mfderiv (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun x' : Hold.Carrier => ((τ : ℝ), x')) (c τ) =
      ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3)) := by
    change mfderiv (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun x : Hold.Carrier => ((τ : ℝ), id x)) (c τ) = _
    rw [mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id, mfderiv_const, mfderiv_id]
    ext w
    · rfl
    · rfl
  have hsl : mfderiv (𝓡 3) (𝓡 3) (fun x' => track p τ hτ ((τ : ℝ), x')) (c τ) e =
      dT ((0 : ℝ), e) := by
    have hc2 := mfderiv_comp (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ).prod (𝓡 3)) (I'' := 𝓡 3) (c τ) hD
      (f := fun x' : Hold.Carrier => ((τ : ℝ), x'))
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    change mfderiv (𝓡 3) (𝓡 3) (track p τ hτ ∘ fun x' : Hold.Carrier => ((τ : ℝ), x')) (c τ) e = _
    rw [hc2, hι]
    rfl
  have hv : ((1 : ℝ), e) = (((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) + ((0 : ℝ), e) : ℝ × EuclideanSpace ℝ (Fin 3)) := by
    ext <;> simp
  have hsplit : dT ((1 : ℝ), e) = dT ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) + dT ((0 : ℝ), e) :=
    (congrArg (fun v => dT v) hv).trans (map_add _ _ _)
  have hneg : mfderiv (𝓡 3) (𝓡 3) (fun x' => track p τ hτ ((τ : ℝ), x')) (c τ) e =
      - dT ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) := by
    rw [hsl]
    exact eq_neg_of_add_eq_zero_right (by rw [← hsplit]; exact hv0)
  have hsp : ((F.tower.history p.n).toHistory.stageMetric ((F.tower.history p.n).toHistory.activeStage τ) τ).inner
      (track p τ hτ ((τ : ℝ), c τ))
      (dT ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))))
      (dT ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))) < α τ ^ 2 / (τ : ℝ) :=
    p.speed τ hτ hT (c τ) hcN
  have htr := inner_mfderiv_track_eq_inner_mfderiv_mold p τ hτ hT hcN e
  rw [hneg] at htr
  simp only [map_neg, neg_apply, neg_neg] at htr
  have hl := hlow e
  rw [← htr] at hl
  calc _ ≤ _ := hl
    _ < (τ : ℝ)⁻¹ * (α τ ^ 2 / (τ : ℝ)) := mul_lt_mul_of_pos_left hsp (inv_pos.mpr hτ0)
    _ = α τ ^ 2 / (τ : ℝ) ^ 2 := by field_simp

end Patch

end DifferentialGeometry.RicciFlow.LongTime
end
end x_descaf_design_110_25

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section
open Set Filter Topology DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Manifold DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem hlow {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (Hold : FiniteVolumeHyperbolicModel.{u}) (start : ℝ)
    (mold : ∀ t : ℝ, start ≤ t → Hold.Carrier → (postStage F.observation t).Carrier) (α : ℝ → ℝ)
    (hck0 : ∀ t (ht : start ≤ t), ∀ q ∈ riemannianBallOf Hold.metric Hold.basepoint (2 * (α t)⁻¹),
      Geometry.Hyperbolic.ckErr Hold (postMetric F.observation t) t⁻¹ (mold t ht) 0 q < α t)
    {t : ℝ} (ht : start ≤ t) {q : Hold.Carrier}
    (hq : q ∈ riemannianBallOf Hold.metric Hold.basepoint (2 * (α t)⁻¹)) (w : TangentSpace (𝓡 3) q) :
    (1 - α t) * Hold.metric.inner q w w ≤
      t⁻¹ * (postMetric F.observation t).inner (mold t ht q)
        (mfderiv (𝓡 3) (𝓡 3) (mold t ht) q w) (mfderiv (𝓡 3) (𝓡 3) (mold t ht) q w) :=
  pullback_inner_ge_of_ckErr Hold (postMetric F.observation t) t⁻¹ (mold t ht) q (hck0 t ht q hq) w

section Patch

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {Hold : FiniteVolumeHyperbolicModel.{u}} {start : ℝ} {α : ℝ → ℝ}
  {Ω : TopologicalSpace.Opens (ℝ × Hold.Carrier)}
  {mold : ∀ t : ℝ, start ≤ t → Hold.Carrier → (postStage F.observation t).Carrier}
  {t₀ : ℝ} {x₀ : Hold.Carrier}

theorem patch_flowline (p : PersistentModelPatch F Hold start α (sourceSlice Ω) mold t₀ x₀)
    (y : (F.tower.history p.n).toHistory.backwardSurvivorDomain p.first p.last p.ordered)
    (W : Set ℝ) (w₀ : ∀ s : ℝ, s ∈ W → (postStage F.observation s).Carrier) :
    ∃ w₂ : ∀ s : ℝ, s ∈ W → (postStage F.observation s).Carrier,
      (∀ (τ : Icc (0 : ℝ) (F.tower.history p.n).horizon) (_ : (τ : ℝ) ∈ Ioo p.a p.b)
        (hT : start ≤ (τ : ℝ)) (hτW : (τ : ℝ) ∈ W) (x : Hold.Carrier) (_ : x ∈ p.neighborhood),
        p.map ((τ : ℝ), x) = y → w₂ τ hτW = mold τ hT x) ∧
      (∀ s : ℝ, p.a < s → s < p.b → ∃ (n : ℕ) (first last : Fin ((F.tower.history n).eventCount + 1))
          (ordered : first ≤ last) (a b : ℝ) (_ : a < s) (_ : s < b)
          (_ : b ≤ (F.tower.history n).horizon)
          (stages : ∀ r : Icc (0 : ℝ) (F.tower.history n).horizon, (r : ℝ) ∈ Ioo a b →
            first ≤ (F.tower.history n).toHistory.activeStage r ∧
              (F.tower.history n).toHistory.activeStage r ≤ last)
          (y : (F.tower.history n).toHistory.backwardSurvivorDomain first last ordered),
          ∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ioo a b) (hrW : (r : ℝ) ∈ W),
            HEq ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
              ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2 y)
              (w₂ r hrW)) := by
  classical
  let w₂ : ∀ s : ℝ, s ∈ W → (postStage F.observation s).Carrier := fun s hsW =>
    if h : s ∈ Ioo p.a p.b then
      liftMap (F := F) p.n p.first p.last p.ordered
        ⟨s, p.a_nonneg.trans h.1.le, h.2.le.trans p.horizon⟩
        (p.stages ⟨s, p.a_nonneg.trans h.1.le, h.2.le.trans p.horizon⟩ h).1
        (p.stages ⟨s, p.a_nonneg.trans h.1.le, h.2.le.trans p.horizon⟩ h).2 y
    else w₀ s hsW
  refine ⟨w₂, ?_, ?_⟩
  · intro τ hτ hT hτW x hx hxy
    have hd : w₂ τ hτW = liftMap (F := F) p.n p.first p.last p.ordered τ (p.stages τ hτ).1
        (p.stages τ hτ).2 y := by
      change (if h : (τ : ℝ) ∈ Ioo p.a p.b then _ else _) = _
      simp only [hτ, ↓reduceDIte]
    rw [hd, ← hxy]
    exact eq_of_heq ((liftMap_heq (F := F) p.n p.first p.last p.ordered τ (p.stages τ hτ).1
      (p.stages τ hτ).2 (p.map ((τ : ℝ), x))).symm.trans (p.agrees τ hτ hT x hx))
  · intro s hsa hsb
    refine ⟨p.n, p.first, p.last, p.ordered, p.a, p.b, hsa, hsb, p.horizon, p.stages, y, ?_⟩
    intro r hr hrW
    have hd : w₂ r hrW = liftMap (F := F) p.n p.first p.last p.ordered r (p.stages r hr).1
        (p.stages r hr).2 y := by
      change (if h : (r : ℝ) ∈ Ioo p.a p.b then _ else _) = _
      simp only [hr, ↓reduceDIte]
    rw [hd]
    exact liftMap_heq (F := F) p.n p.first p.last p.ordered r (p.stages r hr).1 (p.stages r hr).2 y

end Patch

theorem open_step {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (Hold : FiniteVolumeHyperbolicModel.{u}) (start : ℝ) (hstart : 0 < start)
    (mold : ∀ t : ℝ, start ≤ t → Hold.Carrier → (postStage F.observation t).Carrier)
    (α : ℝ → ℝ) (Ω : TopologicalSpace.Opens (ℝ × Hold.Carrier))
    (hαpos : ∀ t, start ≤ t → 0 < α t) (hanti : AntitoneOn α (Ici start))
    (hck0 : ∀ t (ht : start ≤ t), ∀ q ∈ riemannianBallOf Hold.metric Hold.basepoint (2 * (α t)⁻¹),
      Geometry.Hyperbolic.ckErr Hold (postMetric F.observation t) t⁻¹ (mold t ht) 0 q < α t)
    (hball : ∀ t, start ≤ t →
      riemannianBallOf Hold.metric Hold.basepoint (2 * (α t)⁻¹) ⊆ sourceSlice Ω t)
    (hpatch : ∀ t (_ : start ≤ t), ∀ x ∈ sourceSlice Ω t,
      Nonempty (PersistentModelPatch F Hold start α (sourceSlice Ω) mold t x))
    (R r : ℝ) (hr : start ≤ r) (hα12 : ∀ s, r ≤ s → α s < 1 / 2)
    (hRα : ∀ s, r ≤ s → R < 2 * (α s)⁻¹)
    (t : ℝ) (W : Set ℝ) (w : ∀ s : ℝ, s ∈ W → (postStage F.observation s).Carrier) (hW : Icc r t ⊆ W)
    (hlift : ∀ s ∈ Icc r t, ∃ (n : ℕ) (first last : Fin ((F.tower.history n).eventCount + 1))
          (ordered : first ≤ last) (a b : ℝ) (_ : a < s) (_ : s < b)
          (_ : b ≤ (F.tower.history n).horizon)
          (stages : ∀ r : Icc (0 : ℝ) (F.tower.history n).horizon, (r : ℝ) ∈ Ioo a b →
            first ≤ (F.tower.history n).toHistory.activeStage r ∧
              (F.tower.history n).toHistory.activeStage r ≤ last)
          (y : (F.tower.history n).toHistory.backwardSurvivorDomain first last ordered),
          ∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ioo a b) (hrW : (r : ℝ) ∈ W),
            HEq ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
              ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2 y)
              (w r hrW))
    {σ2 : ℝ} (hσ2 : σ2 ∈ Ioc r t) {x2 : Hold.Carrier}
    (hx2 : x2 ∈ riemannianBallOf Hold.metric Hold.basepoint R)
    (hx2m : mold σ2 (hr.trans hσ2.1.le) x2 = w σ2 (hW ⟨hσ2.1.le, hσ2.2⟩)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ σ (hσ : σ ∈ Ioc (σ2 - δ) σ2) (hrσ : r ≤ σ), ∃ x : Hold.Carrier,
      mold σ (hr.trans hrσ) x = w σ (hW ⟨hrσ, hσ.2.trans hσ2.2⟩) ∧
      riemannianEDistOf Hold.metric x x2 ≤
        ENNReal.ofReal (Real.sqrt 2 * α r * Real.log (σ2 / σ)) := by
  have hσ2s : start ≤ σ2 := hr.trans hσ2.1.le
  have hB : ∀ s, r ≤ s → riemannianBallOf Hold.metric Hold.basepoint R ⊆
      riemannianBallOf Hold.metric Hold.basepoint (2 * (α s)⁻¹) := fun s hs =>
    riemannianBallOf_mono _ _ (hRα s hs).le
  have hx2' := hB σ2 hσ2.1.le hx2
  obtain ⟨p⟩ := hpatch σ2 hσ2s x2 (hball σ2 hσ2s hx2')
  have hσ2ab : σ2 ∈ Ioo p.a p.b := ⟨p.before, p.after⟩
  let τ2 : Icc (0 : ℝ) (F.tower.history p.n).horizon :=
    ⟨σ2, p.a_nonneg.trans hσ2ab.1.le, hσ2ab.2.le.trans p.horizon⟩
  let U : TopologicalSpace.Opens (ℝ × Hold.Carrier) :=
    ⟨Ioo p.a p.b ×ˢ (p.neighborhood : Set Hold.Carrier), isOpen_Ioo.prod p.neighborhood.isOpen⟩
  have hinj := patch_inj p τ2 hσ2ab hσ2s p.mem_neighborhood
    (by linarith [hα12 σ2 hσ2.1.le])
    (fun w' => hlow F Hold start mold α hck0 hσ2s hx2' w')
  obtain ⟨c, hc0, δ1, hδ1, hc⟩ := local_curve (Θ := p.map) U p.smooth (σ1 := σ2) (x1 := x2)
    ⟨hσ2ab, p.mem_neighborhood⟩ hinj
  have hcont : ContinuousAt c σ2 := (hc σ2 ⟨by linarith, by linarith⟩).2.2.continuousAt
  have hev : ∀ᶠ σ in nhds σ2, c σ ∈ riemannianBallOf Hold.metric Hold.basepoint R :=
    hcont.eventually_mem ((Geometry.Metric.isOpen_riemannianBallOf Hold.metric Hold.basepoint R).mem_nhds (hc0 ▸ hx2))
  obtain ⟨δ2, hδ2, hδ2'⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, ?_⟩
  intro σ hσ hrσ
  have hmin1 := min_le_left δ1 δ2
  have hmin2 := min_le_right δ1 δ2
  have hσσ2 : σ ≤ σ2 := hσ.2
  have hτ1 : ∀ τ ∈ Icc σ σ2, τ ∈ Ioo (σ2 - δ1) (σ2 + δ1) := fun τ hτ =>
    ⟨by linarith [hσ.1, hτ.1], by linarith [hτ.2]⟩
  have hτR : ∀ τ ∈ Icc σ σ2, c τ ∈ riemannianBallOf Hold.metric Hold.basepoint R := fun τ hτ =>
    hδ2' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hσ.1, hτ.1, hτ.2])
  have hab : ∀ s ∈ Icc σ σ2, s ∈ Ioo p.a p.b := fun s hs =>
    ((hc s (hτ1 s hs)).1 : (s, c s) ∈ Ioo p.a p.b ×ˢ (p.neighborhood : Set Hold.Carrier)).1
  have hcN : ∀ s ∈ Icc σ σ2, c s ∈ p.neighborhood := fun s hs =>
    ((hc s (hτ1 s hs)).1 : (s, c s) ∈ Ioo p.a p.b ×ˢ (p.neighborhood : Set Hold.Carrier)).2
  have hσpos : 0 < σ := hstart.trans_le (hr.trans hrσ)
  have hIcc : Icc σ σ2 ⊆ W := fun s hs => hW ⟨hrσ.trans hs.1, hs.2.trans hσ2.2⟩
  obtain ⟨w₂, hw₂eq, hw₂lift⟩ := patch_flowline p (p.map (σ2, x2)) W w
  have hfl := flowline_unique_Icc F W w w₂ σ σ2 hσpos hσσ2 hIcc
    (fun s hs => hlift s ⟨hrσ.trans hs.1, hs.2.trans hσ2.2⟩)
    (fun s hs => hw₂lift s (hab s hs).1 (hab s hs).2)
    ((hx2m.symm.trans (hw₂eq τ2 hσ2ab hσ2s (hIcc ⟨hσσ2, le_rfl⟩) x2 p.mem_neighborhood rfl).symm))
  have hστ : σ ∈ Ioo p.a p.b := hab σ ⟨le_rfl, hσσ2⟩
  have hmeq : mold σ (hr.trans hrσ) (c σ) = w σ (hW ⟨hrσ, hσ.2.trans hσ2.2⟩) := by
    have e1 := hw₂eq ⟨σ, p.a_nonneg.trans hστ.1.le, hστ.2.le.trans p.horizon⟩ hστ (hr.trans hrσ)
      (hIcc ⟨le_rfl, hσσ2⟩) (c σ) (hcN σ ⟨le_rfl, hσσ2⟩) (hc σ (hτ1 σ ⟨le_rfl, hσσ2⟩)).2.1
    exact e1.symm.trans (hfl σ ⟨le_rfl, hσσ2⟩).symm
  refine ⟨c σ, hmeq, ?_⟩
  have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hK0 : 0 ≤ Real.sqrt 2 * α r := (mul_pos hsq2 (hαpos r hr)).le
  have hmd : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) 1 c (Icc σ σ2) := fun τ hτ =>
    ((hc τ (hτ1 τ hτ)).2.2.of_le (by exact_mod_cast le_top)).contMDiffWithinAt
  have hspd : ∀ τ ∈ Ioo σ σ2, Real.sqrt (Hold.metric.inner (c τ)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c τ 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c τ 1)) ≤ Real.sqrt 2 * α r / τ := by
    intro τ hτ
    have hτI : τ ∈ Icc σ σ2 := ⟨hτ.1.le, hτ.2.le⟩
    have hτab := hab τ hτI
    have hrτ : r ≤ τ := hrσ.trans hτ.1.le
    have hTτ : start ≤ τ := hr.trans hrτ
    have hτ0 : 0 < τ := hσpos.trans hτ.1
    let τe : Icc (0 : ℝ) (F.tower.history p.n).horizon :=
      ⟨τ, p.a_nonneg.trans hτab.1.le, hτab.2.le.trans p.horizon⟩
    have hy : ∀ᶠ σ' in nhds τ, p.map (σ', c σ') = p.map (σ2, x2) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (hτ1 τ hτI)) fun σ' h => (hc σ' h).2.1
    have hspeed := patch_speed p τe hτab hTτ c (hcN τ hτI)
      ((hc τ (hτ1 τ hτI)).2.2.mdifferentiableAt (by simp)) (p.map (σ2, x2)) hy
      (fun w' => hlow F Hold start mold α hck0 hTτ (hB τ hrτ (hτR τ hτI)) w')
    have hατ := hα12 τ hrτ
    have hατpos := hαpos τ hTτ
    have hατr : α τ ≤ α r := hanti (mem_Ici.2 hr) (mem_Ici.2 hTτ) hrτ
    have hnn := metric_inner_self_nonneg Hold.metric (c τ) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c τ 1)
    set I := Hold.metric.inner (c τ) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c τ 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c τ 1) with hI
    have h1 : I ≤ 2 * ((1 - α τ) * I) := by nlinarith
    have h2 : α τ ^ 2 / τ ^ 2 ≤ α r ^ 2 / τ ^ 2 := by gcongr
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    calc I ≤ 2 * ((1 - α τ) * I) := h1
      _ ≤ 2 * (α τ ^ 2 / τ ^ 2) := by linarith
      _ ≤ 2 * (α r ^ 2 / τ ^ 2) := by linarith
      _ = 2 * α r ^ 2 / τ ^ 2 := by ring
  have hcurve := Geometry.Metric.edist_curve_log Hold.metric c hK0 hσpos hσσ2 hmd hspd
  rw [hc0] at hcurve
  exact hcurve

end DifferentialGeometry.RicciFlow.LongTime

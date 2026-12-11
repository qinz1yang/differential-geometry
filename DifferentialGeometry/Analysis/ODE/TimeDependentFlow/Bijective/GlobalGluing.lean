module

public import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.ChartLocalExistence.UniformExistence
public import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.DiffeomorphismFamily.FlowDiffeomorphism
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.ODE

open Bundle Set Filter
open scoped Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

noncomputable def glueFlow
    (Y : ℝ → ∀ x : M, TangentSpace I x)
    (hperY : ∀ α : M, ChartLocalPicardData (I := I) Y α) : ℝ → M → M :=
  (chart_local_picard_flow_selection (I := I) Y hperY).choose_spec.2.choose_spec.2.choose

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem glueFlow_spec
    (Y : ℝ → ∀ x : M, TangentSpace I x)
    (hperY : ∀ α : M, ChartLocalPicardData (I := I) Y α) :
    (∀ x : M, glueFlow (I := I) Y hperY 0 x = x) ∧
    (∀ x : M, ∃ α : M, x ∈ (hperY α).U ∧ ∀ s : ℝ,
      glueFlow (I := I) Y hperY s x =
        (chartAt H α).symm (I.symm ((hperY α).flow (I ((chartAt H α) x)) s))) := by
  have hspec :=
    (chart_local_picard_flow_selection (I := I) Y hperY).choose_spec.2.choose_spec.2.choose_spec
  refine ⟨hspec.1, fun x => ?_⟩
  obtain ⟨α, _hαS, hxU, _hTle, hrepr⟩ := hspec.2 x
  exact ⟨α, hxU, hrepr⟩

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem chartCover_orbit_hasMFDerivWithinAt
    (X : ℝ → ∀ x : M, TangentSpace I x)
    (T : ℝ) (Φcc : ℝ → M → M)
    (hper : ∀ α : M, ChartLocalPicardData (I := I) X α)
    (hTle : ∀ α : M, T ≤ (hper α).T)
    (hrepr : ∀ x : M, ∃ α : M, x ∈ (hper α).U ∧ ∀ s : ℝ, Φcc s x =
      (chartAt H α).symm (I.symm ((hper α).flow (I ((chartAt H α) x)) s)))
    (hconf : ∀ x : M, ∀ α : M, x ∈ (hper α).U →
      ∀ t : ℝ, 0 < t → t < T →
        ((hper α).flow (I ((chartAt H α) x))) ⁻¹' (Set.range I) ∈
          𝓝[Set.Icc (0 : ℝ) (hper α).T] t)
    (htgt : ∀ x : M, ∀ α : M, x ∈ (hper α).U →
      ∀ t : ℝ, 0 < t → t < T →
        (hper α).flow (I ((chartAt H α) x)) t ∈ (extChartAt I α).target) :
    ∀ t : ℝ, 0 < t → t < T → ∀ x : M, ∃ α : M, x ∈ (hper α).U ∧
      (∀ s : ℝ, Φcc s x =
        (chartAt H α).symm (I.symm ((hper α).flow (I ((chartAt H α) x)) s))) ∧
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => Φcc s x)
        (Set.Icc (0 : ℝ) (hper α).T) t
        ((mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (Set.range I)
            ((hper α).flow (I ((chartAt H α) x)) t)) ∘L
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (X t (Φcc t x)))) := by
  intro t ht0 htT x
  obtain ⟨α, hxU, hΦrepr⟩ := hrepr x
  refine ⟨α, hxU, hΦrepr, ?_⟩
  set y : E := I ((chartAt H α) x) with hy
  have ht_Icc : t ∈ Set.Icc (0 : ℝ) (hper α).T :=
    ⟨ht0.le, (htT.le).trans (hTle α)⟩
  have hconf_t : ((hper α).flow y) ⁻¹' (Set.range I) ∈
      𝓝[Set.Icc (0 : ℝ) (hper α).T] t := hconf x α hxU t ht0 htT
  have htgt_t : (hper α).flow y t ∈ (extChartAt I α).target := htgt x α hxU t ht0 htT
  have hbridge :
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I
        (fun s : ℝ => (chartAt H α).symm (I.symm ((hper α).flow y s)))
        (Set.Icc 0 (hper α).T) t
        ((mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (Set.range I)
            ((hper α).flow y t)) ∘L
          ((ContinuousLinearMap.id ℝ ℝ).smulRight
            (X t ((chartAt H α).symm (I.symm ((hper α).flow y t)))))) :=
    manifoldFlow_hasMFDerivWithinAt_of_chartLocal (I := I) X α x (hper α)
      hxU t ht_Icc hconf_t htgt_t
  have hcurve : (fun s : ℝ => Φcc s x) =
      fun s : ℝ => (chartAt H α).symm (I.symm ((hper α).flow y s)) := by
    funext s; rw [hΦrepr s]
  have hvel : (X t (Φcc t x) : E) =
      (X t ((chartAt H α).symm (I.symm ((hper α).flow y t))) : E) := by
    rw [hΦrepr t]
  rw [hcurve, hvel]
  exact hbridge

noncomputable def flowBijectiveHorizon
    (X : ℝ → ∀ x : M, TangentSpace I x)
    (hper : ∀ α : M, ChartLocalPicardData (I := I) X α)
    (hperNeg : ∀ α : M, ChartLocalPicardData (I := I) (fun t x => -(X t x)) α)
    (hBijPerChart : ∀ (Φ Ψ : ℝ → M → M),
      (∀ x, Φ 0 x = x) → (∀ x, Ψ 0 x = x) →
      (∀ x : M, ∃ α : M, ∀ s : ℝ,
        Φ s x = (chartAt H α).symm
          (I.symm ((hper α).flow (I ((chartAt H α) x)) s))) →
      (∀ x : M, ∃ α : M, ∀ s : ℝ,
        Ψ s x = (chartAt H α).symm
          (I.symm ((hperNeg α).flow (I ((chartAt H α) x)) s))) →
      ∀ α : M,
        ∃ S_α : ℝ, 0 < S_α ∧
          ∀ x ∈ (hper α).U ∩ (hperNeg α).U,
            ∀ s ∈ Set.Ico (0 : ℝ) S_α,
              Ψ s (Φ s x) = x ∧ Φ s (Ψ s x) = x) : ℝ :=
  (chart_cover_flow_bijective_two_sided_uniform_horizon (I := I) X hper hperNeg
    (glueFlow (I := I) X hper) (glueFlow (I := I) (fun t x => -(X t x)) hperNeg)
    (hBijPerChart (glueFlow (I := I) X hper)
      (glueFlow (I := I) (fun t x => -(X t x)) hperNeg)
      (glueFlow_spec (I := I) X hper).1
      (glueFlow_spec (I := I) (fun t x => -(X t x)) hperNeg).1
      (fun x => let ⟨α, _, h⟩ := (glueFlow_spec (I := I) X hper).2 x; ⟨α, h⟩)
      (fun x => let ⟨α, _, h⟩ :=
        (glueFlow_spec (I := I) (fun t x => -(X t x)) hperNeg).2 x; ⟨α, h⟩))).choose

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem exists_globalFlow_of_chartLocalFlows
    (X : ℝ → ∀ x : M, TangentSpace I x)
    (T : ℝ) (hT : 0 < T)
    (hper : ∀ α : M, ChartLocalPicardData (I := I) X α)
    (hperNeg : ∀ α : M, ChartLocalPicardData (I := I) (fun t x => -(X t x)) α)
    (hTle : ∀ α : M, T ≤ (hper α).T)
    (hLocalFwd : ∀ (Φ : ℝ → M → M) (T' : ℝ), 0 < T' →
      (∀ x : M, ∃ α : M, x ∈ (hper α).U ∧
        ∀ s : ℝ, Φ s x = (chartAt H α).symm
          (I.symm ((hper α).flow (I ((chartAt H α) x)) s))) →
      ∀ x : M, ∃ (ρ : ℝ) (_ : 0 < ρ) (flow : E → ℝ → E),
        ContDiffOn ℝ ∞ (Function.uncurry flow)
          (Metric.ball (I ((chartAt H x) x)) ρ ×ˢ Set.Ioo 0 T') ∧
        (∀ s ∈ Set.Ioo (0 : ℝ) T', ∀ y ∈ (chartAt H x).source,
          I ((chartAt H x) y) ∈ Metric.ball (I ((chartAt H x) x)) ρ →
          Φ s y = (chartAt H x).symm (I.symm (flow (I ((chartAt H x) y)) s))) ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) T',
          I.symm (flow (I ((chartAt H x) x)) t) ∈ (chartAt H x).target))
    (hLocalRev : ∀ (Ψ : ℝ → M → M) (T' : ℝ), 0 < T' →
      (∀ x : M, ∃ α : M, x ∈ (hperNeg α).U ∧
        ∀ s : ℝ, Ψ s x = (chartAt H α).symm
          (I.symm ((hperNeg α).flow (I ((chartAt H α) x)) s))) →
      ∀ x : M, ∃ (ρ : ℝ) (_ : 0 < ρ) (flow : E → ℝ → E),
        ContDiffOn ℝ ∞ (Function.uncurry flow)
          (Metric.ball (I ((chartAt H x) x)) ρ ×ˢ Set.Ioo 0 T') ∧
        (∀ s ∈ Set.Ioo (0 : ℝ) T', ∀ y ∈ (chartAt H x).source,
          I ((chartAt H x) y) ∈ Metric.ball (I ((chartAt H x) x)) ρ →
          Ψ s y = (chartAt H x).symm (I.symm (flow (I ((chartAt H x) y)) s))) ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) T',
          I.symm (flow (I ((chartAt H x) x)) t) ∈ (chartAt H x).target))
    (hBijPerChart : ∀ (Φ Ψ : ℝ → M → M),
      (∀ x, Φ 0 x = x) → (∀ x, Ψ 0 x = x) →
      (∀ x : M, ∃ α : M, ∀ s : ℝ,
        Φ s x = (chartAt H α).symm
          (I.symm ((hper α).flow (I ((chartAt H α) x)) s))) →
      (∀ x : M, ∃ α : M, ∀ s : ℝ,
        Ψ s x = (chartAt H α).symm
          (I.symm ((hperNeg α).flow (I ((chartAt H α) x)) s))) →
      ∀ α : M,
        ∃ S_α : ℝ, 0 < S_α ∧
          ∀ x ∈ (hper α).U ∩ (hperNeg α).U,
            ∀ s ∈ Set.Ico (0 : ℝ) S_α,
              Ψ s (Φ s x) = x ∧ Φ s (Ψ s x) = x)
    (hconf : ∀ x : M, ∀ α : M, x ∈ (hper α).U →
      ∀ t : ℝ, 0 < t → t < T →
        ((hper α).flow (I ((chartAt H α) x))) ⁻¹' (Set.range I) ∈
          𝓝[Set.Icc (0 : ℝ) (hper α).T] t)
    (htgt : ∀ x : M, ∀ α : M, x ∈ (hper α).U →
      ∀ t : ℝ, 0 < t → t < T →
        (hper α).flow (I ((chartAt H α) x)) t ∈ (extChartAt I α).target)
    (hThoriz : T ≤ flowBijectiveHorizon (I := I) X hper hperNeg hBijPerChart) :
    ∃ Φcc : ℝ → M → M, (∀ x : M, Φcc 0 x = x) ∧
      (∀ x : M, ∃ α : M, ∀ s : ℝ, Φcc s x =
        (chartAt H α).symm (I.symm ((hper α).flow (I ((chartAt H α) x)) s))) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) T, ∃ d : M ≃ₘ⟮I, I⟯ M, ∀ x : M, d x = Φcc t x) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∃ α : M, x ∈ (hper α).U ∧
        (∀ s : ℝ, Φcc s x =
          (chartAt H α).symm (I.symm ((hper α).flow (I ((chartAt H α) x)) s))) ∧
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => Φcc s x)
          (Set.Icc (0 : ℝ) (hper α).T) t
          ((mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (Set.range I)
              ((hper α).flow (I ((chartAt H α) x)) t)) ∘L
            ((ContinuousLinearMap.id ℝ ℝ).smulRight (X t (Φcc t x))))) := by
  classical
  set Φ : ℝ → M → M := glueFlow (I := I) X hper with hΦ_def
  set Ψ : ℝ → M → M := glueFlow (I := I) (fun t x => -(X t x)) hperNeg with hΨ_def
  obtain ⟨hΦ0, hΦreprU⟩ := glueFlow_spec (I := I) X hper
  obtain ⟨hΨ0, hΨreprU⟩ := glueFlow_spec (I := I) (fun t x => -(X t x)) hperNeg
  have hΦrepr : ∀ x : M, ∃ α : M, ∀ s : ℝ, Φ s x =
      (chartAt H α).symm (I.symm ((hper α).flow (I ((chartAt H α) x)) s)) :=
    fun x => let ⟨α, _, h⟩ := hΦreprU x; ⟨α, h⟩
  have hΨrepr : ∀ x : M, ∃ α : M, ∀ s : ℝ, Ψ s x =
      (chartAt H α).symm (I.symm ((hperNeg α).flow (I ((chartAt H α) x)) s)) :=
    fun x => let ⟨α, _, h⟩ := hΨreprU x; ⟨α, h⟩
  refine ⟨Φ, hΦ0, hΦrepr, ?_, ?_⟩
  · have hΦsmooth : ∀ t, 0 < t → t < T → ContMDiff I I ∞ (Φ t) :=
      time_dependent_vf_flow_smooth_in_space T Φ
        (hLocalFwd Φ T hT hΦreprU)
    have hΨsmooth : ∀ t, 0 < t → t < T → ContMDiff I I ∞ (Ψ t) :=
      time_dependent_vf_flow_smooth_in_space T Ψ
        (hLocalRev Ψ T hT hΨreprU)
    have hbij := (chart_cover_flow_bijective_two_sided_uniform_horizon (I := I) X hper hperNeg
      Φ Ψ
      (hBijPerChart Φ Ψ hΦ0 hΨ0 hΦrepr hΨrepr)).choose_spec
    have hTbij_def : flowBijectiveHorizon (I := I) X hper hperNeg hBijPerChart =
        (chart_cover_flow_bijective_two_sided_uniform_horizon (I := I) X hper hperNeg
          Φ Ψ
          (hBijPerChart Φ Ψ hΦ0 hΨ0 hΦrepr hΨrepr)).choose := rfl
    obtain ⟨_hTbij_pos, hΨΦ, hΦΨ⟩ := hbij
    have hΨΦ_T : ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ x : M, Ψ s (Φ s x) = x := by
      intro s hs x
      exact hΨΦ s ⟨hs.1, lt_of_lt_of_le hs.2 (by
        rw [hTbij_def] at hThoriz; exact hThoriz)⟩ x
    have hΦΨ_T : ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ x : M, Φ s (Ψ s x) = x := by
      intro s hs x
      exact hΦΨ s ⟨hs.1, lt_of_lt_of_le hs.2 (by
        rw [hTbij_def] at hThoriz; exact hThoriz)⟩ x
    intro t ht
    exact time_dependent_vf_hdiffeo_of_smooth_bijective Φ Ψ T
      hΦsmooth hΨsmooth hΨΦ_T hΦΨ_T t ht.1 ht.2
  · intro t ht x
    exact chartCover_orbit_hasMFDerivWithinAt X T Φ hper hTle
      hΦreprU hconf htgt t ht.1 ht.2 x

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem interior_local_flow_existence
    (X_DT : ℝ → ∀ x : M, TangentSpace I x) (α : M)
    (hCont : ContinuousOn (Function.uncurry (fun t x => X_DT t x))
      (Set.univ : Set (ℝ × M)))
    (hLip : ∃ L K r : ℝ, 0 < L ∧ 0 < r ∧ 0 ≤ K ∧
      ∀ t ∈ Set.Icc (0 : ℝ) L,
        LipschitzOnWith (Real.toNNReal K)
          (fun y : E => (X_DT t ((chartAt H α).symm (I.symm y)) : E))
          (Metric.ball (I ((chartAt H α) α)) r)) :
    ∃ T : ℝ, 0 < T ∧ ∃ r' : ℝ, 0 < r' ∧
      ∃ flow : E → ℝ → E,
        (∀ y ∈ Metric.closedBall (I ((chartAt H α) α)) r',
          flow y 0 = y ∧
          ∀ t ∈ Set.Icc (0 : ℝ) T,
            HasDerivWithinAt (flow y)
              ((X_DT t ((chartAt H α).symm (I.symm (flow y t)))) : E)
              (Set.Icc (0 : ℝ) T) t) :=
  time_dependent_vf_chart_local_picard_with_lipschitz (I := I) X_DT α hCont hLip

structure ChartFlowEngineInputs
    (X : ℝ → ∀ x : M, TangentSpace I x)
    (hper : ∀ α : M, ChartLocalPicardData (I := I) X α)
    (hperNeg : ∀ α : M, ChartLocalPicardData (I := I) (fun t x => -(X t x)) α) where
  localFwd : ∀ (Φ : ℝ → M → M) (T : ℝ), 0 < T →
      (∀ x : M, ∃ α : M, x ∈ (hper α).U ∧
        ∀ s : ℝ, Φ s x = (chartAt H α).symm
          (I.symm ((hper α).flow (I ((chartAt H α) x)) s))) →
      ∀ x : M, ∃ (ρ : ℝ) (_ : 0 < ρ) (flow : E → ℝ → E),
        ContDiffOn ℝ ∞ (Function.uncurry flow)
          (Metric.ball (I ((chartAt H x) x)) ρ ×ˢ Set.Ioo 0 T) ∧
        (∀ s ∈ Set.Ioo (0 : ℝ) T, ∀ y ∈ (chartAt H x).source,
          I ((chartAt H x) y) ∈ Metric.ball (I ((chartAt H x) x)) ρ →
          Φ s y = (chartAt H x).symm (I.symm (flow (I ((chartAt H x) y)) s))) ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) T,
          I.symm (flow (I ((chartAt H x) x)) t) ∈ (chartAt H x).target)
  localRev : ∀ (Ψ : ℝ → M → M) (T : ℝ), 0 < T →
      (∀ x : M, ∃ α : M, x ∈ (hperNeg α).U ∧
        ∀ s : ℝ, Ψ s x = (chartAt H α).symm
          (I.symm ((hperNeg α).flow (I ((chartAt H α) x)) s))) →
      ∀ x : M, ∃ (ρ : ℝ) (_ : 0 < ρ) (flow : E → ℝ → E),
        ContDiffOn ℝ ∞ (Function.uncurry flow)
          (Metric.ball (I ((chartAt H x) x)) ρ ×ˢ Set.Ioo 0 T) ∧
        (∀ s ∈ Set.Ioo (0 : ℝ) T, ∀ y ∈ (chartAt H x).source,
          I ((chartAt H x) y) ∈ Metric.ball (I ((chartAt H x) x)) ρ →
          Ψ s y = (chartAt H x).symm (I.symm (flow (I ((chartAt H x) y)) s))) ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) T,
          I.symm (flow (I ((chartAt H x) x)) t) ∈ (chartAt H x).target)
  bijPerChart : ∀ (Φ Ψ : ℝ → M → M),
      (∀ x, Φ 0 x = x) → (∀ x, Ψ 0 x = x) →
      (∀ x : M, ∃ α : M, ∀ s : ℝ,
        Φ s x = (chartAt H α).symm
          (I.symm ((hper α).flow (I ((chartAt H α) x)) s))) →
      (∀ x : M, ∃ α : M, ∀ s : ℝ,
        Ψ s x = (chartAt H α).symm
          (I.symm ((hperNeg α).flow (I ((chartAt H α) x)) s))) →
      ∀ α : M,
        ∃ S_α : ℝ, 0 < S_α ∧
          ∀ x ∈ (hper α).U ∩ (hperNeg α).U,
            ∀ s ∈ Set.Ico (0 : ℝ) S_α,
              Ψ s (Φ s x) = x ∧ Φ s (Ψ s x) = x

noncomputable def ChartFlowEngineInputs.flowBijectiveHorizon
    (X : ℝ → ∀ x : M, TangentSpace I x)
    (hper : ∀ α : M, ChartLocalPicardData (I := I) X α)
    (hperNeg : ∀ α : M, ChartLocalPicardData (I := I) (fun t x => -(X t x)) α)
    (hinputs : ChartFlowEngineInputs (I := I) X hper hperNeg) : ℝ :=
  DifferentialGeometry.Analysis.ODE.flowBijectiveHorizon (I := I) X hper hperNeg
    hinputs.bijPerChart

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem interior_flow_uniqueness_glue
    (X : ℝ → ∀ x : M, TangentSpace I x)
    (T : ℝ) (hT : 0 < T)
    (hper : ∀ α : M, ChartLocalPicardData (I := I) X α)
    (hperNeg : ∀ α : M, ChartLocalPicardData (I := I) (fun t x => -(X t x)) α)
    (hTle : ∀ α : M, T ≤ (hper α).T)
    (hinputs : ChartFlowEngineInputs (I := I) X hper hperNeg)
    (hThoriz : T ≤ ChartFlowEngineInputs.flowBijectiveHorizon (I := I) X hper hperNeg hinputs)
    (hconf : ∀ x : M, ∀ α : M, x ∈ (hper α).U →
      ∀ t : ℝ, 0 < t → t < T →
        ((hper α).flow (I ((chartAt H α) x))) ⁻¹' (Set.range I) ∈
          𝓝[Set.Icc (0 : ℝ) (hper α).T] t)
    (htgt : ∀ x : M, ∀ α : M, x ∈ (hper α).U →
      ∀ t : ℝ, 0 < t → t < T →
        (hper α).flow (I ((chartAt H α) x)) t ∈ (extChartAt I α).target) :
    ∃ Φcc : ℝ → M → M, (∀ x : M, Φcc 0 x = x) ∧
      (∀ x : M, ∃ α : M, ∀ s : ℝ, Φcc s x =
        (chartAt H α).symm (I.symm ((hper α).flow (I ((chartAt H α) x)) s))) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) T, ∃ d : M ≃ₘ⟮I, I⟯ M, ∀ x : M, d x = Φcc t x) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∃ α : M, x ∈ (hper α).U ∧
        (∀ s : ℝ, Φcc s x =
          (chartAt H α).symm (I.symm ((hper α).flow (I ((chartAt H α) x)) s))) ∧
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => Φcc s x)
          (Set.Icc (0 : ℝ) (hper α).T) t
          ((mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (Set.range I)
              ((hper α).flow (I ((chartAt H α) x)) t)) ∘L
            ((ContinuousLinearMap.id ℝ ℝ).smulRight (X t (Φcc t x))))) := by
  exact exists_globalFlow_of_chartLocalFlows (I := I)
    X T hT hper hperNeg hTle hinputs.localFwd hinputs.localRev hinputs.bijPerChart
    hconf htgt hThoriz

end DifferentialGeometry.Analysis.ODE

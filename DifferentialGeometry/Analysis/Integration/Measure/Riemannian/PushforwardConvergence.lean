module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped CompactlySupported ENNReal Topology

namespace DifferentialGeometry.Analysis.Measure

open DifferentialGeometry.Integral.Measure

variable {ι : Type*} {l : Filter ι}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : WithTop ℕ∞) M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

section

variable {Mk : Type*} [TopologicalSpace Mk] [ChartedSpace H Mk]
  [IsManifold I (⊤ : WithTop ℕ∞) Mk] [T2Space Mk] [SigmaCompactSpace Mk]

local instance instMeasurableSpacePushforwardConvergence : MeasurableSpace Mk := borel Mk
private local instance : BorelSpace Mk := ⟨rfl⟩

def mapRestrictRiemannianVolume
    (g : SmoothRiemannianMetric I Mk) (e : PartialDiffeomorph I I M Mk (⊤ : WithTop ℕ∞)) :
    Measure M :=
  Measure.map e.symm ((riemannianVolumeMeasure (I := I) (M := Mk) g).restrict e.target)

def mapRestrictRiemannianVolumeWithDensity
    (g : SmoothRiemannianMetric I Mk) (e : PartialDiffeomorph I I M Mk (⊤ : WithTop ℕ∞))
    (ρ : Mk → ℝ) : Measure M :=
  Measure.map e.symm
    (((riemannianVolumeMeasure (I := I) (M := Mk) g).withDensity
      (fun y => ENNReal.ofReal (ρ y))).restrict e.target)

end

variable {Mk : ι → Type*} [∀ k, TopologicalSpace (Mk k)] [∀ k, ChartedSpace H (Mk k)]
  [∀ k, IsManifold I (⊤ : WithTop ℕ∞) (Mk k)] [∀ k, T2Space (Mk k)]
  [∀ k, SigmaCompactSpace (Mk k)]

local instance instMeasurableSpaceMk (k : ι) : MeasurableSpace (Mk k) := borel (Mk k)
private local instance instBorelSpaceMk (k : ι) : BorelSpace (Mk k) := ⟨rfl⟩

theorem tendsto_integral_map_riemannianVolume_withDensity_of_tendstoLocallyUniformly
    (g : SmoothRiemannianMetric I M) (gk : ∀ k, SmoothRiemannianMetric I (Mk k))
    (e : ∀ k, PartialDiffeomorph I I M (Mk k) (⊤ : WithTop ℕ∞))
    (ρ : ∀ k, Mk k → ℝ) (ρLim : M → ℝ) (f : C_c(M, ℝ))
    (hDensity : ∀ k, Measurable (ρ k))
    (hDensityLim : Continuous ρLim)
    (hρ0 : ∀ k y, 0 ≤ ρ k y) (hρLim0 : ∀ y, 0 ≤ ρLim y)
    (hconv : TendstoLocallyUniformly (fun k y => ρ k ((e k) y)) ρLim l)
    (hvol : ∀ φ : C_c(M, ℝ),
      Tendsto (fun k => ∫ y, φ y ∂mapRestrictRiemannianVolume (gk k) (e k))
        l (𝓝 (∫ y, φ y ∂riemannianVolumeMeasure (I := I) (M := M) g)))
    (hmass : ∃ A : ℝ, ∀ᶠ k in l,
      mapRestrictRiemannianVolume (gk k) (e k) (tsupport (f : M → ℝ)) ≤ ENNReal.ofReal A)
    (hintG : ∀ᶠ k in l, Integrable
      (fun y => f y * (ρ k ((e k) y) - ρLim y))
      (mapRestrictRiemannianVolume (gk k) (e k)))
    (hintLimν : ∀ᶠ k in l, Integrable (fun y => f y * ρLim y)
      (mapRestrictRiemannianVolume (gk k) (e k)))
    (Cf : ℝ) (hCf : 0 ≤ Cf) (hf_bound : ∀ y, |f y| ≤ Cf) :
    Tendsto
      (fun k => ∫ y, f y ∂mapRestrictRiemannianVolumeWithDensity (gk k) (e k) (ρ k))
      l (𝓝 (∫ y, f y
        ∂(riemannianVolumeMeasure (I := I) (M := M) g).withDensity
          (fun y => ENNReal.ofReal (ρLim y)))) := by
  classical
  let ν : ι → Measure M := fun k => mapRestrictRiemannianVolume (gk k) (e k)
  let μ : Measure M := riemannianVolumeMeasure (I := I) (M := M) g
  let F : ι → M → ℝ := fun k y => f y * ρ k ((e k) y)
  let Flim : M → ℝ := fun y => f y * ρLim y
  let G : ι → M → ℝ := fun k y => f y * (ρ k ((e k) y) - ρLim y)
  have hK : IsCompact (tsupport (f : M → ℝ)) := f.hasCompactSupport
  have hKmeas : MeasurableSet (tsupport (f : M → ℝ)) := hK.isClosed.measurableSet
  have hFlim_cont : Continuous Flim := f.continuous.mul hDensityLim
  have hFlim_supp : HasCompactSupport Flim := f.hasCompactSupport.mul_right
  let flim : C_c(M, ℝ) := ⟨⟨Flim, hFlim_cont⟩, hFlim_supp⟩
  have hbase : Tendsto (fun k => ∫ y, Flim y ∂ν k) l (𝓝 (∫ y, Flim y ∂μ)) := by
    change Tendsto (fun k => ∫ y, flim y ∂ν k) l (𝓝 (∫ y, flim y ∂μ))
    exact hvol flim
  have hdiff_zero : Tendsto (fun k => ∫ y, G k y ∂ν k) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨A, hA⟩ := hmass
    have hA0 : 0 ≤ max A 0 := le_max_right _ _
    have hden : 0 < (max A 0 + 1) * (Cf + 1) := by positivity
    have hδ : 0 < η / ((max A 0 + 1) * (Cf + 1)) := div_pos hη hden
    have hUniform : TendstoUniformlyOn
        (fun k y => ρ k ((e k) y)) ρLim l (tsupport (f : M → ℝ)) :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
        hconv.tendstoLocallyUniformlyOn
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hUniform) _ hδ, hA, hintG]
      with k hk hAk hIk
    have hKfinite : ν k (tsupport (f : M → ℝ)) < ∞ :=
      lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hAk)
    have hnorm : ∀ y ∈ tsupport (f : M → ℝ), ‖G k y‖ ≤
        (η / ((max A 0 + 1) * (Cf + 1))) * Cf := by
      intro y hy
      have hdiff : |ρ k ((e k) y) - ρLim y| <
          η / ((max A 0 + 1) * (Cf + 1)) := by
        simpa only [Real.dist_eq, abs_sub_comm] using hk y hy
      calc ‖G k y‖ = |f y| * |ρ k ((e k) y) - ρLim y| := by simp [G]
        _ ≤ Cf * (η / ((max A 0 + 1) * (Cf + 1))) := by
          exact mul_le_mul (hf_bound y) hdiff.le (abs_nonneg _) hCf
        _ = (η / ((max A 0 + 1) * (Cf + 1))) * Cf := by ring
    have hsupp : ∀ y, y ∉ tsupport (f : M → ℝ) → G k y = 0 := by
      intro y hy
      have hf0 : f y = 0 := by
        by_contra h
        exact hy (subset_tsupport f (Function.mem_support.mpr h))
      simp [G, hf0]
    have hset : ∫ y, G k y ∂ν k = ∫ y in tsupport (f : M → ℝ), G k y ∂ν k :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm
    calc dist (∫ y, G k y ∂ν k) 0
        = ‖∫ y, G k y ∂ν k‖ := dist_zero_right _
      _ = ‖∫ y in tsupport (f : M → ℝ), G k y ∂ν k‖ := by rw [hset]
      _ ≤ (η / ((max A 0 + 1) * (Cf + 1))) * Cf *
            (ν k).real (tsupport (f : M → ℝ)) :=
        norm_setIntegral_le_of_norm_le_const hKfinite hnorm
      _ ≤ (η / ((max A 0 + 1) * (Cf + 1))) * Cf * (max A 0 + 1) := by
        gcongr
        have hle : (ν k) (tsupport (f : M → ℝ)) ≤ ENNReal.ofReal (max A 0 + 1) :=
          hAk.trans (ENNReal.ofReal_le_ofReal (le_trans (le_max_left A 0) (lt_add_one _).le))
        simpa only [Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ max A 0 + 1)] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      _ < η := by
        field_simp
        nlinarith [abs_nonneg Cf, hCf]
  have hF_eq : ∀ᶠ k in l, ∫ y, F k y ∂ν k = ∫ y, Flim y ∂ν k + ∫ y, G k y ∂ν k := by
    filter_upwards [hintLimν, hintG] with k h1 h2
    rw [← integral_add h1 h2]
    apply integral_congr_ae
    filter_upwards with y
    change f y * ρ k ((e k) y) = f y * ρLim y + f y * (ρ k ((e k) y) - ρLim y)
    ring
  have hsum : Tendsto (fun k => ∫ y, Flim y ∂ν k + ∫ y, G k y ∂ν k) l
      (𝓝 (∫ y, Flim y ∂μ + 0)) := hbase.add hdiff_zero
  have hmain : Tendsto (fun k => ∫ y, F k y ∂ν k) l (𝓝 (∫ y, Flim y ∂μ)) := by
    simpa only [add_zero] using hsum.congr' (EventuallyEq.symm hF_eq)
  have hleft : (fun k => ∫ y, f y ∂mapRestrictRiemannianVolumeWithDensity (gk k) (e k) (ρ k))
      =ᶠ[l] (fun k => ∫ y, F k y ∂ν k) := by
    filter_upwards [hintG, hintLimν] with k hIk hIlim
    let μk : Measure (Mk k) :=
      (riemannianVolumeMeasure (I := I) (M := Mk k) (gk k)).withDensity
        (fun y => ENNReal.ofReal (ρ k y))
    have hsymm : AEMeasurable (e k).symm
        (μk.restrict (e k).target) :=
      (e k).contMDiffOn_invFun.continuousOn.aemeasurable (e k).open_target.measurableSet
    have hsymm' : AEMeasurable (e k).symm
        (((riemannianVolumeMeasure (I := I) (M := Mk k) (gk k)).restrict (e k).target)) :=
      (e k).contMDiffOn_invFun.continuousOn.aemeasurable (e k).open_target.measurableSet
    have hFint : Integrable (F k) (mapRestrictRiemannianVolume (gk k) (e k)) := by
      convert hIlim.add hIk using 1
      ext y
      change f y * ρ k ((e k) y) = f y * ρLim y + f y * (ρ k ((e k) y) - ρLim y)
      ring
    calc
      (∫ y, f y ∂mapRestrictRiemannianVolumeWithDensity (gk k) (e k) (ρ k))
          = ∫ x, f ((e k).symm x) ∂(μk.restrict (e k).target) := by
            rw [mapRestrictRiemannianVolumeWithDensity]
            change (∫ y, f.toContinuousMap y ∂Measure.map (e k).symm (μk.restrict (e k).target)) =
              ∫ x, f.toContinuousMap ((e k).symm x) ∂(μk.restrict (e k).target)
            exact integral_map hsymm f.continuous.aestronglyMeasurable
      _ = ∫ x, (ENNReal.ofReal (ρ k x)).toReal • f ((e k).symm x)
            ∂((riemannianVolumeMeasure (I := I) (M := Mk k) (gk k)).restrict (e k).target) := by
            rw [restrict_withDensity (e k).open_target.measurableSet]
            exact integral_withDensity_eq_integral_toReal_smul₀
              (g := fun x => f ((e k).symm x))
              (hDensity k).ennreal_ofReal.aemeasurable
              (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
      _ = ∫ x, f ((e k).symm x) * ρ k x
            ∂((riemannianVolumeMeasure (I := I) (M := Mk k) (gk k)).restrict (e k).target) := by
            apply integral_congr_ae
            filter_upwards with x
            rw [ENNReal.toReal_ofReal (hρ0 k x), smul_eq_mul]
            ring
      _ = ∫ x, F k ((e k).symm x)
            ∂((riemannianVolumeMeasure (I := I) (M := Mk k) (gk k)).restrict (e k).target) := by
            apply integral_congr_ae
            filter_upwards [ae_restrict_mem (e k).open_target.measurableSet] with x hx
            simp only [F]
            exact congrArg (fun z => f ((e k).symm x) * ρ k z) ((e k).right_inv hx).symm
      _ = ∫ y, F k y ∂mapRestrictRiemannianVolume (gk k) (e k) := by
            rw [mapRestrictRiemannianVolume]
            exact (integral_map hsymm' hFint.aestronglyMeasurable).symm
  have hlim : (∫ y, f y
      ∂(riemannianVolumeMeasure (I := I) (M := M) g).withDensity
        (fun y => ENNReal.ofReal (ρLim y))) = ∫ y, Flim y ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (g := f) hDensityLim.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with y
    simp only [Flim, ENNReal.toReal_ofReal (hρLim0 y), smul_eq_mul]
    ring
  rw [hlim]
  exact hmain.congr' hleft.symm

end DifferentialGeometry.Analysis.Measure

end

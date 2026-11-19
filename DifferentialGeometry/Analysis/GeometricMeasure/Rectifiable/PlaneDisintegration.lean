/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation.SymmetricDensity
public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.General
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal CompactlySupported

namespace DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold

private theorem exists_slice_density :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U)
      (β : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ)), (∀ S, 0 ≤ β S) →
      ∃ e : EuclideanSpace ℝ (Fin N) → ℝ, Measurable e ∧
        (∀ᵐ x ∂V.weight, Tendsto (fun ρ : ℝ ↦
          (∫ z in closedBall x ρ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))),
            β z.2 ∂V.toMeasure) / (V.weight (closedBall x ρ)).toReal) (𝓝[>] 0) (𝓝 (e x))) ∧
        ∀ A : Set (EuclideanSpace ℝ (Fin N)), MeasurableSet A →
          ∫⁻ z in A ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))),
            ENNReal.ofReal (β z.2) ∂V.toMeasure = ∫⁻ x in A, ENNReal.ofReal (e x) ∂V.weight := by
  intro N n U V β hβ
  have hU : IsOpen U := V.isOpen_domain
  obtain ⟨γ, hγ⟩ : ∃ γ : Measure (EuclideanSpace ℝ (Fin N)), ∀ B, MeasurableSet B →
      γ B = ∫⁻ z in B ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))),
        ENNReal.ofReal (β z.2) ∂V.toMeasure :=
    ⟨(V.toMeasure.withDensity fun z ↦ ENNReal.ofReal (β z.2)).map Prod.fst, fun B hB ↦ by
      rw [Measure.map_apply measurable_fst hB, withDensity_apply _ (measurable_fst hB),
        ← Set.prod_univ]⟩
  have hγle : ∀ B, MeasurableSet B → γ B ≤ ENNReal.ofReal ‖β‖ * V.weight B := by
    intro B hB
    rw [hγ B hB, V.weight_apply hB, ← setLIntegral_const]
    exact lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal
      ((le_abs_self _).trans (β.norm_coe_le_norm z.2))
  have hγac : γ ≪ V.weight :=
    Measure.absolutelyContinuous_of_le_smul (Measure.le_iff.2 fun B hB ↦ hγle B hB)
  have hUc : V.weight Uᶜ = 0 := by
    rw [V.weight_apply hU.measurableSet.compl]
    exact V.supported
  have hγU : γ Uᶜ = 0 := by
    have := hγle Uᶜ hU.measurableSet.compl
    rwa [hUc, mul_zero, nonpos_iff_eq_zero] at this
  have hemb := MeasurableEmbedding.subtype_coe hU.measurableSet
  obtain ⟨γU, hmap, hγUfin⟩ : ∃ γU : Measure U,
      γU.map Subtype.val = γ ∧ IsLocallyFiniteMeasure γU := by
    refine ⟨γ.comap Subtype.val, ?_, ?_⟩
    · rw [map_comap_subtype_coe hU.measurableSet]
      apply Measure.restrict_eq_self_of_ae_mem
      rw [ae_iff]
      exact hγU
    · have : LocallyCompactSpace U := hU.locallyCompactSpace
      refine ⟨fun x ↦ ?_⟩
      obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
      have hK' : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
      refine ⟨K, hKx, ?_⟩
      rw [hemb.comap_apply]
      exact (hγle _ hK'.measurableSet).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_top_iff_ne_top.2 (V.weight_finite_on_compact _ hK'
          (by rintro _ ⟨y, _, rfl⟩; exact y.2))))
  have : SigmaFinite γ := by
    rw [← hmap]
    exact hemb.sigmaFinite_map
  have hdiff := V.ae_tendsto_firstVariationDensity_of_domainMeasure γU
  rw [hmap] at hdiff
  refine ⟨fun x ↦ (γ.rnDeriv V.weight x).toReal,
    (Measure.measurable_rnDeriv γ V.weight).ennreal_toReal, ?_, fun A hA ↦ ?_⟩
  · have hUae : ∀ᵐ x ∂V.weight, x ∈ U := by
      rw [ae_iff]
      exact hUc
    filter_upwards [hdiff, Measure.rnDeriv_lt_top γ V.weight, hUae] with x hx hfin hxU
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hxU
    refine ((ENNReal.tendsto_toReal hfin.ne).comp hx).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with ρ hρ
    have hfinB : V.toMeasure (closedBall x ρ ×ˢ
        (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) ≠ ∞ :=
      V.finite_on_compact _ (isCompact_closedBall x ρ)
        ((closedBall_subset_ball hρ.2).trans hrU)
    have hint : IntegrableOn
        (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦ β z.2)
        (closedBall x ρ ×ˢ univ) V.toMeasure :=
      Measure.integrableOn_of_bounded hfinB
        (β.continuous.comp continuous_snd).aestronglyMeasurable
        (M := ‖β‖) (ae_of_all _ fun z ↦ β.norm_coe_le_norm z.2)
    rw [Function.comp_apply, ENNReal.toReal_div, hγ _ measurableSet_closedBall,
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z ↦ hβ z.2),
      ENNReal.toReal_ofReal (integral_nonneg
        fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦ hβ z.2)]
  · have hRN : V.weight.withDensity (γ.rnDeriv V.weight) A = γ A := by
      rw [Measure.withDensity_rnDeriv_eq γ V.weight hγac]
    rw [withDensity_apply _ hA] at hRN
    rw [← hγ A hA, ← hRN]
    refine setLIntegral_congr_fun_ae hA ?_
    filter_upwards [Measure.rnDeriv_lt_top γ V.weight] with x hx _
    exact (ENNReal.ofReal_toReal hx.ne).symm

private theorem exists_probabilityMeasure_limit :
    ∀ (N n : ℕ) (l : Filter ℝ) (m : ℝ → Measure (Grassmannian n (EuclideanSpace ℝ (Fin N))))
      (D : Set C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ)), l.NeBot →
      (∀ᶠ ρ in l, IsProbabilityMeasure (m ρ)) →
      Dense D → (∀ f ∈ D, ∃ c : ℝ, Tendsto (fun ρ ↦ ∫ S, f S ∂(m ρ)) l (𝓝 c)) →
      ∃ η : Measure (Grassmannian n (EuclideanSpace ℝ (Fin N))), IsProbabilityMeasure η ∧
        ∀ f : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ),
          Tendsto (fun ρ ↦ ∫ S, f S ∂(m ρ)) l (𝓝 (∫ S, f S ∂η)) := by
  intro N n l m D hl hprob hD hlim
  have hint : ∀ μ : Measure (Grassmannian n (EuclideanSpace ℝ (Fin N))), IsProbabilityMeasure μ →
      ∀ f : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ), Integrable (fun S ↦ f S) μ :=
    fun μ _ f ↦ f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hest : ∀ μ : Measure (Grassmannian n (EuclideanSpace ℝ (Fin N))), IsProbabilityMeasure μ →
      ∀ f g : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ),
        dist (∫ S, f S ∂μ) (∫ S, g S ∂μ) ≤ dist f g := by
    intro μ hμ f g
    rw [dist_eq_norm, ← integral_sub (hint μ hμ f) (hint μ hμ g), dist_eq_norm]
    calc ‖∫ S, f S - g S ∂μ‖ ≤ ‖f - g‖ * μ.real univ :=
          norm_integral_le_of_norm_le_const
            (Eventually.of_forall fun S ↦ (f - g).norm_coe_le_norm S)
      _ = ‖f - g‖ := by simp
  have hconv : ∀ f : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ), ∃ c : ℝ,
      Tendsto (fun ρ ↦ ∫ S, f S ∂(m ρ)) l (𝓝 c) := by
    intro f
    refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε ↦ ?_⟩)
    obtain ⟨g, hgD, hfg⟩ := hD.exists_dist_lt f (by positivity : (0 : ℝ) < ε / 4)
    obtain ⟨c, hc⟩ := hlim g hgD
    refine ⟨ball c (ε / 2), ?_, fun x hx y hy ↦ ?_⟩
    · rw [mem_map]
      filter_upwards [hprob, hc (ball_mem_nhds c (by positivity : (0 : ℝ) < ε / 4))] with ρ hρ hgρ
      calc dist (∫ S, f S ∂(m ρ)) c
          ≤ dist (∫ S, f S ∂(m ρ)) (∫ S, g S ∂(m ρ)) + dist (∫ S, g S ∂(m ρ)) c :=
            dist_triangle _ _ _
        _ < ε / 4 + ε / 4 := add_lt_add ((hest (m ρ) hρ f g).trans_lt hfg) hgρ
        _ = ε / 2 := by ring
    · calc dist x y ≤ dist x c + dist y c := dist_triangle_right _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hx hy
        _ = ε := by ring
  choose L hL using hconv
  have hadd : ∀ f g : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ), L (f + g) = L f + L g :=
    fun f g ↦ tendsto_nhds_unique (hL (f + g)) (((hL f).add (hL g)).congr' (by
      filter_upwards [hprob] with ρ hρ
      exact (integral_add (hint _ hρ f) (hint _ hρ g)).symm))
  have hsmul : ∀ (a : ℝ) (f : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ)),
      L (a • f) = a * L f := fun a f ↦
    tendsto_nhds_unique (hL (a • f)) (((hL f).const_mul a).congr'
      (Eventually.of_forall fun ρ ↦ (integral_const_mul a _).symm))
  have hmono : ∀ f g : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ),
      (∀ S, f S ≤ g S) → L f ≤ L g := fun f g hfg ↦
    le_of_tendsto_of_tendsto (hL f) (hL g) (by
      filter_upwards [hprob] with ρ hρ
      exact integral_mono (hint _ hρ f) (hint _ hρ g) hfg)
  have hone : L 1 = 1 :=
    tendsto_nhds_unique (hL 1) (tendsto_const_nhds.congr' (by
      filter_upwards [hprob] with ρ hρ
      simp))
  let Λ : C_c(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f ↦ L f.toContinuousMap
      map_add' := fun f g ↦ hadd f.toContinuousMap g.toContinuousMap
      map_smul' := fun a f ↦ hsmul a f.toContinuousMap
      monotone' := fun f g hfg ↦ hmono f.toContinuousMap g.toContinuousMap hfg }
  have hη : ∀ f : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ),
      ∫ S, f S ∂(RealRMK.rieszMeasure Λ) = L f := fun f ↦
    RealRMK.integral_rieszMeasure Λ ⟨f, HasCompactSupport.of_compactSpace _⟩
  refine ⟨RealRMK.rieszMeasure Λ, ⟨?_⟩, fun f ↦ by rw [hη f]; exact hL f⟩
  have h1 := hη 1
  rw [hone] at h1
  simp only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one] at h1
  rwa [measureReal_def, ENNReal.toReal_eq_one_iff] at h1

private theorem ae_exists_probabilityMeasure_slice_limit :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U),
      ∀ᵐ x ∂V.weight, ∃ η : Measure (Grassmannian n (EuclideanSpace ℝ (Fin N))),
        IsProbabilityMeasure η ∧ ∀ β : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ),
          Tendsto (fun ρ : ℝ ↦
            (∫ z in closedBall x ρ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))),
              β z.2 ∂V.toMeasure) / (V.weight (closedBall x ρ)).toReal) (𝓝[>] 0)
            (𝓝 (∫ S, β S ∂η)) := by
  intro N n U V
  obtain ⟨f, hf⟩ := TopologicalSpace.exists_dense_seq C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ)
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ),
      ∀ j S, β j S = f j S + ‖f j‖ :=
    ⟨fun j ↦ f j + ContinuousMap.const (Grassmannian n (EuclideanSpace ℝ (Fin N))) ‖f j‖,
      fun _ _ ↦ rfl⟩
  have hβ_nonneg : ∀ j S, 0 ≤ β j S := fun j S ↦ by
    rw [hβ]
    linarith [neg_abs_le (f j S), Real.norm_eq_abs (f j S), (f j).norm_coe_le_norm S]
  have hlim : ∀ j, ∃ e : EuclideanSpace ℝ (Fin N) → ℝ, ∀ᵐ x ∂V.weight,
      Tendsto (fun ρ : ℝ ↦
        (∫ z in closedBall x ρ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))),
          β j z.2 ∂V.toMeasure) / (V.weight (closedBall x ρ)).toReal) (𝓝[>] 0) (𝓝 (e x)) :=
    fun j ↦ by
      obtain ⟨e, -, he, -⟩ := exists_slice_density N n U V (β j) (hβ_nonneg j)
      exact ⟨e, he⟩
  choose e he using hlim
  have hU : ∀ᵐ x ∂V.weight, x ∈ U := by
    rw [ae_iff]
    change V.weight Uᶜ = 0
    rw [V.weight_apply V.isOpen_domain.measurableSet.compl]
    exact V.supported
  filter_upwards [hU, Measure.support_mem_ae (μ := V.weight), ae_all_iff.2 he]
    with x hxU hxspt hxlim
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 V.isOpen_domain x hxU
  obtain ⟨m, hm⟩ : ∃ m : ℝ → Measure (Grassmannian n (EuclideanSpace ℝ (Fin N))), ∀ ρ, m ρ =
      (V.weight (closedBall x ρ))⁻¹ •
        (V.toMeasure.restrict (closedBall x ρ ×ˢ
          (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))))).map Prod.snd :=
    ⟨_, fun _ ↦ rfl⟩
  have hm_int : ∀ (ρ : ℝ) (g : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ)),
      ∫ S, g S ∂(m ρ) =
        (∫ z in closedBall x ρ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))),
          g z.2 ∂V.toMeasure) / (V.weight (closedBall x ρ)).toReal := by
    intro ρ g
    rw [hm, integral_smul_measure, integral_map measurable_snd.aemeasurable
      g.continuous.aestronglyMeasurable, ENNReal.toReal_inv, smul_eq_mul, div_eq_inv_mul]
  have hm_prob : ∀ ρ ∈ Ioo 0 r, IsProbabilityMeasure (m ρ) := by
    intro ρ hρ
    have hpos : 0 < V.weight (closedBall x ρ) :=
      (Measure.mem_support_iff_forall x).1 hxspt _ (closedBall_mem_nhds x hρ.1)
    have hfin : V.weight (closedBall x ρ) ≠ ∞ :=
      V.weight_finite_on_compact _ (isCompact_closedBall x ρ)
        ((closedBall_subset_ball hρ.2).trans hrU)
    constructor
    rw [hm, Measure.smul_apply, Measure.map_apply measurable_snd MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, ← V.weight_apply measurableSet_closedBall,
      smul_eq_mul]
    exact ENNReal.inv_mul_cancel hpos.ne' hfin
  have hm_lim : ∀ g ∈ range f, ∃ c : ℝ, Tendsto (fun ρ ↦ ∫ S, g S ∂(m ρ)) (𝓝[>] 0) (𝓝 c) := by
    rintro _ ⟨j, rfl⟩
    refine ⟨e j x - ‖f j‖, ((hxlim j).sub_const ‖f j‖).congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hr] with ρ hρ
    have := hm_prob ρ hρ
    rw [← hm_int]
    simp only [hβ]
    rw [integral_add ((f j).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_const _), integral_const,
      probReal_univ, one_smul, add_sub_cancel_right]
  obtain ⟨η, hη, hηlim⟩ := exists_probabilityMeasure_limit N n (𝓝[>] 0) m (range f)
    inferInstance (by filter_upwards [Ioo_mem_nhdsGT hr] using hm_prob) hf hm_lim
  exact ⟨η, hη, fun g ↦ (hηlim g).congr fun ρ ↦ hm_int ρ g⟩

private theorem lintegral_eq_lintegral_of_slice_limits :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U)
      (η : EuclideanSpace ℝ (Fin N) → Measure (Grassmannian n (EuclideanSpace ℝ (Fin N)))),
      (∀ᵐ x ∂V.weight, IsProbabilityMeasure (η x) ∧
        ∀ β : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ), Tendsto (fun ρ : ℝ ↦
          (∫ z in closedBall x ρ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))),
            β z.2 ∂V.toMeasure) / (V.weight (closedBall x ρ)).toReal) (𝓝[>] 0)
          (𝓝 (∫ S, β S ∂(η x)))) →
      ∀ (A : Set (EuclideanSpace ℝ (Fin N))) (β : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ)),
        MeasurableSet A → (∀ S, 0 ≤ β S) →
        ∫⁻ z in A ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))),
          ENNReal.ofReal (β z.2) ∂V.toMeasure =
          ∫⁻ x in A, (∫⁻ S, ENNReal.ofReal (β S) ∂(η x)) ∂V.weight := by
  intro N n U V η hη A β hA hβ
  obtain ⟨e, -, he, hslice⟩ := exists_slice_density N n U V β hβ
  rw [hslice A hA]
  refine setLIntegral_congr_fun_ae hA ?_
  filter_upwards [hη, he] with x ⟨hprob, hlim⟩ hex _
  rw [tendsto_nhds_unique hex (hlim β)]
  exact ofReal_integral_eq_lintegral_ofReal
    (β.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace β))
    (ae_of_all _ hβ)

theorem exists_plane_disintegration :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U),
      ∃ η : EuclideanSpace ℝ (Fin N) → Measure (Grassmannian n (EuclideanSpace ℝ (Fin N))),
        (∀ᵐ x ∂V.weight, IsProbabilityMeasure (η x) ∧
          ∀ β : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ),
            Tendsto (fun ρ : ℝ ↦
              (∫ z in closedBall x ρ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))),
                β z.2 ∂V.toMeasure) / (V.weight (closedBall x ρ)).toReal)
              (𝓝[>] 0) (𝓝 (∫ S, β S ∂(η x)))) ∧
        ∀ (A : Set (EuclideanSpace ℝ (Fin N)))
          (β : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ)), MeasurableSet A →
          (∀ S, 0 ≤ β S) →
          ∫⁻ z in A ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))),
            ENNReal.ofReal (β z.2) ∂V.toMeasure =
            ∫⁻ x in A, (∫⁻ S, ENNReal.ofReal (β S) ∂(η x)) ∂V.weight := by
  intro N n U V
  obtain ⟨η, hη⟩ := Filter.skolem.1 (ae_exists_probabilityMeasure_slice_limit N n U V)
  exact ⟨η, hη, lintegral_eq_lintegral_of_slice_limits N n U V η hη⟩

end DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

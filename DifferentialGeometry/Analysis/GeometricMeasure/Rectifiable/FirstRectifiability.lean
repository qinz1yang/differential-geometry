/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation.SymmetricDensity
public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.HausdorffWeight
public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.TangentGraphCover
public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.General
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

section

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

end

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal CompactlySupported Pointwise

namespace DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold

private theorem hasDimensionalDensityAt_iff_tendsto {N : ℕ} (n : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) (θ : ℝ≥0∞) :
    HasDimensionalDensityAt μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x θ ↔
      Tendsto (fun r ↦ μ (closedBall x r) /
        (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal r ^ n)) (𝓝[>] 0) (𝓝 θ) := by
  refine Iff.of_eq (congrArg (fun f ↦ Tendsto f (𝓝[>] 0) (𝓝 θ)) (funext fun r ↦ ?_))
  rw [dimensionalDensityQuotient, univ_inter, ENNReal.rpow_natCast]
  rfl

private theorem nonempty_grassmannian {N n : ℕ} (h : n ≤ N) :
    Nonempty (Grassmannian n (EuclideanSpace ℝ (Fin N))) := by
  have hli : LinearIndependent ℝ
      (fun i : Fin n ↦ EuclideanSpace.basisFun (Fin N) ℝ (Fin.castLE h i)) :=
    ((EuclideanSpace.basisFun (Fin N) ℝ).orthonormal.comp _
      (Fin.castLE_injective h)).linearIndependent
  exact ⟨⟨Submodule.span ℝ (Set.range _), (finrank_span_eq_card hli).trans (Fintype.card_fin n)⟩⟩

private theorem aemeasurable_restrict_of_integrableOn_compact {N n : ℕ}
    {U M : Set (EuclideanSpace ℝ (Fin N))} {θ : EuclideanSpace ℝ (Fin N) → ℝ} (hU : IsOpen U)
    (hMU : M ⊆ U)
    (hint : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U →
      IntegrableOn θ (M ∩ K) μHE[n]) :
    AEMeasurable θ ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict M) := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  have hM : M = ⋃ j, M ∩ Subtype.val '' compactCovering U j := by
    rw [← inter_iUnion]
    refine (inter_eq_left.2 fun x hx ↦ ?_).symm
    obtain ⟨j, hj⟩ := mem_iUnion.1 ((iUnion_compactCovering U).symm ▸ mem_univ
      (⟨x, hMU hx⟩ : U))
    exact mem_iUnion.2 ⟨j, ⟨_, hj, rfl⟩⟩
  rw [hM, aemeasurable_iUnion_iff]
  intro j
  exact (hint _ ((isCompact_compactCovering U j).image continuous_subtype_val)
    (by rintro _ ⟨y, -, rfl⟩; exact y.2)).aestronglyMeasurable.aemeasurable

private theorem ball_mass_lower_of_blowup :
    ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ : ℝ), 0 < θ → (∀ g : C_c(EuclideanSpace ℝ (Fin N), ℝ), Tendsto (fun t : ℝ ↦ t⁻¹ ^ n * ∫ z, g (t⁻¹ • (z - x)) ∂μ) (𝓝[>] 0) (𝓝 (θ * ∫ y in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), g y ∂μHE[n]))) → ∀ c : ℝ≥0∞, c < ENNReal.ofReal θ * realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) → ∀ᶠ t in 𝓝[>] (0 : ℝ), c * ENNReal.ofReal t ^ n ≤ μ (closedBall x t) := by
  intro N n μ x T θ hθ hblow c hc
  have hω : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ ∞ := (realUnitBallVolume_ne_top _ _)
  have hc_top : c ≠ ∞ := ne_top_of_lt hc
  have hcθ : c.toReal < θ * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal := by
    have h := (ENNReal.toReal_lt_toReal hc_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hω)).2 hc
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ.le] at h
  have hlim : Tendsto (fun κ : ℝ ↦ θ * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * κ ^ n) (𝓝[<] 1)
      (𝓝 (θ * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal)) := by
    have h := ((continuous_pow n).tendsto (1 : ℝ)).const_mul (θ * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal)
    rw [one_pow, mul_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hκ01 : ∀ᶠ κ in 𝓝[<] (1 : ℝ), κ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨κ, hκc, hκ0, hκ1⟩ := ((hlim.eventually (lt_mem_nhds hcθ)).and hκ01).exists
  have h1κ : 0 < 1 - κ := sub_pos.2 hκ1
  let χ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ max 0 (min 1 ((1 - ‖y‖) / (1 - κ)))
  have hχ_zero : ∀ y : EuclideanSpace ℝ (Fin N), 1 ≤ ‖y‖ → χ y = 0 := fun y hy ↦ by
    have h : (1 - ‖y‖) / (1 - κ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h1κ.le
    simp only [χ]
    rw [min_eq_right (h.trans zero_le_one), max_eq_left h]
  have hχ_one : ∀ y : EuclideanSpace ℝ (Fin N), ‖y‖ ≤ κ → χ y = 1 := fun y hy ↦ by
    have h : 1 ≤ (1 - ‖y‖) / (1 - κ) := (one_le_div h1κ).2 (by linarith)
    simp only [χ]
    rw [min_eq_left h, max_eq_right zero_le_one]
  let g : C_c(EuclideanSpace ℝ (Fin N), ℝ) :=
    ⟨⟨χ, by fun_prop⟩, HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)
      fun y hy ↦ hχ_zero y (not_le.1 fun h ↦ hy (mem_closedBall_zero_iff.2 h)).le⟩
  have hg_nonneg : ∀ y, 0 ≤ g y := fun _ ↦ le_max_left _ _
  have hg_le : ∀ y, g y ≤ 1 := fun _ ↦ max_le zero_le_one (min_le_left _ _)
  set ν : Measure (EuclideanSpace ℝ (Fin N)) :=
    (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) with hν
  have hνB : ∀ r : ℝ, 0 ≤ r → ν (closedBall 0 r) = realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal r ^ n :=
    fun r hr ↦ by
      rw [hν, Measure.restrict_apply measurableSet_closedBall, inter_comm]
      exact plane_measure_closedBall N n T r hr
  have hν1 : ν (closedBall 0 1) ≠ ∞ := by
    rw [hνB 1 zero_le_one]
    exact ENNReal.mul_ne_top hω (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hg_int : Integrable (fun y ↦ g y) ν := by
    refine ((integrableOn_const (C := (1 : ℝ)) hν1).integrable_indicator
      measurableSet_closedBall).mono' (map_continuous g).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg y)]
    by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 1
    · rw [indicator_of_mem hy]
      exact hg_le y
    · rw [indicator_of_notMem hy]
      exact (hχ_zero y (not_le.1 fun h ↦ hy (mem_closedBall_zero_iff.2 h)).le).le
  have hplane : (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * κ ^ n ≤ ∫ y, g y ∂ν := by
    have hle : ∀ y, (closedBall (0 : EuclideanSpace ℝ (Fin N)) κ).indicator 1 y ≤ g y := fun y ↦ by
      by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) κ
      · rw [indicator_of_mem hy, Pi.one_apply]
        exact (hχ_one y (mem_closedBall_zero_iff.1 hy)).ge
      · rw [indicator_of_notMem hy]
        exact hg_nonneg y
    have h := integral_mono_of_nonneg (f := (closedBall (0 : EuclideanSpace ℝ (Fin N)) κ).indicator 1)
      (Eventually.of_forall (indicator_nonneg fun _ _ ↦ zero_le_one)) hg_int
      (Eventually.of_forall hle)
    rwa [integral_indicator_one measurableSet_closedBall, measureReal_def,
      hνB κ hκ0.le, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hκ0.le] at h
  have hlt : c.toReal < θ * ∫ y, g y ∂ν :=
    calc c.toReal < θ * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * κ ^ n := hκc
      _ = θ * ((realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * κ ^ n) := mul_assoc _ _ _
      _ ≤ θ * ∫ y, g y ∂ν := mul_le_mul_of_nonneg_left hplane hθ.le
  filter_upwards [(hblow g).eventually (lt_mem_nhds hlt), self_mem_nhdsWithin] with t ht ht0
  have ht0 : 0 < t := ht0
  rcases eq_or_ne (μ (closedBall x t)) ∞ with hμt | hμt
  · rw [hμt]
    exact le_top
  have hcmp : ∫ z, g (t⁻¹ • (z - x)) ∂μ ≤ μ.real (closedBall x t) := by
    rw [← integral_indicator_one measurableSet_closedBall]
    refine integral_mono_of_nonneg (Eventually.of_forall fun z ↦ hg_nonneg _)
      ((integrableOn_const (C := (1 : ℝ)) hμt).integrable_indicator measurableSet_closedBall)
      (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ closedBall x t
    · rw [indicator_of_mem hz]
      exact hg_le _
    · rw [indicator_of_notMem hz]
      refine (hχ_zero _ ?_).le
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht0), one_le_inv_mul₀ ht0,
        ← dist_eq_norm]
      exact (not_le.1 fun h ↦ hz (mem_closedBall.2 h)).le
  have hfin : c.toReal * t ^ n < μ.real (closedBall x t) := by
    have htn : t⁻¹ ^ n * t ^ n = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ ht0.ne', one_pow]
    calc c.toReal * t ^ n < (t⁻¹ ^ n * ∫ z, g (t⁻¹ • (z - x)) ∂μ) * t ^ n :=
          mul_lt_mul_of_pos_right ht (pow_pos ht0 n)
      _ = ∫ z, g (t⁻¹ • (z - x)) ∂μ := by
          rw [mul_comm, ← mul_assoc, mul_comm (t ^ n), htn, one_mul]
      _ ≤ μ.real (closedBall x t) := hcmp
  calc c * ENNReal.ofReal t ^ n = ENNReal.ofReal (c.toReal * t ^ n) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_pow ht0.le,
          ENNReal.ofReal_toReal hc_top]
    _ ≤ ENNReal.ofReal (μ.real (closedBall x t)) := ENNReal.ofReal_le_ofReal hfin.le
    _ = μ (closedBall x t) := ofReal_measureReal hμt

private theorem ball_mass_upper_of_blowup :
    ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ r₀ : ℝ), 0 < θ → 0 < r₀ → μ (closedBall x r₀) ≠ ⊤ → (∀ g : C_c(EuclideanSpace ℝ (Fin N), ℝ), Tendsto (fun t : ℝ ↦ t⁻¹ ^ n * ∫ z, g (t⁻¹ • (z - x)) ∂μ) (𝓝[>] 0) (𝓝 (θ * ∫ y in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), g y ∂μHE[n]))) → ∀ c : ℝ≥0∞, ENNReal.ofReal θ * realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) < c → ∀ᶠ t in 𝓝[>] (0 : ℝ), μ (closedBall x t) ≤ c * ENNReal.ofReal t ^ n := by
  intro N n μ x T θ r₀ hθ hr₀ hμr₀ hblow c hc
  have hωtop : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ ∞ :=
    realUnitBallVolume_ne_top _ _
  rcases eq_or_ne c ∞ with rfl | hctop
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [ENNReal.top_mul (pow_ne_zero _ (ENNReal.ofReal_pos.2 ht).ne')]
    exact le_top
  have hθω : θ * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal < c.toReal := by
    have h := (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hωtop) hctop).2 hc
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ.le] at h
  obtain ⟨κ, hκc, hκ1⟩ : ∃ κ : ℝ, θ * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * κ ^ n < c.toReal ∧ 1 < κ := by
    have hcont : Tendsto (fun κ : ℝ ↦ θ * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * κ ^ n) (𝓝[>] 1)
        (𝓝 (θ * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * 1 ^ n)) :=
      (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
    rw [one_pow, mul_one] at hcont
    exact ((hcont.eventually (gt_mem_nhds hθω)).and self_mem_nhdsWithin).exists
  have hκ0 : 0 < κ := zero_lt_one.trans hκ1
  obtain ⟨χ, hχ⟩ : ∃ χ : EuclideanSpace ℝ (Fin N) → ℝ, χ = fun y ↦ max 0 (min 1 ((κ - ‖y‖) / (κ - 1))) :=
    ⟨_, rfl⟩
  have hχcont : Continuous χ := by
    rw [hχ]
    fun_prop
  have hχ0 : ∀ y, 0 ≤ χ y := fun y ↦ by
    rw [hχ]
    exact le_max_left _ _
  have hχ1 : ∀ y, χ y ≤ 1 := fun y ↦ by
    rw [hχ]
    exact max_le zero_le_one (min_le_left _ _)
  have hχ_one : ∀ y, ‖y‖ ≤ 1 → χ y = 1 := fun y hy ↦ by
    have h : 1 ≤ (κ - ‖y‖) / (κ - 1) := by
      rw [le_div_iff₀ (sub_pos.2 hκ1)]
      linarith
    simp only [hχ, min_eq_left h, max_eq_right zero_le_one]
  have hχ_zero : ∀ y, κ ≤ ‖y‖ → χ y = 0 := fun y hy ↦ by
    have h : (κ - ‖y‖) / (κ - 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    rw [hχ]
    exact max_eq_left ((min_le_right _ _).trans h)
  have hχsupp : HasCompactSupport χ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) κ) fun y hy ↦ ?_
    rw [mem_closedBall_zero_iff, not_le] at hy
    exact hχ_zero y hy.le
  let g : C_c(EuclideanSpace ℝ (Fin N), ℝ) := ⟨⟨χ, hχcont⟩, hχsupp⟩
  have hg0 : ∀ y, 0 ≤ g y := hχ0
  have hg1 : ∀ y, g y ≤ 1 := hχ1
  have hg_one : ∀ y, ‖y‖ ≤ 1 → g y = 1 := hχ_one
  have hg_zero : ∀ y, κ ≤ ‖y‖ → g y = 0 := hχ_zero
  have hνball : ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))))
      (closedBall 0 κ) = realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal κ ^ n := by
    rw [Measure.restrict_apply measurableSet_closedBall, inter_comm]
    exact plane_measure_closedBall N n T κ hκ0.le
  have hplane : ∫ y in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), g y ∂μHE[n] ≤
      (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * κ ^ n := by
    have hind : Integrable ((closedBall (0 : EuclideanSpace ℝ (Fin N)) κ).indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ))
        ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N)))) := by
      refine (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const ?_)
      rw [hνball]
      exact ENNReal.mul_ne_top hωtop (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    calc ∫ y in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), g y ∂μHE[n]
        ≤ ∫ y in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))),
            (closedBall (0 : EuclideanSpace ℝ (Fin N)) κ).indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) y ∂μHE[n] := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun y ↦ hg0 y) hind
            (Eventually.of_forall fun y ↦ ?_)
          by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) κ
          · rw [indicator_of_mem hy, Pi.one_apply]
            exact hg1 y
          · have hκy : κ ≤ ‖y‖ := by
              rw [mem_closedBall_zero_iff, not_le] at hy
              exact hy.le
            rw [indicator_of_notMem hy, hg_zero y hκy]
      _ = ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N)))).real
            (closedBall 0 κ) := integral_indicator_one measurableSet_closedBall
      _ = (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * κ ^ n := by
          rw [measureReal_def, hνball, ENNReal.toReal_mul, ENNReal.toReal_pow,
            ENNReal.toReal_ofReal hκ0.le]
  have hlim : θ * ∫ y in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), g y ∂μHE[n] < c.toReal :=
    (mul_le_mul_of_nonneg_left hplane hθ.le).trans_lt (by rwa [← mul_assoc])
  filter_upwards [(hblow g).eventually (gt_mem_nhds hlim), Ioo_mem_nhdsGT (div_pos hr₀ hκ0)]
    with t hlt ⟨ht0, htr⟩
  have hκt : κ * t ≤ r₀ := by
    rw [lt_div_iff₀ hκ0] at htr
    linarith
  have hfinκt : μ (closedBall x (κ * t)) ≠ ∞ :=
    ne_top_of_le_ne_top hμr₀ (measure_mono (closedBall_subset_closedBall hκt))
  have hfint : μ (closedBall x t) ≠ ∞ :=
    ne_top_of_le_ne_top hfinκt
      (measure_mono (closedBall_subset_closedBall (le_mul_of_one_le_left ht0.le hκ1.le)))
  have hnorm : ∀ z, ‖t⁻¹ • (z - x)‖ = ‖z - x‖ / t := fun z ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le), inv_mul_eq_div]
  have hint : Integrable (fun z ↦ g (t⁻¹ • (z - x))) μ := by
    have hind : Integrable ((closedBall x (κ * t)).indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ)) μ :=
      (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const hfinκt)
    refine hind.mono' ((map_continuous g).comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hg0 _)]
    by_cases hz : z ∈ closedBall x (κ * t)
    · rw [indicator_of_mem hz, Pi.one_apply]
      exact hg1 _
    · have hκz : κ ≤ ‖t⁻¹ • (z - x)‖ := by
        rw [mem_closedBall, dist_eq_norm, not_le] at hz
        rw [hnorm, le_div_iff₀ ht0]
        exact hz.le
      rw [indicator_of_notMem hz, hg_zero _ hκz]
  have hcmp : μ.real (closedBall x t) ≤ ∫ z, g (t⁻¹ • (z - x)) ∂μ := by
    rw [← integral_indicator_one measurableSet_closedBall]
    refine integral_mono_of_nonneg (Eventually.of_forall fun z ↦ ?_) hint
      (Eventually.of_forall fun z ↦ ?_)
    · exact indicator_nonneg (fun _ _ ↦ zero_le_one) z
    · dsimp only
      by_cases hz : z ∈ closedBall x t
      · have hle : ‖t⁻¹ • (z - x)‖ ≤ 1 := by
          rw [hnorm, div_le_one ht0, ← dist_eq_norm]
          exact hz
        rw [indicator_of_mem hz, Pi.one_apply, hg_one _ hle]
      · rw [indicator_of_notMem hz]
        exact hg0 _
  have hreal : μ.real (closedBall x t) ≤ c.toReal * t ^ n := by
    have heq : (t⁻¹ ^ n * ∫ z, g (t⁻¹ • (z - x)) ∂μ) * t ^ n = ∫ z, g (t⁻¹ • (z - x)) ∂μ := by
      rw [mul_right_comm, ← mul_pow, inv_mul_cancel₀ ht0.ne', one_pow, one_mul]
    rw [← heq] at hcmp
    exact hcmp.trans (mul_le_mul_of_nonneg_right hlt.le (pow_nonneg ht0.le n))
  calc μ (closedBall x t) = ENNReal.ofReal (μ.real (closedBall x t)) :=
        (ENNReal.ofReal_toReal hfint).symm
    _ ≤ ENNReal.ofReal (c.toReal * t ^ n) := ENNReal.ofReal_le_ofReal hreal
    _ = c * ENNReal.ofReal t ^ n := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hctop,
          ENNReal.ofReal_pow ht0.le]

private theorem hasDensity_of_ball_mass_bounds :
    ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) (a : ℝ≥0∞), (∀ c : ℝ≥0∞, c < a * realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) → ∀ᶠ t in 𝓝[>] (0 : ℝ), c * ENNReal.ofReal t ^ n ≤ μ (closedBall x t)) → (∀ c : ℝ≥0∞, a * realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) < c → ∀ᶠ t in 𝓝[>] (0 : ℝ), μ (closedBall x t) ≤ c * ENNReal.ofReal t ^ n) → HasDimensionalDensityAt μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x a := by
  intro N n μ x a hlow hup
  have hω0 : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ 0 :=
    (realUnitBallVolume_pos _).ne'
  have hωt : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ ∞ := realUnitBallVolume_ne_top _ _
  rw [hasDimensionalDensityAt_iff_tendsto, tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨b', hbb', hb'a⟩ := exists_between hb
    filter_upwards [hlow _ (ENNReal.mul_lt_mul_left hω0 hωt hb'a), self_mem_nhdsWithin]
      with t ht (htpos : (0 : ℝ) < t)
    have hD0 : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal t ^ n ≠ 0 :=
      mul_ne_zero hω0 (pow_ne_zero _ (ENNReal.ofReal_pos.2 htpos).ne')
    have hDt : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal t ^ n ≠ ∞ :=
      ENNReal.mul_ne_top hωt (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    refine hbb'.trans_le ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl hD0) (Or.inl hDt), ← mul_assoc]
    exact ht
  · obtain ⟨b', hab', hb'b⟩ := exists_between hb
    filter_upwards [hup _ (ENNReal.mul_lt_mul_left hω0 hωt hab')] with t ht
    exact (ENNReal.div_le_of_le_mul (by rwa [← mul_assoc])).trans_lt hb'b

theorem hasDensity_of_hasTangentPlane :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U) (x : EuclideanSpace ℝ (Fin N)) (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ : ℝ), V.hasTangentPlane x T θ → HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x (ENNReal.ofReal θ) := by
  intro N n U V x T θ hT
  have hθ : 0 < θ := hT.2.1
  obtain ⟨r₀, hr₀, hr₀U⟩ := nhds_basis_closedBall.mem_iff.1 (V.isOpen_domain.mem_nhds hT.1)
  have hμr₀ : V.weight (closedBall x r₀) ≠ ⊤ :=
    V.weight_finite_on_compact _ (isCompact_closedBall x r₀) hr₀U
  have hblow := tendsto_weight_blowup_of_hasTangentPlane N n U V x T θ hT
  exact hasDensity_of_ball_mass_bounds N n V.weight x (ENNReal.ofReal θ)
    (ball_mass_lower_of_blowup N n V.weight x T θ hθ hblow)
    (ball_mass_upper_of_blowup N n V.weight x T θ r₀ hθ hr₀ hμr₀ hblow)

theorem hasTangentPlane_unique :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U) (x : EuclideanSpace ℝ (Fin N))
      (T T' : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ θ' : ℝ),
      V.hasTangentPlane x T θ → V.hasTangentPlane x T' θ' → T' = T ∧ θ' = θ := by
  intro N n U V x T T' θ θ' hT hT'
  have hθ : θ' = θ :=
    (ENNReal.ofReal_eq_ofReal_iff hT'.2.1.le hT.2.1.le).mp
      (tendsto_nhds_unique (hasDensity_of_hasTangentPlane N n U V x T' θ' hT')
        (hasDensity_of_hasTangentPlane N n U V x T θ hT))
  refine ⟨?_, hθ⟩
  have hmeasure : (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (T'.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) =
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) := by
    have := regular_euclideanHausdorffMeasure_restrict_submodule T'.finrank_eq
    have := regular_euclideanHausdorffMeasure_restrict_submodule T.finrank_eq
    refine Measure.ext_of_integral_eq_on_compactlySupported fun g ↦ ?_
    have h := tendsto_nhds_unique (tendsto_weight_blowup_of_hasTangentPlane N n U V x T' θ' hT' g)
      (tendsto_weight_blowup_of_hasTangentPlane N n U V x T θ hT g)
    rw [hθ] at h
    exact mul_left_cancel₀ hT.2.1.ne' h
  have hplane : T'.toSubmodule = T.toSubmodule := by
    apply SetLike.ext'
    rw [← support_euclideanHausdorffMeasure_restrict_submodule T'.finrank_eq,
      ← support_euclideanHausdorffMeasure_restrict_submodule T.finrank_eq, hmeasure]
  exact Grassmannian.ext hplane

private theorem tangent_points_flat_graph_cover :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U), (∀ L : ℝ, 0 < L → L ≤ 1 → ∀ P : Grassmannian n (EuclideanSpace ℝ (Fin N)), ∃ Γ : ℕ → Set (EuclideanSpace ℝ (Fin N)), (∀ i, IsClosed (Γ i)) ∧ (∀ i, ∀ y ∈ Γ i, ∀ z ∈ Γ i, ‖(y - z) - P.starProjection (y - z)‖ ≤ L * ‖P.starProjection (y - z)‖) ∧ ∀ (x : EuclideanSpace ℝ (Fin N)) (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ : ℝ), V.hasTangentPlane x T θ → (∀ v : EuclideanSpace ℝ (Fin N), ‖T.starProjection v - P.starProjection v‖ ≤ L / 4 * ‖v‖) → ∃ i, x ∈ Γ i) → ∀ L : ℝ, 0 < L → L ≤ 1 → ∃ C : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)) × Set (EuclideanSpace ℝ (Fin N))), C.Countable ∧ (∀ c ∈ C, IsClosed c.2 ∧ ∀ y ∈ c.2, ∀ z ∈ c.2, ‖(y - z) - c.1.starProjection (y - z)‖ ≤ L * ‖c.1.starProjection (y - z)‖) ∧ {x | ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ : ℝ), V.hasTangentPlane x T θ} ⊆ ⋃ c ∈ C, c.2 := by
  intro N n U V hcov L hL0 hL1
  let Φ : Grassmannian n (EuclideanSpace ℝ (Fin N)) →
      (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) := fun S ↦ S.starProjection
  have hΦ : Continuous Φ := Grassmannian.continuous_starProjection
  have hΦapp : ∀ S v, Φ S v = S.starProjection v := fun _ _ ↦ rfl
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Grassmannian n (EuclideanSpace ℝ (Fin N)))
  have hnet : ∀ T : Grassmannian n (EuclideanSpace ℝ (Fin N)), ∃ P ∈ D, ∀ v : EuclideanSpace ℝ (Fin N),
      ‖T.starProjection v - P.starProjection v‖ ≤ L / 4 * ‖v‖ := by
    intro T
    have hopen : IsOpen {S | ‖Φ S - Φ T‖ < L / 4} :=
      isOpen_lt (continuous_norm.comp (hΦ.sub continuous_const)) continuous_const
    obtain ⟨P, hPD, hP⟩ := hDd.exists_mem_open hopen ⟨T, by simpa using div_pos hL0 four_pos⟩
    refine ⟨P, hPD, fun v ↦ ?_⟩
    have hTP : ‖Φ T - Φ P‖ ≤ L / 4 := by
      rw [norm_sub_rev]
      exact le_of_lt hP
    simpa [hΦapp] using (Φ T - Φ P).le_of_opNorm_le hTP v
  choose Γ hΓc hΓg hΓx using hcov L hL0 hL1
  refine ⟨(fun p : Grassmannian n (EuclideanSpace ℝ (Fin N)) × ℕ ↦ (p.1, Γ p.1 p.2)) '' (D ×ˢ univ),
    (hDc.prod countable_univ).image _, ?_, ?_⟩
  · rintro c ⟨⟨P, i⟩, -, rfl⟩
    exact ⟨hΓc P i, hΓg P i⟩
  · rintro x ⟨T, θ, hx⟩
    obtain ⟨P, hPD, hP⟩ := hnet T
    obtain ⟨i, hi⟩ := hΓx P x T θ hx hP
    exact mem_iUnion₂.2 ⟨(P, Γ P i), ⟨(P, i), ⟨hPD, mem_univ i⟩, rfl⟩, hi⟩

private theorem countablyRectifiable_of_graph_cover :
    ∀ (N n : ℕ) (M : Set (EuclideanSpace ℝ (Fin N))) (C : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)) × Set (EuclideanSpace ℝ (Fin N)))), C.Countable → (∀ c ∈ C, ∀ y ∈ c.2, ∀ z ∈ c.2, ‖(y - z) - c.1.starProjection (y - z)‖ ≤ ‖c.1.starProjection (y - z)‖) → M ⊆ ⋃ c ∈ C, c.2 → CountablyRectifiable n M := by
  intro N n M C hC hgraph hM
  have hpyth : ∀ (P : Grassmannian n (EuclideanSpace ℝ (Fin N))) (v : EuclideanSpace ℝ (Fin N)),
      ‖v‖ ^ 2 = ‖P.starProjection v‖ ^ 2 + ‖v - P.starProjection v‖ ^ 2 := by
    intro P v
    have horth : inner ℝ (P.starProjection v) (v - P.starProjection v) = 0 := by
      rw [real_inner_comm]
      exact P.toSubmodule.starProjection_inner_eq_zero v _
        (P.toSubmodule.starProjection_apply_mem v)
    have h := norm_add_sq_real (P.starProjection v) (v - P.starProjection v)
    rw [horth, add_sub_cancel] at h
    linarith
  have hparam : ∀ P : Grassmannian n (EuclideanSpace ℝ (Fin N)), ∃ ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N),
      ∀ x ∈ P.toSubmodule, ∃ a, ι a = x := by
    intro P
    let b := (stdOrthonormalBasis ℝ P.toSubmodule).reindex (finCongr P.finrank_eq)
    exact ⟨P.toSubmodule.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry,
      fun x hx ↦ ⟨b.repr ⟨x, hx⟩, by simp⟩⟩
  have hone : ∀ (P : Grassmannian n (EuclideanSpace ℝ (Fin N))) (Γ : Set (EuclideanSpace ℝ (Fin N))),
      (∀ y ∈ Γ, ∀ z ∈ Γ,
        ‖(y - z) - P.starProjection (y - z)‖ ≤ ‖P.starProjection (y - z)‖) →
      ∃ (K : NNReal) (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)),
        LipschitzWith K F ∧ Γ ⊆ range F := by
    intro P Γ hΓ
    have hkey : ∀ y ∈ Γ, ∀ z ∈ Γ,
        ‖y - z‖ ≤ Real.sqrt 2 * ‖P.starProjection y - P.starProjection z‖ := by
      intro y hy z hz
      have hsub : P.starProjection (y - z) =
          P.starProjection y - P.starProjection z :=
        map_sub P.starProjection y z
      have h1 := hpyth P (y - z)
      have h2 := hΓ y hy z hz
      have h3 : ‖y - z‖ ^ 2 ≤ 2 * ‖P.starProjection (y - z)‖ ^ 2 := by
        nlinarith [norm_nonneg ((y - z) - P.starProjection (y - z)),
          norm_nonneg (P.starProjection (y - z))]
      rw [hsub] at h3
      calc ‖y - z‖ = Real.sqrt (‖y - z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (2 * ‖P.starProjection y - P.starProjection z‖ ^ 2) :=
          Real.sqrt_le_sqrt h3
        _ = Real.sqrt 2 * ‖P.starProjection y - P.starProjection z‖ := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)]
    have hinj : InjOn (P).starProjection Γ := by
      intro y hy z hz hyz
      have h := hkey y hy z hz
      rw [hyz, sub_self, norm_zero, mul_zero] at h
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
    let h := Function.invFunOn (P).starProjection Γ
    have hleft : ∀ y ∈ Γ, h (P.starProjection y) = y :=
      fun y hy ↦ hinj.leftInvOn_invFunOn hy
    obtain ⟨ι, hι⟩ := hparam P
    let S : Set (EuclideanSpace ℝ (Fin n)) := ι ⁻¹' (P.starProjection '' Γ)
    have hk : LipschitzOnWith (Real.toNNReal (Real.sqrt 2)) (fun a ↦ h (ι a)) S := by
      refine LipschitzOnWith.of_dist_le' fun a ha b hb ↦ ?_
      obtain ⟨y, hy, hya⟩ := ha
      obtain ⟨z, hz, hzb⟩ := hb
      have hka : h (ι a) = y := by rw [← hya, hleft y hy]
      have hkb : h (ι b) = z := by rw [← hzb, hleft z hz]
      rw [hka, hkb, dist_eq_norm, dist_eq_norm]
      calc ‖y - z‖ ≤ Real.sqrt 2 * ‖P.starProjection y - P.starProjection z‖ :=
            hkey y hy z hz
        _ = Real.sqrt 2 * ‖a - b‖ := by rw [hya, hzb, ← map_sub, ι.norm_map]
    obtain ⟨F, hF, hkF⟩ := hk.extend_finite_dimension
    refine ⟨_, F, hF, fun y hy ↦ ?_⟩
    obtain ⟨a, ha⟩ := hι (P.starProjection y) (P.toSubmodule.starProjection_apply_mem y)
    refine ⟨a, ?_⟩
    rw [← hkF (show a ∈ S from ⟨y, hy, ha.symm⟩)]
    change h (ι a) = y
    rw [ha, hleft y hy]
  have hrect : ∀ S ∈ (fun c : Grassmannian n (EuclideanSpace ℝ (Fin N)) × Set (EuclideanSpace ℝ (Fin N)) ↦ c.2) '' C,
      CountablyRectifiable n S := by
    rintro S ⟨c, hc, rfl⟩
    obtain ⟨K, F, hF, hsub⟩ := hone c.1 c.2 (hgraph c hc)
    exact (countablyRectifiable_range hF).mono hsub
  refine (countablyRectifiable_sUnion (hC.image _) hrect).mono ?_
  rwa [sUnion_image]

private theorem integral_eq_setIntegral_mul :
    ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (M K : Set (EuclideanSpace ℝ (Fin N))) (θ h : EuclideanSpace ℝ (Fin N) → ℝ), NullMeasurableSet M μHE[n] → (∀ y ∈ M, 0 < θ y) → MeasurableSet K → IntegrableOn θ (M ∩ K) μHE[n] → (∀ B : Set (EuclideanSpace ℝ (Fin N)), MeasurableSet B → μ B = ∫⁻ y in B ∩ M, ENNReal.ofReal (θ y) ∂μHE[n]) → (∀ z, z ∉ K → h z = 0) → ∫ z, h z ∂μ = ∫ z in M, h z * θ z ∂μHE[n] := by
  intro N n μ M K θ h hM hθ hK hθK hμ hh
  have hrestr : μ.restrict K =
      ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (M ∩ K)).withDensity
        (fun y ↦ ENNReal.ofReal (θ y)) := by
    ext B hB
    rw [Measure.restrict_apply hB, hμ _ (hB.inter hK), withDensity_apply _ hB,
      Measure.restrict_restrict hB, inter_assoc, inter_comm K M]
  have hMK : NullMeasurableSet (M ∩ K) (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) :=
    hM.inter hK.nullMeasurableSet
  calc ∫ z, h z ∂μ = ∫ z in K, h z ∂μ :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hh).symm
    _ = ∫ z, (ENNReal.ofReal (θ z)).toReal • h z
          ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (M ∩ K)) := by
        rw [hrestr, integral_withDensity_eq_integral_toReal_smul₀
          (Integrable.aemeasurable hθK).ennreal_ofReal
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    _ = ∫ z in M ∩ K, h z * θ z ∂μHE[n] := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem₀ hMK] with z hz
        rw [ENNReal.toReal_ofReal (hθ z hz.1).le, smul_eq_mul, mul_comm]
    _ = ∫ z in M, h z * θ z ∂μHE[n] :=
        (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hM inter_subset_left
          (Eventually.of_forall fun z hz ↦ by
            rw [hh z fun hzK ↦ hz.2 ⟨hz.1, hzK⟩, zero_mul])).symm

theorem setIntegral_blowUp_image :
    ∀ (N n : ℕ) (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) (M : Set (EuclideanSpace ℝ (Fin N))) (F : EuclideanSpace ℝ (Fin N) → ℝ), 0 < r → ∫ y in blowUp x r '' M, F y ∂μHE[n] = r⁻¹ ^ n * ∫ z in M, F (blowUp x r z) ∂μHE[n] := by
  intro N n x r M F hr
  let η : EuclideanSpace ℝ (Fin N) ≃ₜ EuclideanSpace ℝ (Fin N) :=
    (Homeomorph.subRight x).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))
  have hη : (η : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) = blowUp x r := rfl
  have hemb : MeasurableEmbedding η := η.measurableEmbedding
  have hpre : ∀ S : Set (EuclideanSpace ℝ (Fin N)), (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) (η ⁻¹' S) =
      ENNReal.ofReal (r ^ n) * μHE[n] S := by
    intro S
    have hS : (η : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) ⁻¹' S = (fun y ↦ x + y) '' (r • S) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_smul_set]
      constructor
      · intro h
        refine ⟨r • (r⁻¹ • (y - x)), ⟨_, h, rfl⟩, ?_⟩
        simp [smul_smul, mul_inv_cancel₀ hr.ne']
      · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        simpa [η, smul_smul, inv_mul_cancel₀ hr.ne'] using hs
    rw [hS, (isometry_add_left x).euclideanHausdorffMeasure_image,
      Measure.euclideanHausdorffMeasure_smul₀ n hr.ne', ENNReal.smul_def, smul_eq_mul,
      ENNReal.coe_pow, ← enorm_eq_nnnorm, Real.enorm_eq_ofReal hr.le, ENNReal.ofReal_pow hr.le]
  have hmap : (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).map η =
      ENNReal.ofReal (r ^ n) • (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) := by
    ext S hS
    rw [Measure.map_apply hemb.measurable hS, hpre, Measure.smul_apply, smul_eq_mul]
  have hres : ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict M).map η =
      ENNReal.ofReal (r ^ n) • (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (η '' M) := by
    rw [← Measure.restrict_smul, ← hmap, hemb.restrict_map, Set.preimage_image_eq M η.injective]
  have hcov : ∫ z in M, F (η z) ∂μHE[n] = r ^ n * ∫ y in η '' M, F y ∂μHE[n] := by
    rw [← hemb.integral_map, hres, integral_smul_measure,
      ENNReal.toReal_ofReal (pow_nonneg hr.le n), smul_eq_mul]
  rw [← hη, hcov, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow, one_mul]

theorem hasWeightedApproximateTangentSpaceAt_iff_of_hasTangentPlane :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U) (M : Set (EuclideanSpace ℝ (Fin N))) (θ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) (T : Grassmannian n (EuclideanSpace ℝ (Fin N))), NullMeasurableSet M μHE[n] → (∀ y ∈ M, 0 < θ y) → (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → IntegrableOn θ (M ∩ K) μHE[n]) → (∀ B : Set (EuclideanSpace ℝ (Fin N)), MeasurableSet B → V.weight B = ∫⁻ y in B ∩ M, ENNReal.ofReal (θ y) ∂μHE[n]) → V.hasTangentPlane x T (θ x) → ∀ S : Grassmannian n (EuclideanSpace ℝ (Fin N)), HasWeightedApproximateTangentSpaceAt n M θ x S.toSubmodule ↔ S = T := by
  intro N n U V M θ x T hM hθ hint hweight hT
  have hTM : HasWeightedApproximateTangentSpaceAt n M θ x T.toSubmodule := by
    refine ⟨T.finrank_eq, fun f ↦ ?_⟩
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 V.isOpen_domain x hT.1
    obtain ⟨R₀, hR₀⟩ :=
      f.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin N))
    have hR : (0 : ℝ) < max R₀ 1 := lt_max_of_lt_right one_pos
    refine (tendsto_weight_blowup_of_hasTangentPlane N n U V x T (θ x) hT f).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (div_pos hε hR)] with r hr
    have hr0 : 0 < r := hr.1
    have hKU : closedBall x (r * max R₀ 1) ⊆ U :=
      (closedBall_subset_ball ((lt_div_iff₀ hR).1 hr.2)).trans hεU
    have hvanish : ∀ z, z ∉ closedBall x (r * max R₀ 1) → f (r⁻¹ • (z - x)) = 0 := by
      intro z hz
      by_contra hfz
      have hmem := hR₀ (subset_tsupport _ hfz)
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le] at hmem
      refine hz (mem_closedBall_iff_norm.2 ?_)
      calc ‖z - x‖ = r * (r⁻¹ * ‖z - x‖) := by
            rw [← mul_assoc, mul_inv_cancel₀ hr0.ne', one_mul]
        _ ≤ r * max R₀ 1 := mul_le_mul_of_nonneg_left (hmem.trans (le_max_left _ _)) hr0.le
    have h₁ : ∫ z, f (r⁻¹ • (z - x)) ∂V.weight =
        ∫ z in M, f (r⁻¹ • (z - x)) * θ z ∂μHE[n] :=
      integral_eq_setIntegral_mul N n V.weight M
        (closedBall x (r * max R₀ 1)) θ (fun z ↦ f (r⁻¹ • (z - x))) hM hθ
        measurableSet_closedBall (hint _ (isCompact_closedBall x _) hKU) hweight hvanish
    have h₂ : ∫ y in blowUp x r '' M, f y * θ (x + r • y) ∂μHE[n] =
        r⁻¹ ^ n * ∫ z in M, f (blowUp x r z) *
          θ (x + r • blowUp x r z) ∂μHE[n] :=
      setIntegral_blowUp_image N n x r M (fun y ↦ f y * θ (x + r • y)) hr0
    have h₃ : ∀ z, f (blowUp x r z) * θ (x + r • blowUp x r z) =
        f (r⁻¹ • (z - x)) * θ z := fun z ↦ by
      rw [blowUp, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, add_sub_cancel]
    simp only [h₃] at h₂
    rw [h₁, h₂]
  intro S
  refine ⟨fun hS ↦ ?_, fun hST ↦ hST ▸ hTM⟩
  have hplane : S.toSubmodule = T.toSubmodule :=
    HasWeightedApproximateTangentSpaceAt.unique hT.2.1.ne' hS hTM
  exact Grassmannian.ext hplane

private theorem tendsto_product_blowup :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U) (x : EuclideanSpace ℝ (Fin N)) (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ : ℝ), V.hasTangentPlane x T θ → ∀ (g : C_c(EuclideanSpace ℝ (Fin N), ℝ)) (β : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ)), Tendsto (fun t : ℝ ↦ t⁻¹ ^ n * ∫ z, g (t⁻¹ • (z.1 - x)) * β z.2 ∂V.toMeasure) (𝓝[>] 0) (𝓝 (θ * (β T * ∫ y in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), g y ∂μHE[n]))) := by
  intro N n U V x T θ hT g β
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦ g z.1 * β z.2) :=
    (g.continuous.comp continuous_fst).mul (β.continuous.comp continuous_snd)
  have hsupp : HasCompactSupport (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦ g z.1 * β z.2) := by
    refine HasCompactSupport.intro (g.hasCompactSupport.isCompact.prod isCompact_univ) ?_
    intro z hz
    have hz1 : z.1 ∉ tsupport g := fun h ↦ hz ⟨h, mem_univ _⟩
    simp [image_eq_zero_of_notMem_tsupport hz1]
  let f : C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ) := ⟨⟨_, hcont⟩, hsupp⟩
  have h := (hasTangentPlane_iff.1 hT).2.2 f
  have hplane : ∫ z, f z ∂(Varifold.planeVarifoldMeasure T) =
      β T * ∫ y in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), g y ∂μHE[n] := by
    rw [Varifold.planeVarifoldMeasure, integral_map (φ := fun y : EuclideanSpace ℝ (Fin N) ↦ (y, T))
      (continuous_id.prodMk continuous_const).aemeasurable (map_continuous f).aestronglyMeasurable]
    change ∫ y in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), g y * β T ∂μHE[n] = _
    rw [integral_mul_const, mul_comm]
  have hresc : ∀ t ∈ Ioi (0 : ℝ), ∫ z, f z ∂(ENNReal.ofReal (t⁻¹ ^ n) •
        V.toMeasure.map (rescalePointMap (n := n) x t)) =
      t⁻¹ ^ n * ∫ z, g (t⁻¹ • (z.1 - x)) * β z.2 ∂V.toMeasure := by
    intro t ht
    rw [integral_smul_measure,
      integral_map (φ := rescalePointMap (n := n) x t)
        (show Continuous (rescalePointMap (n := n) x t) by
          unfold rescalePointMap; fun_prop).aemeasurable (map_continuous f).aestronglyMeasurable,
      ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr (mem_Ioi.mp ht).le) n), smul_eq_mul]
    rfl
  rw [hplane] at h
  exact h.congr' (eventually_nhdsWithin_of_forall hresc)

private theorem ball_cutoff_sandwich :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U) (x : EuclideanSpace ℝ (Fin N)) (β : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ)) (κ t : ℝ), 0 < κ → κ < 1 → 0 < t → closedBall x (2 * t) ⊆ U → (∀ S, 0 ≤ β S) → (∫ z, max 0 (min 1 ((1 - ‖t⁻¹ • (z.1 - x)‖) / κ)) * β z.2 ∂V.toMeasure) ≤ ∫ z in closedBall x t ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), β z.2 ∂V.toMeasure ∧ ∫ z in closedBall x t ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), β z.2 ∂V.toMeasure ≤ ∫ z, max 0 (min 1 ((1 + κ - ‖t⁻¹ • (z.1 - x)‖) / κ)) * β z.2 ∂V.toMeasure := by
  intro N n U V x β κ t hκ hκ1 ht hU hβ
  have hK : V.toMeasure (closedBall x (2 * t) ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) ≠ ∞ :=
    V.finite_on_compact _ (isCompact_closedBall x (2 * t)) hU
  have hB : MeasurableSet (closedBall x t ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) :=
    measurableSet_closedBall.prod MeasurableSet.univ
  have hβb : ∀ S, ‖β S‖ ≤ ‖β‖ := β.norm_coe_le_norm
  have hw : ∀ y : EuclideanSpace ℝ (Fin N), ‖t⁻¹ • (y - x)‖ = dist y x / t := fun y ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le), dist_eq_norm, inv_mul_eq_div]
  have hin : ∀ z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)),
      z ∈ closedBall x t ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) ↔ ‖t⁻¹ • (z.1 - x)‖ ≤ 1 := fun z ↦ by
    rw [mem_prod, mem_closedBall, hw, div_le_one ht, and_iff_left (mem_univ _)]
  have hfar : ∀ z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)),
      z ∉ closedBall x (2 * t) ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) → 2 < ‖t⁻¹ • (z.1 - x)‖ := by
    intro z hz
    rw [mem_prod, mem_closedBall, and_iff_left (mem_univ _), not_le] at hz
    rw [hw, lt_div_iff₀ ht]
    exact hz
  have hχ0 : ∀ a r : ℝ, 0 ≤ max 0 (min 1 ((a - r) / κ)) := fun a r ↦ le_max_left _ _
  have hχ1 : ∀ a r : ℝ, max 0 (min 1 ((a - r) / κ)) ≤ 1 := fun a r ↦
    max_le zero_le_one (min_le_left _ _)
  have hχz : ∀ a r : ℝ, a ≤ r → max 0 (min 1 ((a - r) / κ)) = 0 := fun a r h ↦
    max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hκ.le))
  have hχo : ∀ a r : ℝ, r ≤ a - κ → max 0 (min 1 ((a - r) / κ)) = 1 := fun a r h ↦ by
    rw [min_eq_left ((one_le_div hκ).2 (by linarith)), max_eq_right zero_le_one]
  have hint : ∀ k : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) → ℝ, AEStronglyMeasurable k V.toMeasure →
      (∀ z, ‖k z‖ ≤ ‖β‖) →
      (∀ z, z ∉ closedBall x (2 * t) ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) → k z = 0) →
      Integrable k V.toMeasure := fun k hk hb h0 ↦
    (Measure.integrableOn_of_bounded hK hk (ae_of_all _ hb)).integrable_of_forall_notMem_eq_zero h0
  have hβc : Continuous fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦ β z.2 :=
    β.continuous.comp continuous_snd
  have hbd : ∀ (a : ℝ) (z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))),
      ‖max 0 (min 1 ((a - ‖t⁻¹ • (z.1 - x)‖) / κ)) * β z.2‖ ≤ ‖β‖ := fun a z ↦ by
    rw [norm_mul, Real.norm_of_nonneg (hχ0 _ _)]
    exact (mul_le_mul (hχ1 _ _) (hβb _) (norm_nonneg _) zero_le_one).trans (one_mul _).le
  have hm : Integrable (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦
      max 0 (min 1 ((1 - ‖t⁻¹ • (z.1 - x)‖) / κ)) * β z.2) V.toMeasure := by
    refine hint _ (Continuous.aestronglyMeasurable (by fun_prop)) (hbd 1) fun z hz ↦ ?_
    rw [hχz 1 _ (by linarith [hfar z hz]), zero_mul]
  have hp : Integrable (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦
      max 0 (min 1 ((1 + κ - ‖t⁻¹ • (z.1 - x)‖) / κ)) * β z.2) V.toMeasure := by
    refine hint _ (Continuous.aestronglyMeasurable (by fun_prop)) (hbd (1 + κ)) fun z hz ↦ ?_
    rw [hχz (1 + κ) _ (by linarith [hfar z hz]), zero_mul]
  have hi : Integrable ((closedBall x t ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))).indicator
      fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦ β z.2) V.toMeasure := by
    refine hint _ (hβc.aestronglyMeasurable.indicator hB)
      (fun z ↦ (norm_indicator_le_norm_self _ z).trans (hβb _)) fun z hz ↦ ?_
    refine indicator_of_notMem (fun hzB ↦ hz ?_) _
    exact ⟨mem_closedBall.2 ((mem_closedBall.1 hzB.1).trans (by linarith)), mem_univ _⟩
  have hle₁ : (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦
      max 0 (min 1 ((1 - ‖t⁻¹ • (z.1 - x)‖) / κ)) * β z.2) ≤
      (closedBall x t ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))).indicator fun z ↦ β z.2 := by
    intro z
    dsimp only
    by_cases hz : z ∈ closedBall x t ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))
    · rw [indicator_of_mem hz]
      exact mul_le_of_le_one_left (hβ _) (hχ1 _ _)
    · rw [indicator_of_notMem hz, hχz 1 _ (not_le.1 (mt (hin z).2 hz)).le, zero_mul]
  have hle₂ : (closedBall x t ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))).indicator
      (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦ β z.2) ≤
      fun z ↦ max 0 (min 1 ((1 + κ - ‖t⁻¹ • (z.1 - x)‖) / κ)) * β z.2 := by
    intro z
    dsimp only
    by_cases hz : z ∈ closedBall x t ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))
    · rw [indicator_of_mem hz, hχo (1 + κ) _ (by linarith [(hin z).1 hz]), one_mul]
    · rw [indicator_of_notMem hz]
      exact mul_nonneg (hχ0 _ _) (hβ _)
  rw [← integral_indicator hB]
  exact ⟨integral_mono hm hi hle₁, integral_mono hi hp hle₂⟩

private theorem plane_cutoff_bounds :
    ∀ (N n : ℕ) (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (κ : ℝ), 0 < κ → κ < 1 → (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * (1 - κ) ^ n ≤ ∫ y in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), max 0 (min 1 ((1 - ‖y‖) / κ)) ∂μHE[n] ∧ ∫ y in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), max 0 (min 1 ((1 + κ - ‖y‖) / κ)) ∂μHE[n] ≤ (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * (1 + κ) ^ n := by
  intro N n T κ hκ hκ1
  set μ : Measure (EuclideanSpace ℝ (Fin N)) :=
    (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) with hμ
  have hball : ∀ r : ℝ, 0 ≤ r → μ (closedBall 0 r) = realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal r ^ n := by
    intro r hr
    rw [hμ, Measure.restrict_apply measurableSet_closedBall, inter_comm]
    exact plane_measure_closedBall N n T r hr
  have hfin : ∀ r : ℝ, 0 ≤ r → μ (closedBall 0 r) ≠ ∞ := by
    intro r hr
    rw [hball r hr]
    exact ENNReal.mul_ne_top (realUnitBallVolume_ne_top _ _) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hreal : ∀ r : ℝ, 0 ≤ r → μ.real (closedBall 0 r) = (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * r ^ n := by
    intro r hr
    rw [measureReal_def, hball r hr, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr]
  have hχ0 : ∀ (a : ℝ) (y : EuclideanSpace ℝ (Fin N)), 0 ≤ max 0 (min 1 ((a - ‖y‖) / κ)) :=
    fun a y ↦ le_max_left _ _
  have hχ1 : ∀ (a : ℝ) (y : EuclideanSpace ℝ (Fin N)), max 0 (min 1 ((a - ‖y‖) / κ)) ≤ 1 :=
    fun a y ↦ max_le zero_le_one (min_le_left _ _)
  have hχ_out : ∀ (a : ℝ) (y : EuclideanSpace ℝ (Fin N)), a ≤ ‖y‖ → max 0 (min 1 ((a - ‖y‖) / κ)) = 0 :=
    fun a y hy ↦ max_eq_left
      ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hy) hκ.le))
  have hχ_in : ∀ (a : ℝ) (y : EuclideanSpace ℝ (Fin N)), ‖y‖ ≤ a - κ → max 0 (min 1 ((a - ‖y‖) / κ)) = 1 := by
    intro a y hy
    rw [min_eq_left ((le_div_iff₀ hκ).2 (by linarith)), max_eq_right zero_le_one]
  have hχ_int : ∀ a : ℝ, a ≤ 2 →
      Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ max 0 (min 1 ((a - ‖y‖) / κ))) μ := by
    intro a ha
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero
      (s := closedBall (0 : EuclideanSpace ℝ (Fin N)) 2) ?_ fun y hy ↦ hχ_out a y ?_
    · refine Measure.integrableOn_of_bounded (M := 1) (hfin 2 zero_le_two) (by fun_prop) ?_
      exact Eventually.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hχ0 a y)]; exact hχ1 a y
    · rw [mem_closedBall_zero_iff, not_le] at hy
      linarith
  have hind_int : ∀ r : ℝ, 0 ≤ r → Integrable ((closedBall (0 : EuclideanSpace ℝ (Fin N)) r).indicator 1) μ :=
    fun r hr ↦ (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (C := (1 : ℝ)) (hfin r hr))
  constructor
  · rw [← hreal (1 - κ) (by linarith), ← integral_indicator_one measurableSet_closedBall]
    refine integral_mono (hind_int (1 - κ) (by linarith)) (hχ_int 1 (by norm_num)) fun y ↦ ?_
    by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (1 - κ)
    · rw [indicator_of_mem hy, Pi.one_apply, hχ_in 1 y (mem_closedBall_zero_iff.1 hy)]
    · rw [indicator_of_notMem hy]
      exact hχ0 1 y
  · rw [← hreal (1 + κ) (by linarith), ← integral_indicator_one measurableSet_closedBall]
    refine integral_mono (hχ_int (1 + κ) (by linarith)) (hind_int (1 + κ) (by linarith))
      fun y ↦ ?_
    by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (1 + κ)
    · rw [indicator_of_mem hy, Pi.one_apply]
      exact hχ1 (1 + κ) y
    · rw [indicator_of_notMem hy, hχ_out (1 + κ) y (not_le.1 (mt mem_closedBall_zero_iff.2 hy)).le]

private theorem tendsto_nonneg_ball_average :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U) (x : EuclideanSpace ℝ (Fin N)) (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ : ℝ), V.hasTangentPlane x T θ → ∀ β : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ), (∀ S, 0 ≤ β S) → Tendsto (fun t : ℝ ↦ t⁻¹ ^ n * ∫ z in closedBall x t ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), β z.2 ∂V.toMeasure) (𝓝[>] 0) (𝓝 (θ * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * β T)) := by
  intro N n U V x T θ hT β hβ
  have hθβ : 0 ≤ θ * β T := mul_nonneg hT.2.1.le (hβ T)
  set c : ℝ := θ * β T * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal with hc
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 V.isOpen_domain x hT.1
  have hgood : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ closedBall x (2 * t) ⊆ U := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with t ht
    exact ⟨ht.1, (closedBall_subset_ball (by linarith [ht.2])).trans hδU⟩
  have hcut : ∀ a κ : ℝ, 0 < κ →
      ∃ g : C_c(EuclideanSpace ℝ (Fin N), ℝ), ∀ y, g y = max 0 (min 1 ((a - ‖y‖) / κ)) := by
    intro a κ hκ
    refine ⟨⟨⟨fun y ↦ max 0 (min 1 ((a - ‖y‖) / κ)), by fun_prop⟩,
      HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) a) fun y hy ↦ ?_⟩,
      fun _ ↦ rfl⟩
    have hay : a < ‖y‖ := by simpa using hy
    exact max_eq_left ((min_le_right _ _).trans (div_neg_of_neg_of_pos (by linarith) hκ).le)
  rw [show θ * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * β T = c by rw [hc]; ring]
  refine tendsto_order.2 ⟨fun a' ha' ↦ ?_, fun b' hb' ↦ ?_⟩
  · have hε : 0 < c - a' := sub_pos.2 ha'
    have hcont : Tendsto (fun κ : ℝ ↦ c * (1 - κ) ^ n) (𝓝[>] 0) (𝓝 c) := by
      have h : Continuous fun κ : ℝ ↦ c * (1 - κ) ^ n := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨κ, hκc, hκ⟩ := ((hcont.eventually (lt_mem_nhds (sub_lt_self c (half_pos hε)))).and
      (Ioo_mem_nhdsGT one_pos)).exists
    obtain ⟨g, hg⟩ := hcut 1 κ hκ.1
    have hlim := tendsto_product_blowup N n U V x T θ hT g β
    simp only [hg] at hlim
    have hL : c * (1 - κ) ^ n ≤ θ * (β T * ∫ y in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))),
        max 0 (min 1 ((1 - ‖y‖) / κ)) ∂μHE[n]) := by
      calc c * (1 - κ) ^ n = θ * β T * ((realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * (1 - κ) ^ n) := by
            rw [hc]; ring
        _ ≤ θ * β T * ∫ y in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))),
            max 0 (min 1 ((1 - ‖y‖) / κ)) ∂μHE[n] :=
          mul_le_mul_of_nonneg_left
            (plane_cutoff_bounds N n T κ hκ.1 hκ.2).1 hθβ
        _ = _ := mul_assoc _ _ _
    filter_upwards [hlim.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε))), hgood]
      with t hI ht
    have hJ := mul_le_mul_of_nonneg_left
      (ball_cutoff_sandwich N n U V x β κ t hκ.1 hκ.2 ht.1 ht.2 hβ).1
      (pow_nonneg (inv_nonneg.2 ht.1.le) n)
    linarith
  · have hε : 0 < b' - c := sub_pos.2 hb'
    have hcont : Tendsto (fun κ : ℝ ↦ c * (1 + κ) ^ n) (𝓝[>] 0) (𝓝 c) := by
      have h : Continuous fun κ : ℝ ↦ c * (1 + κ) ^ n := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨κ, hκc, hκ⟩ := ((hcont.eventually
      (gt_mem_nhds (lt_add_of_pos_right c (half_pos hε)))).and (Ioo_mem_nhdsGT one_pos)).exists
    obtain ⟨g, hg⟩ := hcut (1 + κ) κ hκ.1
    have hlim := tendsto_product_blowup N n U V x T θ hT g β
    simp only [hg] at hlim
    have hU : θ * (β T * ∫ y in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))),
        max 0 (min 1 ((1 + κ - ‖y‖) / κ)) ∂μHE[n]) ≤ c * (1 + κ) ^ n := by
      calc θ * (β T * ∫ y in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))),
            max 0 (min 1 ((1 + κ - ‖y‖) / κ)) ∂μHE[n])
          = θ * β T * ∫ y in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))),
            max 0 (min 1 ((1 + κ - ‖y‖) / κ)) ∂μHE[n] := (mul_assoc _ _ _).symm
        _ ≤ θ * β T * ((realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * (1 + κ) ^ n) :=
          mul_le_mul_of_nonneg_left
            (plane_cutoff_bounds N n T κ hκ.1 hκ.2).2 hθβ
        _ = c * (1 + κ) ^ n := by rw [hc]; ring
    filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hε))), hgood]
      with t hI ht
    have hJ := mul_le_mul_of_nonneg_left
      (ball_cutoff_sandwich N n U V x β κ t hκ.1 hκ.2 ht.1 ht.2 hβ).2
      (pow_nonneg (inv_nonneg.2 ht.1.le) n)
    linarith

private theorem tendsto_ball_average_of_hasTangentPlane :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U) (x : EuclideanSpace ℝ (Fin N)) (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ : ℝ), V.hasTangentPlane x T θ → ∀ β : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ), Tendsto (fun ρ : ℝ ↦ (∫ z in closedBall x ρ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), β z.2 ∂V.toMeasure) / (V.weight (closedBall x ρ)).toReal) (𝓝[>] 0) (𝓝 (β T)) := by
  intro N n U V x T θ hT β
  have hω : 0 < (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal := by
    exact ENNReal.toReal_pos (realUnitBallVolume_pos _).ne' (realUnitBallVolume_ne_top _ _)
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 V.isOpen_domain x hT.1
  have hfin : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      V.toMeasure (closedBall x t ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) ≠ ∞ := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    exact V.finite_on_compact _ (isCompact_closedBall x t)
      ((closedBall_subset_ball ht.2).trans hδU)
  let βp : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ) := ⟨fun S ↦ max (β S) 0, β.continuous.max continuous_const⟩
  let βm : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ) := ⟨fun S ↦ max (-β S) 0, β.continuous.neg.max continuous_const⟩
  have hβpm : ∀ S, βp S - βm S = β S := fun S ↦ max_zero_sub_max_neg_zero_eq_self (β S)
  have hnum : Tendsto (fun t : ℝ ↦ t⁻¹ ^ n *
      ∫ z in closedBall x t ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), β z.2 ∂V.toMeasure) (𝓝[>] 0)
      (𝓝 (θ * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * β T)) := by
    have hlim := (tendsto_nonneg_ball_average N n U V x T θ hT βp
      fun _ ↦ le_max_right _ _).sub
      (tendsto_nonneg_ball_average N n U V x T θ hT βm fun _ ↦ le_max_right _ _)
    rw [← mul_sub, hβpm] at hlim
    refine hlim.congr' ?_
    filter_upwards [hfin] with t ht
    have hint : ∀ γ : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ), IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) ×
        Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦ γ z.2) (closedBall x t ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) V.toMeasure :=
      fun γ ↦ Measure.integrableOn_of_bounded ht
        (γ.continuous.comp continuous_snd).aestronglyMeasurable
        (ae_of_all _ fun z ↦ γ.norm_coe_le_norm z.2)
    rw [← mul_sub, ← integral_sub (hint βp) (hint βm)]
    simp only [hβpm]
  have hden : Tendsto (fun t : ℝ ↦ t⁻¹ ^ n * (V.weight (closedBall x t)).toReal) (𝓝[>] 0)
      (𝓝 (θ * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal)) := by
    have h1 := tendsto_nonneg_ball_average N n U V x T θ hT
      (ContinuousMap.const _ 1) fun _ ↦ zero_le_one
    simp only [ContinuousMap.const_apply, mul_one] at h1
    refine h1.congr fun t ↦ ?_
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      V.weight_apply measurableSet_closedBall]
  have hne : θ * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal ≠ 0 := (mul_pos hT.2.1 hω).ne'
  have hratio := hnum.div hden hne
  rw [mul_div_cancel_left₀ _ hne] at hratio
  refine hratio.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Pi.div_apply]
  exact mul_div_mul_left _ _ (pow_ne_zero n (inv_ne_zero (ne_of_gt ht)))

private theorem measurable_measure_closedBall :
    ∀ (N : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))), SFinite μ → ∀ r : ℝ, Measurable (fun x : EuclideanSpace ℝ (Fin N) ↦ μ (closedBall x r)) := by
  intro N μ hμ r
  have hD : MeasurableSet {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) | dist p.2 p.1 ≤ r} :=
    (isClosed_le (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  have hslice (x : EuclideanSpace ℝ (Fin N)) :
      Prod.mk x ⁻¹' {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) | dist p.2 p.1 ≤ r} = closedBall x r :=
    Set.ext fun _ ↦ mem_closedBall.symm
  simpa only [hslice] using measurable_measure_prodMk_left (ν := μ) hD

private theorem measurable_ball_integral :
    ∀ (N n : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)))), SFinite ν → ∀ (r : ℝ) (β : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ)), Measurable (fun x : EuclideanSpace ℝ (Fin N) ↦ ∫ z in closedBall x r ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), β z.2 ∂ν) := by
  intro N n ν hν r β
  have hE : IsClosed {p : EuclideanSpace ℝ (Fin N) × (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))) | dist p.2.1 p.1 ≤ r} :=
    isClosed_le ((continuous_fst.comp continuous_snd).dist continuous_fst) continuous_const
  have hF : StronglyMeasurable
      ({p : EuclideanSpace ℝ (Fin N) × (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))) | dist p.2.1 p.1 ≤ r}.indicator
        fun p ↦ β p.2.2) :=
    ((β.continuous.measurable.comp (measurable_snd.comp measurable_snd)).indicator
      hE.measurableSet).stronglyMeasurable
  convert (hF.integral_prod_right' (ν := ν)).measurable using 1
  funext x
  rw [← integral_indicator (measurableSet_closedBall.prod MeasurableSet.univ)]
  congr 1
  funext z
  simp [Set.indicator, Set.mem_prod, Metric.mem_closedBall]

private theorem exists_measurable_limit_selection :
    ∀ (X : Type) [MeasurableSpace X] (N n : ℕ), Nonempty (Grassmannian n (EuclideanSpace ℝ (Fin N))) →
      ∀ (a : ℕ → X → Fin N → Fin N → ℝ), (∀ (k : ℕ) (i j : Fin N), Measurable (fun x ↦ a k x i j)) →
      ∃ τ : X → Grassmannian n (EuclideanSpace ℝ (Fin N)), Measurable τ ∧
        ∀ (x : X) (T : Grassmannian n (EuclideanSpace ℝ (Fin N))), (∀ i j : Fin N,
          Tendsto (fun k ↦ a k x i j) atTop (𝓝 (inner ℝ (EuclideanSpace.single i (1 : ℝ))
            (T.starProjection (EuclideanSpace.single j 1))))) → τ x = T := by
  intro X _ N n hne a ha
  obtain ⟨S₀⟩ := hne
  let Φ : Grassmannian n (EuclideanSpace ℝ (Fin N)) → Fin N → Fin N → ℝ := fun S i j ↦
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) (S.starProjection (EuclideanSpace.single j 1))
  have hΦc : Continuous Φ := continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_const.inner ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N))
      (EuclideanSpace.single j (1 : ℝ))).continuous.comp Grassmannian.continuous_starProjection)
  have hΦi : Function.Injective Φ := by
    intro S T h
    apply Grassmannian.starProjection_injective
    apply ContinuousLinearMap.coe_injective
    refine (EuclideanSpace.basisFun (Fin N) ℝ).toBasis.ext fun j ↦ ?_
    ext i
    have hij := congrFun (congrFun h i) j
    simp only [Φ, EuclideanSpace.inner_single_left, map_one, one_mul] at hij
    simpa [EuclideanSpace.basisFun_apply] using hij
  have hemb : MeasurableEmbedding Φ := (hΦc.isClosedEmbedding hΦi).measurableEmbedding
  obtain ⟨ψ, hψm, hψ⟩ := hemb.exists_measurable_extend (g := id) measurable_id fun _ ↦ ⟨S₀⟩
  have hL : ∀ i j : Fin N, Measurable fun x ↦ limUnder atTop fun k ↦ a k x i j :=
    fun i j ↦ (StronglyMeasurable.limUnder fun k ↦ (ha k i j).stronglyMeasurable).measurable
  refine ⟨fun x ↦ ψ fun i j ↦ limUnder atTop fun k ↦ a k x i j,
    hψm.comp (measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ hL i j), ?_⟩
  intro x T hT
  have hM : (fun i j ↦ limUnder atTop fun k ↦ a k x i j) = Φ T :=
    funext fun i ↦ funext fun j ↦ (hT i j).limUnder_eq
  change ψ (fun i j ↦ limUnder atTop fun k ↦ a k x i j) = T
  rw [hM]
  exact congrFun hψ T

private theorem exists_measurable_plane_selection :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U), Nonempty (Grassmannian n (EuclideanSpace ℝ (Fin N))) → ∃ τ : EuclideanSpace ℝ (Fin N) → Grassmannian n (EuclideanSpace ℝ (Fin N)), Measurable τ ∧ ∀ (x : EuclideanSpace ℝ (Fin N)) (T : Grassmannian n (EuclideanSpace ℝ (Fin N))), (∀ β : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ), Tendsto (fun ρ : ℝ ↦ (∫ z in closedBall x ρ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), β z.2 ∂V.toMeasure) / (V.weight (closedBall x ρ)).toReal) (𝓝[>] 0) (𝓝 (β T))) → τ x = T := by
  intro N n U V hG
  let e : Fin N → Fin N → C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ) := fun i j ↦
    ⟨fun S ↦ inner ℝ (EuclideanSpace.single i (1 : ℝ)) (S.starProjection (EuclideanSpace.single j 1)),
      continuous_const.inner ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N))
        (EuclideanSpace.single j (1 : ℝ))).continuous.comp Grassmannian.continuous_starProjection)⟩
  let ρ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  obtain ⟨τ, hτm, hτ⟩ := exists_measurable_limit_selection (EuclideanSpace ℝ (Fin N)) N n hG
    (fun k x i j ↦ (∫ z in closedBall x (ρ k) ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))),
      e i j z.2 ∂V.toMeasure) / (V.weight (closedBall x (ρ k))).toReal)
    (fun k i j ↦ (measurable_ball_integral N n V.toMeasure inferInstance
      (ρ k) (e i j)).div
        (measurable_measure_closedBall N V.weight inferInstance
          (ρ k)).ennreal_toReal)
  refine ⟨τ, hτm, fun x T hT ↦ hτ x T fun i j ↦ ?_⟩
  have hρ : Tendsto ρ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun k ↦ by simp only [Set.mem_Ioi, ρ]; positivity)
  exact (hT (e i j)).comp hρ

private theorem ext_of_lintegral_continuous :
    ∀ (X : Type) [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X] (m₁ m₂ : Measure X), IsFiniteMeasure m₁ → (∀ β : C(X, ℝ), (∀ x, 0 ≤ β x) → ∫⁻ x, ENNReal.ofReal (β x) ∂m₁ = ∫⁻ x, ENNReal.ofReal (β x) ∂m₂) → m₁ = m₂ := by
  intro X _ _ _ _ m₁ m₂ h₁ hβ
  let : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  have huniv : m₁ univ = m₂ univ := by
    simpa using hβ (ContinuousMap.const X 1) fun _ ↦ zero_le_one
  have h₂ : IsFiniteMeasure m₂ := ⟨huniv ▸ measure_lt_top m₁ univ⟩
  have hclosed : ∀ F : Set X, IsClosed F → m₁ F = m₂ F := by
    intro F hF
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · simp
    let β : ℕ → C(X, ℝ) := fun j ↦
      ⟨fun x ↦ max 0 (1 - ((j : ℝ) + 1) * infDist x F),
        continuous_const.max (continuous_const.sub (continuous_const.mul (continuous_infDist_pt F)))⟩
    have hβ0 : ∀ j x, 0 ≤ β j x := fun j x ↦ le_max_left _ _
    have hβ1 : ∀ j x, ENNReal.ofReal (β j x) ≤ 1 := by
      intro j x
      refine ENNReal.ofReal_le_one.2 (max_le zero_le_one ?_)
      have : 0 ≤ ((j : ℝ) + 1) * infDist x F := mul_nonneg (by positivity) infDist_nonneg
      linarith
    have hmeas : ∀ j, Measurable fun x ↦ ENNReal.ofReal (β j x) :=
      fun j ↦ ENNReal.measurable_ofReal.comp (β j).continuous.measurable
    have hlim : ∀ x, Tendsto (fun j ↦ ENNReal.ofReal (β j x)) atTop (𝓝 (F.indicator 1 x)) := by
      intro x
      by_cases hx : x ∈ F
      · have h1 : ∀ j, ENNReal.ofReal (β j x) = 1 := by
          intro j
          change ENNReal.ofReal (max 0 (1 - ((j : ℝ) + 1) * infDist x F)) = 1
          simp [infDist_zero_of_mem hx]
        simp only [h1, indicator_of_mem hx, Pi.one_apply]
        exact tendsto_const_nhds
      · have hpos : 0 < infDist x F := (hF.notMem_iff_infDist_pos hFne).1 hx
        obtain ⟨j₀, hj₀⟩ := exists_nat_gt (infDist x F)⁻¹
        rw [indicator_of_notMem hx]
        refine tendsto_atTop_of_eventually_const (i₀ := j₀) fun j hj ↦ ?_
        have hj' : (j₀ : ℝ) ≤ j := by exact_mod_cast hj
        have h1 : 1 < ((j : ℝ) + 1) * infDist x F := by
          calc (1 : ℝ) = (infDist x F)⁻¹ * infDist x F := (inv_mul_cancel₀ hpos.ne').symm
            _ < ((j : ℝ) + 1) * infDist x F := mul_lt_mul_of_pos_right (by linarith) hpos
        change ENNReal.ofReal (max 0 (1 - ((j : ℝ) + 1) * infDist x F)) = 0
        rw [max_eq_left (by linarith), ENNReal.ofReal_zero]
    have key : ∀ m : Measure X, IsFiniteMeasure m →
        Tendsto (fun j ↦ ∫⁻ x, ENNReal.ofReal (β j x) ∂m) atTop (𝓝 (m F)) := by
      intro m hm
      have := tendsto_lintegral_of_dominated_convergence (μ := m) (fun _ ↦ 1) hmeas
        (fun j ↦ ae_of_all _ (hβ1 j)) (by simp) (ae_of_all _ hlim)
      rwa [lintegral_indicator_one hF.measurableSet] at this
    exact tendsto_nhds_unique (key m₁ h₁)
      ((key m₂ h₂).congr fun j ↦ (hβ (β j) (hβ0 j)).symm)
  refine ext_of_generate_finite {s | IsClosed s} ?_ isPiSystem_isClosed hclosed huniv
  rw [BorelSpace.measurable_eq (α := X), borel_eq_generateFrom_isClosed]

private theorem ext_of_finite_rectangles :
    ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ρ₁ ρ₂ : Measure (X × Y)), SigmaFinite μ → (∀ A : Set X, MeasurableSet A → μ A ≠ ∞ → ρ₁ (A ×ˢ (univ : Set Y)) ≠ ∞) → (∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B → μ A ≠ ∞ → ρ₁ (A ×ˢ B) = ρ₂ (A ×ˢ B)) → ρ₁ = ρ₂ := by
  intro X Y _ _ μ ρ₁ ρ₂ hμ hfin hrect
  have hE : ∀ m, MeasurableSet (spanningSets μ m) ∧ μ (spanningSets μ m) ≠ ∞ :=
    fun m ↦ ⟨measurableSet_spanningSets μ m, (measure_spanningSets_lt_top μ m).ne⟩
  refine Measure.ext_of_generateFrom_of_iUnion
    (image2 (· ×ˢ ·) {A : Set X | MeasurableSet A ∧ μ A ≠ ∞} {B : Set Y | MeasurableSet B})
    (fun m ↦ spanningSets μ m ×ˢ univ) ?_ ?_ ?_ ?_ ?_ ?_
  · refine le_antisymm (generateFrom_prod.symm.le.trans (MeasurableSpace.generateFrom_le ?_))
      (MeasurableSpace.generateFrom_le ?_)
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      have hAB : A ×ˢ B = ⋃ m, (A ∩ spanningSets μ m) ×ˢ B := by
        rw [← iUnion_prod_const, ← inter_iUnion, iUnion_spanningSets, inter_univ]
      dsimp only
      rw [hAB]
      exact MeasurableSet.iUnion fun m ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨A ∩ spanningSets μ m, ⟨hA.inter (hE m).1,
          ne_top_of_le_ne_top (hE m).2 (measure_mono inter_subset_right)⟩, B, hB, rfl⟩
    · rintro _ ⟨A, ⟨hA, -⟩, B, hB, rfl⟩
      exact hA.prod hB
  · rintro _ ⟨A, ⟨hA, hμA⟩, B, hB, rfl⟩ _ ⟨A', ⟨hA', -⟩, B', hB', rfl⟩ -
    rw [prod_inter_prod]
    exact ⟨A ∩ A', ⟨hA.inter hA', ne_top_of_le_ne_top hμA (measure_mono inter_subset_left)⟩,
      B ∩ B', hB.inter hB', rfl⟩
  · rw [← iUnion_prod_const, iUnion_spanningSets, univ_prod_univ]
  · exact fun m ↦ ⟨spanningSets μ m, hE m, univ, MeasurableSet.univ, rfl⟩
  · exact fun m ↦ hfin _ (hE m).1 (hE m).2
  · rintro _ ⟨A, ⟨hA, hμA⟩, B, hB, rfl⟩
    exact hrect A B hA hB hμA

private theorem eq_map_graph_of_lintegral :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U) (τ : EuclideanSpace ℝ (Fin N) → Grassmannian n (EuclideanSpace ℝ (Fin N))), Measurable τ → (∀ (A : Set (EuclideanSpace ℝ (Fin N))) (β : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ)), MeasurableSet A → (∀ S, 0 ≤ β S) → ∫⁻ z in A ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), ENNReal.ofReal (β z.2) ∂V.toMeasure = ∫⁻ x in A, ENNReal.ofReal (β (τ x)) ∂V.weight) → V.toMeasure = V.weight.map (fun x ↦ (x, τ x)) := by
  intro N n U V τ hτ hH
  have hg : Measurable fun x : EuclideanSpace ℝ (Fin N) ↦ (x, τ x) := measurable_id.prodMk hτ
  refine ext_of_finite_rectangles (EuclideanSpace ℝ (Fin N)) (Grassmannian n (EuclideanSpace ℝ (Fin N)))
    V.weight V.toMeasure (V.weight.map fun x ↦ (x, τ x)) inferInstance
    (fun A hA hAfin ↦ by rwa [← V.weight_apply hA]) fun A B hA hB hAfin ↦ ?_
  have hm₁B : (V.toMeasure.restrict (A ×ˢ univ)).map Prod.snd B = V.toMeasure (A ×ˢ B) := by
    rw [Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB)]
    congr 1
    ext z
    simp [and_comm]
  have hm₂B : (V.weight.restrict A).map τ B = V.weight (A ∩ τ ⁻¹' B) := by
    rw [Measure.map_apply hτ hB, Measure.restrict_apply (hτ hB), inter_comm]
  have hfin : IsFiniteMeasure ((V.toMeasure.restrict (A ×ˢ univ)).map Prod.snd) := by
    have : IsFiniteMeasure (V.toMeasure.restrict (A ×ˢ univ)) :=
      isFiniteMeasure_restrict.2 (by rwa [← V.weight_apply hA])
    infer_instance
  have hm : (V.toMeasure.restrict (A ×ˢ univ)).map Prod.snd = (V.weight.restrict A).map τ := by
    refine ext_of_lintegral_continuous (Grassmannian n (EuclideanSpace ℝ (Fin N))) _ _ hfin
      fun β hβ ↦ ?_
    have hβm : Measurable fun S ↦ ENNReal.ofReal (β S) :=
      ENNReal.measurable_ofReal.comp β.continuous.measurable
    rw [lintegral_map hβm measurable_snd, lintegral_map hβm hτ]
    exact hH A β hA hβ
  rw [← hm₁B, hm, hm₂B, Measure.map_apply hg (hA.prod hB)]
  rfl

private theorem exists_tangent_graph :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U),
      Nonempty (Grassmannian n (EuclideanSpace ℝ (Fin N))) →
      (∃ η : EuclideanSpace ℝ (Fin N) → Measure (Grassmannian n (EuclideanSpace ℝ (Fin N))),
        (∀ᵐ x ∂V.weight, IsProbabilityMeasure (η x) ∧
          ∀ β : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ), Tendsto (fun ρ : ℝ ↦
            (∫ z in closedBall x ρ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))),
              β z.2 ∂V.toMeasure) / (V.weight (closedBall x ρ)).toReal) (𝓝[>] 0)
            (𝓝 (∫ S, β S ∂(η x)))) ∧
        ∀ (A : Set (EuclideanSpace ℝ (Fin N))) (β : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ)),
          MeasurableSet A → (∀ S, 0 ≤ β S) →
          ∫⁻ z in A ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))),
            ENNReal.ofReal (β z.2) ∂V.toMeasure =
            ∫⁻ x in A, (∫⁻ S, ENNReal.ofReal (β S) ∂(η x)) ∂V.weight) →
      (∀ᵐ x ∂V.weight, ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ : ℝ),
        V.hasTangentPlane x T θ) →
      ∃ τ : EuclideanSpace ℝ (Fin N) → Grassmannian n (EuclideanSpace ℝ (Fin N)), Measurable τ ∧
        (∀ (x : EuclideanSpace ℝ (Fin N)) (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ : ℝ),
          V.hasTangentPlane x T θ → τ x = T) ∧
        V.toMeasure = V.weight.map (fun x ↦ (x, τ x)) := by
  intro N n U V hG hη htan
  obtain ⟨η, hη₁, hη₂⟩ := hη
  obtain ⟨τ, hτm, hτ⟩ := exists_measurable_plane_selection N n U V hG
  have hτT : ∀ (x : EuclideanSpace ℝ (Fin N)) (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ : ℝ),
      V.hasTangentPlane x T θ → τ x = T := fun x T θ hT ↦
    hτ x T (tendsto_ball_average_of_hasTangentPlane N n U V x T θ hT)
  have hid : ∀ (A' : Set (EuclideanSpace ℝ (Fin N)))
      (β : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ)), MeasurableSet A' → (∀ S, 0 ≤ β S) →
      ∫⁻ z in A' ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))),
        ENNReal.ofReal (β z.2) ∂V.toMeasure =
        ∫⁻ x in A', ENNReal.ofReal (β (τ x)) ∂V.weight := by
    intro A' β hA' hβ
    rw [hη₂ A' β hA' hβ]
    refine setLIntegral_congr_fun_ae hA' ?_
    filter_upwards [hη₁, htan] with x hx htx _
    obtain ⟨hprob, hlim⟩ := hx
    obtain ⟨T, θ, hT⟩ := htx
    have hβT : ∫ S, β S ∂(η x) = β T :=
      tendsto_nhds_unique (hlim β) (tendsto_ball_average_of_hasTangentPlane N n U V x T θ hT β)
    rw [hτT x T θ hT, ← hβT, ofReal_integral_eq_lintegral_ofReal
      (β.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall hβ)]
  exact ⟨τ, hτm, hτT, eq_map_graph_of_lintegral N n U V τ hτm hid⟩

theorem measure_eq_tangent_graph_measure :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U), (∃ η : EuclideanSpace ℝ (Fin N) → Measure (Grassmannian n (EuclideanSpace ℝ (Fin N))), (∀ᵐ x ∂V.weight, IsProbabilityMeasure (η x) ∧ ∀ β : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ), Tendsto (fun ρ : ℝ ↦ (∫ z in closedBall x ρ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), β z.2 ∂V.toMeasure) / (V.weight (closedBall x ρ)).toReal) (𝓝[>] 0) (𝓝 (∫ S, β S ∂(η x)))) ∧ ∀ (A : Set (EuclideanSpace ℝ (Fin N))) (β : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ)), MeasurableSet A → (∀ S, 0 ≤ β S) → ∫⁻ z in A ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), ENNReal.ofReal (β z.2) ∂V.toMeasure = ∫⁻ x in A, (∫⁻ S, ENNReal.ofReal (β S) ∂(η x)) ∂V.weight) → (∀ᵐ x ∂V.weight, ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ : ℝ), V.hasTangentPlane x T θ) → ∀ A : Set (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))), MeasurableSet A → NullMeasurableSet {x | ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ : ℝ), V.hasTangentPlane x T θ ∧ (x, T) ∈ A} V.weight ∧ V.toMeasure A = V.weight {x | ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ : ℝ), V.hasTangentPlane x T θ ∧ (x, T) ∈ A} := by
  intro N n U V hη htan A hA
  obtain ⟨η, hη₁, hη₂⟩ := hη
  rcases isEmpty_or_nonempty (Grassmannian n (EuclideanSpace ℝ (Fin N))) with hG | hG
  · have hS : {x | ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ : ℝ), V.hasTangentPlane x T θ ∧ (x, T) ∈ A} = ∅ :=
      eq_empty_of_forall_notMem fun _ ⟨T, _⟩ ↦ hG.elim T
    have hA₀ : A = ∅ := eq_empty_of_forall_notMem fun z _ ↦ hG.elim z.2
    rw [hS, hA₀]
    simp
  obtain ⟨τ, hτm, hτT, hV⟩ := exists_tangent_graph N n U V hG ⟨η, hη₁, hη₂⟩ htan
  have hg : Measurable fun x ↦ (x, τ x) := measurable_id.prodMk hτm
  have hAe : {x | ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ : ℝ), V.hasTangentPlane x T θ ∧ (x, T) ∈ A}
      =ᵐ[V.weight] (fun x ↦ (x, τ x)) ⁻¹' A := by
    filter_upwards [htan] with x htx
    obtain ⟨T, θ, hT⟩ := htx
    refine propext ⟨fun ⟨T', θ', hT', hmem⟩ ↦ ?_, fun hmem ↦ ⟨T, θ, hT, ?_⟩⟩
    · change (x, τ x) ∈ A
      rwa [hτT x T' θ' hT']
    · rwa [← hτT x T θ hT]
  refine ⟨(hg hA).nullMeasurableSet.congr hAe.symm, ?_⟩
  rw [hV, Measure.map_apply hg hA, measure_congr hAe]

theorem isRectifiable_of_ae_hasTangentPlane :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U), n ≤ N →
      (∀ᵐ x ∂V.weight, ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ : ℝ),
        V.hasTangentPlane x T θ) →
      ∃ θ : EuclideanSpace ℝ (Fin N) → ℝ,
        (∀ x ∈ {x | x ∈ V.weight.support ∧ ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N)))
            (θ' : ℝ), V.hasTangentPlane x T θ'},
          ∃ T : Grassmannian n (EuclideanSpace ℝ (Fin N)), V.hasTangentPlane x T (θ x)) ∧
        V.isVarifoldOf {x | x ∈ V.weight.support ∧
          ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ), V.hasTangentPlane x T θ'} θ := by
  intro N n U V hnN hae
  classical
  set M : Set (EuclideanSpace ℝ (Fin N)) := {x | x ∈ V.weight.support ∧ ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ),
    V.hasTangentPlane x T θ'}
  let θ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    if h : ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ), V.hasTangentPlane x T θ' then
      h.choose_spec.choose else 0
  have hθ : ∀ x (h : ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ), V.hasTangentPlane x T θ'),
      V.hasTangentPlane x h.choose (θ x) := fun x h ↦ by
    rw [show θ x = h.choose_spec.choose from dite_eq_left h]
    exact h.choose_spec.choose_spec
  have hMU : M ⊆ U := fun x hx ↦ (hθ x hx.2).1
  have hθpos : ∀ x ∈ M, 0 < θ x := fun x hx ↦ (hθ x hx.2).2.1
  have hdens : ∀ x ∈ M, 0 < θ x ∧ HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x (ENNReal.ofReal (θ x)) := fun x hx ↦
    ⟨hθpos x hx, hasDensity_of_hasTangentPlane N n U V x _ _ (hθ x hx.2)⟩
  have hMc : V.weight Mᶜ = 0 := by
    have h0 := measure_union_null (Measure.measure_compl_support (μ := V.weight)) (ae_iff.1 hae)
    refine measure_mono_null (fun x hx ↦ ?_) h0
    by_contra h
    simp only [mem_union, mem_compl_iff, mem_ofPred_eq, not_or, not_not] at h
    exact hx h
  have hcov := tangent_points_flat_graph_cover N n U V
    fun L hL hL1 P ↦ tangent_points_lipschitz_graph_cover N n L hL hL1 U V P
  have hMmeas : NullMeasurableSet M μHE[n] :=
    nullMeasurableSet_carrier N n U V M θ hMU hMc hdens
  have hrect : CountablyRectifiable n M := by
    obtain ⟨C, hC, hCg, hCM⟩ := hcov 1 one_pos le_rfl
    exact countablyRectifiable_of_graph_cover N n M C hC
      (fun c hc y hy z hz ↦ ((hCg c hc).2 y hy z hz).trans_eq (one_mul _)) fun x hx ↦ hCM hx.2
  obtain ⟨hint, hweight⟩ := weight_eq_multiplicity_hausdorff N n U V M θ hMU hMc
    hdens fun L hL hL1 ↦ (hcov L hL hL1).imp fun C hC ↦ ⟨hC.1, hC.2.1, fun x hx ↦ hC.2.2 hx.2⟩
  obtain ⟨τ, hτm, hτT, hV⟩ := exists_tangent_graph N n U V (nonempty_grassmannian hnN)
    (exists_plane_disintegration N n U V) hae
  have happrox : ∀ x (hx : x ∈ M) (S : Grassmannian n (EuclideanSpace ℝ (Fin N))),
      HasWeightedApproximateTangentSpaceAt n M θ x S.toSubmodule ↔ S = hx.2.choose :=
    fun x hx ↦ hasWeightedApproximateTangentSpaceAt_iff_of_hasTangentPlane N n U V M θ x _ hMmeas hθpos hint
      (fun B hB ↦ hweight B hB.nullMeasurableSet) (hθ x hx.2)
  have hweq : V.weight = ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict M).withDensity
      (fun x ↦ ENNReal.ofReal (θ x)) := by
    ext B hB
    rw [hweight B hB.nullMeasurableSet, withDensity_apply _ hB, Measure.restrict_restrict hB]
  refine ⟨θ, fun x hx ↦ ⟨_, hθ x hx.2⟩, hrect,
    ⟨hMU, hMmeas, hθpos, aemeasurable_restrict_of_integrableOn_compact V.isOpen_domain hMU hint, hint⟩,
    τ, hτm.aemeasurable, ?_, by rw [hV, hweq]⟩
  filter_upwards [ae_restrict_mem₀ hMmeas] with x hx
  exact (happrox x hx (τ x)).2 (hτT x _ _ (hθ x hx.2))

theorem measure_eq_lintegral_of_ae_hasTangentPlane :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U),
      (∀ᵐ x ∂V.weight, ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ : ℝ),
        V.hasTangentPlane x T θ) →
      ∃ θ : EuclideanSpace ℝ (Fin N) → ℝ,
        (∀ x ∈ {x | x ∈ V.weight.support ∧ ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N)))
            (θ' : ℝ), V.hasTangentPlane x T θ'},
          ∃ T : Grassmannian n (EuclideanSpace ℝ (Fin N)), V.hasTangentPlane x T (θ x)) ∧
        {x | x ∈ V.weight.support ∧ ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ),
          V.hasTangentPlane x T θ'} ⊆ U ∧
        NullMeasurableSet {x | x ∈ V.weight.support ∧
          ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ), V.hasTangentPlane x T θ'}
          μHE[n] ∧
        CountablyRectifiable n {x | x ∈ V.weight.support ∧
          ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ), V.hasTangentPlane x T θ'} ∧
        (∀ x ∈ {x | x ∈ V.weight.support ∧ ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N)))
            (θ' : ℝ), V.hasTangentPlane x T θ'}, 0 < θ x) ∧
        (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U →
          IntegrableOn θ ({x | x ∈ V.weight.support ∧
            ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ),
              V.hasTangentPlane x T θ'} ∩ K) μHE[n]) ∧
        ∀ A : Set (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))),
          MeasurableSet A →
          V.toMeasure A = ∫⁻ x in {x | x ∈ {x | x ∈ V.weight.support ∧
              ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ),
                V.hasTangentPlane x T θ'} ∧
            ∃ S : Grassmannian n (EuclideanSpace ℝ (Fin N)),
              HasWeightedApproximateTangentSpaceAt n {x | x ∈ V.weight.support ∧
                ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ),
                  V.hasTangentPlane x T θ'} θ x S.toSubmodule ∧ (x, S) ∈ A},
            ENNReal.ofReal (θ x) ∂μHE[n] := by
  intro N n U V hae
  classical
  set M : Set (EuclideanSpace ℝ (Fin N)) := {x | x ∈ V.weight.support ∧ ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ),
    V.hasTangentPlane x T θ'}
  let θ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    if h : ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ), V.hasTangentPlane x T θ' then
      h.choose_spec.choose else 0
  have hθ : ∀ x (h : ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ), V.hasTangentPlane x T θ'),
      V.hasTangentPlane x h.choose (θ x) := fun x h ↦ by
    rw [show θ x = h.choose_spec.choose from dite_eq_left h]
    exact h.choose_spec.choose_spec
  have hMU : M ⊆ U := fun x hx ↦ (hθ x hx.2).1
  have hθpos : ∀ x ∈ M, 0 < θ x := fun x hx ↦ (hθ x hx.2).2.1
  have hdens : ∀ x ∈ M, 0 < θ x ∧ HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x (ENNReal.ofReal (θ x)) := fun x hx ↦
    ⟨hθpos x hx, hasDensity_of_hasTangentPlane N n U V x _ _ (hθ x hx.2)⟩
  have hMc : V.weight Mᶜ = 0 := by
    have h0 := measure_union_null (Measure.measure_compl_support (μ := V.weight)) (ae_iff.1 hae)
    refine measure_mono_null (fun x hx ↦ ?_) h0
    by_contra h
    simp only [mem_union, mem_compl_iff, mem_ofPred_eq, not_or, not_not] at h
    exact hx h
  have hcov := tangent_points_flat_graph_cover N n U V
    fun L hL hL1 P ↦ tangent_points_lipschitz_graph_cover N n L hL hL1 U V P
  have hMmeas : NullMeasurableSet M μHE[n] :=
    nullMeasurableSet_carrier N n U V M θ hMU hMc hdens
  have hrect : CountablyRectifiable n M := by
    obtain ⟨C, hC, hCg, hCM⟩ := hcov 1 one_pos le_rfl
    exact countablyRectifiable_of_graph_cover N n M C hC
      (fun c hc y hy z hz ↦ ((hCg c hc).2 y hy z hz).trans_eq (one_mul _)) fun x hx ↦ hCM hx.2
  obtain ⟨hint, hweight⟩ := weight_eq_multiplicity_hausdorff N n U V M θ hMU hMc
    hdens fun L hL hL1 ↦ (hcov L hL hL1).imp fun C hC ↦ ⟨hC.1, hC.2.1, fun x hx ↦ hC.2.2 hx.2⟩
  refine ⟨θ, fun x hx ↦ ⟨_, hθ x hx.2⟩, hMU, hMmeas, hrect, hθpos, hint, fun A hA ↦ ?_⟩
  obtain ⟨hSA, hVA⟩ := measure_eq_tangent_graph_measure N n U V
    (exists_plane_disintegration N n U V) hae A hA
  have happrox : ∀ x (hx : x ∈ M) (S : Grassmannian n (EuclideanSpace ℝ (Fin N))),
      HasWeightedApproximateTangentSpaceAt n M θ x S.toSubmodule ↔ S = hx.2.choose :=
    fun x hx ↦ hasWeightedApproximateTangentSpaceAt_iff_of_hasTangentPlane N n U V M θ x _ hMmeas hθpos hint
      (fun B hB ↦ hweight B hB.nullMeasurableSet) (hθ x hx.2)
  have hset : {x | ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ), V.hasTangentPlane x T θ' ∧ (x, T) ∈ A} ∩ M =
      {x | x ∈ M ∧ ∃ S : Grassmannian n (EuclideanSpace ℝ (Fin N)),
        HasWeightedApproximateTangentSpaceAt n M θ x S.toSubmodule ∧ (x, S) ∈ A} := by
    ext x
    constructor
    · rintro ⟨⟨T, θ', hT, hxT⟩, hx⟩
      refine ⟨hx, T, (happrox x hx T).2 ?_, hxT⟩
      exact (hasTangentPlane_unique N n U V x _ T (θ x) θ' (hθ x hx.2) hT).1
    · rintro ⟨hx, S, hS, hxS⟩
      refine ⟨⟨S, θ x, ?_, hxS⟩, hx⟩
      rw [(happrox x hx S).1 hS]
      exact hθ x hx.2
  rw [hVA, hweight _ hSA, hset]

end DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

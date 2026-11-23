module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import DifferentialGeometry.Analysis.Integration.Measure.LipschitzChangeOfVariables
public import DifferentialGeometry.External.DeGiorgi.SobolevSpace.WeakDerivatives

@[expose] public section

section

noncomputable section

open Set Filter MeasureTheory Topology
open scoped Topology Convolution NNReal

namespace ContDiffBump

theorem tendstoUniformlyOn_convolution_compact_family
    {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F]
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {ι : Type*} {l : Filter ι}
    (φ : ι → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0))
    (f : K → EuclideanSpace ℝ (Fin d) → F) (hf : Continuous (Function.uncurry f))
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : IsCompact s) :
    TendstoUniformlyOn
      (fun i (p : K × EuclideanSpace ℝ (Fin d)) =>
        ((φ i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f p.1) p.2)
      (Function.uncurry f) l (univ ×ˢ s) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hlocal : TendstoLocallyUniformly
      (fun i (p : K × E) =>
        ((φ i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f p.1) p.2)
      (Function.uncurry f) l := by
    apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
    intro p
    have hparam : Tendsto (fun q : (ι × (K × E)) × E => (q.1.2.1, q.2))
        ((l ×ˢ 𝓝 p) ×ˢ 𝓝 p.2) (𝓝 (p.1, p.2)) :=
      ((continuous_fst.tendsto p).comp (tendsto_snd.comp tendsto_fst)).prodMk_nhds
        tendsto_snd
    have hconv : Tendsto
        (fun q : ι × (K × E) =>
          ((φ q.1).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            f q.2.1) q.2.2)
        (l ×ˢ 𝓝 p) (𝓝 (f p.1 p.2)) := by
      apply ContDiffBump.convolution_tendsto_right
        (φ := fun q : ι × (K × E) => φ q.1)
        (g := fun q : ι × (K × E) => f q.2.1)
        (k := fun q : ι × (K × E) => q.2.2)
      · exact hφ.comp tendsto_fst
      · exact Eventually.of_forall fun q =>
          (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · exact (hf.tendsto p).comp hparam
      · exact (continuous_snd.tendsto p).comp tendsto_snd
    exact (((hf.tendsto p).comp tendsto_snd).prodMk_nhds hconv).mono_right
      (nhds_le_uniformity _)
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_univ.prod hs)).mp hlocal.tendstoLocallyUniformlyOn

end ContDiffBump

end
end

section

noncomputable section

open Set Filter MeasureTheory Topology
open scoped Topology

namespace MeasureTheory

open Metric in
private theorem tangentConeAt_eq_univ_of_differentiableAt_infDist
    {d : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ s) (hdiff : DifferentiableAt ℝ (fun y => infDist y s) x) :
    tangentConeAt ℝ s x = univ := by
  have hmin : IsLocalMin (fun y => infDist y s) x := by
    change ∀ᶠ y in 𝓝 x, infDist x s ≤ infDist y s
    exact Eventually.of_forall fun y => by
      rw [infDist_zero_of_mem hx]
      exact infDist_nonneg
  have hd : HasFDerivAt (fun y => infDist y s) (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x := by
    simpa only [hmin.fderiv_eq_zero] using hdiff.hasFDerivAt
  apply eq_univ_of_forall
  intro v
  have hsl : Tendsto (fun t : ℝ => t⁻¹ * infDist (x + t • v) s)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_apply, infDist_zero_of_mem hx,
      sub_zero, smul_eq_mul] using (hd.hasLineDerivAt v).tendsto_slope_zero_right
  choose p hps hpd using fun t : ℝ =>
    exists_mem_closure_infDist_eq_dist (show s.Nonempty from ⟨x, hx⟩) (x + t • v)
  let e : ℝ → EuclideanSpace ℝ (Fin d) := fun t => t⁻¹ • (p t - (x + t • v))
  have he : Tendsto e (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ hsl
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    apply le_of_eq
    dsimp only [e]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),
      ← dist_eq_norm, dist_comm, ← hpd t]
  have halg : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ • (p t - x) = e t + v := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hsplit : p t - x = (p t - (x + t • v)) + t • v := by abel
    rw [hsplit, smul_add, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  have hc : Tendsto (fun t : ℝ => t⁻¹ • (p t - x)) (𝓝[>] 0) (𝓝 v) := by
    have h := he.add (tendsto_const_nhds : Tendsto (fun _ : ℝ => v) (𝓝[>] 0) (𝓝 v))
    have halg' : (fun t : ℝ => t⁻¹ • (p t - x)) =ᶠ[𝓝[>] 0]
        (fun t => e t + v) := halg
    simpa only [zero_add] using h.congr' halg'.symm
  have hz : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hp0 : Tendsto (fun t : ℝ => p t - x) (𝓝[>] 0) (𝓝 0) := by
    have h := hz.smul hc
    simp only [zero_smul] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hcone : v ∈ tangentConeAt ℝ (closure s) x := by
    apply mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ)) (fun t => t⁻¹)
      (fun t => p t - x) hp0 _ hc
    exact Eventually.of_forall fun t => by
      convert hps t using 1
      abel
  simpa only [tangentConeAt_closure] using hcone

theorem ae_uniqueDiffWithinAt_of_measurableSet {d : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) :
    ∀ᵐ x ∂(volume.restrict s), UniqueDiffWithinAt ℝ s x := by
  filter_upwards [ae_restrict_of_ae
    ((Metric.lipschitz_infDist_pt s).ae_differentiableAt (μ := volume)),
    ae_restrict_mem hs] with x hdiff hx
  rw [uniqueDiffWithinAt_iff,
    tangentConeAt_eq_univ_of_differentiableAt_infDist hx hdiff]
  exact ⟨by simp, subset_closure hx⟩

end MeasureTheory

end
end

noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology Convolution NNReal

namespace DifferentialGeometry.Analysis.Calculus

section DerivativeConvolution

open Metric

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F]
local notation "E" => EuclideanSpace ℝ (Fin d)

omit [CompleteSpace F] in
private theorem hasFDerivAt_convolution_of_compact_left
    (κ : E → ℝ) (hκ : HasCompactSupport κ) (hκint : LocallyIntegrable κ)
    (f : E → F) (hf : ContDiff ℝ 1 f) (x₀ : E) :
    HasFDerivAt (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f)
      ((κ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ :
        ℝ →L[ℝ] F →L[ℝ] F).precompR E, volume] fderiv ℝ f) x₀) x₀ := by
  let L : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
  obtain ⟨B, hB⟩ := (hκ.isCompact.image continuous_norm).bddAbove
  let R : ℝ := max 1 (‖x₀‖ + B + 2)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let χ : ContDiffBump (0 : E) := ⟨R, R + 1, hR, lt_add_one _⟩
  let g : E → F := fun x => χ x • f x
  have hg : ContDiff ℝ 1 g := χ.contDiff.smul hf
  have hgcomp : HasCompactSupport g := χ.hasCompactSupport.smul_right
  have hgf (y : E) (hy : y ∈ ball x₀ 1) (t : E) (ht : t ∈ tsupport κ) :
      g =ᶠ[𝓝 (y - t)] f := by
    have htB : ‖t‖ ≤ B := hB ⟨t, ht, rfl⟩
    have hy1 : ‖y - x₀‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hy
    have hsmall : ‖y - t‖ < R := calc
      _ ≤ ‖y‖ + ‖t‖ := norm_sub_le y t
      _ ≤ (‖y - x₀‖ + ‖x₀‖) + B :=
        add_le_add (norm_le_norm_sub_add y x₀) htB
      _ < ‖x₀‖ + B + 2 := by linarith
      _ ≤ R := le_max_right _ _
    have hball : y - t ∈ ball (0 : E) χ.rIn := by
      simpa only [mem_ball, dist_zero_right, χ] using hsmall
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hball] with z hz
    change χ z • f z = f z
    simp only [hz, Pi.one_apply, one_smul]
  have hconv : (κ ⋆[L, volume] g) =ᶠ[𝓝 x₀] (κ ⋆[L, volume] f) := by
    filter_upwards [ball_mem_nhds x₀ zero_lt_one] with y hy
    simp only [convolution_def]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : κ t = 0
    · simp [ht]
    · exact congrArg (L (κ t))
        ((hgf y hy t (subset_tsupport κ (Function.mem_support.mpr ht))).eq_of_nhds)
  have hdfconv : (κ ⋆[L.precompR E, volume] fderiv ℝ g) x₀ =
      (κ ⋆[L.precompR E, volume] fderiv ℝ f) x₀ := by
    simp only [convolution_def]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : κ t = 0
    · simp [ht]
    · exact congrArg ((L.precompR E) (κ t))
        ((hgf x₀ (mem_ball_self zero_lt_one) t
          (subset_tsupport κ (Function.mem_support.mpr ht))).fderiv_eq)
  have hd := hgcomp.hasFDerivAt_convolution_right L hκint hg x₀
  rw [hdfconv] at hd
  exact hd.congr_of_eventuallyEq hconv.symm

omit [CompleteSpace F] in
private theorem fderiv_convolution_of_compact_left
    (κ : E → ℝ) (hκ : HasCompactSupport κ) (hκint : LocallyIntegrable κ)
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    fderiv ℝ (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x =
      (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ f) x := by
  have hL : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompR E =
      (ContinuousLinearMap.lsmul ℝ ℝ :
        ℝ →L[ℝ] (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] F)) := by
    ext a D
    rfl
  have h := (hasFDerivAt_convolution_of_compact_left κ hκ hκint f hf x).fderiv
  rw [hL] at h
  exact h

end DerivativeConvolution

theorem lipschitzWith_of_norm_sub_le
    {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    {D : Set X} {C : ℝ} (hC : 0 ≤ C) (F : D → Y)
    (hF : ∀ x y : D, ‖F x - F y‖ ≤ C * ‖(x : X) - (y : X)‖) :
    LipschitzWith ⟨C, hC⟩ F := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hcoe : ((⟨C, hC⟩ : NNReal) : ℝ) = C := rfl
  calc
    dist (F x) (F y) = ‖F x - F y‖ := dist_eq_norm _ _
    _ ≤ C * ‖(x : X) - (y : X)‖ := hF x y
    _ = ((⟨C, hC⟩ : NNReal) : ℝ) * ‖(x : X) - (y : X)‖ :=
      congrArg (fun a : ℝ => a * ‖(x : X) - (y : X)‖) hcoe.symm
    _ = ((⟨C, hC⟩ : NNReal) : ℝ) * dist x y := by
      rw [Subtype.dist_eq, dist_eq_norm]

variable {d m n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ (Fin m)

private theorem lipschitz_lineDeriv_weak
    {g : E → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) (i : Fin d) :
    DeGiorgi.HasWeakPartialDeriv i
      (fun x => lineDeriv ℝ g x (EuclideanSpace.single i 1)) g univ := by
  intro φ hφ hsupp _
  simp only [setIntegral_univ]
  obtain ⟨D, hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hsupp hφ (by simp)
  have h := hg.integral_lineDeriv_mul_eq (μ := volume) hD hsupp
    (EuclideanSpace.single i 1)
  simp_rw [(hφ.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv,
    map_neg, neg_mul, integral_neg] at h
  have hcomm : (∫ x : E, (fderiv ℝ φ x) (EuclideanSpace.single i 1) * g x) =
      ∫ x : E, g x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
    apply integral_congr_ae
    filter_upwards with x using mul_comm _ _
  rw [hcomm] at h
  linarith

theorem lipschitzOn_hasWeakPartialDeriv
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → F} {L : ℝ≥0}
    (hf : LipschitzOnWith L f Ω) (i : Fin d) (j : Fin m) :
    LocallyIntegrableOn
      (fun x => (fderiv ℝ f x (EuclideanSpace.single i 1)) j) Ω ∧
    DeGiorgi.HasWeakPartialDeriv i
      (fun x => (fderiv ℝ f x (EuclideanSpace.single i 1)) j)
      (fun x => f x j) Ω := by
  let P : F →L[ℝ] ℝ := EuclideanSpace.proj j
  have hscalar := P.lipschitzWith.comp_lipschitzOnWith hf
  obtain ⟨g, hg, heq⟩ := hscalar.extend_real
  have heq' : EqOn (fun x => f x j) g Ω := heq
  have hderiv : (fun x => lineDeriv ℝ g x (EuclideanSpace.single i 1))
      =ᵐ[volume.restrict Ω]
      (fun x => (fderiv ℝ f x (EuclideanSpace.single i 1)) j) := by
    filter_upwards [ae_restrict_of_ae (hg.ae_differentiableAt (μ := volume)),
      hf.ae_differentiableWithinAt hΩ.measurableSet,
      ae_restrict_mem hΩ.measurableSet] with x hxg hxf hx
    have hfg : (fun y => f y j) =ᶠ[𝓝 x] g := by
      filter_upwards [hΩ.mem_nhds hx] with y hy using heq' hy
    have hdf := P.hasFDerivAt.comp x
      (hxf.differentiableAt (hΩ.mem_nhds hx)).hasFDerivAt
    calc
      lineDeriv ℝ g x (EuclideanSpace.single i 1) =
          fderiv ℝ g x (EuclideanSpace.single i 1) := hxg.lineDeriv_eq_fderiv
      _ = fderiv ℝ (fun y => f y j) x (EuclideanSpace.single i 1) :=
        congrArg (fun A : E →L[ℝ] ℝ => A (EuclideanSpace.single i 1))
          hfg.fderiv_eq.symm
      _ = (fderiv ℝ f x (EuclideanSpace.single i 1)) j :=
        congrArg (fun A : E →L[ℝ] ℝ => A (EuclideanSpace.single i 1)) hdf.fderiv
  refine ⟨((hg.locallyIntegrable_lineDeriv (μ := volume)
    (EuclideanSpace.single i 1)).locallyIntegrableOn Ω).congr hderiv, ?_⟩
  have hweak := DeGiorgi.HasWeakPartialDeriv.restrict hΩ (subset_univ Ω)
    (lipschitz_lineDeriv_weak hg i)
  intro φ hφ hsupp hsub
  have h := hweak φ hφ hsupp hsub
  calc
    (∫ x in Ω, f x j * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) =
        ∫ x in Ω, g x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
      exact congrArg (fun a : ℝ => a * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
        (heq' hx)
    _ = -∫ x in Ω, lineDeriv ℝ g x (EuclideanSpace.single i 1) * φ x := h
    _ = -∫ x in Ω, (fderiv ℝ f x (EuclideanSpace.single i 1)) j * φ x := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hderiv] with x hx
      rw [hx]

theorem lipschitzOn_ae_fderiv_smooth_comp
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → F} {L : ℝ≥0}
    (hf : LipschitzOnWith L f Ω) (G : F → EuclideanSpace ℝ (Fin n))
    (hG : ContDiff ℝ 1 G) :
    ∀ᵐ x ∂volume.restrict Ω,
      fderiv ℝ (G ∘ f) x = (fderiv ℝ G (f x)).comp (fderiv ℝ f x) := by
  filter_upwards [hf.ae_differentiableWithinAt hΩ.measurableSet,
    ae_restrict_mem hΩ.measurableSet] with x hx hxs
  exact fderiv_comp x (hG.differentiable_one (f x))
    (hx.differentiableAt (hΩ.mem_nhds hxs))

theorem convolution_tendstoUniformlyOn_compact_family
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {ι : Type*} {l : Filter ι} (φ : ι → ContDiffBump (0 : E))
    (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0))
    (f : K → E → F) (hf : Continuous (Function.uncurry f))
    {s : Set E} (hs : IsCompact s) :
    TendstoUniformlyOn
      (fun i (p : K × E) =>
        ((φ i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f p.1) p.2)
      (Function.uncurry f) l (univ ×ˢ s) := by
  exact ContDiffBump.tendstoUniformlyOn_convolution_compact_family φ hφ f hf hs

theorem convolution_fderiv_tendstoUniformlyOn_compact_family
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {ι : Type*} {l : Filter ι} (φ : ι → ContDiffBump (0 : E))
    (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0))
    (f : K → E → F) (hf : Continuous (Function.uncurry f))
    (hf1 : ∀ k, ContDiff ℝ 1 (f k))
    (hdf : Continuous (fun p : K × E => fderiv ℝ (f p.1) p.2))
    {s : Set E} (hs : IsCompact s) :
    TendstoUniformlyOn
      (fun i (p : K × E) => fderiv ℝ
        ((φ i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f p.1) p.2)
      (fun p : K × E => fderiv ℝ (f p.1) p.2) l (univ ×ˢ s) := by
  let _ := hf
  have hmaps :
      (fun i (p : K × E) => fderiv ℝ
        ((φ i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f p.1) p.2) =
      (fun i (p : K × E) =>
        ((φ i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          fderiv ℝ (f p.1)) p.2) := by
    funext i p
    exact fderiv_convolution_of_compact_left ((φ i).normed volume)
      (φ i).hasCompactSupport_normed (φ i).integrable_normed.locallyIntegrable
      (f p.1) (hf1 p.1) p.2
  rw [hmaps]
  let : CompleteSpace (E →L[ℝ] F) :=
    ContinuousLinearMap.instCompleteSpace (σ := RingHom.id ℝ)
  exact ContDiffBump.tendstoUniformlyOn_convolution_compact_family φ hφ
    (fun k x => fderiv ℝ (f k) x) hdf hs

private theorem fderivWithin_eq_fderiv_of_lipschitzWith_eqOn
    {s : Set E} (hs : MeasurableSet s) {f g : E → E} {L : ℝ≥0}
    (hg : LipschitzWith L g) (hfg : EqOn f g s) :
    (fun x => fderivWithin ℝ f s x) =ᵐ[volume.restrict s]
      (fun x => fderiv ℝ g x) := by
  filter_upwards [ae_restrict_of_ae (hg.ae_differentiableAt (μ := volume)),
    MeasureTheory.ae_uniqueDiffWithinAt_of_measurableSet hs,
    ae_restrict_mem hs] with x hgx huniq hx
  rw [fderivWithin_congr' hfg hx]
  exact hgx.fderivWithin huniq

theorem biLipschitz_integrableOn_image_iff
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {s : Set E} (hs : MeasurableSet s) {f : E → E} {L A : ℝ≥0}
    (hf : LipschitzOnWith L f s)
    (hinv : AntilipschitzWith A (fun x : s => f x)) (h : E → B) :
    IntegrableOn h (f '' s) ↔
      IntegrableOn (fun x => |(fderivWithin ℝ f s x).det| • h (f x)) s := by
  obtain ⟨g, hg, hfg⟩ := hf.extend_finite_dimension
  have himage : f '' s = g '' s := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hfg hx).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, hfg hx⟩
  have hg_inj : InjOn g s := by
    intro x hx y hy hxy
    have hfx : f x = f y := (hfg hx).trans (hxy.trans (hfg hy).symm)
    exact congrArg Subtype.val
      (hinv.injective (show f (⟨x, hx⟩ : s) = f (⟨y, hy⟩ : s) from hfx))
  let t : Set E := s ∩ {x | DifferentiableAt ℝ g x}
  have ht : MeasurableSet t := hs.inter (measurableSet_of_differentiableAt ℝ g)
  have hts : t ⊆ s := inter_subset_left
  have hteq : t =ᵐ[volume] s := by
    filter_upwards [hg.ae_differentiableAt (μ := volume)] with x hx
    apply propext
    exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
  have hnull : volume (s \ t) = 0 := by
    apply measure_mono_null (show s \ t ⊆ {x | ¬ DifferentiableAt ℝ g x} from
      fun x hx hd => hx.2 ⟨hx.1, hd⟩)
    exact ae_iff.mp (hg.ae_differentiableAt (μ := volume))
  have himage_t : g '' s =ᵐ[volume] g '' t := by
    apply ae_eq_set.mpr
    constructor
    · apply measure_mono_null _ (DifferentialGeometry.Analysis.volume_image_eq_zero_of_lipschitz hg hnull)
      rintro y ⟨⟨x, hx, rfl⟩, hxt⟩
      exact ⟨x, ⟨hx, fun hxt' => hxt ⟨x, hxt', rfl⟩⟩, rfl⟩
    · rw [sdiff_eq_empty.mpr (image_mono hts), measure_empty]
  have hbase := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (μ := volume) ht (f' := fun x => fderiv ℝ g x)
      (fun x hx => hx.2.hasFDerivAt.hasFDerivWithinAt) (hg_inj.mono hts) h
  have hdet := fderivWithin_eq_fderiv_of_lipschitzWith_eqOn hs hg hfg
  have hright : IntegrableOn (fun x => |(fderiv ℝ g x).det| • h (g x)) t ↔
      IntegrableOn (fun x => |(fderivWithin ℝ f s x).det| • h (f x)) s := by
    rw [IntegrableOn, IntegrableOn, Measure.restrict_congr_set hteq]
    apply integrable_congr
    filter_upwards [hdet, ae_restrict_mem hs] with x hx hxs
    rw [← hx, ← hfg hxs]
  calc
    IntegrableOn h (f '' s) ↔ IntegrableOn h (g '' s) := by simp [himage]
    _ ↔ IntegrableOn h (g '' t) := by
      rw [IntegrableOn, IntegrableOn, Measure.restrict_congr_set himage_t]
    _ ↔ IntegrableOn (fun x => |(fderiv ℝ g x).det| • h (g x)) t := hbase
    _ ↔ IntegrableOn (fun x => |(fderivWithin ℝ f s x).det| • h (f x)) s := hright

theorem biLipschitz_integral_image
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {s : Set E} (hs : MeasurableSet s) {f : E → E} {L A : ℝ≥0}
    (hf : LipschitzOnWith L f s)
    (hinv : AntilipschitzWith A (fun x : s => f x)) (h : E → B)
    (hh : IntegrableOn h (f '' s)) :
    ∫ x in f '' s, h x =
      ∫ x in s, |(fderivWithin ℝ f s x).det| • h (f x) := by
  let _ := hh
  obtain ⟨g, hg, hfg⟩ := hf.extend_finite_dimension
  have himage : f '' s = g '' s := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hfg hx).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, hfg hx⟩
  have hg_inj : InjOn g s := by
    intro x hx y hy hxy
    have hfx : f x = f y := (hfg hx).trans (hxy.trans (hfg hy).symm)
    exact congrArg Subtype.val
      (hinv.injective (show f (⟨x, hx⟩ : s) = f (⟨y, hy⟩ : s) from hfx))
  have hdet := fderivWithin_eq_fderiv_of_lipschitzWith_eqOn hs hg hfg
  calc
    (∫ x in f '' s, h x) = ∫ x in g '' s, h x := by rw [himage]
    _ = ∫ x in s, |(fderiv ℝ g x).det| • h (g x) :=
      DifferentialGeometry.Analysis.integral_image_eq_integral_abs_det_of_lipschitz
        hg hs hg_inj h
    _ = ∫ x in s, |(fderivWithin ℝ f s x).det| • h (f x) := by
      apply setIntegral_congr_ae hs
      filter_upwards [ae_imp_of_ae_restrict hdet] with x hx hxs
      rw [← hx hxs, ← hfg hxs]

end DifferentialGeometry.Analysis.Calculus

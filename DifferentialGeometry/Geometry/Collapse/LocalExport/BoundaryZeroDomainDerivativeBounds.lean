module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryChainEDerivative
public import DifferentialGeometry.Analysis.Calculus.Manifold.ChainRule
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryStageChainZeroDomains
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainAdjustedFunctional
public import DifferentialGeometry.Geometry.Collapse.Fibration.ZeroDomainIsotopySupported
public import DifferentialGeometry.Topology.Homeomorph.LevelIsotopy
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainBindingMap

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

section

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Generic

variable {M : Type*} [TopologicalSpace M]

end Generic

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}
  {Lmax τ γ vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

def levelIsotopyFamily (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁) (k : Z.finite_centres.toFinset)
    (f : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²)) : ℝ × X → ℝ :=
  fun q => zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial q.2) +
    Real.smoothTransition q.1 *
      (zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial q.2) *
        (zeroAdjustedFunctional L Z k (f q.2) + 2 / 5 -
          (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial q.2)) - 2 / 5

theorem exists_supported_isotopy_zeroDomain
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁) (k : Z.finite_centres.toFinset)
    (f : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²))
    (hf : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²)) ∞ f)
    (hF : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²)) ∞ (globalBlockMap L Z))
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1 / 1000)
    (hZE : ∀ p, ‖f p (.inr (.inr (.inr (.inl k)))) -
        globalBlockMap L Z p (.inr (.inr (.inr (.inl k))))‖ <
      δ₀ * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)
    {Hd : ℝ} (hHd : Hd < 1 / 100) (hder : ∀ p (W : TangentSpace 𝓘(ℝ, E3) p),
      ‖mvfderiv 𝓘(ℝ, E3) f p W - mvfderiv 𝓘(ℝ, E3) (globalBlockMap L Z) p W‖ ≤
        Hd * Real.sqrt (g.inner p W W))
    (hεr : εr < 1 / 2) (he : e < 1 / 40)
    (hS : IsCompact ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial ⁻¹'
      Icc (398 / 1000 : ℝ) (402 / 1000))) :
    ∃ (K' : Set X) (Φ : ℝ → X ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ X),
      IsCompact K' ∧
      (∀ x ∈ K', 39 / 100 < (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ∧
        (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x < 41 / 100) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E3)) 𝓘(ℝ, E3) ∞ (fun q : ℝ × X => Φ q.1 q.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ t x, x ∉ K' → Φ t x = x) ∧
      Φ 1 '' {z | (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z ≤ 2 / 5} =
        zeroDomain L Z k f ∧
      Φ 1 '' {z | (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z = 2 / 5} =
        zeroFace L Z k f := by
  obtain ⟨hηc, -, -, -, -⟩ := radial_facts Z k
  obtain ⟨hsub, hlev1⟩ := zeroDomain_eq_sublevel_and_face L Z k f hδ₀ hZE he
  have hh0 := contMDiff_referenceLevel Z k
  have hk := contMDiff_correction L Z k f hf
  have hΨ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E3)) 𝓘(ℝ, ℝ) ∞ (levelIsotopyFamily L Z k f) :=
    ((hh0.comp contMDiff_snd).add
      ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).mul
        (hk.comp contMDiff_snd))).sub contMDiff_const
  have hB : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E3)) 𝓘(ℝ, ℝ) ∞ (fun _ : ℝ × X => (1 : ℝ)) :=
    contMDiff_const
  have hτ : ∀ t : ℝ, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    fun t => ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hlevq : ∀ q : ℝ × X, levelIsotopyFamily L Z k f q = 0 →
      zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial q.2) +
        Real.smoothTransition q.1 *
          (zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial q.2) *
            (zeroAdjustedFunctional L Z k (f q.2) + 2 / 5 -
              (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial q.2)) = 2 / 5 := by
    intro q hq
    unfold levelIsotopyFamily at hq
    linarith
  have hloc : ∀ q : ℝ × X, levelIsotopyFamily L Z k f q = 0 →
      |(Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial q.2 - 2 / 5| < 1 / 500 := by
    intro q hq
    refine zsp_level_location (hτ q.1) (fun h1 h2 => ?_) (hlevq q hq)
    have hqc := zeroAdjustedFunctional_close_radial L Z k f hZE (p := q.2) ⟨by linarith, by linarith⟩
    linarith
  have htrans : ∀ q : ℝ × X, levelIsotopyFamily L Z k f q = 0 →
      0 ≤ (fun _ : ℝ × X => (1 : ℝ)) q →
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y => levelIsotopyFamily L Z k f (q.1, y)) q.2) := by
    rintro q hq -
    have hsurj := level_differential_surjective L Z k f hf hF hδ₀ hZE hHd hder hεr (hτ q.1)
      (hlevq q hq)
    have hd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun z =>
        zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) +
          Real.smoothTransition q.1 *
            (zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
              (zeroAdjustedFunctional L Z k (f z) + 2 / 5 -
                (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z))) q.2 :=
      ((hh0.add (contMDiff_const.mul hk)) q.2).mdifferentiableAt (by simp)
    have hm := (hd.hasMFDerivAt.sub (hasMFDerivAt_const (I := 𝓘(ℝ, E3)) (I' := 𝓘(ℝ, ℝ))
      (2 / 5 : ℝ) q.2)).mfderiv
    have heq : (fun y => levelIsotopyFamily L Z k f (q.1, y)) = (fun z =>
        zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) +
          Real.smoothTransition q.1 *
            (zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
              (zeroAdjustedFunctional L Z k (f z) + 2 / 5 -
                (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z))) -
        fun _ => (2 / 5 : ℝ) := rfl
    rw [heq, hm]
    intro y
    obtain ⟨v, hv⟩ := hsurj y
    refine ⟨v, ?_⟩
    exact (sub_zero _).trans hv
  have hN : IsOpen ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial ⁻¹'
      Ioo (39 / 100 : ℝ) (41 / 100)) := isOpen_Ioo.preimage hηc
  have hSN : (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial ⁻¹'
      Icc (398 / 1000 : ℝ) (402 / 1000) ⊆
      (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial ⁻¹'
        Ioo (39 / 100 : ℝ) (41 / 100) :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hWS : ∀ q : ℝ × X, levelIsotopyFamily L Z k f q = 0 →
      0 ≤ (fun _ : ℝ × X => (1 : ℝ)) q →
      q.2 ∈ (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial ⁻¹'
        Icc (398 / 1000 : ℝ) (402 / 1000) := by
    rintro q hq -
    obtain ⟨h1, h2⟩ := abs_lt.mp (hloc q hq)
    exact ⟨by linarith, by linarith⟩
  obtain ⟨K', Φ₂, hK', hK'N, hΦs, hΦ0, hΦid, hΦW, -⟩ :=
    DifferentialGeometry.Topology.Manifold.FiniteOrderFlow.exists_isotopy_regularSublevel_smooth hΨ hB htrans
      (fun q _ h1 => absurd h1 one_ne_zero) hS hWS hN hSN
  have hΦc : Continuous fun q : ℝ × X => Φ₂ 0 q.1 q.2 :=
    (hΦs.comp ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)).continuous
  have hΦ0' : ∀ x, Φ₂ 0 0 x = x := fun x => by rw [hΦ0]; rfl
  have hlevt : ∀ t, Φ₂ 0 t '' {x | levelIsotopyFamily L Z k f (0, x) = 0} =
      {x | levelIsotopyFamily L Z k f (t, x) = 0} := by
    intro t
    have h := hΦW 0 t
    simp only [zero_le_one, and_true] at h
    exact h
  have hsubt := (DifferentialGeometry.Topology.level_sign_and_image_sublevel_of_isotopy
    (M := X) (P := ℝ) (p₀ := (0 : ℝ)) (Ψ := levelIsotopyFamily L Z k f) hΨ.continuous
    (fun x => hΦc.comp (continuous_id.prodMk continuous_const))
    hΦ0' (fun t => (Φ₂ 0 t).injective) (fun t => (Φ₂ 0 t).surjective)
    hlevt (1 : ℝ)).2
  have hs0 : ∀ x, levelIsotopyFamily L Z k f (0, x) =
      zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x) - 2 / 5 := by
    intro x
    simp only [levelIsotopyFamily, Real.smoothTransition.zero, zero_mul, add_zero]
  have hs1 : ∀ x, levelIsotopyFamily L Z k f (1, x) =
      zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x) +
        zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x) *
          (zeroAdjustedFunctional L Z k (f x) + 2 / 5 -
            (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x) - 2 / 5 := by
    intro x
    simp only [levelIsotopyFamily, Real.smoothTransition.one, one_mul]
  refine ⟨K', fun t => Φ₂ 0 t, hK', fun x hx => hK'N hx,
    hΦs.comp ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd),
    hΦ0', fun t x hx => hΦid 0 t x hx, ?_, ?_⟩
  · rw [← hsub]
    have h1 : {z | (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z ≤ 2 / 5} =
        {x | levelIsotopyFamily L Z k f (0, x) ≤ 0} := by
      ext x
      simp only [mem_ofPred_eq, hs0, sub_nonpos]
      exact standardSmoothRamp_le_iff.symm
    have h2 : {z | zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) +
        zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
          (zeroAdjustedFunctional L Z k (f z) + 2 / 5 -
            (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) ≤ 2 / 5} =
        {x | levelIsotopyFamily L Z k f (1, x) ≤ 0} := by
      ext x
      simp only [mem_ofPred_eq, hs1, sub_nonpos]
    rw [h1, h2]
    exact hsubt
  · rw [← hlev1]
    have h1 : {z | (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z = 2 / 5} =
        {x | levelIsotopyFamily L Z k f (0, x) = 0} := by
      ext x
      simp only [mem_ofPred_eq, hs0, sub_eq_zero]
      exact standardSmoothRamp_eq_iff.symm
    have h2 : {z | zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) +
        zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
          (zeroAdjustedFunctional L Z k (f z) + 2 / 5 -
            (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) = 2 / 5} =
        {x | levelIsotopyFamily L Z k f (1, x) = 0} := by
      ext x
      simp only [mem_ofPred_eq, hs1, sub_eq_zero]
    rw [h1, h2]
    exact hlevt 1

end

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

theorem BoundarySupply.transport_W
    (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ
      W g δn n B oM) (k : S.ZeroIdx) (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hεr : εr < 1 / 2) (he : e < 1 / 40)
    (f : W.pieceInterior ⊤ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))
    (hf : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²)) ∞ f)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1 / 1000)
    (hZE : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      letI := S.family.instMetricN
      letI := S.family.instChartedN
      letI := S.family.instMetricC
      ∀ p, ‖f p (.inr (.inr (.inr (.inl k)))) -
        globalBlockMap S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero p
          (.inr (.inr (.inr (.inl k))))‖ <
      δ₀ * (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)
    {Hd : ℝ} (hHd : Hd < 1 / 100)
    (hder : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      letI := S.family.instMetricN
      letI := S.family.instChartedN
      letI := S.family.instMetricC
      ∀ p (v : TangentSpace 𝓘(ℝ, E3) p),
      ‖mvfderiv 𝓘(ℝ, E3) f p v -
          mvfderiv 𝓘(ℝ, E3) (globalBlockMap S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero) p v‖ ≤
        Hd * Real.sqrt (S.completion.metric.inner p v v)) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    ∃ (K' : Set (W.pieceInterior ⊤)) (Ψ : W.Carrier ≃ₘ⟮W.model, W.model⟯ W.Carrier),
      IsCompact K' ∧
      (∀ x ∈ K', 39 / 100 < S.zeroRadial k x ∧ S.zeroRadial k x < 41 / 100) ∧
      (∀ y, y ∉ Subtype.val '' K' → Ψ y = y) ∧
      Ψ '' (Subtype.val '' {q | S.zeroRadial k q ≤ 2 / 5}) =
        Subtype.val '' zeroDomain S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero k f ∧
      Ψ '' (Subtype.val '' {q | S.zeroRadial k q = 2 / 5}) =
        Subtype.val '' zeroFace S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero k f := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  have hF : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²)) ∞
      (globalBlockMap S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero) := by
    rw [← S.interiorMapOn_eq_cgpGlobalMap]
    exact S.contMDiff_interiorMapOn hΛ hΔ hμ hτ hΔΛ (by linarith only [he])
  obtain ⟨K', Φ, hK', hK'a, -, -, hΦid, hdom, hface⟩ :=
    exists_supported_isotopy_zeroDomain S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero k f hf hF
      hδ₀ hZE hHd hder hεr he (isCompact_zeroAnnulus S k)
  have hid : ∀ x, x ∉ K' → Φ 1 x = x := fun x hx => hΦid 1 x hx
  refine ⟨K', extendDiffeomorph (Φ 1) hK' hid, hK', hK'a, fun y hy => ?_, ?_, ?_⟩
  · rw [extendDiffeomorph_apply]
    exact extendInterior_eq_self hid hy
  · have himg : ∀ A : Set (W.pieceInterior ⊤),
        extendDiffeomorph (Φ 1) hK' hid '' (Subtype.val '' A) =
          Subtype.val '' (Φ 1 '' A) := fun A => by
      rw [image_image, image_image]
      refine image_congr fun x _ => ?_
      rw [extendDiffeomorph_apply, extendInterior_apply_val]
    rw [himg]
    exact congrArg (Subtype.val '' ·) hdom
  · have himg : ∀ A : Set (W.pieceInterior ⊤),
        extendDiffeomorph (Φ 1) hK' hid '' (Subtype.val '' A) =
          Subtype.val '' (Φ 1 '' A) := fun A => by
      rw [image_image, image_image]
      refine image_congr fun x _ => ?_
      rw [extendDiffeomorph_apply, extendInterior_apply_val]
    rw [himg]
    exact congrArg (Subtype.val '' ·) hface

theorem BoundaryStageChain.transport_chain
    {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ
      W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
    {DP : BoundaryAugmentedPlaneModel S (Collapse.actualSlots S) Γ Sg eg} {Kj : ℕ}
    {Ξ c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
    (C : BoundaryStageChain DP.toBoundaryAugmentedData Kj Ξ Sg eg c cw bcut bder κ)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) (he : e < 1 / 40)
    (hT : 1600 * (1000000 * Δ) ≤ T) (hεr : εr < 1 / 2) (k : S.ZeroIdx) {Hd : ℝ}
    (hHd : Hd < 1 / 100)
    (hder : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      letI := S.family.instMetricN
      letI := S.family.instChartedN
      letI := S.family.instMetricC
      ∀ p (v : TangentSpace 𝓘(ℝ, E3) p),
      ‖mvfderiv 𝓘(ℝ, E3) C.zeroBindMap p v -
          mvfderiv 𝓘(ℝ, E3) (globalBlockMap S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero) p v‖ ≤
        Hd * Real.sqrt (S.completion.metric.inner p v v)) :
    ∃ Ψ : W.Carrier ≃ₘ⟮W.model, W.model⟯ W.Carrier,
      Ψ '' (Subtype.val '' {q | S.zeroRadial k q ≤ 2 / 5}) = C.actualZeroDomain k ∧
      Ψ '' (Subtype.val '' {q | S.zeroRadial k q = 2 / 5}) = C.actualZeroFace k := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hT1 : 1 ≤ T := by nlinarith only [hT, hΔ]
  have hT0 : 0 < T := by linarith only [hT1]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hc2, -⟩ := C.numbers
  have hc20 : 0 ≤ c 2 := (C.c_pos_mono.1.le.trans C.c_pos_mono.2.1).trans
    C.c_pos_mono.2.2
  have hδ₀ : 200 * c 2 / T < 1 / 1000 := by
    rw [div_lt_iff₀ hT0]
    nlinarith only [hc2, hc20, hT, hΔ]
  obtain ⟨-, Ψ, -, -, -, hdom, hface⟩ := S.transport_W k hΛ hΔ0 hμ hτ hΔΛ hεr he
    C.zeroBindMap
    (C.contMDiff_zeroBindMap hΛ hΔ0 hμ hτ hΔΛ hV hβ1 hb (by linarith only [he]))
    hδ₀ (C.zeroBind hT0 he k) hHd hder
  refine ⟨Ψ, ?_, ?_⟩
  · rw [hdom, C.actualZeroDomain_eq_image hT1 he k]
  · rw [hface, C.actualZeroFace_eq_image hT1 he k]

namespace BoundarySupply

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM)

theorem cgpGlobalMap_eq_proj_original :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    globalBlockMap S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero =
      fun x : W.pieceInterior ⊤ => augIntProjCLM (ι := S.IntTag)
        (κ := Fin S.boundaryCollar.cusp.count) (S.boundaryOriginalMap x.val) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  rw [← S.interiorMapOn_eq_cgpGlobalMap]
  funext x
  rw [← S.interiorMapW_val x]
  rfl

theorem mvfderiv_cgpGlobalMap (p : W.pieceInterior ⊤) (v : TangentSpace (𝓡 3) p)
    (hFd : MDifferentiableAt W.model
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) S.boundaryOriginalMap
        p.val) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    mvfderiv 𝓘(ℝ, E3) (globalBlockMap S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero) p v =
      augIntProjCLM (ι := S.IntTag) (κ := Fin S.boundaryCollar.cusp.count)
        (mvfderiv W.model S.boundaryOriginalMap p.val (mfderiv (𝓡 3) W.model Subtype.val p v)) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  exact (congrArg (fun f => mvfderiv 𝓘(ℝ, E3) f p v) S.cgpGlobalMap_eq_proj_original).trans
    (mvfderiv_clm_comp_subtype _ _ p hFd v)

end BoundarySupply

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

include C in
theorem mdifferentiableAt_original (p : W.Carrier) :
    MDifferentiableAt W.model 𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
      S.boundaryOriginalMap p := by
  obtain ⟨hΛ, hΔ, hμ, hτ, hΔΛ, hV, hβ1, hb0, he, -⟩ := C.std
  exact (S.boundaryOriginalMap_smooth hΛ hΔ hμ hτ hΔΛ hV hβ1 hb0 he).mdifferentiableAt (by simp)

theorem mdifferentiableAt_E (p : W.Carrier) :
    MDifferentiableAt W.model 𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
      C.toChain.E p :=
  (C.stage_smooth 3).mdifferentiableAt (by simp)

theorem zeroBlockProjection_derivative_bound_of {Hd : ℝ} (hHd : 0 ≤ Hd)
    (hder : ∀ (p : W.Carrier) (v : TangentSpace W.model p),
      ‖mvfderiv W.model C.toChain.E p v - mvfderiv W.model S.boundaryOriginalMap p v‖ ≤
        Hd * Real.sqrt (g.inner p v v)) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    ∀ p (v : TangentSpace 𝓘(ℝ, E3) p),
    ‖mvfderiv 𝓘(ℝ, E3) C.toChain.zeroBindMap p v -
        mvfderiv 𝓘(ℝ, E3) (globalBlockMap S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero) p v‖ ≤
      Hd * Real.sqrt (S.completion.metric.inner p v v) := by
  intro p v
  have hEd : MDifferentiableAt W.model
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) C.toChain.E p.val :=
    (C.stage_smooth 3).mdifferentiableAt (by simp)
  have hFd := C.mdifferentiableAt_original p.val
  have h1 := mvfderiv_clm_comp_subtype (augIntProjCLM (ι := S.IntTag)
    (κ := Fin S.boundaryCollar.cusp.count)) C.toChain.E p hEd v
  have e1 : mvfderiv 𝓘(ℝ, E3) C.toChain.zeroBindMap p v =
      augIntProjCLM (ι := S.IntTag) (κ := Fin S.boundaryCollar.cusp.count)
        (mvfderiv W.model C.toChain.E p.val (mfderiv (𝓡 3) W.model Subtype.val p v)) := h1
  have e2 := S.mvfderiv_cgpGlobalMap p v hFd
  have hg : g.inner p.val (mfderiv (𝓡 3) W.model Subtype.val p v)
      (mfderiv (𝓡 3) W.model Subtype.val p v) ≤ S.completion.metric.inner p v v := by
    rw [← Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric_inner W g ⊤ p v v]
    exact S.completion.inner_le p v
  have key : ‖augIntProjCLM (ι := S.IntTag) (κ := Fin S.boundaryCollar.cusp.count)
        (mvfderiv W.model C.toChain.E p.val (mfderiv (𝓡 3) W.model Subtype.val p v)) -
      augIntProjCLM (ι := S.IntTag) (κ := Fin S.boundaryCollar.cusp.count)
        (mvfderiv W.model S.boundaryOriginalMap p.val (mfderiv (𝓡 3) W.model Subtype.val p v))‖ ≤
      Hd * Real.sqrt (S.completion.metric.inner p v v) := by
    rw [← map_sub]
    calc _ ≤ ‖mvfderiv W.model C.toChain.E p.val (mfderiv (𝓡 3) W.model Subtype.val p v) -
          mvfderiv W.model S.boundaryOriginalMap p.val
            (mfderiv (𝓡 3) W.model Subtype.val p v)‖ := norm_augIntProj_le _
      _ ≤ Hd * Real.sqrt (g.inner p.val (mfderiv (𝓡 3) W.model Subtype.val p v)
            (mfderiv (𝓡 3) W.model Subtype.val p v)) := hder p.val _
      _ ≤ Hd * Real.sqrt (S.completion.metric.inner p v v) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg) hHd
  exact (congrArg₂ (fun a b => ‖a - b‖) e1 e2).trans_le key

theorem exists_transport_to_actualZeroDomain (hεr : εr < 1 / 2) (k : S.ZeroIdx) :
    ∃ Ψ : W.Carrier ≃ₘ⟮W.model, W.model⟯ W.Carrier,
      Ψ '' (Subtype.val '' {q | S.zeroRadial k q ≤ 2 / 5}) =
          C.toChain.actualZeroDomain k ∧
        Ψ '' (Subtype.val '' {q | S.zeroRadial k q = 2 / 5}) =
          C.toChain.actualZeroFace k := by
  obtain ⟨hΛ, -, hμ, hτ, hΔΛ, hV, hβ1, hb, -, hΔ, -, -, he, hT, -⟩ := C.std
  obtain ⟨Hd, hHd, hder⟩ := C.stage_derivative_lt 2
  exact C.toChain.transport_chain hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he hT hεr k
    ((max_lt hHd C.toChain.c_two_pos).trans (C.validity.c_two_lt.trans (by norm_num)))
    (C.zeroBlockProjection_derivative_bound_of (le_max_right Hd 0) fun p v => (hder p v).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))

theorem zeroDomains_transport_placement (hεr : εr < 1 / 2) (he : e ≤ 1 / 1000) :
    (∀ k : S.ZeroIdx, ∃ Ψ : W.Carrier ≃ₘ⟮W.model, W.model⟯ W.Carrier,
      Ψ '' (Subtype.val '' {q | S.zeroRadial k q ≤ 2 / 5}) =
          C.toChain.actualZeroDomain k ∧
        Ψ '' (Subtype.val '' {q | S.zeroRadial k q = 2 / 5}) =
          C.toChain.actualZeroFace k) ∧
    (∀ k : S.ZeroIdx, C.toChain.actualZeroDomain k ⊆
      riemannianBallOf g k.1.val (S.zeroRadius k)) ∧
    (∀ (k : S.ZeroIdx) (q : W.pieceInterior ⊤),
      (letI := inducedMetricSpace S.completion.metric; dist q k.1) <
        38 / 100 * S.zeroRadius k →
      q.val ∈ interior (C.toChain.actualZeroDomain k)) ∧
    (∀ k : S.ZeroIdx, IsCompact (C.toChain.actualZeroDomain k)) ∧
    Pairwise (Disjoint on C.toChain.actualZeroDomain) :=
  ⟨C.exists_transport_to_actualZeroDomain hεr, C.actualZeroDomain_subset_ball,
    C.actualZeroDomain_cover he, C.isCompact_actualZeroDomain,
    C.actualZeroDomain_pairwise_disjoint⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

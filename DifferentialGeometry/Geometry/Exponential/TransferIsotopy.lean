module

public import DifferentialGeometry.Topology.Embedding.TransferIsotopyAmbient
public import DifferentialGeometry.Geometry.Exponential.ChartAtlas

@[expose] public section

open DifferentialGeometry.Geometry.Riemannian.Exponential

set_option autoImplicit false
open scoped Manifold ContDiff Topology ENNReal
open Set Function Bundle Filter Metric
noncomputable section

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

open _root_.DifferentialGeometry.RicciFlow.LongTime

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [LocallyCompactSpace M]

variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)

omit [LocallyCompactSpace M] in
theorem exists_ambientIsotopy_of_smallDisplacement
    {X : ∀ y : M, TangentSpace I y}
    (hX : ContMDiff I I.tangent ∞ (secBundle X))
    {D U : Set M} (hD : IsCompact D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hsmall : ∀ t : ℝ, |t| ≤ 2 →
      (∀ x ∈ U, Function.Injective
        (mfderiv I I (scaledExp g hEnorm X t) x)) ∧
      InjOn (scaledExp g hEnorm X t) D) :
    ∃ (Ψ : ℝ → ℝ → M → M) (C : Set M), IsCompact C ∧
      ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) I ∞
        (fun q : (ℝ × ℝ) × M => Ψ q.1.1 q.1.2 q.2) ∧
      (∀ s y, Ψ s s y = y) ∧ (∀ s t u y, Ψ t u (Ψ s t y) = Ψ s u y) ∧
      (∀ s t y, y ∉ C → Ψ s t y = y) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D,
        Ψ 0 t x = expMapIntrinsic g hEnorm x (t • X x)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D, Manifold.riemannianEDist I x (Ψ 0 t x) ≤
        ENNReal.ofReal (tanLen g (secBundle X x))) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → ∀ x ∈ D,
        Manifold.riemannianEDist I (Ψ 0 s x) (Ψ 0 t x) ≤
          ENNReal.ofReal (tanLen g (secBundle X x) * (t - s))) := by
  set F : ℝ × M → M := fun q => scaledExp g hEnorm X q.1 q.2 with hF
  have hFs : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F :=
    contMDiff_scaledExp (J := 𝓘(ℝ, ℝ).prod I) g hEnorm
      (fun q : ℝ × M => secBundle X q.2) (fun q : ℝ × M => q.1)
      (hX.comp contMDiff_snd) contMDiff_fst
  have hJ : IsOpen (Ioo (-2 : ℝ) 2) := isOpen_Ioo
  obtain ⟨Ψ, C, hC, hsm, hself, hcoc, hsupp, hΨF⟩ := Topology.transfer_ambient_isotopy (I := I)
    (F := F) (J := Ioo (-2 : ℝ) 2) (U := U) hJ hU hD hDU (a := 0) (b := 1) zero_le_one
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) ⟨le_rfl, zero_le_one⟩
    hFs.contMDiffOn
    (fun t ht x hx => (hsmall t (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)).1 x hx)
    (fun t ht => (hsmall t (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)).2)
    (fun x _ => by
      simp only [hF, scaledExp, zero_smul]
      exact expMapIntrinsic_zero g hEnorm x)
  refine ⟨Ψ, C, hC, hsm, hself, hcoc, hsupp, ?_, ?_, ?_⟩
  · intro t ht x hx
    rw [hΨF t ht x hx]
    simp only [hF, scaledExp]
  · intro t ht x hx
    rw [hΨF t ht x hx]
    refine (edist_scaledExp_le g hEnorm X t x).trans (ENNReal.ofReal_le_ofReal ?_)
    have hn : 0 ≤ tanLen g (secBundle X x) := Real.sqrt_nonneg _
    rw [abs_of_nonneg ht.1]
    nlinarith [ht.2]
  · intro s t hs hst ht x hx
    rw [hΨF s ⟨hs, hst.trans ht⟩ x hx, hΨF t ⟨hs.trans hst, ht⟩ x hx]
    simp only [hF, scaledExp, expMapIntrinsic_def, intrinsicGeodesic_smul]
    exact intrinsicGeodesic_riemannianEDist_le g hEnorm x (X x) hst

end DifferentialGeometry.Geometry.Riemannian.Exponential

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.RicciFlow.LongTime

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section Complete
variable [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [LocallyCompactSpace M]

variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)

omit [LocallyCompactSpace M] in
theorem scaledExp_eq_geodesic (X : ∀ y : M, TangentSpace I y) (μ : ℝ) (y : M) :
    scaledExp g hEnorm X μ y = intrinsicGeodesic g hEnorm y (X y) μ := by
  simp only [scaledExp, expMapIntrinsic_def, intrinsicGeodesic_smul]

theorem transfer_isotopy_of_field (A : CkAtlas I M) {D : Set M} (hD : IsCompact D)
    (hDA : D ⊆ A.cover) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ X : (∀ y : M, TangentSpace I y),
      ContMDiff I I.tangent ∞ (secBundle X) → CkSmall g A X 1 ε →
      ∃ (Ψ : ℝ → ℝ → M → M) (C : Set M), IsCompact C ∧
        ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) I ∞
          (fun q : (ℝ × ℝ) × M => Ψ q.1.1 q.1.2 q.2) ∧
        (∀ s y, Ψ s s y = y) ∧ (∀ s t u y, Ψ t u (Ψ s t y) = Ψ s u y) ∧
        (∀ s t y, y ∉ C → Ψ s t y = y) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D, Ψ 0 t x = expMapIntrinsic g hEnorm x (t • X x)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D, Manifold.riemannianEDist I x (Ψ 0 t x) ≤
          ENNReal.ofReal (tanLen g (secBundle X x))) ∧
        (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → ∀ x ∈ D,
          Manifold.riemannianEDist I (Ψ 0 s x) (Ψ 0 t x) ≤
            ENNReal.ofReal (tanLen g (secBundle X x) * (t - s))) := by
  obtain ⟨ε, hε, hgood⟩ := transfer_family_good g hEnorm A hD hDA
  refine ⟨ε, hε, fun X hX hsmall => ?_⟩
  exact DifferentialGeometry.Geometry.Riemannian.Exponential.exists_ambientIsotopy_of_smallDisplacement
    g hEnorm hX hD (isOpen_iUnion fun i => A.isOpen_U i) hDA
    (fun t ht => hgood X hX hsmall t ht)

def secOf (v : M → TangentBundle I M) : ∀ y : M, TangentSpace I y :=
  fun y => show TangentSpace I y from (v y).snd

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [LocallyCompactSpace M] in
theorem secBundle_secOf (v : M → TangentBundle I M) {y : M} (h : (v y).proj = y) :
    secBundle (secOf v) y = v y := by
  have key : ∀ u : TangentBundle I M, u.proj = y → (⟨y, u.snd⟩ : TangentBundle I M) = u := by
    rintro ⟨b, w⟩ hb
    simp only at hb
    subst hb
    rfl
  exact key (v y) h

theorem exists_transfer_field {D1 D2 : Set M} (hD1 : IsCompact D1) (hD2 : IsCompact D2)
    (hD12 : D1 ⊆ interior D2) :
    ∃ O : Set M, IsOpen O ∧ D2 ⊆ O ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∃ χ : M → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ p ∈ D1, χ p = 1) ∧ (∀ p, χ p ∈ Icc (0 : ℝ) 1) ∧
      tsupport χ ⊆ O ∧
      ∀ Φ : M → M, ContMDiffOn I I ∞ Φ O →
        (∀ p ∈ O, Manifold.riemannianEDist I p (Φ p) < ENNReal.ofReal ρ) →
        ∃ X : (∀ y : M, TangentSpace I y), ContMDiff I I.tangent ∞ (secBundle X) ∧
          (∀ p ∈ D1, expMapIntrinsic g hEnorm p (X p) = Φ p) ∧
          (∀ p, p ∉ O → X p = 0) ∧
          (∀ p ∈ O, tanLen g (secBundle X p) ≤ (Manifold.riemannianEDist I p (Φ p)).toReal) := by
  obtain ⟨O, hO, hD2O, ρ, hρ, hsec⟩ := exists_transfer_section g hEnorm hD2
  have hD1O : D1 ⊆ O := fun p hp => hD2O (interior_subset (hD12 hp))
  obtain ⟨W, hWo, hD1W, hWO, hWc⟩ := exists_open_between_and_isCompact_closure hD1 hO hD1O
  obtain ⟨χ, hχ, hrange, hsupp, hone⟩ := exists_contMDiff_support_eq_eq_one_iff I hWo
    hD1.isClosed hD1W
  have hts : tsupport χ ⊆ O := by
    rw [tsupport, hsupp]; exact hWO
  refine ⟨O, hO, hD2O, ρ, hρ, χ, hχ, fun p hp => (hone p).mp hp, fun p => hrange ⟨p, rfl⟩, hts, ?_⟩
  intro Φ hΦ hdist
  obtain ⟨v, hvs, hv⟩ := hsec Φ hΦ hdist
  set X : (∀ y : M, TangentSpace I y) := fun y => χ y • secOf v y with hX
  have hXO : ∀ p ∉ O, X p = 0 := by
    intro p hp
    have : χ p = 0 := by
      by_contra hne
      exact hp (hts (subset_tsupport _ hne))
    simp [hX, this]
  refine ⟨X, ?_, ?_, hXO, ?_⟩
  · intro p
    by_cases hp : p ∈ O
    · have hV : ContMDiffAt I I.tangent ∞ (secBundle (secOf v)) p := by
        refine ((hvs.contMDiffAt (hO.mem_nhds hp))).congr_of_eventuallyEq ?_
        filter_upwards [hO.mem_nhds hp] with y hy
        exact secBundle_secOf v (hv y hy).1
      exact contMDiffAt_smul_tangent (secBundle (secOf v)) χ hV (hχ p)
    · have hpt : p ∉ tsupport χ := fun h => hp (hts h)
      have hev : χ =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hpt
      have hz : ContMDiffAt I I.tangent ∞ (fun y : M => (⟨y, (0 : E)⟩ : TangentBundle I M)) p :=
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace I (M := M))) p
      refine hz.congr_of_eventuallyEq ?_
      filter_upwards [hev] with y hy
      simp only [secBundle, hX, hy, Pi.zero_apply, zero_smul]
      rfl
  · intro p hp
    have hχ1 : χ p = 1 := (hone p).mp hp
    obtain ⟨hproj, hexp, -⟩ := hv p (hD1O hp)
    simp only [hX, hχ1, one_smul]
    exact hexp
  · intro p hp
    obtain ⟨hproj, -, hlen⟩ := hv p hp
    have h1 := tanLen_smul g p (χ p) (secOf v p)
    have h2 : tanLen g (⟨p, secOf v p⟩ : TangentBundle I M) = tanLen g (v p) := by
      rw [← secBundle_secOf v hproj]; rfl
    have hχ0 := hrange ⟨p, rfl⟩
    change tanLen g (⟨p, χ p • secOf v p⟩ : TangentBundle I M) ≤ _
    rw [h1, abs_of_nonneg hχ0.1, h2, ← hlen]
    have : 0 ≤ tanLen g (v p) := Real.sqrt_nonneg _
    nlinarith [hχ0.2]

theorem transfer_isotopy (A : CkAtlas I M) {D D1 D2 : Set M} (hD : IsCompact D)
    (hD1 : IsCompact D1) (hD2 : IsCompact D2) (hDD1 : D ⊆ D1) (hD12 : D1 ⊆ interior D2)
    (hD2A : D2 ⊆ A.cover) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ O : Set M, IsOpen O ∧ D2 ⊆ O ∧ ∃ ρ : ℝ, 0 < ρ ∧
      ∀ Φ : M → M, ContMDiffOn I I ∞ Φ O →
        (∀ p ∈ O, Manifold.riemannianEDist I p (Φ p) < ENNReal.ofReal ρ) →
        ∃ X : (∀ y : M, TangentSpace I y), ContMDiff I I.tangent ∞ (secBundle X) ∧
          (∀ p, p ∉ O → X p = 0) ∧ (∀ p ∈ D1, expMapIntrinsic g hEnorm p (X p) = Φ p) ∧
          (CkSmall g A X 1 ε →
            ∃ (Ψ : ℝ → ℝ → M → M) (C : Set M), IsCompact C ∧
              ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) I ∞
                (fun q : (ℝ × ℝ) × M => Ψ q.1.1 q.1.2 q.2) ∧
              (∀ s y, Ψ s s y = y) ∧ (∀ s t u y, Ψ t u (Ψ s t y) = Ψ s u y) ∧
              (∀ s t y, y ∉ C → Ψ s t y = y) ∧ (∀ x ∈ D, Ψ 0 1 x = Φ x) ∧
              (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D, Manifold.riemannianEDist I x (Ψ 0 t x) ≤
                ENNReal.ofReal (Manifold.riemannianEDist I x (Φ x)).toReal) ∧
              (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → ∀ x ∈ D,
                Manifold.riemannianEDist I (Ψ 0 s x) (Ψ 0 t x) ≤
                  ENNReal.ofReal ((Manifold.riemannianEDist I x (Φ x)).toReal * (t - s)))) := by
  obtain ⟨O, hO, hD2O, ρ, hρ, χ, -, -, -, -, hfield⟩ :=
    exists_transfer_field g hEnorm hD1 hD2 hD12
  have hD2cov : D ⊆ A.cover := hDD1.trans ((hD12.trans interior_subset).trans hD2A)
  obtain ⟨ε, hε, hiso⟩ := transfer_isotopy_of_field g hEnorm A hD hD2cov
  refine ⟨ε, hε, O, hO, hD2O, ρ, hρ, fun Φ hΦ hd => ?_⟩
  obtain ⟨X, hXs, hXexp, hX0, hXlen⟩ := hfield Φ hΦ hd
  refine ⟨X, hXs, hX0, hXexp, fun hsm => ?_⟩
  obtain ⟨Ψ, C, hC, hsm', hself, hcoc, hsupp, hΨ, hd1, hd2⟩ := hiso X hXs hsm
  have hDO : ∀ x ∈ D, x ∈ O := fun x hx =>
    hD2O (interior_subset (hD12 (hDD1 hx)))
  have hlen : ∀ x ∈ D, tanLen g (secBundle X x) ≤
      (Manifold.riemannianEDist I x (Φ x)).toReal := fun x hx => hXlen x (hDO x hx)
  refine ⟨Ψ, C, hC, hsm', hself, hcoc, hsupp, ?_, ?_, ?_⟩
  · intro x hx
    rw [hΨ 1 ⟨zero_le_one, le_rfl⟩ x hx, one_smul]
    exact hXexp x (hDD1 hx)
  · intro t ht x hx
    exact (hd1 t ht x hx).trans (ENNReal.ofReal_le_ofReal (hlen x hx))
  · intro s t hs hst ht x hx
    refine (hd2 s t hs hst ht x hx).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (hlen x hx) (by linarith)

end Complete
end DifferentialGeometry.Geometry.Riemannian.Exponential

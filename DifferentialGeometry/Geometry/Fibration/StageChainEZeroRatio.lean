module

public import DifferentialGeometry.Geometry.Fibration.StageChainEZeroFacesRegular
public import DifferentialGeometry.Topology.Manifold.RatioCompatibleDefiner

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

private theorem zspRatio_value_ZSP35 (A B C D : ℝ) (hC : C ≠ 0) (hD : D ≠ 0) :
    A + 1 * (C⁻¹ * (B - 2 / 5 * D) + 2 / 5 - A) - 2 / 5 = C⁻¹ * D * (B / D - 2 / 5) := by
  field_simp [hC, hD]
  ring

section Kernel

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

def zspDefiner (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (k : Z.finite_centres.toFinset)
    (f : X → BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) : X → ℝ :=
  fun z => zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) +
    zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
      (zeroBlockRadialFunctional L Z k (f z) + 2 / 5 -
        (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z)

theorem zspDefiner_sub_eq
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (k : Z.finite_centres.toFinset)
    (f : X → BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) {z : X}
    (h1 : 39 / 100 < (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z)
    (h2 : (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z < 41 / 100)
    (hv : (f z (.inr (.inr (.inr (.inl k))))).snd ≠ 0) :
    zspDefiner L Z k f z - 2 / 5 =
      ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ *
          (f z (.inr (.inr (.inr (.inl k))))).snd *
        (((f z (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
          (f z (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) := by
  have hR := (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  rw [zspDefiner, zspPsi_eq_self (by linarith only [h1]) (by linarith only [h2]),
    zspChi_eq_one (by linarith only [h1]) (by linarith only [h2]), zeroBlockRadialFunctional_apply]
  exact zspRatio_value_ZSP35 _ _ _ _ (ne_of_gt hR) hv

end Kernel

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

omit [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] in
private theorem zspRatio_shift_regular_ZSP35 (H : X → ℝ) (a : ℝ)
    (hH : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ H)
    (hreg : ∀ x, H x = a → Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) H x)) :
    ∀ x, H x - a = 0 →
      mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun z => H z - a) x ≠ 0 := by
  intro x hx h0
  have hd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) H x :=
    (hH x).mdifferentiableAt (by simp)
  have hm := (hd.hasMFDerivAt.sub
    (hasMFDerivAt_const (I := 𝓘(ℝ, E3)) (I' := 𝓘(ℝ, ℝ)) a x)).mfderiv
  have heq : (fun z => H z - a) = H - fun _ => a := rfl
  rw [heq, hm] at h0
  obtain ⟨v, hv⟩ := hreg x (sub_eq_zero.mp hx) 1
  have h1 := DFunLike.congr_fun h0 v
  have h2 : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) H x v = 0 :=
    (sub_zero _).symm.trans h1
  exact (zero_ne_one : (0 : ℝ) ≠ 1) (show (0 : ℝ) = 1 from h2.symm.trans hv)

private theorem zspRatio_marker_lower_ZSP35 {R v d : ℝ} (hR : 0 < R)
    (hd : d < 1 / 1000) (hv : (1 - d) * R < v) : 99 / 100 * R < v := by
  exact (mul_lt_mul_of_pos_right (by linarith only [hd]) hR).trans hv

private theorem zspRatio_of_definer_ZSP35 (H η v r : X → ℝ) (R : ℝ) (D B : Set X)
    (hH : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ H)
    (hreg : ∀ x, H x = 2 / 5 → Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) H x))
    (hsub : {z | H z ≤ 2 / 5} = D) (hlev : {z | H z = 2 / 5} = B)
    (hη : Continuous η) (hv : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ v) (hR : 0 < R)
    (hface : ∀ z ∈ B, |η z - 2 / 5| < 1 / 500)
    (hband : ∀ z, 39 / 100 < η z → η z < 41 / 100 → 99 / 100 * R < v z)
    (hfactor : ∀ z, 39 / 100 < η z → η z < 41 / 100 → v z ≠ 0 →
      H z - 2 / 5 = R⁻¹ * v z * r z) :
    ∃ (F : X → ℝ) (N : Set X), IsOpen N ∧ B ⊆ N ∧
      (∀ z ∈ closure N, 39 / 100 < η z ∧ η z < 41 / 100 ∧ 99 / 100 * R < v z) ∧
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ F ∧ (∀ z ∈ N, F z = r z) ∧
      {z | F z ≤ 0} = D ∧ {z | F z = 0} = B ∧
      ∀ x, F x = 0 → mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) F x ≠ 0 := by
  have hG : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun z => H z - 2 / 5) :=
    hH.sub contMDiff_const
  have hGeq : ∀ z, H z - 2 / 5 = 0 ↔ z ∈ B := fun z => by
    rw [sub_eq_zero, ← hlev]
    rfl
  have hGle : ∀ z, H z - 2 / 5 ≤ 0 ↔ z ∈ D := fun z => by
    rw [sub_nonpos, ← hsub]
    rfl
  have hvpos : ∀ z, 39 / 100 < η z → η z < 41 / 100 → 0 < v z := by
    intro z h1 h2
    exact (mul_pos (by norm_num : (0 : ℝ) < 99 / 100) hR).trans (hband z h1 h2)
  let O : Set X := {z | 39 / 100 < η z ∧ η z < 41 / 100}
  have hO : IsOpen O := (isOpen_lt continuous_const hη).inter (isOpen_lt hη continuous_const)
  have hzero : {z | H z - 2 / 5 = 0} ⊆ O := by
    intro z hz
    obtain ⟨h1, h2⟩ := abs_lt.mp (hface z ((hGeq z).mp hz))
    exact ⟨by linarith only [h1], by linarith only [h2]⟩
  obtain ⟨F, N, hNo, hZN, hNO, hFs, hFr, hFle, hF0, hFreg⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_ratioCompatible_global_definer
      hG (zspRatio_shift_regular_ZSP35 H (2 / 5) hH hreg) hO hzero (r := r)
      (a := fun z => R⁻¹ * v z)
      (contMDiff_const.mul hv).contMDiffOn
      (fun z hz => mul_pos (inv_pos.mpr hR) (hvpos z hz.1 hz.2))
      (fun z hz => hfactor z hz.1 hz.2 (ne_of_gt (hvpos z hz.1 hz.2)))
  refine ⟨F, N, hNo, fun z hz => hZN ((hGeq z).mpr hz), fun z hz => ?_, hFs, hFr, ?_, ?_, hFreg⟩
  · obtain ⟨h1, h2⟩ := hNO hz
    exact ⟨h1, h2, hband z h1 h2⟩
  · rw [hFle]
    ext z
    exact hGle z
  · rw [hF0]
    ext z
    exact hGeq z

theorem StageChainWithPlanes.global_ratio
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} (Ĉ : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hεr : εr < 1 / 2)
    (k : P.zero.finite_centres.toFinset) :
    ∃ (F : X → ℝ) (N : Set X), IsOpen N ∧
      zspFace P.toLocalChartFamily P.zero k Ĉ.E ⊆ N ∧
      (∀ z ∈ closure N,
        39 / 100 < (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z ∧
        (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z < 41 / 100 ∧
        99 / 100 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius <
          (Ĉ.E z (.inr (.inr (.inr (.inl k))))).snd) ∧
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ F ∧
      (∀ z ∈ N, F z = ((Ĉ.E z (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
        (Ĉ.E z (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) ∧
      {z | F z ≤ 0} = zspDomain P.toLocalChartFamily P.zero k Ĉ.E ∧
      {z | F z = 0} = zspFace P.toLocalChartFamily P.zero k Ĉ.E ∧
      ∀ x, F x = 0 → mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) F x ≠ 0 := by
  obtain ⟨hH, hreg, hsub, hlev, -, -⟩ := Ĉ.defining_global hεr k
  obtain ⟨-, -, -, -, -, hface, -⟩ := Ĉ.zeroDomain_isCompact_and_defined hεr k
  obtain ⟨hf, -, hδ₀, hZE, -, -⟩ := Ĉ.inputs
  have hηc := (zsp_radial_facts P.zero k).1
  have hR := (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  let w := fun y => Ĉ.E y (.inr (.inr (.inr (.inl k))))
  let v : X → ℝ := fun y => (w y).snd
  have hv : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ v :=
    (blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inr (.inl k))))).contDiff.comp_contMDiff hf
  refine zspRatio_of_definer_ZSP35
    (zspDefiner P.toLocalChartFamily P.zero k Ĉ.E)
    (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial
    v
    (fun z => ((w z).fst : ℝ²) 0 / (w z).snd - 2 / 5)
    (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius
    (zspDomain P.toLocalChartFamily P.zero k Ĉ.E)
    (zspFace P.toLocalChartFamily P.zero k Ĉ.E)
    hH hreg hsub hlev hηc hv hR hface ?_ ?_
  · intro z h1 h2
    exact zspRatio_marker_lower_ZSP35 hR hδ₀
      (zsp_band_marker P.toLocalChartFamily P.zero k Ĉ.E (hZE k)
        ⟨by linarith only [h1], by linarith only [h2]⟩)
  · intro z h1 h2 hvz
    exact zspDefiner_sub_eq P.toLocalChartFamily P.zero k Ĉ.E h1 h2 hvz

section Final

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

theorem global_ratio
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (Ĉ : StageChainWithPlanes P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw)
    (hεr : εr < 1 / 2) (k : P.zero.finite_centres.toFinset) :
    ∃ (F : X → ℝ) (N : Set X), IsOpen N ∧
      frontier (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) ⊆ N ∧
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ F ∧
      (∀ z ∈ N, F z = ((Ĉ.E z (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
        (Ĉ.E z (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) ∧
      {z | F z ≤ 0} = zspDomain P.toLocalChartFamily P.zero k Ĉ.E ∧
      {z | F z = 0} = frontier (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) ∧
      ∀ x, F x = 0 → mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) F x ≠ 0 := by
  obtain ⟨F, N, hNo, hZN, -, hFs, hFr, hFle, hF0, hFreg⟩ := Ĉ.global_ratio hεr k
  have hfr := (Ĉ.zeroDomain_isCompact_and_defined hεr k).2.2.1
  exact ⟨F, N, hNo, hfr ▸ hZN, hFs, hFr, hFle, hfr ▸ hF0, hFreg⟩

end Final

end DifferentialGeometry.Geometry.Collapse

module

public import DifferentialGeometry.Topology.Morse.RegularLevel.FieldBand
public import DifferentialGeometry.Topology.Collar.VerticalChartLevel
public import DifferentialGeometry.Topology.Morse.RegularLevel.Sublevel
public import DifferentialGeometry.Topology.Morse.SublevelInclusion
public import DifferentialGeometry.Topology.Morse.RegularSublevelBoundary
public import DifferentialGeometry.Topology.Manifold.Homeomorph.Transport
public import DifferentialGeometry.Topology.Manifold.InteriorAtlas
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen
public import DifferentialGeometry.Geometry.VectorField.ExtensionAlongSubmanifold
public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative
public import DifferentialGeometry.Topology.Manifold.BandGlobalization
public import Mathlib.Geometry.Manifold.Instances.Icc

public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry.Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Morse

section VerticalChart

variable {m : ℕ} {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H}
  [I.Boundaryless] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {S : Type} [TopologicalSpace S] [ChartedSpace G S] [IsManifold J ∞ S]

theorem exists_band_diffeomorph_of_vertical_chart [Nonempty S] [CompactSpace S] [T2Space S]
    (hdim : Module.finrank ℝ F = m) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a b : ℝ}
    (hab : a < b) (hK : IsCompact (f ⁻¹' Icc a b)) (Y : (x : M) → TangentSpace I x)
    (hY : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) ∞
      (fun x => (⟨x, Y x⟩ : TangentBundle I M)))
    (hpos : ∀ x ∈ f ⁻¹' Icc a b, 0 < mvfderiv (I := I) f x (Y x))
    {k : ℕ} (hk : 1 ≤ k) {a₀ b₀ : ℝ} {j : S × ℝ → M}
    (hj : ContMDiffOn (J.prod 𝓘(ℝ, ℝ)) I k j (univ ×ˢ Ioo a₀ b₀))
    (hjinj : InjOn j (univ ×ˢ Ioo a₀ b₀))
    (hjd : ∀ p ∈ (univ : Set S) ×ˢ Ioo a₀ b₀, Injective (mfderiv (J.prod 𝓘(ℝ, ℝ)) I j p))
    (hvert : ∀ x : S, ∀ s ∈ Ioo a₀ b₀, 0 < deriv (fun s : ℝ => f (j (x, s))) s)
    (hcross : ∀ x : S, ∃ s ∈ Ioo a₀ b₀, f (j (x, s)) = a)
    (hlevel : ∀ z, f z = a → z ∈ j '' (univ ×ˢ Ioo a₀ b₀)) :
    haveI : Fact (a < b) := ⟨hab⟩
    ∃ cs : ChartedSpace (MorseHalfSpace m) ↥(f ⁻¹' Icc a b),
      letI := cs
      IsManifold (morseModelWithCornersHalfSpace m) ∞ ↥(f ⁻¹' Icc a b) ∧
      ContMDiff (morseModelWithCornersHalfSpace m) I ∞ (fun y : ↥(f ⁻¹' Icc a b) => (y : M)) ∧
      (∀ y : ↥(f ⁻¹' Icc a b), (morseModelWithCornersHalfSpace m).IsBoundaryPoint y ↔
        f (y : M) = a ∨ f (y : M) = b) ∧
      ∃ D : Diffeomorph (J.prod (𝓡∂ 1)) (morseModelWithCornersHalfSpace m)
          (S × Icc a b) ↥(f ⁻¹' Icc a b) ∞,
        ∀ p, f (D p : M) = (p.2 : ℝ) := by
  have : Fact (a < b) := ⟨hab⟩
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  obtain ⟨Φ, hΦ0, hΦc, -, hΦadd, hval, -⟩ :=
    exists_field_band_product_of_contMDiffOn hf.continuous isOpen_univ hf.contMDiffOn hab ha
      hK (subset_univ _) Y hY.contMDiffOn hpos
  have hΦ0' : ∀ x, Φ 0 x = x := fun x => by rw [hΦ0]; rfl
  have hrega : ∀ x, f x = a → ¬ IsCriticalPointAt I f x :=
    Collar.not_isCriticalPointAt_of_vertical_chart hf hk hj hvert hlevel
  have hregband : ∀ x, f x ∈ Icc a b → ¬ IsCriticalPointAt I f x := by
    intro x hx hcrit
    have h := hpos x hx
    change mfderiv I 𝓘(ℝ, ℝ) f x = 0 at hcrit
    have hz : mvfderiv (I := I) f x (Y x) = 0 := by
      change NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ, ℝ) f x (Y x)) = 0
      rw [hcrit]
      rfl
    linarith
  set g : M → ℝ := fun x => (f x - a) * (f x - b) with hgdef
  have hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g := (hf.sub contMDiff_const).mul (hf.sub contMDiff_const)
  have hgband : ∀ x, g x ≤ 0 ↔ f x ∈ Icc a b := fun x => by
    have h := congrArg (fun s : Set M => x ∈ s) (DifferentialGeometry.Morse.sublevel_bandDefiningFunction f hab.le)
    exact iff_of_eq h
  have hregg : ∀ x, g x = 0 → ¬ IsCriticalPointAt I g x := fun x hx =>
    DifferentialGeometry.Morse.bandDefiningFunction_regular hab ((hf x).mdifferentiableAt (by simp)) hx
      (hregband x ((hgband x).mp hx.le))
  obtain ⟨σ⟩ := Collar.nonempty_diffeomorph_levelSet_of_vertical_chart hdim hf hrega hk hj hjinj hjd
    hvert hcross hlevel
  rw [← DifferentialGeometry.Morse.sublevel_bandDefiningFunction f hab.le]
  let _ : ChartedSpace (MorseModel m) (LevelSetSpace f a) :=
    manifoldLevelSetChartedSpace I f a hf hrega
  have _ := manifoldLevelSetIsManifold I f a hf hrega
  let cs : ChartedSpace (MorseHalfSpace m) (SublevelSpace g 0) :=
    manifoldSublevelChartedSpace I g 0 hg hregg
  have hmK : IsManifold (morseModelWithCornersHalfSpace m) ∞ (SublevelSpace g 0) :=
    manifoldSublevelIsManifold I g 0 hg hregg
  have hincL : ContMDiff 𝓘(ℝ, MorseModel m) I ∞ (fun x : LevelSetSpace f a => (x : M)) :=
    contMDiff_levelSetInclusion I f a hf hrega
  have hincK : ContMDiff (morseModelWithCornersHalfSpace m) I ∞
      (fun y : SublevelSpace g 0 => (y : M)) :=
    contMDiff_manifoldSublevelInclusion (I := I) g 0 hg hregg
  have hlev : ∀ x : LevelSetSpace f a, f x = a := fun x => x.2
  have hfwd : ∀ p : LevelSetSpace f a × Icc a b, g (Φ ((p.2 : ℝ) - a) p.1) ≤ 0 := by
    intro p
    have h := hval p.1 (by rw [hlev p.1]; exact ha) p.2 p.2.2
    rw [hlev p.1] at h
    rw [hgband, h]
    exact p.2.2
  have hbwd : ∀ y : SublevelSpace g 0, f (Φ (a - f y) y) = a := fun y =>
    hval y ((hgband y).mp y.2) a ha
  let eqv : (LevelSetSpace f a × Icc a b) ≃ SublevelSpace g 0 :=
    { toFun := fun p => ⟨Φ ((p.2 : ℝ) - a) p.1, hfwd p⟩
      invFun := fun y => (⟨Φ (a - f y) y, hbwd y⟩, ⟨f y, (hgband y).mp y.2⟩)
      left_inv := by
        intro p
        have h := hval p.1 (by rw [hlev p.1]; exact ha) p.2 p.2.2
        rw [hlev p.1] at h
        apply Prod.ext
        · apply Subtype.ext
          change Φ (a - f (Φ ((p.2 : ℝ) - a) p.1)) (Φ ((p.2 : ℝ) - a) p.1) = p.1
          rw [h, ← hΦadd, sub_add_sub_cancel, sub_self, hΦ0']
        · apply Subtype.ext
          exact h
      right_inv := by
        intro y
        apply Subtype.ext
        change Φ (f y - a) (Φ (a - f y) y) = y
        rw [← hΦadd, sub_add_sub_cancel, sub_self, hΦ0'] }
  have hamb : ContMDiff ((𝓘(ℝ, MorseModel m)).prod (𝓡∂ 1)) I ∞
      (fun p : LevelSetSpace f a × Icc a b => Φ ((p.2 : ℝ) - a) p.1) :=
    hΦc.comp (((contMDiff_subtypeVal_Icc.comp contMDiff_snd).sub contMDiff_const).prodMk
      (hincL.comp contMDiff_fst))
  have hto : ContMDiff ((𝓘(ℝ, MorseModel m)).prod (𝓡∂ 1)) (morseModelWithCornersHalfSpace m) ∞
      eqv :=
    contMDiff_sublevelCorestrict (I := I) g 0 hg hregg _ hamb hfwd
  have hheight : ContMDiff (morseModelWithCornersHalfSpace m) 𝓘(ℝ, ℝ) ∞
      (fun y : SublevelSpace g 0 => f y) := hf.comp hincK
  have hamb' : ContMDiff (morseModelWithCornersHalfSpace m) I ∞
      (fun y : SublevelSpace g 0 => Φ (a - f y) y) :=
    hΦc.comp ((contMDiff_const.sub hheight).prodMk hincK)
  have hfirst : ContMDiff (morseModelWithCornersHalfSpace m) 𝓘(ℝ, MorseModel m) ∞
      (fun y : SublevelSpace g 0 => (⟨Φ (a - f y) y, hbwd y⟩ : LevelSetSpace f a)) :=
    contMDiff_levelSet_factor I f a hf hrega _ hamb' hbwd
  have hsecond : ContMDiff (morseModelWithCornersHalfSpace m) (𝓡∂ 1) ∞
      (fun y : SublevelSpace g 0 => (⟨f y, (hgband y).mp y.2⟩ : Icc a b)) := by
    rw [contMDiff_iff_comp_subtypeVal_Icc]
    exact ⟨hheight.continuous.subtype_mk _, hheight⟩
  have hinv : ContMDiff (morseModelWithCornersHalfSpace m)
      ((𝓘(ℝ, MorseModel m)).prod (𝓡∂ 1)) ∞ eqv.symm := hfirst.prodMk hsecond
  let d : Diffeomorph ((𝓘(ℝ, MorseModel m)).prod (𝓡∂ 1)) (morseModelWithCornersHalfSpace m)
      (LevelSetSpace f a × Icc a b) (SublevelSpace g 0) ∞ :=
    { toEquiv := eqv, contMDiff_toFun := hto, contMDiff_invFun := hinv }
  let D := (σ.symm.prodCongr (Diffeomorph.refl (𝓡∂ 1) (Icc a b) ∞)).trans d
  refine ⟨cs, hmK, hincK, fun y => ?_, D, fun p => ?_⟩
  · rw [manifoldSublevel_isBoundaryPoint_iff I g 0 hg hregg y]
    exact mul_eq_zero.trans (or_congr sub_eq_zero sub_eq_zero)
  · change f (Φ ((p.2 : ℝ) - a) (σ.symm p.1)) = p.2
    have h := hval (σ.symm p.1) (by rw [hlev (σ.symm p.1)]; exact ha) p.2 p.2.2
    rw [hlev (σ.symm p.1)] at h
    exact h

end VerticalChart

section Band

variable {m : ℕ} {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H}
  [I.Boundaryless] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {S : Type} [TopologicalSpace S] [ChartedSpace G S] [IsManifold J ∞ S]

theorem exists_band_diffeomorph_of_vertical_chart_of_band [Nonempty S] [CompactSpace S]
    [T2Space S] (hdim : Module.finrank ℝ F = m) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {a b : ℝ} (hab : a < b) (hK : IsCompact (f ⁻¹' Icc a b)) {k : ℕ} (hk : 1 ≤ k)
    {a₀ b₀ : ℝ} {j : S × ℝ → M}
    (hj : ContMDiffOn (J.prod 𝓘(ℝ, ℝ)) I k j (univ ×ˢ Ioo a₀ b₀))
    (hjinj : InjOn j (univ ×ˢ Ioo a₀ b₀))
    (hjd : ∀ p ∈ (univ : Set S) ×ˢ Ioo a₀ b₀, Injective (mfderiv (J.prod 𝓘(ℝ, ℝ)) I j p))
    (hvert : ∀ x : S, ∀ s ∈ Ioo a₀ b₀, 0 < deriv (fun s : ℝ => f (j (x, s))) s)
    (hcross : ∀ x : S, ∃ s ∈ Ioo a₀ b₀, f (j (x, s)) = a)
    (hband : ∀ z, f z ∈ Icc a b → z ∈ j '' (univ ×ˢ Ioo a₀ b₀)) :
    haveI : Fact (a < b) := ⟨hab⟩
    ∃ cs : ChartedSpace (MorseHalfSpace m) ↥(f ⁻¹' Icc a b),
      letI := cs
      IsManifold (morseModelWithCornersHalfSpace m) ∞ ↥(f ⁻¹' Icc a b) ∧
      ContMDiff (morseModelWithCornersHalfSpace m) I ∞ (fun y : ↥(f ⁻¹' Icc a b) => (y : M)) ∧
      (∀ y : ↥(f ⁻¹' Icc a b), (morseModelWithCornersHalfSpace m).IsBoundaryPoint y ↔
        f (y : M) = a ∨ f (y : M) = b) ∧
      ∃ D : Diffeomorph (J.prod (𝓡∂ 1)) (morseModelWithCornersHalfSpace m)
          (S × Icc a b) ↥(f ⁻¹' Icc a b) ∞,
        ∀ p, f (D p : M) = (p.2 : ℝ) := by
  have hk0 : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hk)
  have hD : IsOpen ((univ : Set S) ×ˢ Ioo a₀ b₀) := isOpen_univ.prod isOpen_Ioo
  have hreg : ∀ x ∈ f ⁻¹' Icc a b, mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0 := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := hband x hx
    exact DifferentialGeometry.Topology.mfderiv_ne_zero_of_deriv_vertical_pos ((hf (j p)).mdifferentiableAt (by simp))
      ((hj.contMDiffAt (hD.mem_nhds hp)).mdifferentiableAt hk0) (hvert p.1 p.2 hp.2)
  obtain ⟨Y, hY, hpos⟩ :=
    DifferentialGeometry.Geometry.exists_contMDiff_field_deriv_pos hf (isClosed_Icc.preimage hf.continuous) hreg
  exact exists_band_diffeomorph_of_vertical_chart hdim hf hab hK Y hY hpos hk hj
    hjinj hjd hvert hcross
    (fun z hz => hband z (by rw [hz]; exact ⟨le_rfl, hab.le⟩))

end Band

section Interior

variable {m : ℕ} {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {S : Type} [TopologicalSpace S] [ChartedSpace G S] [IsManifold J ∞ S]

theorem exists_band_diffeomorph_of_interior_vertical_chart [T2Space M] [SigmaCompactSpace M]
    [Nonempty S] [CompactSpace S] [T2Space S] (e : E ≃L[ℝ] MorseModel (m + 1))
    (hdim : Module.finrank ℝ F = m) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a b : ℝ}
    (hab : a < b) (hK : IsCompact (f ⁻¹' Icc a b)) {k : ℕ} (hk : 1 ≤ k) {a₀ b₀ : ℝ}
    {j : S × ℝ → M} (hj : ContMDiffOn (J.prod 𝓘(ℝ, ℝ)) I k j (univ ×ˢ Ioo a₀ b₀))
    (hjinj : InjOn j (univ ×ˢ Ioo a₀ b₀))
    (hjd : ∀ p ∈ (univ : Set S) ×ˢ Ioo a₀ b₀, Injective (mfderiv (J.prod 𝓘(ℝ, ℝ)) I j p))
    (hjint : ∀ p ∈ (univ : Set S) ×ˢ Ioo a₀ b₀, I.IsInteriorPoint (j p))
    (hvert : ∀ x : S, ∀ s ∈ Ioo a₀ b₀, 0 < deriv (fun s : ℝ => f (j (x, s))) s)
    (hcross : ∀ x : S, ∃ s ∈ Ioo a₀ b₀, f (j (x, s)) = a)
    (hband : ∀ z, f z ∈ Icc a b → z ∈ j '' (univ ×ˢ Ioo a₀ b₀)) :
    haveI : Fact (a < b) := ⟨hab⟩
    ∃ cs : ChartedSpace (MorseHalfSpace m) ↥(f ⁻¹' Icc a b),
      letI := cs
      IsManifold (morseModelWithCornersHalfSpace m) ∞ ↥(f ⁻¹' Icc a b) ∧
      ContMDiff (morseModelWithCornersHalfSpace m) I ∞ (fun y : ↥(f ⁻¹' Icc a b) => (y : M)) ∧
      (∀ y : ↥(f ⁻¹' Icc a b), (morseModelWithCornersHalfSpace m).IsBoundaryPoint y ↔
        f (y : M) = a ∨ f (y : M) = b) ∧
      ∃ D : Diffeomorph (J.prod (𝓡∂ 1)) (morseModelWithCornersHalfSpace m)
          (S × Icc a b) ↥(f ⁻¹' Icc a b) ∞,
        ∀ p, f (D p : M) = (p.2 : ℝ) := by
  classical
  have : Fact (a < b) := ⟨hab⟩
  have hk0 : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hk)
  set D : Set (S × ℝ) := univ ×ˢ Ioo a₀ b₀ with hDdef
  have hDo : IsOpen D := isOpen_univ.prod isOpen_Ioo
  let U := Manifold.intrinsicInterior I ∞ (by simp) (M := M)
  let _ := interiorChartedSpace I ∞ (M := U)
  let _ : IsManifold 𝓘(ℝ, E) ∞ U := interiorIsManifold I ∞
  let IJ := (𝓘(ℝ, E)).transContinuousLinearEquiv e
  have _ : IJ.Boundaryless := by
    refine ⟨?_⟩
    rw [ModelWithCorners.transContinuousLinearEquiv_range, ModelWithCorners.range_eq_univ,
      image_univ]
    exact e.surjective.range_eq
  have : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I U.isOpen)
  have hval₀ : ContMDiff 𝓘(ℝ, E) I ∞ (Subtype.val : U → M) :=
    contMDiff_intrinsicInterior_val I ∞ (show (∞ : ℕ∞ω) ≠ 0 from by simp)
  have hval : ContMDiff IJ I ∞ (Subtype.val : U → M) := by
    simpa only [IJ, ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left] using hval₀
  obtain ⟨x₀⟩ := (inferInstance : Nonempty S)
  obtain ⟨s₀, hs₀, -⟩ := hcross x₀
  let u₀ : U := ⟨j (x₀, s₀), hjint (x₀, s₀) ⟨mem_univ _, hs₀⟩⟩
  let j' : S × ℝ → U := fun p => if h : p ∈ D then ⟨j p, hjint p h⟩ else u₀
  have hj'eq : ∀ p ∈ D, (j' p : M) = j p := fun p hp => by simp only [j', dite_eq_left hp]
  have hj'I : ContMDiffOn (J.prod 𝓘(ℝ, ℝ)) I k j' D := by
    intro p hp
    have h : ContMDiffWithinAt (J.prod 𝓘(ℝ, ℝ)) I k (Subtype.val ∘ j') D p :=
      (hj p hp).congr (fun q hq => hj'eq q hq) (hj'eq p hp)
    exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (U := U) j' D p).mp h
  have hj' : ContMDiffOn (J.prod 𝓘(ℝ, ℝ)) IJ k j' D := by
    rw [ContinuousLinearEquiv.contMDiffOn_transContinuousLinearEquiv_right]
    exact ((contMDiff_id_interiorAtlas I ∞ (M := U)).of_le
      (by exact_mod_cast le_top)).comp_contMDiffOn hj'I
  have hjinj' : InjOn j' D := fun p hp q hq h => hjinj hp hq (by
    rw [← hj'eq p hp, ← hj'eq q hq, h])
  have hjd' : ∀ p ∈ D, Injective (mfderiv (J.prod 𝓘(ℝ, ℝ)) IJ j' p) := by
    intro p hp v w hvw
    apply hjd p hp
    have hev : j =ᶠ[𝓝 p] Subtype.val ∘ j' :=
      Filter.eventuallyEq_of_mem (hDo.mem_nhds hp) fun q hq => (hj'eq q hq).symm
    have hcomp : mfderiv (J.prod 𝓘(ℝ, ℝ)) I j p =
        (mfderiv IJ I (Subtype.val : U → M) (j' p)).comp
          (mfderiv (J.prod 𝓘(ℝ, ℝ)) IJ j' p) :=
      ((((hval (j' p)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
        ((hj'.contMDiffAt (hDo.mem_nhds hp)).mdifferentiableAt hk0).hasMFDerivAt)
        |>.congr_of_eventuallyEq_abuse hev).mfderiv
    rw [hcomp]
    exact congrArg (mfderiv IJ I (Subtype.val : U → M) (j' p)) hvw
  let f' : U → ℝ := fun y => f y
  have hf' : ContMDiff IJ 𝓘(ℝ, ℝ) ∞ f' := hf.comp hval
  have hvert' : ∀ x : S, ∀ s ∈ Ioo a₀ b₀, 0 < deriv (fun s : ℝ => f' (j' (x, s))) s := by
    intro x s hs
    have hev : (fun s : ℝ => f' (j' (x, s))) =ᶠ[𝓝 s] fun s : ℝ => f (j (x, s)) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht => by
        change f (j' (x, t) : M) = f (j (x, t))
        rw [hj'eq (x, t) ⟨mem_univ _, ht⟩]
    rw [hev.deriv_eq]
    exact hvert x s hs
  have hcross' : ∀ x : S, ∃ s ∈ Ioo a₀ b₀, f' (j' (x, s)) = a := by
    intro x
    obtain ⟨s, hs, hfs⟩ := hcross x
    refine ⟨s, hs, ?_⟩
    change f (j' (x, s) : M) = a
    rw [hj'eq (x, s) ⟨mem_univ _, hs⟩, hfs]
  have hint : ∀ z : M, f z ∈ Icc a b → z ∈ (U : Set M) := fun z hz => by
    obtain ⟨p, hp, rfl⟩ := hband z hz
    exact hjint p hp
  have hband' : ∀ z : U, f' z ∈ Icc a b → z ∈ j' '' D := by
    intro z hz
    obtain ⟨p, hp, hpz⟩ := hband z hz
    exact ⟨p, hp, Subtype.ext ((hj'eq p hp).trans hpz)⟩
  have hK' : IsCompact (f' ⁻¹' Icc a b) := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    convert hK using 1
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hz
      exact ⟨⟨z, hint z hz⟩, hz, rfl⟩
  obtain ⟨cs', hm', hinc', hbd', D', hD'⟩ :=
    exists_band_diffeomorph_of_vertical_chart_of_band (I := IJ) (M := U) hdim hf' hab hK' hk
      hj' hjinj' hjd' hvert' hcross' hband'
  let hlev : ↥(f ⁻¹' Icc a b) ≃ₜ ↥(f' ⁻¹' Icc a b) :=
    { toFun := fun y => ⟨⟨y.1, hint y.1 y.2⟩, y.2⟩
      invFun := fun z => ⟨z.1.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let cs := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace
    (H := MorseHalfSpace m) hlev
  have hm := DifferentialGeometry.Manifold.Homeomorph.instIsManifoldPullback
    (I := morseModelWithCornersHalfSpace m) (n := ∞) hlev
  let d₁ := DifferentialGeometry.Manifold.Homeomorph.pullbackDiffeomorph
    (I := morseModelWithCornersHalfSpace m) (n := ∞) hlev
  refine ⟨cs, hm, hval.comp (hinc'.comp d₁.contMDiff), fun y => ?_, D'.trans d₁.symm,
    fun p => hD' p⟩
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
    ((d₁.isLocalDiffeomorph y).isInteriorPoint_iff (by simp)),
    ← ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
  exact hbd' (d₁ y)

end Interior

section FlowBand

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem flowBand_aux {m : ℕ} (hdim : Module.finrank ℝ E = m + 1) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a b c : ℝ} (hab : a < b) (hc : c ∈ Icc a b)
    (hreg : ∀ x, f x ∈ Icc a b → ¬ IsCriticalPointAt I f x) {Φ : ℝ → M → M}
    (hΦc : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Φ q.1 q.2))
    (hΦadd : ∀ s t x, Φ (s + t) x = Φ t (Φ s x)) (hΦ0 : ∀ x, Φ 0 x = x)
    (hval : ∀ x, f x ∈ Icc a b → ∀ s ∈ Icc a b, f (Φ (s - f x) x) = s)
    {L K : Set M} (hL : {x | f x = c} = L)
    (hK : sublevel (fun x => (f x - a) * (f x - b)) 0 = K) :
    haveI : Fact (a < b) := ⟨hab⟩
    ∃ (cs₁ : ChartedSpace (MorseModel m) L) (cs₂ : ChartedSpace (MorseHalfSpace m) K),
      letI := cs₁
      letI := cs₂
      IsManifold 𝓘(ℝ, MorseModel m) ∞ L ∧ IsManifold (morseModelWithCornersHalfSpace m) ∞ K ∧
      ContMDiff 𝓘(ℝ, MorseModel m) I ∞ (fun x : L => (x : M)) ∧
      ContMDiff (morseModelWithCornersHalfSpace m) I ∞ (fun y : K => (y : M)) ∧
      (∀ y : K, (morseModelWithCornersHalfSpace m).IsBoundaryPoint y ↔
        f (y : M) = a ∨ f (y : M) = b) ∧
      ∃ d : Diffeomorph ((𝓘(ℝ, MorseModel m)).prod (𝓡∂ 1)) (morseModelWithCornersHalfSpace m)
          (L × Icc a b) K ∞,
        (∀ p, (d p : M) = Φ ((p.2 : ℝ) - c) p.1) ∧
        (∀ y, ((d.symm y).1 : M) = Φ (c - f y) y) ∧
        (∀ y, ((d.symm y).2 : ℝ) = f y) := by
  subst hL hK
  have : Fact (a < b) := ⟨hab⟩
  let e : E ≃L[ℝ] MorseModel (m + 1) :=
    ContinuousLinearEquiv.ofFinrankEq (hdim.trans (Module.finrank_fin_fun ℝ).symm)
  let J := I.transContinuousLinearEquiv e
  have hfJ : ContMDiff J 𝓘(ℝ, ℝ) ∞ f := (e.contMDiff_transContinuousLinearEquiv_left).mpr hf
  have hregJ : ∀ x, f x ∈ Icc a b → ¬ IsCriticalPointAt J f x := fun x hx hcr =>
    hreg x hx ((isCriticalPointAt_transContinuousLinearEquiv_iff I e f x).mp hcr)
  have hregc : ∀ x, f x = c → ¬ IsCriticalPointAt J f x := fun x hx =>
    hregJ x (by rw [hx]; exact hc)
  set g : M → ℝ := fun x => (f x - a) * (f x - b) with hgdef
  have hgJ : ContMDiff J 𝓘(ℝ, ℝ) ∞ g := (hfJ.sub contMDiff_const).mul (hfJ.sub contMDiff_const)
  have hgband : ∀ x, g x ≤ 0 ↔ f x ∈ Icc a b := fun x => by
    have h := congrArg (fun s : Set M => x ∈ s) (DifferentialGeometry.Morse.sublevel_bandDefiningFunction f hab.le)
    exact iff_of_eq h
  have hregg : ∀ x, g x = 0 → ¬ IsCriticalPointAt J g x := fun x hx =>
    DifferentialGeometry.Morse.bandDefiningFunction_regular hab
      ((hfJ x).mdifferentiableAt (by simp)) hx
      (hregJ x ((hgband x).mp hx.le))
  let T : M ≃ₘ⟮I, J⟯ M := ContinuousLinearEquiv.toTransContinuousLinearEquiv I M e
  have hΦJ : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ (fun q : ℝ × M => Φ q.1 q.2) :=
    (e.contMDiff_transContinuousLinearEquiv_right.mpr hΦc).comp
      (contMDiff_fst.prodMk (T.symm.contMDiff.comp contMDiff_snd))
  let cs₁ : ChartedSpace (MorseModel m) ↥({x | f x = c} : Set M) :=
    manifoldLevelSetChartedSpace J f c hfJ hregc
  let cs₂ : ChartedSpace (MorseHalfSpace m) (SublevelSpace g 0) :=
    manifoldSublevelChartedSpace J g 0 hgJ hregg
  have hm₁ : IsManifold 𝓘(ℝ, MorseModel m) ∞ ↥({x | f x = c} : Set M) :=
    manifoldLevelSetIsManifold J f c hfJ hregc
  have hm₂ : IsManifold (morseModelWithCornersHalfSpace m) ∞ (SublevelSpace g 0) :=
    manifoldSublevelIsManifold J g 0 hgJ hregg
  have hincA : ContMDiff 𝓘(ℝ, MorseModel m) J ∞
      (fun x : ↥({x | f x = c} : Set M) => (x : M)) :=
    contMDiff_levelSetInclusion J f c hfJ hregc
  have hincB : ContMDiff (morseModelWithCornersHalfSpace m) J ∞
      (fun y : SublevelSpace g 0 => (y : M)) :=
    contMDiff_manifoldSublevelInclusion (I := J) g 0 hgJ hregg
  have hlev : ∀ x : ↥({x | f x = c} : Set M), f x = c := fun x => x.2
  have hfwd : ∀ p : ↥({x | f x = c} : Set M) × Icc a b, g (Φ ((p.2 : ℝ) - c) p.1) ≤ 0 := by
    intro p
    have h := hval p.1 (by rw [hlev p.1]; exact hc) p.2 p.2.2
    rw [hlev p.1] at h
    rw [hgband, h]
    exact p.2.2
  have hbwd : ∀ y : SublevelSpace g 0, f (Φ (c - f y) y) = c := fun y =>
    hval y ((hgband y).mp y.2) c hc
  let eqv : (↥({x | f x = c} : Set M) × Icc a b) ≃ SublevelSpace g 0 :=
    { toFun := fun p => ⟨Φ ((p.2 : ℝ) - c) p.1, hfwd p⟩
      invFun := fun y => (⟨Φ (c - f y) y, hbwd y⟩, ⟨f y, (hgband y).mp y.2⟩)
      left_inv := by
        intro p
        have h := hval p.1 (by rw [hlev p.1]; exact hc) p.2 p.2.2
        rw [hlev p.1] at h
        apply Prod.ext
        · apply Subtype.ext
          change Φ (c - f (Φ ((p.2 : ℝ) - c) p.1)) (Φ ((p.2 : ℝ) - c) p.1) = p.1
          rw [h, ← hΦadd, sub_add_sub_cancel, sub_self, hΦ0]
        · apply Subtype.ext
          exact h
      right_inv := by
        intro y
        apply Subtype.ext
        change Φ (f y - c) (Φ (c - f y) y) = y
        rw [← hΦadd, sub_add_sub_cancel, sub_self, hΦ0] }
  have hamb : ContMDiff ((𝓘(ℝ, MorseModel m)).prod (𝓡∂ 1)) J ∞
      (fun p : ↥({x | f x = c} : Set M) × Icc a b => Φ ((p.2 : ℝ) - c) p.1) :=
    hΦJ.comp (((contMDiff_subtypeVal_Icc.comp contMDiff_snd).sub contMDiff_const).prodMk
      (hincA.comp contMDiff_fst))
  have hto : ContMDiff ((𝓘(ℝ, MorseModel m)).prod (𝓡∂ 1)) (morseModelWithCornersHalfSpace m) ∞
      eqv :=
    contMDiff_sublevelCorestrict (I := J) g 0 hgJ hregg _ hamb hfwd
  have hheight : ContMDiff (morseModelWithCornersHalfSpace m) 𝓘(ℝ, ℝ) ∞
      (fun y : SublevelSpace g 0 => f y) := hfJ.comp hincB
  have hamb' : ContMDiff (morseModelWithCornersHalfSpace m) J ∞
      (fun y : SublevelSpace g 0 => Φ (c - f y) y) :=
    hΦJ.comp ((contMDiff_const.sub hheight).prodMk hincB)
  have hfirst : ContMDiff (morseModelWithCornersHalfSpace m) 𝓘(ℝ, MorseModel m) ∞
      (fun y : SublevelSpace g 0 => (⟨Φ (c - f y) y, hbwd y⟩ : ↥({x | f x = c} : Set M))) :=
    contMDiff_levelSet_factor J f c hfJ hregc _ hamb' hbwd
  have hsecond : ContMDiff (morseModelWithCornersHalfSpace m) (𝓡∂ 1) ∞
      (fun y : SublevelSpace g 0 => (⟨f y, (hgband y).mp y.2⟩ : Icc a b)) := by
    rw [contMDiff_iff_comp_subtypeVal_Icc]
    exact ⟨hheight.continuous.subtype_mk _, hheight⟩
  have hinv : ContMDiff (morseModelWithCornersHalfSpace m) ((𝓘(ℝ, MorseModel m)).prod (𝓡∂ 1)) ∞
      eqv.symm := hfirst.prodMk hsecond
  refine ⟨cs₁, cs₂, hm₁, hm₂, e.contMDiff_transContinuousLinearEquiv_right.mp hincA,
    e.contMDiff_transContinuousLinearEquiv_right.mp hincB, ?_,
    ⟨{ toEquiv := eqv, contMDiff_toFun := hto, contMDiff_invFun := hinv },
      fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩
  intro y
  rw [manifoldSublevel_isBoundaryPoint_iff J g 0 hgJ hregg y]
  exact mul_eq_zero.trans (or_congr sub_eq_zero sub_eq_zero)

theorem exists_flowBand_diffeomorph {m : ℕ} (hdim : Module.finrank ℝ E = m + 1) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a b c : ℝ} (hab : a < b) (hc : c ∈ Icc a b)
    (hreg : ∀ x, f x ∈ Icc a b → ¬ IsCriticalPointAt I f x) {Φ : ℝ → M → M}
    (hΦc : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Φ q.1 q.2))
    (hΦadd : ∀ s t x, Φ (s + t) x = Φ t (Φ s x)) (hΦ0 : ∀ x, Φ 0 x = x)
    (hval : ∀ x, f x ∈ Icc a b → ∀ s ∈ Icc a b, f (Φ (s - f x) x) = s) :
    haveI : Fact (a < b) := ⟨hab⟩
    ∃ (cs₁ : ChartedSpace (MorseModel m) ↥({x | f x = c} : Set M))
      (cs₂ : ChartedSpace (MorseHalfSpace m) ↥(f ⁻¹' Icc a b)),
      letI := cs₁
      letI := cs₂
      IsManifold 𝓘(ℝ, MorseModel m) ∞ ↥({x | f x = c} : Set M) ∧
      IsManifold (morseModelWithCornersHalfSpace m) ∞ ↥(f ⁻¹' Icc a b) ∧
      ContMDiff 𝓘(ℝ, MorseModel m) I ∞ (fun x : ↥({x | f x = c} : Set M) => (x : M)) ∧
      ContMDiff (morseModelWithCornersHalfSpace m) I ∞ (fun y : ↥(f ⁻¹' Icc a b) => (y : M)) ∧
      (∀ y : ↥(f ⁻¹' Icc a b), (morseModelWithCornersHalfSpace m).IsBoundaryPoint y ↔
        f (y : M) = a ∨ f (y : M) = b) ∧
      ∃ d : Diffeomorph ((𝓘(ℝ, MorseModel m)).prod (𝓡∂ 1)) (morseModelWithCornersHalfSpace m)
          (↥({x | f x = c} : Set M) × Icc a b) ↥(f ⁻¹' Icc a b) ∞,
        (∀ p, (d p : M) = Φ ((p.2 : ℝ) - c) p.1) ∧
        (∀ y, ((d.symm y).1 : M) = Φ (c - f y) y) ∧
        (∀ y, ((d.symm y).2 : ℝ) = f y) :=
  flowBand_aux hdim hf hab hc hreg hΦc hΦadd hΦ0 hval rfl
    (DifferentialGeometry.Morse.sublevel_bandDefiningFunction f hab.le)

end FlowBand

section FieldBand

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem exists_flowBand_diffeomorph_of_contMDiffOn {m : ℕ} (hdim : Module.finrank ℝ E = m + 1)
    {η : M → ℝ} (hη : Continuous η) {W : Set M} (hW : IsOpen W)
    (hηW : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η W) {a b c : ℝ} (hab : a < b) (hc : c ∈ Icc a b)
    (hK : IsCompact (η ⁻¹' Icc a b)) (hKW : η ⁻¹' Icc a b ⊆ W)
    (hregη : ∀ x ∈ η ⁻¹' Icc a b, mfderiv I 𝓘(ℝ, ℝ) η x ≠ 0) {Φ : ℝ → M → M}
    (hΦc : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Φ q.1 q.2))
    (hΦadd : ∀ s t x, Φ (s + t) x = Φ t (Φ s x)) (hΦ0 : ∀ x, Φ 0 x = x)
    (hval : ∀ x, η x ∈ Icc a b → ∀ s ∈ Icc a b, η (Φ (s - η x) x) = s) :
    haveI : Fact (a < b) := ⟨hab⟩
    ∃ (cs₁ : ChartedSpace (MorseModel m) ↥({x | η x = c} : Set M))
      (cs₂ : ChartedSpace (MorseHalfSpace m) ↥(η ⁻¹' Icc a b)),
      letI := cs₁
      letI := cs₂
      IsManifold 𝓘(ℝ, MorseModel m) ∞ ↥({x | η x = c} : Set M) ∧
      IsManifold (morseModelWithCornersHalfSpace m) ∞ ↥(η ⁻¹' Icc a b) ∧
      ContMDiff 𝓘(ℝ, MorseModel m) I ∞ (fun x : ↥({x | η x = c} : Set M) => (x : M)) ∧
      ContMDiff (morseModelWithCornersHalfSpace m) I ∞ (fun y : ↥(η ⁻¹' Icc a b) => (y : M)) ∧
      (∀ y : ↥(η ⁻¹' Icc a b), (morseModelWithCornersHalfSpace m).IsBoundaryPoint y ↔
        η (y : M) = a ∨ η (y : M) = b) ∧
      ∃ d : Diffeomorph ((𝓘(ℝ, MorseModel m)).prod (𝓡∂ 1)) (morseModelWithCornersHalfSpace m)
          (↥({x | η x = c} : Set M) × Icc a b) ↥(η ⁻¹' Icc a b) ∞,
        (∀ p, (d p : M) = Φ ((p.2 : ℝ) - c) p.1) ∧
        (∀ y, ((d.symm y).1 : M) = Φ (c - η y) y) ∧
        (∀ y, ((d.symm y).2 : ℝ) = η y) := by
  obtain ⟨f, hf, ⟨O, hOo, hKO, -, hEq⟩, hlo, hhi⟩ :=
    Topology.Manifold.exists_contMDiff_eqOn_band hη hW hηW hab hK hKW
  have hband : ∀ x, f x ∈ Icc a b ↔ η x ∈ Icc a b := fun x =>
    Topology.Manifold.band_mem_Icc_iff hEq hKO hlo hhi
  have hfη : ∀ x ∈ η ⁻¹' Icc a b, f x = η x := fun x hx => hEq (hKO hx)
  have hreg : ∀ x, f x ∈ Icc a b → ¬ IsCriticalPointAt I f x := by
    intro x hx hcrit
    have hx' : x ∈ η ⁻¹' Icc a b := (hband x).mp hx
    have hloc : f =ᶠ[𝓝 x] η := Filter.eventuallyEq_of_mem (hOo.mem_nhds (hKO hx')) hEq
    apply hregη x hx'
    change mfderiv I 𝓘(ℝ, ℝ) f x = 0 at hcrit
    rw [hloc.symm.mfderiv_eq, hcrit]
    exact ContinuousLinearMap.comp_zero _
  have hvalf : ∀ x, f x ∈ Icc a b → ∀ s ∈ Icc a b, f (Φ (s - f x) x) = s := by
    intro x hx s hs
    have hx' : x ∈ η ⁻¹' Icc a b := (hband x).mp hx
    have h := hval x hx' s hs
    rw [hfη x hx']
    have hin : Φ (s - η x) x ∈ η ⁻¹' Icc a b := by
      change η (Φ (s - η x) x) ∈ Icc a b
      rw [h]
      exact hs
    rw [hfη _ hin]
    exact h
  have hL : {x | f x = c} = {x | η x = c} := Set.ext fun x => Topology.Manifold.band_eq_iff hEq hKO hlo hhi hc
  have hKs : sublevel (fun x => (f x - a) * (f x - b)) 0 = η ⁻¹' Icc a b :=
    (DifferentialGeometry.Morse.sublevel_bandDefiningFunction f hab.le).trans (Set.ext fun x => hband x)
  obtain ⟨cs₁, cs₂, hm₁, hm₂, hinc₁, hinc₂, hbdry, d, hd, hds₁, hds₂⟩ :=
    flowBand_aux hdim hf hab hc hreg hΦc hΦadd hΦ0 hvalf hL hKs
  refine ⟨cs₁, cs₂, hm₁, hm₂, hinc₁, hinc₂, fun y => ?_, d, hd, fun y => ?_, fun y => ?_⟩
  · rw [hbdry y, hfη y y.2]
  · rw [hds₁ y, hfη y y.2]
  · rw [hds₂ y, hfη y y.2]

theorem exists_field_band_diffeomorph {m : ℕ} (hdim : Module.finrank ℝ E = m + 1) {η : M → ℝ}
    (hη : Continuous η) {W : Set M} (hW : IsOpen W) (hηW : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η W)
    {a b c : ℝ} (hab : a < b) (hc : c ∈ Icc a b) (hK : IsCompact (η ⁻¹' Icc a b))
    (hKW : η ⁻¹' Icc a b ⊆ W) (Y : (x : M) → TangentSpace I x)
    (hY : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, Y x⟩ : TangentBundle I M)) W)
    (hpos : ∀ x ∈ η ⁻¹' Icc a b, 0 < mvfderiv (I := I) η x (Y x)) :
    haveI : Fact (a < b) := ⟨hab⟩
    ∃ Φ : ℝ → Diffeomorph I I M M ∞,
      Φ 0 = Diffeomorph.refl I M ∞ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => (Φ p.1).symm p.2) ∧
      (∀ s t x, Φ (s + t) x = Φ t (Φ s x)) ∧
      (∀ x, η x ∈ Icc a b → ∀ s ∈ Icc a b, η (Φ (s - η x) x) = s) ∧
      (∃ S : Set M, IsCompact S ∧ S ⊆ W ∧ ∀ t x, x ∉ S → Φ t x = x ∧ (Φ t).symm x = x) ∧
      (∀ x t, η (Φ t x) ∈ Icc a b →
        HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => Φ s x) t ((1 : ℝ →L[ℝ] ℝ).smulRight
          ((mvfderiv (I := I) η (Φ t x) (Y (Φ t x)))⁻¹ • Y (Φ t x)))) ∧
      ∃ (cs₁ : ChartedSpace (MorseModel m) ↥({x | η x = c} : Set M))
        (cs₂ : ChartedSpace (MorseHalfSpace m) ↥(η ⁻¹' Icc a b)),
        letI := cs₁
        letI := cs₂
        IsManifold 𝓘(ℝ, MorseModel m) ∞ ↥({x | η x = c} : Set M) ∧
        IsManifold (morseModelWithCornersHalfSpace m) ∞ ↥(η ⁻¹' Icc a b) ∧
        ContMDiff 𝓘(ℝ, MorseModel m) I ∞ (fun x : ↥({x | η x = c} : Set M) => (x : M)) ∧
        ContMDiff (morseModelWithCornersHalfSpace m) I ∞ (fun y : ↥(η ⁻¹' Icc a b) => (y : M)) ∧
        (∀ y : ↥(η ⁻¹' Icc a b), (morseModelWithCornersHalfSpace m).IsBoundaryPoint y ↔
          η (y : M) = a ∨ η (y : M) = b) ∧
        ∃ d : Diffeomorph ((𝓘(ℝ, MorseModel m)).prod (𝓡∂ 1)) (morseModelWithCornersHalfSpace m)
            (↥({x | η x = c} : Set M) × Icc a b) ↥(η ⁻¹' Icc a b) ∞,
          (∀ p, (d p : M) = Φ ((p.2 : ℝ) - c) p.1) ∧
          (∀ y, ((d.symm y).1 : M) = Φ (c - η y) y) ∧
          (∀ y, ((d.symm y).2 : ℝ) = η y) := by
  obtain ⟨Φ, hΦ0, hΦc, hΦs, hΦadd, hval, hsupp, hvel, -⟩ :=
    exists_field_band_product_of_contMDiffOn hη hW hηW hab hc hK hKW Y hY hpos
  have hΦ0' : ∀ x, Φ 0 x = x := fun x => by rw [hΦ0]; rfl
  exact ⟨Φ, hΦ0, hΦc, hΦs, hΦadd, hval, hsupp, hvel,
    exists_flowBand_diffeomorph_of_contMDiffOn (Φ := fun t x => Φ t x) hdim hη hW hηW hab hc hK
      hKW (fun x hx => DifferentialGeometry.Analysis.mfderiv_ne_zero_of_mvfderiv_pos (hpos x hx))
      hΦc hΦadd hΦ0' hval⟩

end FieldBand

end DifferentialGeometry.Topology.Morse

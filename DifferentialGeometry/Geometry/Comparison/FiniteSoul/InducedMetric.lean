module

public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.FiniteParallelSlice
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.InducedMetricGauss
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.InducedMetricPullback
public import DifferentialGeometry.Geometry.Metric.Comparison.CoreEnclosure

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology InnerProductSpace

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

open DifferentialGeometry.Geometry.Comparison.FiniteSoul (affineSliceCoeff affineSliceCoeff_apply coefficientSectional_affineSliceCoeff)
open DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet (coefficientSectional_transition_cross)

theorem finrank_eq_of_local_rightInverse {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Φ₀ : V → P} {Ψ : P → V} {u₀ : V} {z₀ : P} (hΨ : Ψ z₀ = u₀)
    (hcomp : ∀ᶠ z in 𝓝 z₀, Φ₀ (Ψ z) = z) (hΦd : DifferentiableAt ℝ Φ₀ u₀)
    (hΨd : DifferentiableAt ℝ Ψ z₀) (hinj : Injective (fderiv ℝ Φ₀ u₀)) :
    Module.finrank ℝ V = Module.finrank ℝ P := by
  have hΦd' : DifferentiableAt ℝ Φ₀ (Ψ z₀) := hΨ ▸ hΦd
  have hc : fderiv ℝ (Φ₀ ∘ Ψ) z₀ = (fderiv ℝ Φ₀ (Ψ z₀)).comp (fderiv ℝ Ψ z₀) :=
    fderiv_comp z₀ hΦd' hΨd
  have hid : fderiv ℝ (Φ₀ ∘ Ψ) z₀ = ContinuousLinearMap.id ℝ P := by
    have hev : (Φ₀ ∘ Ψ) =ᶠ[𝓝 z₀] id := hcomp
    rw [hev.fderiv_eq, fderiv_id]
  rw [hΨ] at hc
  have hsurj : Surjective (fderiv ℝ Φ₀ u₀) := fun z =>
    ⟨fderiv ℝ Ψ z₀ z, by
      have h := congrArg (fun L : P →L[ℝ] P => L z) (hc.symm.trans hid)
      simpa using h⟩
  exact (LinearEquiv.ofBijective (fderiv ℝ Φ₀ u₀ : V →ₗ[ℝ] P) ⟨hinj, hsurj⟩).finrank_eq

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {B : Type*} [TopologicalSpace B] [ChartedSpace EB B] [IsManifold 𝓘(ℝ, EB) ∞ B]

variable {r : ℕ∞}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ EB] [IsManifold I ∞ M]
  [IsManifold 𝓘(ℝ, EB) ∞ B] in
theorem injective_mfderiv_of_leftInverse_soulCarrier {n : ℕ∞ω} (hn : n ≠ 0) {b : B → M} {R : M → B}
    (hRb : ∀ s, R (b s) = s) {s : B} (hbs : ContMDiffAt 𝓘(ℝ, EB) I n b s)
    (hRs : ContMDiffAt I 𝓘(ℝ, EB) n R (b s)) : Injective (mfderiv 𝓘(ℝ, EB) I b s) := by
  have hcomp := mfderiv_comp s (hRs.mdifferentiableAt hn) (hbs.mdifferentiableAt hn)
  have hid : mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) (R ∘ b) s = ContinuousLinearMap.id ℝ _ := by
    rw [show R ∘ b = id from funext hRb, mfderiv_id]
  have key : ∀ u, mfderiv I 𝓘(ℝ, EB) R (b s) (mfderiv 𝓘(ℝ, EB) I b s u) = u := fun u => by
    have h := congrArg (fun L : TangentSpace 𝓘(ℝ, EB) s →L[ℝ] TangentSpace 𝓘(ℝ, EB) ((R ∘ b) s) =>
      L u) hcomp
    rw [hid] at h
    exact h.symm
  intro v w hvw
  rw [← key v, ← key w, hvw]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ EB]
  [IsManifold 𝓘(ℝ, EB) ∞ B] in
theorem soulCarrier_orders_of_four_le {k : ℕ∞} (hk : 4 ≤ k) :
    (3 : ℕ∞ω) ≤ ((k - 1 : ℕ∞) : ℕ∞ω) ∧ (2 : ℕ∞ω) ≤ ((k - 2 : ℕ∞) : ℕ∞ω) ∧
      ((k - 2 : ℕ∞) : ℕ∞ω) + 1 ≤ ((k - 1 : ℕ∞) : ℕ∞ω) ∧
      ((k - 2 : ℕ∞) : ℕ∞ω) ≤ (k : ℕ∞ω) + 1 ∧ ((k - 1 : ℕ∞) : ℕ∞ω) ≤ (k : ℕ∞ω) ∧
      (3 : ℕ∞ω) ≤ (k : ℕ∞ω) := by
  have a1 : (3 : ℕ∞) ≤ k - 1 := by
    induction k using ENat.recTopCoe with
    | top => simp
    | coe n =>
      have hn : 4 ≤ n := by exact_mod_cast hk
      rw [← ENat.natCast_one, ← ENat.natCast_sub]
      exact_mod_cast (by omega : 3 ≤ n - 1)
  have a2 : (2 : ℕ∞) ≤ k - 2 := by
    induction k using ENat.recTopCoe with
    | top => simp
    | coe n =>
      have hn : 4 ≤ n := by exact_mod_cast hk
      rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, ← ENat.natCast_sub]
      exact_mod_cast (by omega : 2 ≤ n - 2)
  have a3 : (k - 2) + 1 ≤ k - 1 := by
    induction k using ENat.recTopCoe with
    | top => simp
    | coe n =>
      have hn : 4 ≤ n := by exact_mod_cast hk
      rw [← ENat.natCast_one, show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, ← ENat.natCast_sub,
        ← ENat.natCast_sub]
      exact_mod_cast (by omega : n - 2 + 1 ≤ n - 1)
  have a4 : k - 2 ≤ k + 1 := tsub_le_self.trans le_self_add
  have a5 : k - 1 ≤ k := tsub_le_self
  have a6 : (3 : ℕ∞) ≤ k := le_trans (by norm_num) hk
  refine ⟨WithTop.coe_le_coe.mpr a1, WithTop.coe_le_coe.mpr a2, by exact_mod_cast a3,
    by exact_mod_cast a4, by exact_mod_cast a5, WithTop.coe_le_coe.mpr a6⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ EB] [IsManifold 𝓘(ℝ, EB) ∞ B] in
private theorem soulCarrier_chart_fderiv {φ : EB → B} {b : B → M} {c : M → E} {y : EB}
    (hφ : MDifferentiableAt 𝓘(ℝ, EB) 𝓘(ℝ, EB) φ y)
    (hb : MDifferentiableAt 𝓘(ℝ, EB) I b (φ y))
    (hc : MDifferentiableAt I 𝓘(ℝ, E) c (b (φ y))) (X : EB) :
    fderiv ℝ (c ∘ (b ∘ φ)) y X =
      mfderiv I 𝓘(ℝ, E) c (b (φ y))
        (mfderiv 𝓘(ℝ, EB) I b (φ y) (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) φ y X)) := by
  have h1 := mfderiv_comp y hb hφ
  have h2 := mfderiv_comp y hc (hb.comp y hφ)
  have e1 := congrArg (fun L : TangentSpace 𝓘(ℝ, EB) y →L[ℝ]
    TangentSpace 𝓘(ℝ, E) (c (b (φ y))) => L X) h2
  have e2 := congrArg (fun L : TangentSpace 𝓘(ℝ, EB) y →L[ℝ] TangentSpace I (b (φ y)) =>
    mfderiv I 𝓘(ℝ, E) c (b (φ y)) (L X)) h1
  exact (congrArg (fun L : EB →L[ℝ] E => L X)
    (mfderiv_eq_fderiv (f := c ∘ (b ∘ φ)) (x := y))).symm.trans (e1.trans e2)

omit [FiniteDimensional ℝ E] in
private theorem soulCarrier_affineSliceCoeff_isCoercive
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {C : E → E →L[ℝ] E →L[ℝ] ℝ} {a : E} {J : P →L[ℝ] E} {z : P}
    (hC : IsCoercive (C (a + J z))) (hJ : Injective J) :
    IsCoercive (affineSliceCoeff C a J z) := by
  apply ContinuousLinearMap.isCoercive_of_posDef
  intro u hu
  rw [affineSliceCoeff_apply]
  obtain ⟨κ, hκ, hκu⟩ := hC
  have hJu : J u ≠ 0 := fun h => hu (hJ (h.trans (map_zero J).symm))
  exact lt_of_lt_of_le (mul_pos (mul_pos hκ (norm_pos_iff.mpr hJu)) (norm_pos_iff.mpr hJu))
    (hκu _)

theorem sectionalCurvature_eq_of_totallyGeodesic_carrier [T2Space M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 4 ≤ r) (hD : g.geodesicFlowDomain = univ)
    {S : Set M} {d : ℕ} (hS : IsEmbeddedSliceOfOrder I (r : ℕ∞ω) d S)
    (htg : IsTotallyGeodesicFinite g S)
    {b : B → M} (hb : ContMDiff 𝓘(ℝ, EB) I ((r - 1 : ℕ∞) : ℕ∞ω) b) (hbS : range b = S)
    {R : M → B} (hRb : ∀ s, R (b s) = s)
    (hR : ∀ x ∈ S, ContMDiffAt I 𝓘(ℝ, EB) ((r - 1 : ℕ∞) : ℕ∞ω) R x)
    {m : ℕ∞ω} (hm : 2 ≤ m)
    (gS : ContMDiffRiemannianMetric 𝓘(ℝ, EB) m EB (TangentSpace 𝓘(ℝ, EB) : B → Type _))
    (hinner : ∀ (s : B) (v w : TangentSpace 𝓘(ℝ, EB) s),
      gS.inner s v w = g.inner (b s) (mfderiv 𝓘(ℝ, EB) I b s v) (mfderiv 𝓘(ℝ, EB) I b s w))
    (s₀ : B) (v w : TangentSpace 𝓘(ℝ, EB) s₀) :
    gS.sectionalCurvature s₀ v w =
      g.sectionalCurvature (b s₀) (mfderiv 𝓘(ℝ, EB) I b s₀ v) (mfderiv 𝓘(ℝ, EB) I b s₀ w) := by
  classical
  obtain ⟨h3n1, -, -, -, hn1r, h3r⟩ := soulCarrier_orders_of_four_le hr
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  have hk0 : (r : ℕ∞ω) ≠ 0 := (lt_of_lt_of_le (by norm_num) h3r).ne'
  have hn10 : ((r - 1 : ℕ∞) : ℕ∞ω) ≠ 0 := (lt_of_lt_of_le (by norm_num) h3n1).ne'
  have h30 : (3 : ℕ∞ω) ≠ 0 := by norm_num
  have hbS' : ∀ s, b s ∈ S := fun s => hbS ▸ mem_range_self s
  set x₀ : M := b s₀ with hx₀
  obtain ⟨c, A, hA, hx₀c, -, himage⟩ := hS x₀ (hbS' s₀)
  have hAfd : FiniteDimensional ℝ A.direction := hA
  set D : Submodule ℝ E := A.direction with hDdef
  set J : D →L[ℝ] E := D.subtypeL with hJdef
  have hJinj : Injective J := Subtype.val_injective
  set a₀ : E := c x₀ with ha₀
  have ha₀A : a₀ ∈ A := (himage.apply_mem_iff hx₀c).2 (hbS' s₀)
  have hJA : ∀ z : D, a₀ + J z ∈ A := fun z => by
    have h := AffineSubspace.vadd_mem_of_mem_direction z.2 ha₀A
    rwa [vadd_eq_add, add_comm] at h
  set C := sliceCoeffFinite g c with hCdef
  have hC2 : ContDiffOn ℝ 2 C c.target :=
    contDiffOn_sliceCoeffFinite g (le_trans (by norm_num) (le_self_add.trans' h3r))
      (le_trans (by norm_num) h3r) c
  have hCsymm : ∀ y ∈ c.target, ∀ u v : E, C y u v = C y v u := fun y _ u v =>
    sliceCoeffFinite_symm g c y u v
  have hCco : ∀ y ∈ c.target, IsCoercive (C y) := fun y hy => isCoercive_sliceCoeffFinite hk0 g hy
  set W : Set D := (fun z : D => a₀ + J z) ⁻¹' c.target with hWdef
  have hWo : IsOpen W := c.open_target.preimage (continuous_const.add J.continuous)
  have hWU : MapsTo (fun z : D => a₀ + J z) W c.target := fun z hz => hz
  have htg' : ∀ z ∈ W, ∀ X u : D, ∃ Z : D,
      Geodesic.Equation.MetricSpray.raisedKoszulOp (C (a₀ + J z)) (fderiv ℝ C (a₀ + J z)) (J X) (J u) = J Z := by
    intro z hz X u
    have hy : c.symm (a₀ + J z) ∈ c.source := c.toPartialEquiv.map_target hz
    have hyS : c.symm (a₀ + J z) ∈ S := (himage.symm_apply_mem_iff hz).2 (hJA z)
    have hcy : c (c.symm (a₀ + J z)) = a₀ + J z := c.toPartialEquiv.right_inv hz
    have h0 := projection_sliceChristoffelFinite_eq_zero hr1 g (le_trans (by norm_num) h3r) hD htg
      hA himage hyS hy (Dᗮ).starProjection
      (fun w hw => Submodule.starProjection_orthogonal_apply_eq_zero hw) X.2 u.2
    rw [hcy] at h0
    have h1 := (Submodule.starProjection_apply_eq_zero_iff Dᗮ).mp h0
    rw [Submodule.orthogonal_orthogonal] at h1
    exact ⟨⟨_, h1⟩, rfl⟩
  set ψ := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.extChartAt 𝓘(ℝ, EB) 3 s₀ with hψ
  have hψs₀ : s₀ ∈ ψ.source := mem_extChartAt_source s₀
  have hψl : ∀ p ∈ ψ.source, ψ.symm (ψ p) = p := fun p hp => ψ.toPartialEquiv.left_inv hp
  have hcl : ∀ x ∈ c.source, c.symm (c x) = x := fun x hx => c.toPartialEquiv.left_inv hx
  have hcr : ∀ y ∈ c.target, c (c.symm y) = y := fun y hy => c.toPartialEquiv.right_inv hy
  set u₀ : EB := ψ s₀ with hu₀def
  have hps : ψ.symm u₀ = s₀ := hψl s₀ hψs₀
  refine (gS.sectionalCurvature_eq_coefficientSectional hm ψ hψs₀ v w).trans ?_
  set c3 := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.ofLE c h3r with hc3
  refine Eq.trans ?_ (g.sectionalCurvature_eq_coefficientSectional
    (le_trans (by norm_num) (le_self_add.trans' h3r)) c3 hx₀c
    (mfderiv 𝓘(ℝ, EB) I b s₀ v) (mfderiv 𝓘(ℝ, EB) I b s₀ w)).symm
  set U : Set EB := ψ.target ∩ ψ.symm ⁻¹' (b ⁻¹' c.source) with hUdef
  have hUo : IsOpen U :=
    ψ.symm.contMDiffOn.continuousOn.isOpen_inter_preimage ψ.open_target
      (c.open_source.preimage hb.continuous)
  have hu₀U : u₀ ∈ U := ⟨ψ.toPartialEquiv.map_source hψs₀, by
    change b (ψ.symm u₀) ∈ c.source
    rw [hps]; exact hx₀c⟩
  set Φ : EB → E := fun y => c (b (ψ.symm y)) with hΦdef
  set prD : E →L[ℝ] D := D.orthogonalProjectionOnto with hprD
  set Φ₀ : EB → D := fun y => prD (Φ y - a₀) with hΦ₀def
  have hΦA : ∀ y ∈ U, Φ y ∈ A := fun y hy => (himage.apply_mem_iff hy.2).2 (hbS' _)
  have hΦeq : ∀ y ∈ U, a₀ + J (Φ₀ y) = Φ y := by
    intro y hy
    have hmem : Φ y - a₀ ∈ D := AffineSubspace.vsub_mem_direction (hΦA y hy) ha₀A
    have hJ : (J (Φ₀ y) : E) = Φ y - a₀ := by
      change ((D.orthogonalProjectionOnto (Φ y - a₀) : D) : E) = Φ y - a₀
      rw [Submodule.coe_orthogonalProjectionOnto_apply,
        Submodule.starProjection_eq_self_iff.mpr hmem]
    rw [hJ]
    exact (add_comm _ _).trans (sub_add_cancel _ _)
  have hΦs : ContMDiffOn 𝓘(ℝ, EB) 𝓘(ℝ, E) 3 Φ U := by
    have h1 : ContMDiffOn 𝓘(ℝ, EB) I 3 (fun y => b (ψ.symm y)) U :=
      (hb.of_le h3n1).comp_contMDiffOn (ψ.symm.contMDiffOn.mono inter_subset_left)
    exact (c.contMDiffOn.of_le h3r).comp h1 (fun y hy => hy.2)
  have hΦd : ContDiffOn ℝ 3 Φ U := contMDiffOn_iff_contDiffOn.mp hΦs
  have hΦ₀d : ContDiffOn ℝ 3 Φ₀ U := prD.contDiff.comp_contDiffOn (hΦd.sub contDiffOn_const)
  have hΦ₀diff : ∀ y ∈ U, DifferentiableAt ℝ Φ₀ y := fun y hy =>
    (hΦ₀d.contDiffAt (hUo.mem_nhds hy)).differentiableAt (by norm_num)
  have hfd : ∀ y ∈ U, fderiv ℝ Φ y = J.comp (fderiv ℝ Φ₀ y) := by
    intro y hy
    have hev : Φ =ᶠ[𝓝 y] fun y => a₀ + J (Φ₀ y) := by
      filter_upwards [hUo.mem_nhds hy] with y' hy' using (hΦeq y' hy').symm
    exact hev.fderiv_eq.trans
      ((J.hasFDerivAt.comp y (hΦ₀diff y hy).hasFDerivAt).const_add a₀).fderiv
  have hchain : ∀ y ∈ U, ∀ X : EB, fderiv ℝ Φ y X =
      mfderiv I 𝓘(ℝ, E) c (b (ψ.symm y)) (mfderiv 𝓘(ℝ, EB) I b (ψ.symm y)
        (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) ψ.symm y X)) := by
    intro y hy X
    have hψd : MDifferentiableAt 𝓘(ℝ, EB) 𝓘(ℝ, EB) ψ.symm y := ψ.symm.mdifferentiableAt h30 hy.1
    have hbd : MDifferentiableAt 𝓘(ℝ, EB) I b (ψ.symm y) := (hb _).mdifferentiableAt hn10
    have hcd : MDifferentiableAt I 𝓘(ℝ, E) c (b (ψ.symm y)) := c.mdifferentiableAt hk0 hy.2
    exact soulCarrier_chart_fderiv hψd hbd hcd X
  have hpull : ∀ y ∈ U, ∀ X Y : EB,
      (gS.inner (ψ.symm y) : EB →L[ℝ] EB →L[ℝ] ℝ).bilinearComp
        (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) ψ.symm y : EB →L[ℝ] EB)
        (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) ψ.symm y : EB →L[ℝ] EB) X Y =
      affineSliceCoeff C a₀ J (Φ₀ y) (fderiv ℝ Φ₀ y X) (fderiv ℝ Φ₀ y Y) := by
    intro y hy X Y
    have hX : J (fderiv ℝ Φ₀ y X) = _ :=
      (congrArg (fun L : EB →L[ℝ] E => L X) (hfd y hy)).symm.trans (hchain y hy X)
    have hY : J (fderiv ℝ Φ₀ y Y) = _ :=
      (congrArg (fun L : EB →L[ℝ] E => L Y) (hfd y hy)).symm.trans (hchain y hy Y)
    have e1 := hinner (ψ.symm y) (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) ψ.symm y X)
      (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) ψ.symm y Y)
    have e2 := inner_eq_sliceCoeffFinite hk0 g hy.2
      (mfderiv 𝓘(ℝ, EB) I b (ψ.symm y) (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) ψ.symm y X))
      (mfderiv 𝓘(ℝ, EB) I b (ψ.symm y) (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) ψ.symm y Y))
    have e3 : affineSliceCoeff C a₀ J (Φ₀ y) (fderiv ℝ Φ₀ y X) (fderiv ℝ Φ₀ y Y) =
        C (Φ y) (J (fderiv ℝ Φ₀ y X)) (J (fderiv ℝ Φ₀ y Y)) := by
      rw [affineSliceCoeff_apply, hΦeq y hy]
    refine e1.trans (e2.trans ((congrArg₂ (fun a a' => C (Φ y) a a') hX.symm hY.symm).trans
      e3.symm))
  have hDbinj : ∀ s, Injective (mfderiv 𝓘(ℝ, EB) I b s) := fun s =>
    injective_mfderiv_of_leftInverse_soulCarrier hn10 hRb (hb s) (hR _ (hbS' s))
  have hinj : ∀ y ∈ U, Injective (fderiv ℝ Φ₀ y) := by
    intro y hy X Y hXY
    have h1 := (hchain y hy X).symm.trans
      ((congrArg (fun L : EB →L[ℝ] E => L X) (hfd y hy)).trans
        ((congrArg J hXY).trans
          ((congrArg (fun L : EB →L[ℝ] E => L Y) (hfd y hy)).symm.trans (hchain y hy Y))))
    have hcinj : Injective (mfderiv I 𝓘(ℝ, E) c (b (ψ.symm y))) :=
      Function.LeftInverse.injective (mfderiv_symm_apply_mfderiv_ofOrder hk0 hy.2)
    have hψinj : Injective (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) ψ.symm y) :=
      Function.LeftInverse.injective
        (fun a : EB => mfderiv_apply_mfderiv_symm_ofOrder h30 hy.1 a)
    exact hψinj (hDbinj _ (hcinj h1))
  set z₀ : D := Φ₀ u₀ with hz₀def
  have hcx₀ : c.symm (a₀ + J z₀) = x₀ :=
    (congrArg c.symm (hΦeq u₀ hu₀U)).trans
      ((congrArg (fun p => c.symm (c (b p))) hps).trans (hcl x₀ hx₀c))
  have hz₀W : z₀ ∈ W := by
    change a₀ + J z₀ ∈ c.target
    rw [hΦeq u₀ hu₀U]
    exact c.toPartialEquiv.map_source hu₀U.2
  set Ψ : D → EB := fun z => ψ (R (c.symm (a₀ + J z))) with hΨdef
  have hΨz₀ : Ψ z₀ = u₀ :=
    (congrArg (fun x => ψ (R x)) hcx₀).trans (congrArg ψ (hRb s₀))
  have hRc : ContinuousAt R x₀ := (hR x₀ (hbS' s₀)).continuousAt
  have hcsc : ContinuousAt (fun z : D => c.symm (a₀ + J z)) z₀ :=
    ContinuousAt.comp (g := c.symm) (f := fun z : D => a₀ + J z)
      (c.symm.contMDiffOn.continuousOn.continuousAt (c.open_target.mem_nhds hz₀W))
      (continuous_const.add J.continuous).continuousAt
  have hRz : ContinuousAt (fun z : D => R (c.symm (a₀ + J z))) z₀ := by
    have hRc' : ContinuousAt R (c.symm (a₀ + J z₀)) := by rw [hcx₀]; exact hRc
    exact ContinuousAt.comp (g := R) (f := fun z : D => c.symm (a₀ + J z)) hRc' hcsc
  have hcomp : ∀ᶠ z in 𝓝 z₀, Φ₀ (Ψ z) = z := by
    have h2 : ∀ᶠ z in 𝓝 z₀, R (c.symm (a₀ + J z)) ∈ ψ.source :=
      hRz.preimage_mem_nhds (ψ.open_source.mem_nhds (by rw [hcx₀, hx₀, hRb]; exact hψs₀))
    filter_upwards [hWo.mem_nhds hz₀W, h2] with z hzW hzψ
    have hyS : c.symm (a₀ + J z) ∈ S := (himage.symm_apply_mem_iff hzW).2 (hJA z)
    obtain ⟨s, hs⟩ : c.symm (a₀ + J z) ∈ range b := hbS ▸ hyS
    have hbR : b (R (c.symm (a₀ + J z))) = c.symm (a₀ + J z) := by rw [← hs, hRb]
    have hΦΨ : Φ (Ψ z) = a₀ + J z := by
      change c (b (ψ.symm (ψ (R (c.symm (a₀ + J z)))))) = a₀ + J z
      rw [hψl _ hzψ, hbR]
      exact hcr _ hzW
    change prD (Φ (Ψ z) - a₀) = z
    rw [hΦΨ, add_sub_cancel_left]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z
  have hΨd : DifferentiableAt ℝ Ψ z₀ := by
    have h1 : MDifferentiableAt 𝓘(ℝ, D) 𝓘(ℝ, E) (fun z : D => a₀ + J z) z₀ :=
      ((contDiff_const.add J.contDiff).contMDiff (n := 1)).mdifferentiableAt one_ne_zero
    have h2 : MDifferentiableAt 𝓘(ℝ, E) I c.symm (a₀ + J z₀) := c.symm.mdifferentiableAt hk0 hz₀W
    have h3 : MDifferentiableAt I 𝓘(ℝ, EB) R (c.symm (a₀ + J z₀)) := by
      rw [hcx₀]; exact (hR x₀ (hbS' s₀)).mdifferentiableAt hn10
    have h4 : MDifferentiableAt 𝓘(ℝ, EB) 𝓘(ℝ, EB) ψ (R (c.symm (a₀ + J z₀))) := by
      rw [hcx₀, hx₀, hRb]; exact ψ.mdifferentiableAt h30 hψs₀
    exact mdifferentiableAt_iff_differentiableAt.mp (h4.comp z₀ (h3.comp z₀ (h2.comp z₀ h1)))
  have hdim := finrank_eq_of_local_rightInverse hΨz₀ hcomp (hΦ₀diff u₀ hu₀U) hΨd (hinj u₀ hu₀U)
  have hinv : ∀ y ∈ U, (fderiv ℝ Φ₀ y).IsInvertible := by
    intro y hy
    have hbij : Bijective (fderiv ℝ Φ₀ y : EB →ₗ[ℝ] D) :=
      ⟨hinj y hy, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp (hinj y hy)⟩
    exact ⟨(LinearEquiv.ofBijective (fderiv ℝ Φ₀ y : EB →ₗ[ℝ] D) hbij).toContinuousLinearEquiv,
      rfl⟩
  have hΦUW : MapsTo Φ₀ U W := fun y hy => by
    change a₀ + J (Φ₀ y) ∈ c.target
    rw [hΦeq y hy]
    exact c.toPartialEquiv.map_source hy.2
  have hCAsymm : ∀ z ∈ W, ∀ u v : D, affineSliceCoeff C a₀ J z u v = affineSliceCoeff C a₀ J z v u :=
    fun z hz u v => hCsymm _ (hWU hz) (J u) (J v)
  have hCAco : ∀ z ∈ W, IsCoercive (affineSliceCoeff C a₀ J z) :=
    fun z hz => soulCarrier_affineSliceCoeff_isCoercive (hCco _ (hWU hz)) hJinj
  refine (coefficientSectional_transition_cross
    (b := fun y => (gS.inner (ψ.symm y) : EB →L[ℝ] EB →L[ℝ] ℝ).bilinearComp
      (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) ψ.symm y : EB →L[ℝ] EB)
      (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) ψ.symm y : EB →L[ℝ] EB))
    hUo hWo (DifferentialGeometry.Geometry.Comparison.FiniteSoul.contDiffOn_affineSliceCoeff hC2 a₀ J hWU) hCAsymm hCAco
    hΦ₀d hΦUW hinv hpull hu₀U (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) ψ s₀ v)
    (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) ψ s₀ w)).trans ?_
  refine (coefficientSectional_affineSliceCoeff c.open_target hC2 hCsymm hCco a₀ hJinj hWo hWU htg'
    (hΦUW hu₀U) _ _).trans ?_
  have key : ∀ p, ψ.symm u₀ = p → ∀ a : TangentSpace 𝓘(ℝ, EB) s₀, p = s₀ →
      J (fderiv ℝ Φ₀ u₀ (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) ψ s₀ a)) =
        mfderiv I 𝓘(ℝ, E) c (b p) (mfderiv 𝓘(ℝ, EB) I b p a) := by
    rintro p rfl a -
    have h := (congrArg (fun L : EB →L[ℝ] E => L (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) ψ s₀ a))
      (hfd u₀ hu₀U)).symm.trans (hchain u₀ hu₀U (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) ψ s₀ a))
    have hid : mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) ψ.symm u₀ (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) ψ s₀ a) = a :=
      mfderiv_symm_apply_mfderiv_ofOrder h30 hψs₀ a
    refine h.trans ?_
    exact congrArg (fun t => mfderiv I 𝓘(ℝ, E) c (b (ψ.symm u₀)) (mfderiv 𝓘(ℝ, EB) I b
      (ψ.symm u₀) t)) hid
  have hJv : ∀ a : TangentSpace 𝓘(ℝ, EB) s₀,
      J (fderiv ℝ Φ₀ u₀ (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) ψ s₀ a)) =
        mfderiv I 𝓘(ℝ, E) c x₀ (mfderiv 𝓘(ℝ, EB) I b s₀ a) := fun a => key s₀ hps a rfl
  have hpt : a₀ + J (Φ₀ u₀) = a₀ :=
    (hΦeq u₀ hu₀U).trans (congrArg (fun p => c (b p)) hps)
  exact (congrArg (fun z => DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.coefficientSectional C z _ _) hpt).trans
    (congrArg₂ (DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.coefficientSectional C a₀) (hJv v) (hJv w))

end Pointwise

section Frozen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {B : Type*} [TopologicalSpace B] [ChartedSpace EB B] [IsManifold 𝓘(ℝ, EB) ∞ B]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem exists_inducedMetric_sectional_eq
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 4 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {S : Set M} {d : ℕ} (hS : IsEmbeddedSliceOfOrder I (r : ℕ∞ω) d S)
    (htg : IsTotallyGeodesicFinite g S)
    (b : B → M) (hb : ContMDiff 𝓘(ℝ, EB) I ((r - 1 : ℕ∞) : ℕ∞ω) b) (hbS : range b = S)
    (hbinv : ∃ R : M → B, (∀ s, R (b s) = s) ∧
      ∀ x ∈ S, ContMDiffAt I 𝓘(ℝ, EB) ((r - 1 : ℕ∞) : ℕ∞ω) R x) :
    ∃ gS : ContMDiffRiemannianMetric 𝓘(ℝ, EB) ((r - 2 : ℕ∞) : ℕ∞ω) EB
        (TangentSpace 𝓘(ℝ, EB) : B → Type _),
      (∀ (s : B) (v w : TangentSpace 𝓘(ℝ, EB) s), gS.inner s v w =
        g.inner (b s) (mfderiv 𝓘(ℝ, EB) I b s v) (mfderiv 𝓘(ℝ, EB) I b s w)) ∧
      ∀ (s : B) (v w : TangentSpace 𝓘(ℝ, EB) s), gS.sectionalCurvature s v w =
        g.sectionalCurvature (b s) (mfderiv 𝓘(ℝ, EB) I b s v) (mfderiv 𝓘(ℝ, EB) I b s w) := by
  obtain ⟨R, hRb, hR⟩ := hbinv
  obtain ⟨h3n1, h2n2, hn2n1, hn2r, -, -⟩ := soulCarrier_orders_of_four_le hr
  have hD : g.geodesicFlowDomain = univ :=
    Bundle.ContMDiffRiemannianMetric.geodesicFlowDomain_eq_univ g (le_trans (by norm_num) hr)
      hnorm
  have hn10 : ((r - 1 : ℕ∞) : ℕ∞ω) ≠ 0 := (lt_of_lt_of_le (by norm_num) h3n1).ne'
  have hbS' : ∀ s, b s ∈ S := fun s => hbS ▸ mem_range_self s
  have hinj : ∀ s, Injective (mfderiv 𝓘(ℝ, EB) I b s) := fun s =>
    injective_mfderiv_of_leftInverse_soulCarrier hn10 hRb (hb s) (hR _ (hbS' s))
  refine ⟨finiteImmersionPullbackMetric g b hb hinj hn2r hn2n1, fun s v w => rfl,
    fun s v w => ?_⟩
  exact sectionalCurvature_eq_of_totallyGeodesic_carrier g hr hD hS htg hb hbS hRb hR h2n2 _
    (fun _ _ _ => rfl) s v w

end Frozen

section CoreEnclosure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [MetricSpace N] [ChartedSpace H N]

theorem finite_core_sublevel_enclosure {M : Type*} [MetricSpace M] [ChartedSpace H M]
    (j : PartialDiffeomorph I I N M ∞) (q n : N) {R : ℝ} (hnR : dist q n + 3 ≤ R)
    (hsrc : ball q R ⊆ j.source)
    (hdistj : ∀ x ∈ ball q R, ∀ y ∈ ball q R, |dist (j x) (j y) - dist x y| < 1 / 10)
    (hcov : ball (j q) (dist q n + 1) ⊆ (j : N → M) '' ball q R)
    {η : M → ℝ} {e : ℝ} (he : e < 1 / 40) (hclose : ∀ x, |η x - dist (j n) x| < e)
    {D : Set N} (hin : closedBall n (1 / 2) ⊆ interior D) (hout : D ⊆ ball n 2) :
    {x | η x ≤ 1 / 8} ⊆ interior ((j : N → M) '' D) ∧ (j : N → M) '' D ⊆ {x | η x < 3} := by
  have hqn : 0 ≤ dist q n := dist_nonneg
  have hRpos : 0 < R := by linarith only [hqn, hnR]
  have hqR : q ∈ ball q R := mem_ball_self hRpos
  have hnR' : n ∈ ball q R := by rw [mem_ball, dist_comm]; linarith only [hnR]
  have hqsrc : q ∈ j.source := hsrc hqR
  have hnsrc : n ∈ j.source := hsrc hnR'
  have hDR : D ⊆ ball q R := fun x hx => by
    have h := hout hx
    rw [mem_ball] at h ⊢
    have htri := dist_triangle x n q
    rw [dist_comm n q] at htri
    linarith only [h, htri, hnR]
  let q' : j.source := ⟨q, hqsrc⟩
  let n' : j.source := ⟨n, hnsrc⟩
  let j' : j.source → M := fun x => j x
  let D' : Set j.source := {x | (x : N) ∈ D}
  have hj' : IsOpenMap j' := by
    intro U hU
    have hval : IsOpen ((fun x : j.source => (x : N)) '' U) :=
      j.open_source.isOpenMap_subtype_val U hU
    have hsub : ((fun x : j.source => (x : N)) '' U) ⊆ j.source := by
      rintro x ⟨y, hy, rfl⟩
      exact y.2
    have hIm := j.toOpenPartialHomeomorph.isOpen_image_of_subset_source hval hsub
    have hEq : j.toOpenPartialHomeomorph '' ((fun x : j.source => (x : N)) '' U) =
        j' '' U := by
      ext y
      constructor
      · rintro ⟨x, ⟨z, hz, rfl⟩, hxz⟩
        exact ⟨z, hz, by simpa [j'] using hxz⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨(z : N), ⟨z, hz, rfl⟩, by simp [j']⟩
    rw [hEq] at hIm
    exact hIm
  have hdist' : ∀ x ∈ ball q' R, ∀ y ∈ ball q' R,
      |dist (j' x) (j' y) - dist x y| < 1 / 10 := by
    intro x hx y hy
    exact hdistj x (by simpa [Subtype.dist_eq, q'] using hx)
      y (by simpa [Subtype.dist_eq, q'] using hy)
  have hcov' : ball (j' q') (dist q' n' + 1) ⊆ j' '' ball q' R := by
    intro y hy
    have hyN : y ∈ ball (j q) (dist q n + 1) := by
      simpa [Subtype.dist_eq, j', q', n'] using hy
    obtain ⟨x, hxR, hjx⟩ := hcov hyN
    exact ⟨⟨x, hsrc hxR⟩, by simpa [Subtype.dist_eq, q'] using hxR,
      by simpa [j'] using hjx⟩
  have hin' : closedBall n' (1 / 2) ⊆ interior D' := by
    intro x hx
    have hxN : (x : N) ∈ closedBall n (1 / 2) := by
      simpa [Subtype.dist_eq, n'] using hx
    have hxint : (x : N) ∈ interior D := hin hxN
    have hpre : (fun y : j.source => (y : N)) ⁻¹' interior D = interior D' :=
      j.open_source.isOpenMap_subtype_val.preimage_interior_eq_interior_preimage
        continuous_subtype_val D
    rw [← hpre]
    exact hxint
  have hout' : D' ⊆ ball n' 2 := by
    intro x hx
    simpa [Subtype.dist_eq, n'] using hout hx
  have himg : j' '' D' = j '' D := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hsrc (hDR hx)⟩, hx, rfl⟩
  have hmain := DifferentialGeometry.Geometry.sublevel_subset_interior_image_of_distortion
    j' hj' (by simpa [Subtype.dist_eq, q', n'] using hnR) hdist' hcov' he
    (by simpa [j', n'] using hclose) hin' hout'
  rw [himg] at hmain
  exact hmain

end CoreEnclosure

end DifferentialGeometry.Geometry.Comparison.FiniteSoul

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem exists_inducedMetric_sectional_nonneg
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    {B : Type*} [TopologicalSpace B] [ChartedSpace EB B] [IsManifold 𝓘(ℝ, EB) ∞ B]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 4 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {S : Set M} {d : ℕ} (hS : IsEmbeddedSliceOfOrder I (r : ℕ∞ω) d S)
    (htg : IsTotallyGeodesicFinite g S)
    (b : B → M) (hb : ContMDiff 𝓘(ℝ, EB) I ((r - 1 : ℕ∞) : ℕ∞ω) b) (hbS : range b = S)
    (hbinv : ∃ R : M → B, (∀ s, R (b s) = s) ∧
      ∀ x ∈ S, ContMDiffAt I 𝓘(ℝ, EB) ((r - 1 : ℕ∞) : ℕ∞ω) R x) :
    ∃ gS : ContMDiffRiemannianMetric 𝓘(ℝ, EB) ((r - 2 : ℕ∞) : ℕ∞ω) EB
        (TangentSpace 𝓘(ℝ, EB) : B → Type _),
      (∀ (s : B) (v w : TangentSpace 𝓘(ℝ, EB) s), gS.inner s v w =
        g.inner (b s) (mfderiv 𝓘(ℝ, EB) I b s v) (mfderiv 𝓘(ℝ, EB) I b s w)) ∧
      ∀ (s : B) (v w : TangentSpace 𝓘(ℝ, EB) s), 0 ≤ gS.sectionalCurvature s v w := by
  obtain ⟨gS, hin, hsecS⟩ := exists_inducedMetric_sectional_eq g hr hnorm hS htg b hb hbS hbinv
  exact ⟨gS, hin, fun s v w => (hsecS s v w).symm ▸ hsec _ _ _⟩

end DifferentialGeometry.Geometry.Comparison.FiniteSoul

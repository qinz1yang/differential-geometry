module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Topology.FiberBundle.BallTrivialization.Defs
public import DifferentialGeometry.Topology.Ehresmann.ProperSubmersion
public import DifferentialGeometry.Topology.Manifold.DiffeomorphFamily
public import DifferentialGeometry.Topology.Manifold.SubmersionFiber
public import DifferentialGeometry.Topology.VectorField.OpenRestriction

public section

set_option autoImplicit false

noncomputable section

open Set Function Bundle Metric
open DifferentialGeometry.Analysis.ODE DifferentialGeometry.Topology.Manifold
open scoped ContDiff Manifold Topology BigOperators RealInnerProductSpace

namespace DifferentialGeometry.Topology.FiberBundle

section VectorSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
theorem contMDiff_modelTangentSection_of_contDiff {v : F → F} (hv : ContDiff ℝ ∞ v) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F).tangent ∞
      (fun x : F => (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, F) F)) := by
  intro x
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  refine hv.contMDiff.contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards with y
  rw [trivializationAt_model_space_apply]

private theorem compactSupportFlowDiffeomorph_eq_add_smul {v : F → F} (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) {S : Set F} (hS : IsOpen S) (hSc : Convex ℝ S) {e : F}
    (hvS : ∀ w ∈ S, v w = e) {w : F} {t : ℝ} (hw : w ∈ S) (hwt : w + t • e ∈ S) :
    Ehresmann.compactSupportFlowDiffeomorph (I := 𝓘(ℝ, F)) v
      (contMDiff_modelTangentSection_of_contDiff hv) hc t w = w + t • e := by
  set T : Set ℝ := {s | w + s • e ∈ S} with hTdef
  have hTo : IsOpen T := hS.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hTc : T.OrdConnected := by
    have hconv : Convex ℝ T := by
      intro x hx y hy a b ha hb hab
      have := hSc hx hy ha hb hab
      change w + (a • x + b • y) • e ∈ S
      convert this using 1
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul, add_smul,
        smul_assoc, smul_assoc]
    exact hconv.ordConnected
  have h0 : (0 : ℝ) ∈ T := by simpa [hTdef] using hw
  have ht : t ∈ T := hwt
  obtain ⟨ε₀, hε₀, hb0⟩ := Metric.isOpen_iff.mp hTo 0 h0
  obtain ⟨ε₁, hε₁, hbt⟩ := Metric.isOpen_iff.mp hTo t ht
  set a := min 0 t - min ε₀ ε₁ / 2
  set b := max 0 t + min ε₀ ε₁ / 2
  have hmin : 0 < min ε₀ ε₁ := lt_min hε₀ hε₁
  have hsub : Ioo a b ⊆ T := by
    intro s hs
    have haT : min 0 t - min ε₀ ε₁ / 2 ∈ T := by
      rcases le_total 0 t with h | h
      · apply hb0; rw [mem_ball, Real.dist_eq, min_eq_left h]
        rw [abs_of_neg (by linarith)]; linarith [min_le_left ε₀ ε₁]
      · apply hbt; rw [mem_ball, Real.dist_eq, min_eq_right h]
        rw [abs_of_neg (by linarith)]; linarith [min_le_right ε₀ ε₁]
    have hbT : max 0 t + min ε₀ ε₁ / 2 ∈ T := by
      rcases le_total 0 t with h | h
      · apply hbt; rw [mem_ball, Real.dist_eq, max_eq_right h]
        rw [abs_of_pos (by linarith)]; linarith [min_le_right ε₀ ε₁]
      · apply hb0; rw [mem_ball, Real.dist_eq, max_eq_left h]
        rw [abs_of_pos (by linarith)]; linarith [min_le_left ε₀ ε₁]
    exact hTc.out haT hbT ⟨hs.1.le, hs.2.le⟩
  have hta : t ∈ Ioo a b := ⟨by simp only [a]; linarith [min_le_right (0:ℝ) t],
    by simp only [b]; linarith [le_max_right (0:ℝ) t]⟩
  have h0a : (0 : ℝ) ∈ Ioo a b := ⟨by simp only [a]; linarith [min_le_left (0:ℝ) t],
    by simp only [b]; linarith [le_max_left (0:ℝ) t]⟩
  let γ : ℝ → F := fun s => w + s • e
  have hγ : IsMIntegralCurveOn (I := 𝓘(ℝ, F)) γ (fun x : F => (v x : TangentSpace 𝓘(ℝ, F) x)) (Ioo a b) := by
    intro s hs
    have hd : HasDerivAt γ e s := by
      have h1 := ((hasDerivAt_id s).smul_const e).const_add w
      simp only [id, one_smul] at h1
      exact h1
    have hvs : v (γ s) = e := hvS _ (hsub hs)
    change HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ (Ioo a b) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ s)))
    rw [hvs]
    exact (hasMFDerivAt_iff_hasFDerivAt.mpr hd.hasFDerivAt).hasMFDerivWithinAt
  have hcurve := curveAt_integralCurve (I := 𝓘(ℝ, F)) (fun x : F => (v x : TangentSpace 𝓘(ℝ, F) x))
    (exists_globalIntegralCurve_of_compactSupport (I := 𝓘(ℝ, F)) v
      (contMDiff_modelTangentSection_of_contDiff hv) hc) w
  have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0a
    ((contMDiff_modelTangentSection_of_contDiff hv).of_le (by norm_num))
    (hcurve.isMIntegralCurveOn _) hγ (by
      have h0c := curveAt_zero (I := 𝓘(ℝ, F)) (fun x : F => (v x : TangentSpace 𝓘(ℝ, F) x))
        (exists_globalIntegralCurve_of_compactSupport (I := 𝓘(ℝ, F)) v
          (contMDiff_modelTangentSection_of_contDiff hv) hc) w
      exact h0c.trans (by simp [γ]))
  exact heq hta

end VectorSpace

private theorem norm_sum_smul_orthonormal_le {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b : OrthonormalBasis (Fin n) ℝ F) (s : Finset (Fin n)) (w : F) :
    ‖∑ i ∈ s, ⟪b i, w⟫ • b i‖ ≤ ‖w‖ := by
  have hsum : ∀ t : Finset (Fin n),
      ‖∑ i ∈ t, ⟪b i, w⟫ • b i‖ ^ 2 = ∑ i ∈ t, ⟪b i, w⟫ ^ 2 := by
    intro t
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
      simp [sq]
    · intro j _ hji
      rw [inner_smul_left, inner_smul_right, b.orthonormal.2 hji.symm, mul_zero, mul_zero]
    · intro hni
      exact False.elim (hni hi)
  have hsq : ‖∑ i ∈ s, ⟪b i, w⟫ • b i‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [hsum s]
    calc
      ∑ i ∈ s, ⟪b i, w⟫ ^ 2
          ≤ ∑ i : Fin n, ⟪b i, w⟫ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun _ _ _ => sq_nonneg _)
      _ = ‖∑ i : Fin n, ⟪b i, w⟫ • b i‖ ^ 2 := (hsum Finset.univ).symm
      _ = ‖w‖ ^ 2 := by rw [b.sum_repr']
  nlinarith [norm_nonneg (∑ i ∈ s, ⟪b i, w⟫ • b i), norm_nonneg w]

section Section

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [I.Boundaryless] [J.Boundaryless] [IsManifold I ∞ M] [IsManifold J ∞ N]

private theorem exists_trivialization_of_related_family_of_section
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (f : M → N) (hf : ContMDiff I J ∞ f) (hreg : ∀ x, Surjective (mfderiv I J f x)) (y : N)
    (D : P → M ≃ₘ⟮I, I⟯ M) (d : P → N ≃ₘ⟮J, J⟯ N)
    (hD : ContMDiff (𝓘(ℝ, P).prod I) I ∞ (fun p : P × M ↦ D p.1 p.2))
    (hDi : ContMDiff (𝓘(ℝ, P).prod I) I ∞ (fun p : P × M ↦ (D p.1).symm p.2))
    (hrel : ∀ t x, f (D t x) = d t (f x))
    (Q : TopologicalSpace.Opens N) (hy : y ∈ Q) (σ : Q → P) (hσ : ContMDiff J 𝓘(ℝ, P) ∞ σ)
    (hσy : σ ⟨y, hy⟩ = 0) (hσright : ∀ z : Q, d (σ z) y = z.1)
    (hD0 : D 0 = Diffeomorph.refl I M ∞) :
    let _ := regularFiberChartedSpace f y hf (fun x _ ↦ hreg x)
    let U : TopologicalSpace.Opens M := ⟨f ⁻¹' Q, Q.isOpen.preimage hf.continuous⟩
    ∃ Θ : Diffeomorph
        (𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ).prod J) I
        ({x : M // f x = y} × Q) U ∞,
      (∀ p, f (Θ p).1 = p.2.1) ∧ (∀ x, (Θ (x, ⟨y, hy⟩)).1 = x.1) := by
  dsimp only
  let _ := regularFiberChartedSpace f y hf (fun x _ ↦ hreg x)
  let K := Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ
  let U : TopologicalSpace.Opens M := ⟨f ⁻¹' Q, Q.isOpen.preimage hf.continuous⟩
  have hreturn : ∀ z : U, f ((D (σ ⟨f z.1, z.2⟩)).symm z.1) = y := by
    intro z
    apply (d (σ ⟨f z.1, z.2⟩)).injective
    change d (σ ⟨f z.1, z.2⟩) (f ((D (σ ⟨f z.1, z.2⟩)).symm z.1)) =
      d (σ ⟨f z.1, z.2⟩) y
    rw [← hrel, Diffeomorph.apply_symm_apply, hσright]
  let forward : {x : M // f x = y} × Q → U := fun p ↦
    ⟨D (σ p.2) p.1.1, by
      change f (D (σ p.2) p.1.1) ∈ Q
      rw [hrel, p.1.2, hσright]
      exact p.2.2⟩
  let inverse : U → {x : M // f x = y} × Q := fun z ↦
    (⟨(D (σ ⟨f z.1, z.2⟩)).symm z.1, hreturn z⟩, ⟨f z.1, z.2⟩)
  have hover : ∀ p, f (forward p).1 = p.2.1 := by
    intro p
    change f (D (σ p.2) p.1.1) = p.2.1
    rw [hrel, p.1.2, hσright]
  have hleft : ∀ p, inverse (forward p) = p := by
    intro p
    have hz : (⟨f (forward p).1, (forward p).2⟩ : Q) = p.2 := Subtype.ext (hover p)
    apply Prod.ext
    · apply Subtype.ext
      change (D (σ ⟨f (forward p).1, (forward p).2⟩)).symm (D (σ p.2) p.1.1) = p.1.1
      rw [hz, Diffeomorph.symm_apply_apply]
    · exact hz
  have hright : ∀ z, forward (inverse z) = z := by
    intro z
    apply Subtype.ext
    exact (D (σ ⟨f z.1, z.2⟩)).apply_symm_apply z.1
  have hforward : ContMDiff (𝓘(ℝ, K).prod J) I ∞ forward := by
    apply (ContMDiff.subtypeVal_comp_iff U forward).mp
    exact hD.comp ((hσ.comp contMDiff_snd).prodMk
      ((contMDiff_regularFiberInclusion f y hf (fun x _ ↦ hreg x)).comp contMDiff_fst))
  have hheight : ContMDiff I J ∞ (fun z : U ↦ (⟨f z.1, z.2⟩ : Q)) := by
    apply (ContMDiff.subtypeVal_comp_iff Q _).mp
    exact hf.comp contMDiff_subtype_val
  have hinverse : ContMDiff I (𝓘(ℝ, K).prod J) ∞ inverse := by
    apply ContMDiff.prodMk _ hheight
    apply (contMDiff_regularFiber_iff f y hf (fun x _ ↦ hreg x) _).mpr
    exact hDi.comp ((hσ.comp hheight).prodMk contMDiff_subtype_val)
  let Θ : Diffeomorph (𝓘(ℝ, K).prod J) I ({x : M // f x = y} × Q) U ∞ :=
    { toEquiv := ⟨forward, inverse, hleft, hright⟩
      contMDiff_toFun := hforward
      contMDiff_invFun := hinverse }
  refine ⟨Θ, hover, ?_⟩
  intro x
  change D (σ ⟨y, hy⟩) x.1 = x.1
  rw [hσy, hD0]
  rfl

end Section

section Ball

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
theorem mem_normedBallOpens_iff {r : ℝ} {w : F} :
    w ∈ BallTrivialization.normedBallOpens (F := F) r ↔ ‖w‖ < r := by
  change w ∈ ball (0 : F) r ↔ _
  rw [mem_ball, dist_zero_right]

omit [NormedSpace ℝ F] in
theorem zero_mem_normedBallOpens {r : ℝ} (hr : 0 < r) :
    (0 : F) ∈ BallTrivialization.normedBallOpens (F := F) r :=
  mem_normedBallOpens_iff.mpr (by simpa using hr)

omit [NormedSpace ℝ F] in
theorem mem_normedBallInner_iff {r R : ℝ} {z : BallTrivialization.normedBallOpens (F := F) r} :
    z ∈ BallTrivialization.normedBallInner r R ↔ ‖(z : F)‖ < R := by
  change (z : F) ∈ ball (0 : F) R ↔ _
  rw [mem_ball, dist_zero_right]

end Ball

theorem exists_trivialization_over_normedBallInner_of_proper
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {r : ℝ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M]
    (f : M → BallTrivialization.normedBallOpens (F := F) r) (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hp : IsProperMap f)
    (hreg : ∀ x, Surjective (mfderiv I 𝓘(ℝ, F) f x))
    {R : ℝ} (hR : 0 < R) (hRr : R < r) :
    let y₀ : BallTrivialization.normedBallOpens (F := F) r := ⟨0, zero_mem_normedBallOpens (hR.trans hRr)⟩
    letI : ChartedSpace (Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)
        {x : M // f x = y₀} :=
      regularFiberChartedSpace f y₀ hf (fun x _ => hreg x)
    let U : TopologicalSpace.Opens M :=
      ⟨f ⁻¹' BallTrivialization.normedBallInner (F := F) r R,
        (BallTrivialization.normedBallInner (F := F) r R).isOpen.preimage hf.continuous⟩
    ∃ (hy : y₀ ∈ BallTrivialization.normedBallInner (F := F) r R) (Θ : Diffeomorph
        (𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ).prod 𝓘(ℝ, F)) I
        ({x : M // f x = y₀} × BallTrivialization.normedBallInner (F := F) r R) U ∞),
      (∀ p, f (Θ p).1 = p.2.1) ∧ (∀ x, (Θ (x, ⟨y₀, hy⟩)).1 = x.1) := by
  intro y₀
  dsimp only
  have hy : y₀ ∈ BallTrivialization.normedBallInner (F := F) r R :=
    mem_normedBallInner_iff.mpr (by simpa [y₀] using hR)
  let N := BallTrivialization.normedBallOpens (F := F) r
  let Q := BallTrivialization.normedBallInner (F := F) r R
  let n := Module.finrank ℝ F
  let ob : OrthonormalBasis (Fin n) ℝ F := stdOrthonormalBasis ℝ F
  let b : ContDiffBump (0 : F) :=
    { rIn := (2 * R + r) / 3, rOut := (R + 2 * r) / 3,
      rIn_pos := by linarith, rIn_lt_rOut := by linarith }
  let e : Fin n → F := fun i => ob i
  let V : Fin n → F → F := fun i w => b w • e i
  have hV : ∀ i, ContDiff ℝ ∞ (V i) := fun i => b.contDiff.smul contDiff_const
  have hVc : ∀ i, HasCompactSupport (V i) := fun i => b.hasCompactSupport.smul_right
  have hVS : ∀ i, ∀ w ∈ ball (0 : F) ((2 * R + r) / 3), V i w = e i := by
    intro i w hw
    simp only [V, b.one_of_mem_closedBall (ball_subset_closedBall hw), one_smul]
  let Z : Fin n → (z : N) → TangentSpace 𝓘(ℝ, F) z := fun i z => V i z.1
  have hZ : ∀ i, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F).tangent ∞
      (fun z : N => (⟨z, Z i z⟩ : TangentBundle 𝓘(ℝ, F) N)) := fun i =>
    DifferentialGeometry.VectorField.contMDiff_restrict N
      (contMDiff_modelTangentSection_of_contDiff (hV i)).contMDiffOn
  have hZc : ∀ i, IsCompact (tsupport (Z i)) := by
    intro i
    have hsub : tsupport (V i) ⊆ (N : Set F) := by
      intro w hw
      have hw' : w ∈ tsupport b := tsupport_smul_subset_left _ _ hw
      rw [b.tsupport_eq, mem_closedBall, dist_zero_right] at hw'
      change ‖w‖ ≤ (R + 2 * r) / 3 at hw'
      exact mem_normedBallOpens_iff.mpr (by linarith)
    have hK : IsCompact (Subtype.val ⁻¹' tsupport (V i) : Set N) := by
      rw [Subtype.isCompact_iff, Set.image_preimage_eq_inter_range, Subtype.range_coe_subtype]
      have heq : tsupport (V i) ∩ {x | x ∈ N} = tsupport (V i) :=
        inter_eq_left.mpr (fun w hw => hsub hw)
      rw [heq]
      exact hVc i
    exact hK.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_comp_subset_preimage (V i) continuous_subtype_val)
  have hlift := fun i => Ehresmann.exists_compactlySupported_relatedFlow_of_surjective f hp hf hreg
    (Z i) (hZ i) (hZc i)
  choose X hXc hrelX hsuppX hflow using hlift
  let d : Fin n → ℝ → N ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ N :=
    fun i => Ehresmann.compactSupportFlowDiffeomorph (Z i) (hZ i) (hZc i)
  let D : Fin n → ℝ → M ≃ₘ⟮I, I⟯ M := fun i =>
    Ehresmann.compactSupportFlowDiffeomorph (X i) (X i).contMDiff (hXc i)
  have hbase : ∀ i t (z : N), (d i t z : F) =
      Ehresmann.compactSupportFlowDiffeomorph (I := 𝓘(ℝ, F)) (V i)
        (contMDiff_modelTangentSection_of_contDiff (hV i)) (hVc i) t z.1 := by
    intro i t z
    exact Ehresmann.compactSupportFlowDiffeomorph_map_of_mfderiv_eq (Subtype.val : N → F)
      contMDiff_subtype_val (Z i) (hZ i) (hZc i) (V i)
      (contMDiff_modelTangentSection_of_contDiff (hV i)) (hVc i)
      (fun z => DifferentialGeometry.mfderiv_subtype_val_apply
        (I := 𝓘(ℝ, F)) N z (Z i z)) t z
  have htrans : ∀ i t (z : N), ‖(z : F)‖ < (2 * R + r) / 3 →
      ‖(z : F) + t • e i‖ < (2 * R + r) / 3 →
      (d i t z : F) = z + t • e i := by
    intro i t z hz hzt
    rw [hbase]
    exact compactSupportFlowDiffeomorph_eq_add_smul (hV i) (hVc i) isOpen_ball (convex_ball _ _)
      (hVS i) (by rwa [mem_ball, dist_zero_right]) (by rwa [mem_ball, dist_zero_right])
  let l : List (Fin n) := List.finRange n
  let Dl : (Fin n → ℝ) → M ≃ₘ⟮I, I⟯ M := diffeomorphList D l
  let dl : (Fin n → ℝ) → N ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ N := diffeomorphList d l
  have hDj : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M => D i p.1 p.2) := fun i =>
    contMDiff_globalFlow_joint_of_compactSupport (X i) (X i).contMDiff (hXc i)
  have hDji : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M => (D i p.1).symm p.2) :=
    fun i => (hDj i).comp (contMDiff_fst.neg.prodMk contMDiff_snd)
  have hrelated : ∀ (l : List (Fin n)) (t : Fin n → ℝ) (x : M),
      f (diffeomorphList D l t x) = diffeomorphList d l t (f x) := by
    intro l t
    induction l with
    | nil => exact fun _ => rfl
    | cons i l ih =>
      intro x
      change f (diffeomorphList D l t (D i (t i) x)) =
        diffeomorphList d l t (d i (t i) (f x))
      rw [ih, hflow]
  have htranslate : ∀ (l : List (Fin n)), l.Nodup → ∀ t (z : N),
      (∀ s : Finset (Fin n), s ⊆ l.toFinset →
        ‖(z : F) + ∑ i ∈ s, t i • e i‖ < (2 * R + r) / 3) →
      (diffeomorphList d l t z : F) =
        (z : F) + ∑ i ∈ l.toFinset, t i • e i := by
    intro l hl
    induction l with
    | nil =>
      intro t z _
      simp [diffeomorphList]
    | cons i l ih =>
      intro t z H
      have hnot : i ∉ l := (List.nodup_cons.mp hl).1
      have hl' : l.Nodup := (List.nodup_cons.mp hl).2
      have hz1 : ‖(z : F)‖ < (2 * R + r) / 3 := by
        simpa using H ∅ (by simp)
      have hz2 : ‖(z : F) + t i • e i‖ < (2 * R + r) / 3 := by
        simpa using H (insert i ∅) (by
          intro x hx
          rw [List.toFinset_cons]
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact Finset.mem_insert_self _ _
          · exfalso; simp at hx)
      have hztrans := htrans i (t i) z hz1 hz2
      have htail : ∀ s : Finset (Fin n), s ⊆ l.toFinset →
          ‖(d i (t i) z : F) + ∑ j ∈ s, t j • e j‖ <
            (2 * R + r) / 3 := by
        intro s hs
        have his : i ∉ s := fun h => hnot (List.mem_toFinset.mp (hs h))
        have hset : insert i s ⊆ (i :: l).toFinset := by
          intro x hx
          rw [List.toFinset_cons]
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hs hx)
        have hH := H (insert i s) hset
        rw [Finset.sum_insert his] at hH
        rw [hztrans]
        convert hH using 2
        abel
      have hih := ih hl' t (d i (t i) z) htail
      calc
        (diffeomorphList d (i :: l) t z : F)
            = (diffeomorphList d l t (d i (t i) z) : F) := by
              simp [diffeomorphList]
        _ = (d i (t i) z : F) + ∑ j ∈ l.toFinset, t j • e j := hih
        _ = ((z : F) + t i • e i) + ∑ j ∈ l.toFinset, t j • e j := by rw [hztrans]
        _ = (z : F) + ∑ j ∈ (i :: l).toFinset, t j • e j := by
          rw [List.toFinset_cons, Finset.sum_insert (by simpa [List.mem_toFinset] using hnot)]
          abel
  let σ : Q → (Fin n → ℝ) := fun z i => ⟪e i, (z : F)⟫
  have hσ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Fin n → ℝ) ∞ σ := by
    have hcd : ContDiff ℝ ∞ (fun w : F => fun i : Fin n => ⟪e i, w⟫) :=
      contDiff_pi.mpr (fun i => (innerSL ℝ (e i)).contDiff)
    exact hcd.contMDiff.comp (contMDiff_subtype_val.comp contMDiff_subtype_val)
  have hσy : σ ⟨y₀, hy⟩ = 0 := by
    ext i
    simp [σ, y₀]
  have hσright : ∀ z : Q, dl (σ z) y₀ = z.1 := by
    intro z
    apply Subtype.ext
    have hzR : ‖(z : F)‖ < R := mem_normedBallInner_iff.mp z.2
    have hth : ‖(z : F)‖ < (2 * R + r) / 3 := by linarith
    have H : ∀ s : Finset (Fin n), s ⊆ l.toFinset →
        ‖(y₀ : F) + ∑ i ∈ s, σ z i • e i‖ < (2 * R + r) / 3 := by
      intro s _
      have hnorm := norm_sum_smul_orthonormal_le ob s (z : F)
      simpa [σ, e, y₀] using lt_of_le_of_lt hnorm hth
    have hmain := htranslate l (List.nodup_finRange n) (σ z) y₀ H
    rw [hmain]
    have hfin : l.toFinset = Finset.univ := by
      ext i
      simp [l]
    rw [hfin]
    have hrepr : (z : F) = ∑ i, ⟪ob i, (z : F)⟫ • ob i := (ob.sum_repr' (z : F)).symm
    simpa [σ, e, y₀] using hrepr.symm
  have hD0 : Dl 0 = Diffeomorph.refl I M ∞ :=
    diffeomorphList_zero D (fun i => Ehresmann.compactSupportFlowDiffeomorph_zero (X i) (X i).contMDiff
      (hXc i)) l
  exact ⟨hy, exists_trivialization_of_related_family_of_section f hf hreg y₀ Dl dl
    (contMDiff_diffeomorphList D hDj l) (contMDiff_diffeomorphList_symm D hDji l)
    (hrelated l) Q hy σ hσ hσy hσright hD0⟩

private noncomputable def innerBallEquiv (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r R : ℝ) (hRr : R < r) :
    BallTrivialization.normedBallInner (F := F) r R ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ BallTrivialization.normedBallOpens (F := F) R where
  toEquiv :=
    { toFun := fun z => ⟨z.1.1, z.2⟩
      invFun := fun w => ⟨⟨w.1, mem_normedBallOpens_iff.mpr
        ((mem_normedBallOpens_iff.mp w.2).trans hRr)⟩, w.2⟩
      left_inv := fun z => Subtype.ext (Subtype.ext rfl)
      right_inv := fun w => Subtype.ext rfl }
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff (BallTrivialization.normedBallOpens (F := F) R)
      (fun z : BallTrivialization.normedBallInner (F := F) r R => (⟨z.1.1, z.2⟩ : BallTrivialization.normedBallOpens (F := F) R))).mp
    exact (contMDiff_subtype_val (U := BallTrivialization.normedBallOpens (F := F) r)).comp
      (contMDiff_subtype_val (U := BallTrivialization.normedBallInner (F := F) r R))
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff (BallTrivialization.normedBallInner (F := F) r R)
      (fun w : BallTrivialization.normedBallOpens (F := F) R =>
        (⟨⟨w.1, mem_normedBallOpens_iff.mpr
          ((mem_normedBallOpens_iff.mp w.2).trans hRr)⟩, w.2⟩ :
            BallTrivialization.normedBallInner (F := F) r R))).mp
    apply (ContMDiff.subtypeVal_comp_iff (BallTrivialization.normedBallOpens (F := F) r)
      (fun w : BallTrivialization.normedBallOpens (F := F) R =>
        (⟨w.1, mem_normedBallOpens_iff.mpr
          ((mem_normedBallOpens_iff.mp w.2).trans hRr)⟩ : BallTrivialization.normedBallOpens (F := F) r))).mp
    exact contMDiff_subtype_val

theorem exists_trivialization_over_ball_of_proper
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {r : ℝ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M]
    (f : M → BallTrivialization.normedBallOpens (F := F) r)
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (hp : IsProperMap f)
    (hreg : ∀ x, Surjective (mfderiv I 𝓘(ℝ, F) f x))
    {R : ℝ} (hR : 0 < R) (hRr : R < r) :
    let y₀ : BallTrivialization.normedBallOpens (F := F) r := ⟨0, zero_mem_normedBallOpens (hR.trans hRr)⟩
    letI : ChartedSpace (Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)
        {x : M // f x = y₀} :=
      regularFiberChartedSpace f y₀ hf (fun x _ => hreg x)
    let U : TopologicalSpace.Opens M :=
      ⟨f ⁻¹' (Subtype.val ⁻¹' (BallTrivialization.normedBallOpens (F := F) R : Set F)),
        (BallTrivialization.normedBallOpens (F := F) R).isOpen.preimage (continuous_subtype_val.comp hf.continuous)⟩
    ∃ Θ : Diffeomorph
        (𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ).prod 𝓘(ℝ, F)) I
        ({x : M // f x = y₀} × BallTrivialization.normedBallOpens (F := F) R) U ∞,
      (∀ p, f (Θ p).1 = p.2.1) ∧
        ∀ x, (Θ (x, ⟨0, zero_mem_normedBallOpens (r := R) hR⟩)).1 = x.1 := by
  let y0 : BallTrivialization.normedBallOpens (F := F) r := ⟨0, zero_mem_normedBallOpens (hR.trans hRr)⟩
  let _ : ChartedSpace (Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ) {x : M // f x = y0} :=
    regularFiberChartedSpace f y0 hf (fun x _ => hreg x)
  obtain ⟨hy, Θ, hproj, hzero⟩ :=
    exists_trivialization_over_normedBallInner_of_proper f hf hp hreg hR hRr
  let e := innerBallEquiv F r R hRr
  let Ψ : Diffeomorph
      (𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ).prod 𝓘(ℝ, F))
      (𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ).prod 𝓘(ℝ, F))
      ({x : M // f x = y0} × BallTrivialization.normedBallOpens (F := F) R)
      ({x : M // f x = y0} × BallTrivialization.normedBallInner (F := F) r R) ∞ :=
    Diffeomorph.prodCongr (Diffeomorph.refl _ _ ∞) e.symm
  refine ⟨Ψ.trans Θ, ?_, ?_⟩
  · intro p
    change ((f (Θ (Ψ p)).1 : BallTrivialization.normedBallOpens (F := F) r) : F) = p.2.1
    have hval : (((e.symm p.2 : BallTrivialization.normedBallInner (F := F) r R).1 :
        BallTrivialization.normedBallOpens (F := F) r) : F) = p.2.1 := rfl
    simpa [Ψ, hval] using
      congrArg (fun z : BallTrivialization.normedBallOpens (F := F) r => (z : F)) (hproj (Ψ p))
  · intro x
    let z0 : BallTrivialization.normedBallOpens (F := F) R := ⟨0, zero_mem_normedBallOpens (r := R) hR⟩
    let a : BallTrivialization.normedBallInner (F := F) r R := ⟨y0, hy⟩
    have hzero0 : e a = z0 := by
      ext
      rfl
    have hsymm : e.symm z0 = a := by
      rw [← hzero0, Diffeomorph.symm_apply_apply]
    change ((Θ (Ψ (x, z0))).1 : M) = x.1
    simpa [Ψ, hsymm, a, z0] using hzero x

end DifferentialGeometry.Topology.FiberBundle

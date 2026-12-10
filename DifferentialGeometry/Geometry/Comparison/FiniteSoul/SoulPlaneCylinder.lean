module

public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.BandProduct
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.ClosedGeodesicNormal
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.ShapeLocal
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.TransverseShiftNormalExists
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import DifferentialGeometry.Geometry.Curve.NormalField
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.Sequences.EventualDiagonal
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.ClosedGeodesicTubeApplications
public import DifferentialGeometry.Geometry.Geodesic.FiniteMetric.Speed
public import DifferentialGeometry.Topology.Manifold.Orientation
public import DifferentialGeometry.Topology.VectorBundle.Orientation.BasisContinuity
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem linearIndependent_pair_of_orthonormal {B : E →L[ℝ] E →L[ℝ] ℝ} {U N : E}
    (hU : B U U = 1) (hN : B N N = 1) (hNU : B N U = 0) (hUN : B U N = 0) :
    LinearIndependent ℝ ![U, N] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 := congrArg (fun z => B z U) hst
  have h2 := congrArg (fun z => B z N) hst
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, map_zero, zero_apply, hU, hN,
    hNU, hUN] at h1 h2
  constructor <;> linarith

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem holonomy_eq_one_of_orientation
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 1 ≤ r) (hdom : g.geodesicFlowDomain = univ) (hdim : Module.finrank ℝ E = 2)
    (p : TangentBundle I M) {ℓ : ℝ} (hunit : g.inner p.proj p.snd p.snd = 1)
    (hper : g.geodesicFlow p ℓ = p) {ν : ℝ → E}
    (hν : Continuous (fun t => (⟨(g.geodesicFlow p t).proj, ν t⟩ : TangentBundle I M)))
    (hνunit : ∀ t, g.inner (g.geodesicFlow p t).proj (ν t) (ν t) = 1)
    (hνperp : ∀ t, g.inner (g.geodesicFlow p t).proj (ν t) (g.geodesicFlow p t).snd = 0)
    (o : DifferentialGeometry.ManifoldOrientation I M 2) {σ : ℤˣ}
    (hσ : ∀ t, ν (t + ℓ) = ((σ : ℤ) : ℝ) • ν t) : σ = 1 := by
  have hmem : ∀ q : TangentBundle I M × ℝ, q ∈ g.geodesicFlowDomain := fun q => by
    rw [hdom]; exact mem_univ q
  set γ : ℝ → M := fun t => (g.geodesicFlow p t).proj with hγ
  set U : ℝ → E := fun t => (g.geodesicFlow p t).snd with hU
  have hflc : Continuous fun t => g.geodesicFlow p t := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hin : ContMDiff 𝓘(ℝ, ℝ) (I.tangent.prod 𝓘(ℝ, ℝ)) ∞ (fun s : ℝ => (p, s)) :=
      contMDiff_const.prodMk contMDiff_id
    exact (((g.contMDiffOn_geodesicFlow hr).contMDiffAt
      ((g.isOpen_geodesicFlowDomain hr).mem_nhds (hmem _))).comp t
      ((hin t).of_le (by exact_mod_cast le_top))).continuousAt
  have hγc : Continuous γ :=
    (FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).comp hflc
  have hli : ∀ t, LinearIndependent ℝ ![U t, ν t] := by
    intro t
    set B : E →L[ℝ] E →L[ℝ] ℝ := g.inner (γ t) with hB
    have h1 : B (U t) (U t) = 1 := by
      change g.inner (g.geodesicFlow p t).proj (g.geodesicFlow p t).snd
        (g.geodesicFlow p t).snd = 1
      rw [g.inner_geodesicFlow_eq hr p t (hmem _), hunit]
    have h2 : B (ν t) (ν t) = 1 := hνunit t
    have h3 : B (ν t) (U t) = 0 := hνperp t
    have h4 : B (U t) (ν t) = 0 := (g.symm _ _ _).trans (hνperp t)
    exact linearIndependent_pair_of_orthonormal h1 h2 h3 h4
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ E := by rw [hdim, Fintype.card_fin]
  set b : ℝ → Module.Basis (Fin 2) ℝ E := fun t =>
    basisOfLinearIndependentOfCardEqFinrank (hli t) hcard with hb
  have hbapp : ∀ t i, b t i = ![U t, ν t] i := fun t i => by
    simp only [hb, coe_basisOfLinearIndependentOfCardEqFinrank]
  set s : ℝ → Prop := fun t => (b t).orientation = (o.orientation (γ t) : Orientation ℝ E (Fin 2))
    with hs
  have hloc : ∀ t₀, ∀ᶠ t in 𝓝 t₀, s t = s t₀ := by
    intro t₀
    set x₀ := γ t₀ with hx₀def
    set T := trivializationAt E (TangentSpace I : M → Type _) x₀ with hT
    have hx₀ : x₀ ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    obtain ⟨V, hVo, hx₀V, hVsub, hconst⟩ := o.locally_constant x₀ x₀ hx₀
    set X : Set ℝ := γ ⁻¹' V with hX
    have hXo : IsOpen X := hVo.preimage hγc
    have ht₀X : t₀ ∈ X := hx₀V
    let L : X → (E ≃ₗ[ℝ] E) := fun t =>
      DifferentialGeometry.tangentChartEquiv I M x₀ (γ t) (hVsub t.2)
    let c : X → Module.Basis (Fin 2) ℝ E := fun t => (b t).map (L t)
    have hcapp : ∀ (t : X) (i : Fin 2), c t i =
        (T (⟨γ t, ![U t, ν t] i⟩ : TangentBundle I M)).2 := by
      intro t i
      change L t (b t i) = _
      rw [hbapp]
      exact Trivialization.linearEquivAt_apply (R := ℝ) T (γ t) (hVsub t.2) _
    have hcvec : ∀ i, Continuous fun t : X => c t i := by
      intro i
      have hcurve : Continuous fun t : X => (⟨γ t, ![U t, ν t] i⟩ : TangentBundle I M) := by
        fin_cases i
        · exact hflc.comp continuous_subtype_val
        · exact hν.comp continuous_subtype_val
      have hT : Continuous fun t : X => T (⟨γ t, ![U t, ν t] i⟩ : TangentBundle I M) :=
        T.continuousOn.comp_continuous hcurve fun t => by
          rw [T.mem_source]; exact hVsub t.2
      exact (continuous_snd.comp hT).congr fun t => (hcapp t i).symm
    let _ := DifferentialGeometry.Topology.Orientation.VectorBundle.orientationTopology (V := E) (n := 2)
    have hdisc : DiscreteTopology (Orientation ℝ E (Fin 2)) := ⟨rfl⟩
    have hcc := DifferentialGeometry.Topology.Orientation.VectorBundle.continuous_basis_orientation hdim c hcvec
    set t₀' : X := ⟨t₀, ht₀X⟩ with ht₀'
    set W : Set X := (fun t => (c t).orientation) ⁻¹' {(c t₀').orientation} with hW
    have hWo : IsOpen W := hcc.isOpen_preimage _ (isOpen_discrete _)
    have hWℝ : IsOpen (Subtype.val '' W) := hXo.isOpenMap_subtype_val W hWo
    filter_upwards [hWℝ.mem_nhds ⟨t₀', rfl, rfl⟩] with t ht
    obtain ⟨t', ht'W, rfl⟩ := ht
    have hread : ∀ t'' : X, s t'' = ((c t'').orientation =
        Orientation.map (Fin 2) (DifferentialGeometry.tangentChartEquiv I M x₀ x₀ hx₀)
          (o.orientation x₀)) := by
      intro t''
      rw [← hconst (γ t'') t''.2]
      apply propext
      change (b t'').orientation = (o.orientation (γ t'') : Orientation ℝ E (Fin 2)) ↔ _
      rw [Module.Basis.orientation_map]
      exact (Orientation.map (Fin 2) (L t'')).injective.eq_iff.symm
    have h1 := hread t'
    have h2 := hread t₀'
    have hcw : (c t').orientation = (c t₀').orientation := ht'W
    rw [h1, h2, hcw]
  have hlc : IsLocallyConstant s := (IsLocallyConstant.iff_eventually_eq s).mpr hloc
  have hsℓ : s ℓ = s 0 := hlc.apply_eq_of_preconnectedSpace ℓ 0
  have hP : g.geodesicFlow p ℓ = g.geodesicFlow p 0 := by
    rw [g.geodesicFlow_zero hr]; exact hper
  have hγℓ : γ ℓ = γ 0 := congrArg Bundle.TotalSpace.proj hP
  have hUℓ : U ℓ = U 0 := congrArg (fun q : TangentBundle I M => (q.snd : E)) hP
  have hνℓ : ν ℓ = ((σ : ℤ) : ℝ) • ν 0 := by simpa using hσ 0
  have hoℓ : (o.orientation (γ ℓ) : Orientation ℝ E (Fin 2)) = o.orientation (γ 0) := by
    have key : ∀ x y : M, x = y →
        (o.orientation x : Orientation ℝ E (Fin 2)) = o.orientation y := by
      rintro x y rfl; rfl
    exact key _ _ hγℓ
  rcases Int.units_eq_one_or σ with h | h
  · exact h
  exfalso
  rw [h] at hνℓ
  have hbℓ : b ℓ = (b 0).unitsSMul (Function.update 1 1 (-1)) := by
    apply Module.Basis.eq_of_apply_eq
    intro i
    rw [Module.Basis.unitsSMul_apply, hbapp, hbapp]
    fin_cases i
    · simp [hUℓ]
    · simp [hνℓ]
  have hor : (b ℓ).orientation = -(b 0).orientation := by
    rw [hbℓ, Module.Basis.orientation_neg_single]
  have hs0 : s ℓ ↔ s 0 := by rw [hsℓ]
  change (b ℓ).orientation = (o.orientation (γ ℓ) : Orientation ℝ E (Fin 2)) ↔
    (b 0).orientation = (o.orientation (γ 0) : Orientation ℝ E (Fin 2)) at hs0
  rw [hor, hoℓ] at hs0
  set O₀ : Orientation ℝ E (Fin 2) := o.orientation (γ 0) with hO₀
  rcases (b 0).orientation_eq_or_eq_neg O₀ with h0 | h0
  · have h' := hs0.mpr h0.symm
    rw [← h0] at h'
    exact Module.Ray.ne_neg_self O₀ h'.symm
  · have h' := hs0.mp h0.symm
    rw [h'] at h0
    exact Module.Ray.ne_neg_self O₀ h0

end DifferentialGeometry.Geometry.Comparison.FiniteSoul
end

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

theorem holonomyPow_one_left (k : ℤ) : holonomyPow 1 k = 1 := by
  simp [holonomyPow]

namespace NormalLineBundle

def toCylinder : NormalLineBundle 1 → AddCircle (1 : ℝ) × ℝ :=
  Quotient.lift (fun z : NormalCover 1 =>
    (((NormalCover.time 1 z : ℝ) : AddCircle (1 : ℝ)), NormalCover.fiber 1 z)) (by
    intro a b hab
    obtain ⟨n, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hab)
    change (((NormalCover.time 1 (n • b) : ℝ) : AddCircle (1 : ℝ)), NormalCover.fiber 1 (n • b)) =
      (((NormalCover.time 1 b : ℝ) : AddCircle (1 : ℝ)), NormalCover.fiber 1 b)
    rw [NormalCover.smul_def, NormalCover.time_mk, NormalCover.fiber_mk, holonomyPow_one_left,
      one_mul, AddCircle.coe_add]
    congr 1
    rw [add_eq_left, AddCircle.coe_eq_zero_iff]
    exact ⟨Multiplicative.toAdd n, by simp⟩)

@[simp] theorem toCylinder_mk (t h : ℝ) : toCylinder (mk 1 t h) = ((t : AddCircle (1 : ℝ)), h) :=
  rfl

theorem continuous_toCylinder : Continuous toCylinder :=
  Continuous.quotient_lift
    ((continuous_quotient_mk'.comp (NormalCover.continuous_time 1)).prodMk
      (NormalCover.continuous_fiber 1)) _

theorem bijective_toCylinder : Function.Bijective toCylinder := by
  constructor
  · intro q q' hqq'
    obtain ⟨t, -, h, rfl⟩ := exists_mk_eq 1 q
    obtain ⟨t', -, h', rfl⟩ := exists_mk_eq 1 q'
    rw [toCylinder_mk, toCylinder_mk, Prod.mk.injEq] at hqq'
    obtain ⟨h1, h2⟩ := hqq'
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp h1)
    rw [mk_eq_mk_iff]
    refine ⟨k, ?_, by rw [holonomyPow_one_left, one_mul, h2]⟩
    rw [zsmul_eq_mul, mul_one] at hk
    linarith
  · rintro ⟨c, h⟩
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective c
    exact ⟨mk 1 t h, rfl⟩

theorem isOpenMap_toCylinder : IsOpenMap toCylinder := by
  intro W hW
  have hpre : IsOpen ((fun p : ℝ × ℝ => mk 1 p.1 p.2) ⁻¹' W) := hW.preimage (continuous_mk 1)
  have hopen : IsOpenMap (fun p : ℝ × ℝ => ((p.1 : AddCircle (1 : ℝ)), p.2)) :=
    (QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1 : ℝ))).prodMap IsOpenMap.id
  convert hopen _ hpre using 1
  ext ⟨c, h⟩
  constructor
  · rintro ⟨q, hq, hqc⟩
    obtain ⟨t, -, h', rfl⟩ := exists_mk_eq 1 q
    exact ⟨(t, h'), hq, hqc⟩
  · rintro ⟨⟨t, h'⟩, hq, hqc⟩
    exact ⟨mk 1 t h', hq, hqc⟩

def toCylinderHomeomorph : NormalLineBundle 1 ≃ₜ AddCircle (1 : ℝ) × ℝ :=
  (Equiv.ofBijective toCylinder bijective_toCylinder).toHomeomorphOfContinuousOpen
    continuous_toCylinder isOpenMap_toCylinder

@[simp] theorem toCylinderHomeomorph_apply (q : NormalLineBundle 1) :
    toCylinderHomeomorph q = toCylinder q := rfl

theorem fiberAbs_eq_abs_toCylinder (q : NormalLineBundle 1) : fiberAbs 1 q = |(toCylinder q).2| := by
  obtain ⟨t, -, h, rfl⟩ := exists_mk_eq 1 q
  rfl

end NormalLineBundle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem exists_closedGeodesic_cylinderTube_of_orientation [CompleteSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hdim : Module.finrank ℝ E = 2) (p : TangentBundle I M) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hunit : g.inner p.proj p.snd p.snd = 1) (hper : g.geodesicFlow p ℓ = p)
    (hinj : InjOn (fun t => (g.geodesicFlow p t).proj) (Ico 0 ℓ)) {ν : ℝ → E}
    (hν : Continuous (fun t => (⟨(g.geodesicFlow p t).proj, ν t⟩ : TangentBundle I M)))
    (hνunit : ∀ t, g.inner (g.geodesicFlow p t).proj (ν t) (ν t) = 1)
    (hνperp : ∀ t, g.inner (g.geodesicFlow p t).proj (ν t) (g.geodesicFlow p t).snd = 0)
    (o : DifferentialGeometry.ManifoldOrientation I M 2) :
    (∀ t, ν (t + ℓ) = ν t) ∧ ∃ ε > 0, ∃ F : AddCircle (1 : ℝ) × ℝ → M,
      (∀ t h : ℝ, F ((t : AddCircle (1 : ℝ)), h) =
        g.expMap (⟨(g.geodesicFlow p (ℓ * t)).proj, h • ν (ℓ * t)⟩ : TangentBundle I M)) ∧
      (∀ q : AddCircle (1 : ℝ) × ℝ, |q.2| < ε →
        infDist (F q) (range fun t => (g.geodesicFlow p t).proj) = |q.2|) ∧
      ∃ e : ({q : AddCircle (1 : ℝ) × ℝ | |q.2| < ε} : Set (AddCircle (1 : ℝ) × ℝ)) ≃ₜ
          ({y | infDist y (range fun t => (g.geodesicFlow p t).proj) < ε} : Set M),
        ∀ q, (e q : M) = F q := by
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  have hdom := g.geodesicFlowDomain_eq_univ hr hnorm
  obtain ⟨σ, hσ, ε, hε, F, hFexp, -, hcal, e, he⟩ :=
    exists_closedGeodesic_normalTube_homeomorph g hr hnorm hdim p hℓ hunit hper hinj hν hνunit
      hνperp
  have hσ1 := holonomy_eq_one_of_orientation g hr1 hdom hdim p hunit hper hν hνunit hνperp o hσ
  subst hσ1
  set φ := NormalLineBundle.toCylinderHomeomorph with hφ
  have hφabs : ∀ q, NormalLineBundle.fiberAbs 1 q = |(φ q).2| := fun q =>
    NormalLineBundle.fiberAbs_eq_abs_toCylinder q
  refine ⟨fun t => by simpa using hσ t, ε, hε, F ∘ φ.symm, fun t h => ?_, fun q hq => ?_,
    ((φ.subtype (p := fun q => q ∈ {q : NormalLineBundle 1 | NormalLineBundle.fiberAbs 1 q < ε})
      (q := fun c => c ∈ {c : AddCircle (1 : ℝ) × ℝ | |c.2| < ε})
      (fun q => by simp only [mem_ofPred_eq, hφabs])).symm.trans e), fun q => ?_⟩
  · have hq : φ.symm ((t : AddCircle (1 : ℝ)), h) = NormalLineBundle.mk 1 t h := by
      rw [Homeomorph.symm_apply_eq]
      rfl
    simp only [Function.comp_apply, hq]
    exact hFexp t h
  · simp only [Function.comp_apply]
    have hq' : NormalLineBundle.fiberAbs 1 (φ.symm q) < ε := by
      rw [hφabs, Homeomorph.apply_symm_apply]; exact hq
    rw [hcal _ hq', hφabs, Homeomorph.apply_symm_apply]
  · rw [Homeomorph.trans_apply, he]
    rfl

end DifferentialGeometry.Geometry.Comparison.FiniteSoul
end

set_option autoImplicit false

noncomputable section

open Set Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

section Glue

variable {P M : Type*} [TopologicalSpace P] [TopologicalSpace M] {ρ : P → ℝ} {η : M → ℝ}
  {a ε : ℝ}

theorem exists_continuous_tube_halfBand_glue (hρ : Continuous ρ) (haε : a < ε)
    (T : {p // ρ p < ε} → M) (hT : Continuous T)
    (L : {p // ρ p = a} → {y // η y = a}) (hL : Continuous L)
    (hLT : ∀ z : {p // ρ p = a}, (L z : M) = T ⟨z, by rw [z.2]; exact haε⟩)
    (eP : ({p // ρ p = a} × Ici a) ≃ₜ {p // ρ p ∈ Ici a}) (heP : ∀ z, ρ (eP z) = z.2)
    (heP0 : ∀ z, (eP (z, ⟨a, self_mem_Ici⟩) : P) = z)
    (eM : ({y // η y = a} × Ici a) → {y // η y ∈ Ici a}) (heM : Continuous eM)
    (heM0 : ∀ z, (eM (z, ⟨a, self_mem_Ici⟩) : M) = z) :
    ∃ F : P → M, Continuous F ∧ (∀ p (hp : ρ p < ε), ρ p ≤ a → F p = T ⟨p, hp⟩) ∧
      ∀ z s, F (eP (z, s)) = eM (L z, s) := by
  classical
  set G₀ : {p // ρ p ∈ Ici a} → M := fun q => (eM (L (eP.symm q).1, (eP.symm q).2) : M) with hG₀
  have hG₀c : Continuous G₀ :=
    continuous_subtype_val.comp (heM.comp
      ((hL.comp (continuous_fst.comp eP.symm.continuous)).prodMk
        (continuous_snd.comp eP.symm.continuous)))
  set Tt : P → M := fun p => if h : ρ p < ε then T ⟨p, h⟩
    else G₀ ⟨p, show a ≤ ρ p from (haε.trans_le (not_lt.mp h)).le⟩ with hTt
  set Gt : P → M := fun p => if h : a ≤ ρ p then G₀ ⟨p, h⟩
    else T ⟨p, (not_le.mp h).trans haε⟩ with hGt
  have hTtc : ContinuousOn Tt {p | ρ p ≤ a} := by
    have h1 : ContinuousOn Tt {p | ρ p < ε} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have he : ({p | ρ p < ε}.domRestrict Tt) = fun q => T ⟨q.1, q.2⟩ :=
        funext fun q => dite_eq_left q.2
      rw [he]
      exact hT.comp (continuous_subtype_val.subtype_mk _)
    exact h1.mono fun p hp => lt_of_le_of_lt hp haε
  have hGtc : ContinuousOn Gt {p | a ≤ ρ p} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : ({p | a ≤ ρ p}.domRestrict Gt) = fun q => G₀ ⟨q.1, q.2⟩ :=
      funext fun q => dite_eq_left q.2
    rw [he]
    exact hG₀c.comp (continuous_subtype_val.subtype_mk _)
  have hG₀lev : ∀ p (h : a ≤ ρ p) (hp : ρ p < ε), ρ p = a → G₀ ⟨p, h⟩ = T ⟨p, hp⟩ := by
    intro p h hp hpa
    set w := eP.symm ⟨p, h⟩ with hw
    have hew : eP w = ⟨p, h⟩ := eP.apply_symm_apply _
    have hw2 : w.2 = ⟨a, self_mem_Ici⟩ := by
      apply Subtype.ext
      have := heP w
      rw [hew] at this
      change ρ p = (w.2 : ℝ) at this
      rw [← this, hpa]
    have hw1 : ((w.1 : P)) = p := by
      have h2 : w = (w.1, ⟨a, self_mem_Ici⟩) := Prod.ext rfl hw2
      have h3 := heP0 w.1
      rw [← h2, hew] at h3
      exact h3.symm
    change (eM (L w.1, w.2) : M) = T ⟨p, hp⟩
    rw [hw2, heM0, hLT]
    congr 1
    exact Subtype.ext hw1
  set F : P → M := fun p => if ρ p ≤ a then Tt p else Gt p with hF
  have hFc : Continuous F := by
    refine continuous_if_le hρ continuous_const hTtc hGtc fun p hpa => ?_
    have hp : ρ p < ε := hpa ▸ haε
    have h : a ≤ ρ p := hpa.ge
    change Tt p = Gt p
    rw [hTt, hGt]
    simp only [dite_eq_left hp, dite_eq_left h]
    exact (hG₀lev p h hp hpa).symm
  have hFT : ∀ p (hp : ρ p < ε), ρ p ≤ a → F p = T ⟨p, hp⟩ := by
    intro p hp hpa
    change (if ρ p ≤ a then Tt p else Gt p) = _
    rw [ite_eq_left hpa, hTt]
    simp only [dite_eq_left hp]
  have hFG : ∀ p (h : a ≤ ρ p), F p = G₀ ⟨p, h⟩ := by
    intro p h
    change (if ρ p ≤ a then Tt p else Gt p) = _
    by_cases hpa : ρ p ≤ a
    · have hp : ρ p < ε := lt_of_le_of_lt hpa haε
      rw [ite_eq_left hpa, hTt]
      simp only [dite_eq_left hp]
      exact (hG₀lev p h hp (le_antisymm hpa h)).symm
    · rw [ite_eq_right hpa, hGt]
      simp only [dite_eq_left h]
  refine ⟨F, hFc, hFT, fun z s => ?_⟩
  have hmem : a ≤ ρ (eP (z, s)) := (eP (z, s)).2
  rw [hFG _ hmem]
  change (eM (L (eP.symm ⟨(eP (z, s) : P), hmem⟩).1, (eP.symm ⟨(eP (z, s) : P), hmem⟩).2) : M) = _
  have hq : (⟨(eP (z, s) : P), hmem⟩ : {p // ρ p ∈ Ici a}) = eP (z, s) := Subtype.coe_eta _ _
  rw [hq, eP.symm_apply_apply]

theorem exists_homeomorph_tube_halfBand_glue (hρ : Continuous ρ) (hη : Continuous η)
    (haε : a < ε) (T : {p // ρ p < ε} ≃ₜ {y // η y < ε}) (hT : ∀ p, η (T p) = ρ p)
    (eP : ({p // ρ p = a} × Ici a) ≃ₜ {p // ρ p ∈ Ici a}) (heP : ∀ z, ρ (eP z) = z.2)
    (heP0 : ∀ z, (eP (z, ⟨a, self_mem_Ici⟩) : P) = z)
    (eM : ({y // η y = a} × Ici a) ≃ₜ {y // η y ∈ Ici a}) (heM : ∀ z, η (eM z) = z.2)
    (heM0 : ∀ z, (eM (z, ⟨a, self_mem_Ici⟩) : M) = z) :
    ∃ F : P ≃ₜ M, (∀ p, η (F p) = ρ p) ∧ ∀ p (hp : ρ p < ε), ρ p ≤ a → F p = T ⟨p, hp⟩ := by
  have hTs : ∀ y, ρ (T.symm y) = η y := fun y => by
    rw [← hT, T.apply_symm_apply]
  set L : {p // ρ p = a} → {y // η y = a} :=
    fun z => ⟨T ⟨z, by rw [z.2]; exact haε⟩, by rw [hT]; exact z.2⟩ with hLdef
  set L' : {y // η y = a} → {p // ρ p = a} :=
    fun y => ⟨T.symm ⟨y, by rw [y.2]; exact haε⟩, by rw [hTs]; exact y.2⟩ with hL'def
  have hLc : Continuous L :=
    ((continuous_subtype_val.comp T.continuous).comp
      (continuous_subtype_val.subtype_mk _)).subtype_mk _
  have hL'c : Continuous L' :=
    ((continuous_subtype_val.comp T.symm.continuous).comp
      (continuous_subtype_val.subtype_mk _)).subtype_mk _
  have hL'L : ∀ z, L' (L z) = z := fun z => by
    apply Subtype.ext
    change (T.symm ⟨(T ⟨z, _⟩ : M), _⟩ : P) = z
    rw [Subtype.coe_eta, T.symm_apply_apply]
  have hLL' : ∀ y, L (L' y) = y := fun y => by
    apply Subtype.ext
    change (T ⟨(T.symm ⟨y, _⟩ : P), _⟩ : M) = y
    rw [Subtype.coe_eta, T.apply_symm_apply]
  obtain ⟨F₁, hF₁c, hF₁T, hF₁e⟩ := exists_continuous_tube_halfBand_glue hρ haε
    (fun p => (T p : M)) (continuous_subtype_val.comp T.continuous) L hLc (fun _ => rfl)
    eP heP heP0 eM eM.continuous heM0
  obtain ⟨F₂, hF₂c, hF₂T, hF₂e⟩ := exists_continuous_tube_halfBand_glue hη haε
    (fun y => (T.symm y : P)) (continuous_subtype_val.comp T.symm.continuous) L' hL'c
    (fun _ => rfl) eM heM heM0 eP eP.continuous heP0
  have hPout : ∀ p, a ≤ ρ p → ∃ w, (eP w : P) = p := fun p h =>
    ⟨eP.symm ⟨p, h⟩, by rw [eP.apply_symm_apply]⟩
  have hMout : ∀ y, a ≤ η y → ∃ w, (eM w : M) = y := fun y h =>
    ⟨eM.symm ⟨y, h⟩, by rw [eM.apply_symm_apply]⟩
  have hηF₁ : ∀ p, η (F₁ p) = ρ p := by
    intro p
    by_cases hpa : ρ p ≤ a
    · have hp : ρ p < ε := lt_of_le_of_lt hpa haε
      rw [hF₁T p hp hpa]
      exact hT _
    · obtain ⟨w, rfl⟩ := hPout p (not_le.mp hpa).le
      rw [hF₁e, heM, heP]
  have hρF₂ : ∀ y, ρ (F₂ y) = η y := by
    intro y
    by_cases hya : η y ≤ a
    · have hy : η y < ε := lt_of_le_of_lt hya haε
      rw [hF₂T y hy hya]
      exact hTs _
    · obtain ⟨w, rfl⟩ := hMout y (not_le.mp hya).le
      rw [hF₂e, heP, heM]
  have hleft : ∀ p, F₂ (F₁ p) = p := by
    intro p
    by_cases hpa : ρ p ≤ a
    · have hp : ρ p < ε := lt_of_le_of_lt hpa haε
      have hy : η (F₁ p) < ε := by rw [hηF₁]; exact hp
      have hya : η (F₁ p) ≤ a := by rw [hηF₁]; exact hpa
      rw [hF₂T _ hy hya]
      have hq : (⟨F₁ p, hy⟩ : {y // η y < ε}) = T ⟨p, hp⟩ := by
        apply Subtype.ext
        exact hF₁T p hp hpa
      rw [hq, T.symm_apply_apply]
    · obtain ⟨w, rfl⟩ := hPout p (not_le.mp hpa).le
      rw [hF₁e, hF₂e, hL'L]
  have hright : ∀ y, F₁ (F₂ y) = y := by
    intro y
    by_cases hya : η y ≤ a
    · have hy : η y < ε := lt_of_le_of_lt hya haε
      have hp : ρ (F₂ y) < ε := by rw [hρF₂]; exact hy
      have hpa : ρ (F₂ y) ≤ a := by rw [hρF₂]; exact hya
      rw [hF₁T _ hp hpa]
      have hq : (⟨F₂ y, hp⟩ : {p // ρ p < ε}) = T.symm ⟨y, hy⟩ := by
        apply Subtype.ext
        exact hF₂T y hy hya
      rw [hq, T.apply_symm_apply]
    · obtain ⟨w, rfl⟩ := hMout y (not_le.mp hya).le
      rw [hF₂e, hF₁e, hLL']
  refine ⟨{ toFun := F₁, invFun := F₂, left_inv := hleft, right_inv := hright,
            continuous_toFun := hF₁c, continuous_invFun := hF₂c }, hηF₁, hF₁T⟩

end Glue

section Radial

theorem exists_scaling_halfBand_product {P : Type*} [TopologicalSpace P] {ρ : P → ℝ}
    (hρ : Continuous ρ) (scale : ℝ → P → P) (hscale : Continuous (fun q : ℝ × P => scale q.1 q.2))
    (hscale1 : ∀ p, scale 1 p = p) (hscale_mul : ∀ s t p, scale s (scale t p) = scale (s * t) p)
    (hρscale : ∀ t p, 0 ≤ t → ρ (scale t p) = t * ρ p) {a : ℝ} (ha : 0 < a) :
    ∃ e : ({p // ρ p = a} × Ici a) ≃ₜ {p // ρ p ∈ Ici a},
      (∀ z, (e z : P) = scale ((z.2 : ℝ) / a) z.1) ∧ (∀ z, ρ (e z) = z.2) ∧
      ∀ z, (e (z, ⟨a, self_mem_Ici⟩) : P) = z := by
  have hfwd : ∀ z : {p // ρ p = a} × Ici a, ρ (scale ((z.2 : ℝ) / a) z.1) = z.2 := by
    rintro ⟨z, s, hs⟩
    change ρ (scale (s / a) z) = s
    rw [hρscale _ _ (div_nonneg (ha.le.trans hs) ha.le), z.2]
    field_simp
  have hpos : ∀ q : {p // ρ p ∈ Ici a}, 0 < ρ q := fun q => lt_of_lt_of_le ha q.2
  have hbwd : ∀ q : {p // ρ p ∈ Ici a}, ρ (scale (a / ρ q) q) = a := fun q => by
    rw [hρscale _ _ (div_nonneg ha.le (hpos q).le)]
    field_simp [(hpos q).ne']
  refine ⟨{ toFun := fun z => ⟨scale ((z.2 : ℝ) / a) z.1, show a ≤ _ by rw [hfwd]; exact z.2.2⟩
            invFun := fun q => (⟨scale (a / ρ q) q, hbwd q⟩, ⟨ρ q, q.2⟩)
            left_inv := ?_, right_inv := ?_, continuous_toFun := ?_, continuous_invFun := ?_ },
    fun _ => rfl, fun z => hfwd z, fun z => ?_⟩
  · rintro ⟨z, s, hs⟩
    have hs0 : 0 < s := lt_of_lt_of_le ha hs
    have hρs : ρ (scale (s / a) z) = s := hfwd (z, ⟨s, hs⟩)
    apply Prod.ext
    · apply Subtype.ext
      change scale (a / ρ (scale (s / a) z)) (scale (s / a) z) = z
      rw [hρs, hscale_mul, show a / s * (s / a) = 1 by field_simp, hscale1]
    · apply Subtype.ext
      exact hρs
  · intro q
    apply Subtype.ext
    change scale (ρ q / a) (scale (a / ρ q) q) = q
    rw [hscale_mul, show ρ q / a * (a / ρ q) = 1 by field_simp [(hpos q).ne'], hscale1]
  · apply Continuous.subtype_mk
    exact hscale.comp (((continuous_subtype_val.comp continuous_snd).div_const a).prodMk
      (continuous_subtype_val.comp continuous_fst))
  · apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact hscale.comp ((continuous_const.div (hρ.comp continuous_subtype_val)
        fun q => (hpos q).ne').prodMk continuous_subtype_val)
    · exact (hρ.comp continuous_subtype_val).subtype_mk _
  · change scale (a / a) (z : P) = z
    rw [div_self ha.ne', hscale1]

theorem exists_smul_sqrt_halfBand_product {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ e : ({v // Real.sqrt (B v v) = a} × Ici a) ≃ₜ {v // Real.sqrt (B v v) ∈ Ici a},
      (∀ z, (e z : V) = ((z.2 : ℝ) / a) • (z.1 : V)) ∧ (∀ z, Real.sqrt (B (e z) (e z)) = z.2) ∧
      ∀ z, (e (z, ⟨a, self_mem_Ici⟩) : V) = z := by
  have hρ : Continuous (fun v : V => Real.sqrt (B v v)) :=
    Real.continuous_sqrt.comp (B.continuous₂.comp (continuous_id.prodMk continuous_id))
  exact exists_scaling_halfBand_product hρ (fun t v => t • v) continuous_smul (fun v => one_smul ℝ v)
    (fun s t v => smul_smul s t v) (fun t v ht => by
      have hB : B (t • v) (t • v) = (t * t) * B v v := by
        simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hB, Real.sqrt_mul (mul_self_nonneg t), Real.sqrt_mul_self ht]) ha

theorem exists_cylinder_halfBand_product {a : ℝ} (ha : 0 < a) :
    ∃ e : ({q : AddCircle (1 : ℝ) × ℝ // |q.2| = a} × Ici a) ≃ₜ
        {q : AddCircle (1 : ℝ) × ℝ // |q.2| ∈ Ici a},
      (∀ z, (e z : AddCircle (1 : ℝ) × ℝ) = ((z.1 : AddCircle (1 : ℝ) × ℝ).1,
        (z.2 : ℝ) / a * (z.1 : AddCircle (1 : ℝ) × ℝ).2)) ∧ (∀ z, |(e z : AddCircle (1 : ℝ) × ℝ).2| = z.2) ∧
      ∀ z, (e (z, ⟨a, self_mem_Ici⟩) : AddCircle (1 : ℝ) × ℝ) = z :=
  exists_scaling_halfBand_product (continuous_abs.comp continuous_snd)
    (fun t q => (q.1, t * q.2))
    ((continuous_fst.comp continuous_snd).prodMk (continuous_fst.mul (continuous_snd.comp continuous_snd)))
    (fun q => by simp) (fun s t q => by simp [mul_assoc])
    (fun t q ht => by simp [abs_mul, abs_of_nonneg ht]) ha

end Radial

end DifferentialGeometry.Geometry.Comparison.FiniteSoul
end

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem exists_halfBand_product_of_strict_outward [NeZero (Module.finrank ℝ E)]
    [SigmaCompactSpace M] [CompleteSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {S : Set M} (hS : IsCompact S) (hSne : S.Nonempty)
    (hout : ∀ q ∉ S, ∃ v : E, g.inner q v v = 1 ∧
      ∀ u ∈ g.finiteMinimizingDirectionsTo S q, g.inner q v u < 0) {a : ℝ} (ha : 0 < a) :
    ∃ e : ({x : M // infDist x S = a} × Ici a) ≃ₜ {x : M // infDist x S ∈ Ici a},
      (∀ p, infDist (e p : M) S = p.2) ∧ ∀ x, (e (x, ⟨a, self_mem_Ici⟩) : M) = x := by
  have hnot : ∀ x : M, a ≤ infDist x S → x ∉ S := fun x hx hxS => by
    rw [infDist_zero_of_mem hxS] at hx
    linarith
  have hout' : ∀ x : M, ∃ w : TangentSpace I x, x ∉ S → g.inner x w w = 1 ∧
      ∀ u ∈ g.finiteMinimizingDirectionsTo S x, g.inner x w u < 0 := fun x => by
    by_cases hx : x ∈ S
    · exact ⟨0, fun h => absurd hx h⟩
    · obtain ⟨w, hw⟩ := hout x hx
      exact ⟨w, fun _ => hw⟩
  choose v hv using hout'
  have hvspec : ∀ x, a ≤ infDist x S → g.inner x (v x) (v x) = 1 ∧
      ∀ u ∈ g.finiteMinimizingDirectionsTo S x, g.inner x (v x) u < 0 := fun x hx =>
    hv x (hnot x hx)
  have hA : IsClosed {x : M | a ≤ infDist x S} :=
    isClosed_le continuous_const (continuous_infDist_pt S)
  obtain ⟨V, hV, hVR, O, -, hAO, hOout⟩ :=
    exists_contMDiff_outward_field_minimizingDirections g hr hnorm hS.isClosed hA two_pos v
      (c := 0) (fun x hx => by rw [(hvspec x hx).1]; norm_num)
      (fun x hx u hu => by rw [neg_zero]; exact (hvspec x hx).2 u hu)
  obtain ⟨-, -, -, -, -, -, -, e, -, -, -, he4, he5⟩ := exists_flow_infDist_halfBand_product g hr
    hnorm hS hSne (n := ⊤) le_top V hV (B := 2) (fun x => (hVR x).le) ha (c := a) self_mem_Ici
    (fun x hx u hu => by have := hOout x (hAO hx) u hu; rwa [neg_zero] at this)
  exact ⟨e, he4, he5⟩

theorem exists_homeomorph_tangentSpace_of_point_soul [NeZero (Module.finrank ℝ E)]
    [SigmaCompactSpace M] [CompleteSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (x : M) (hout : ∀ q ∉ ({x} : Set M), ∃ v : E, g.inner q v v = 1 ∧
      ∀ u ∈ g.finiteMinimizingDirectionsTo {x} q, g.inner q v u < 0) :
    ∃ F : E ≃ₜ M, ∀ v, infDist (F v) {x} = Real.sqrt (g.inner x v v) := by
  obtain ⟨ε, hε, Φ, hsrc, htgt, -, hΦ⟩ := exists_point_normalTube g hr hnorm x
  set ρ : E → ℝ := fun v => Real.sqrt (g.inner x v v) with hρdef
  set η : M → ℝ := fun y => infDist y {x} with hηdef
  have hρ : Continuous ρ :=
    Real.continuous_sqrt.comp ((g.inner x).continuous₂.comp (continuous_id.prodMk continuous_id))
  have hη : Continuous η := continuous_infDist_pt _
  have hsrc' : {v : E | ρ v < ε} = Φ.toOpenPartialHomeomorph.source := by
    change {v : E | ρ v < ε} = Φ.source
    rw [hsrc]
    ext v
    exact Real.sqrt_lt' hε
  have htgt' : Φ.toOpenPartialHomeomorph.target = {y : M | η y < ε} := by
    change Φ.target = {y : M | η y < ε}
    rw [htgt]
  set T : {v : E // ρ v < ε} ≃ₜ {y : M // η y < ε} :=
    (Homeomorph.setCongr hsrc').trans
      (Φ.toOpenPartialHomeomorph.toHomeomorphSourceTarget.trans (Homeomorph.setCongr htgt'))
    with hTdef
  have hT : ∀ p, η (T p) = ρ p := fun p => by
    have hp : (p : E) ∈ Φ.source := by
      rw [hsrc]
      exact (Real.sqrt_lt' hε).mp p.2
    exact (hΦ p hp).2
  have ha : 0 < ε / 2 := half_pos hε
  obtain ⟨eP, -, heP, heP0⟩ := exists_smul_sqrt_halfBand_product (V := E) (g.inner x) ha
  obtain ⟨eM, heM, heM0⟩ := exists_halfBand_product_of_strict_outward g hr hnorm
    (isCompact_singleton (x := x)) (singleton_nonempty x) hout ha
  obtain ⟨F, hF, -⟩ := exists_homeomorph_tube_halfBand_glue hρ hη (half_lt_self hε) T hT eP heP
    heP0 eM heM heM0
  exact ⟨F, hF⟩

theorem exists_homeomorph_cylinder_of_closedGeodesic_soul [SigmaCompactSpace M] [CompleteSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hdim : Module.finrank ℝ E = 2) (p : TangentBundle I M) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hunit : g.inner p.proj p.snd p.snd = 1) (hper : g.geodesicFlow p ℓ = p)
    (hinj : InjOn (fun t => (g.geodesicFlow p t).proj) (Ico 0 ℓ))
    (o : DifferentialGeometry.ManifoldOrientation I M 2)
    (hout : ∀ q ∉ range (fun t => (g.geodesicFlow p t).proj), ∃ v : E, g.inner q v v = 1 ∧
      ∀ u ∈ g.finiteMinimizingDirectionsTo (range fun t => (g.geodesicFlow p t).proj) q,
        g.inner q v u < 0) :
    ∃ F : AddCircle (1 : ℝ) × ℝ ≃ₜ M,
      ∀ q, infDist (F q) (range fun t => (g.geodesicFlow p t).proj) = |q.2| := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  set S := range fun t => (g.geodesicFlow p t).proj with hSdef
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hdom := g.geodesicFlowDomain_eq_univ hr hnorm
  have hS : IsCompact S := isCompact_range_geodesicFlow g hr1 hdom hℓ hper
  have hSne : S.Nonempty := range_nonempty _
  obtain ⟨ν, hν, hνunit, hνperp⟩ :=
    exists_unitNormal_closedGeodesic_dim_two g hr hnorm hdim p hℓ hunit hper
  obtain ⟨-, ε, hε, F₀, -, hcal, e, he⟩ := exists_closedGeodesic_cylinderTube_of_orientation g hr
    hnorm hdim p hℓ hunit hper hinj hν hνunit hνperp o
  set ρ : AddCircle (1 : ℝ) × ℝ → ℝ := fun q => |q.2| with hρdef
  set η : M → ℝ := fun y => infDist y S with hηdef
  have hρ : Continuous ρ := continuous_abs.comp continuous_snd
  have hη : Continuous η := continuous_infDist_pt _
  set T : {q : AddCircle (1 : ℝ) × ℝ // ρ q < ε} ≃ₜ {y : M // η y < ε} := e with hTdef
  have hT : ∀ q, η (T q) = ρ q := fun q => by
    change infDist (e q : M) S = |(q : AddCircle (1 : ℝ) × ℝ).2|
    rw [he]
    exact hcal q q.2
  have ha : 0 < ε / 2 := half_pos hε
  obtain ⟨eP, -, heP, heP0⟩ := exists_cylinder_halfBand_product ha
  obtain ⟨eM, heM, heM0⟩ := exists_halfBand_product_of_strict_outward g hr hnorm hS hSne hout ha
  obtain ⟨F, hF, -⟩ := exists_homeomorph_tube_halfBand_glue hρ hη (half_lt_self hε) T hT eP heP
    heP0 eM heM heM0
  exact ⟨F, hF⟩

theorem nonempty_homeomorph_plane_or_cylinder_of_soul [SigmaCompactSpace M] [CompleteSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hdim : Module.finrank ℝ E = 2) (o : DifferentialGeometry.ManifoldOrientation I M 2)
    {S : Set M}
    (hshape : (∃ x, S = {x}) ∨
      ∃ (p : TangentBundle I M) (ℓ : ℝ), 0 < ℓ ∧ g.inner p.proj p.snd p.snd = 1 ∧
        g.geodesicFlow p ℓ = p ∧ InjOn (fun t => (g.geodesicFlow p t).proj) (Ico 0 ℓ) ∧
        S = range (fun t => (g.geodesicFlow p t).proj))
    (hout : ∀ q ∉ S, ∃ v : E, g.inner q v v = 1 ∧
      ∀ u ∈ g.finiteMinimizingDirectionsTo S q, g.inner q v u < 0) :
    Nonempty (M ≃ₜ EuclideanSpace ℝ (Fin 2)) ∨ Nonempty (M ≃ₜ AddCircle (1 : ℝ) × ℝ) := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  rcases hshape with ⟨x, rfl⟩ | ⟨p, ℓ, hℓ, hunit, hper, hinj, rfl⟩
  · obtain ⟨F, -⟩ := exists_homeomorph_tangentSpace_of_point_soul g hr hnorm x hout
    have hE : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [hdim, finrank_euclideanSpace_fin]
    exact Or.inl ⟨F.symm.trans (ContinuousLinearEquiv.ofFinrankEq hE).toHomeomorph⟩
  · obtain ⟨F, -⟩ := exists_homeomorph_cylinder_of_closedGeodesic_soul g hr hnorm hdim p hℓ hunit
      hper hinj o hout
    exact Or.inr ⟨F.symm⟩

end DifferentialGeometry.Geometry.Comparison.FiniteSoul

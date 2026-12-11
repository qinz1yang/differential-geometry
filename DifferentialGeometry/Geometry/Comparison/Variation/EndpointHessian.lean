module

public import DifferentialGeometry.Analysis.Calculus.Cutoff.Clamp.Smooth
public import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.ChainRule
public import DifferentialGeometry.Geometry.Comparison.Variation.FirstVariation.Basic
public import DifferentialGeometry.Geometry.Comparison.Variation.Curve.PrescribedTangentInOpenSet
public import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.Existence
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Chart

public section

set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.Variation

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem hess_endpointAction_eq_covDeriv
    (g : SmoothRiemannianMetric I M)
    {alpha : E × ℝ → M} {V : Set E} {K : Set ℝ} {A0 : E} {a b : ℝ}
    (hVopen : IsOpen V) (hA0V : A0 ∈ V)
    (hKopen : IsOpen K) (hKconn : IsPreconnected K)
    (haK : a ∈ K) (hbK : b ∈ K) (hab : a < b)
    (halpha : ContMDiffOn
      (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) I ∞ alpha (V ×ˢ K))
    (hloc : IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞
      (fun A : E => alpha (A, b)) A0)
    (branch : M → ℝ) (U : Set M) (hUopen : IsOpen U)
    (hyU : alpha (A0, b) ∈ U)
    (hbranch : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ branch U)
    (hUsource : U ⊆ hloc.localInverse.source)
    (hUV : U ⊆ hloc.localInverse ⁻¹' V)
    (hgrad : ∀ y ∈ U, gradientFun (I := I) g branch y =
      ((mfderiv 𝓘(ℝ, ℝ) I
        (fun s : ℝ => alpha (hloc.localInverse y, s)) b :
        ℝ →L[ℝ] TangentSpace I (alpha (hloc.localInverse y, b))) (1 : ℝ)))
    (Y Z : TangentSpace I (alpha (A0, b))) :
    let W := mfderiv I 𝓘(ℝ, E) hloc.localInverse (alpha (A0, b)) Y
    let J : ∀ s, TangentSpace I (alpha (A0, s)) := fun s =>
      mfderiv 𝓘(ℝ, E) I (fun A : E => alpha (A, s)) A0 W
    hessFun (I := I) g branch (alpha (A0, b)) Y Z =
      g.inner (alpha (A0, b))
        (covDerivAlong (I := I) g (fun s => alpha (A0, s)) J b) Z := by
  dsimp only
  let y : M := alpha (A0, b)
  let W : E := mfderiv I 𝓘(ℝ, E) hloc.localInverse y Y
  let J : ∀ s, TangentSpace I (alpha (A0, s)) := fun s =>
    mfderiv 𝓘(ℝ, E) I (fun A : E => alpha (A, s)) A0 W
  have hinv0 : hloc.localInverse y = A0 := by
    exact hloc.localInverse_left_inv hloc.localInverse_mem_target
  obtain ⟨eta, heta, hetaU, heta0, hetaVelocity⟩ :=
    Curve.exists_smooth_curve y Y U hUopen (by simpa only [y] using hyU)
  let zeta : ℝ → E := fun u => hloc.localInverse (eta u)
  have hzeta : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ zeta := by
    rw [← contMDiffOn_univ]
    exact hloc.contMDiffOn_localInverse.comp heta.contMDiffOn
      (fun u _hu => hUsource (hetaU u))
  have hzetaV : ∀ u : ℝ, zeta u ∈ V := by
    intro u
    exact hUV (hetaU u)
  have hzeta0 : zeta 0 = A0 := by
    dsimp only [zeta]
    rw [heta0]
    exact hinv0
  have hzetaVelocity :
      ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) zeta 0 : ℝ →L[ℝ] E) (1 : ℝ)) = W := by
    have hInv0 : MDifferentiableAt I 𝓘(ℝ, E)
        hloc.localInverse (eta 0) := by
      simpa only [heta0, y] using
        hloc.contMDiffAt_localInverse.mdifferentiableAt (by simp)
    have hc := mfderiv_comp 0 hInv0
      (heta.contMDiffAt.mdifferentiableAt (by simp))
    change ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
      (hloc.localInverse ∘ eta) 0 : ℝ →L[ℝ] E) (1 : ℝ)) = W
    rw [hc]
    change (mfderiv I 𝓘(ℝ, E) hloc.localInverse (eta 0))
        (((mfderiv 𝓘(ℝ, ℝ) I eta 0 : ℝ →L[ℝ] E) (1 : ℝ))) = W
    rw [heta0]
    exact congrArg (mfderiv I 𝓘(ℝ, E) hloc.localInverse y) hetaVelocity
  obtain ⟨rho, lo, hi, hloa, hbhi, hrho, hrhoId, _hrhoDeriv, hrhoK⟩ :=
    DifferentialGeometry.exists_smooth_time_clamp_range_subset
      hKopen hab (hKconn.ordConnected.out haK hbK)
  have hrhoM : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ rho :=
    contMDiff_iff_contDiff.mpr hrho
  let F : ℝ → ℝ → M := fun u s => alpha (zeta u, rho s)
  have hpair : ContMDiff
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ => (zeta p.1, rho p.2)) :=
    (hzeta.comp contMDiff_fst).prodMk (hrhoM.comp contMDiff_snd)
  have hF : Coordinates.IsSmoothVariation (I := I) F := by
    have h8inf : (↑(8 : ℕ) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) :=
      WithTop.coe_le_coe.mpr le_top
    unfold Coordinates.IsSmoothVariation
    rw [← contMDiffOn_univ]
    change ContMDiffOn
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I 8
      (alpha ∘ fun p : ℝ × ℝ => (zeta p.1, rho p.2)) univ
    exact (halpha.of_le h8inf).comp
      (hpair.of_le h8inf).contMDiffOn
      (fun p _hp => ⟨hzetaV p.1, hrhoK p.2⟩)
  have hbad : b ∈ Icc lo hi :=
    ⟨(hloa.trans hab).le, hbhi.le⟩
  have hrhob : rho b = b := by
    simpa only [id_eq] using hrhoId hbad
  have hend : (fun u : ℝ => F u b) = eta := by
    funext u
    change alpha (zeta u, rho b) = eta u
    rw [hrhob]
    exact hloc.localInverse_right_inv (hUsource (hetaU u))
  let Vterm : ∀ u, TangentSpace I (eta u) := fun u =>
    mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => alpha (zeta u, s)) b (1 : ℝ)
  have hgradEv :
      (fun u => gradientFun (I := I) g branch (eta u)) =ᶠ[nhds 0]
        Vterm := by
    exact Filter.Eventually.of_forall fun u => by
      change gradientFun (I := I) g branch (eta u) =
        ((mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => alpha (hloc.localInverse (eta u), s)) b :
          ℝ →L[ℝ] TangentSpace I (alpha (hloc.localInverse (eta u), b))) (1 : ℝ))
      exact hgrad (eta u) (hetaU u)
  have hcovGrad := ParallelTransport.Construction.covDerivAlong_congr_of_eventuallyEq
    (I := I) g eta hgradEv
  obtain ⟨f₀, hf₀, hf₀eq⟩ :=
    DifferentialGeometry.exists_smooth_germ (I := I) hUopen hyU hbranch
  have hgradEq :
      (T% fun q => gradientFun (I := I) g f₀ q) =ᶠ[nhds y]
        (T% fun q => gradientFun (I := I) g branch q) := by
    filter_upwards [hf₀eq.eventuallyEq_nhds] with q hq
    change TotalSpace.mk' E q (gradientFun (I := I) g f₀ q) =
      TotalSpace.mk' E q (gradientFun (I := I) g branch q)
    unfold gradientFun
    have hmv : (mvfderiv (I := I) f₀ q).toLinearMap =
        (mvfderiv (I := I) branch q).toLinearMap := by
      apply LinearMap.ext
      intro Z
      change mvfderiv (I := I) f₀ q Z =
        mvfderiv (I := I) branch q Z
      rw [DifferentialGeometry.mvfderiv_real_eq_mfderiv,
        DifferentialGeometry.mvfderiv_real_eq_mfderiv,
        hq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ))]
      rw [hq.self_of_nhds]
      simp [tangentSpaceCast]
    exact congrArg
      (fun L : TangentSpace I q →ₗ[ℝ] ℝ =>
        TotalSpace.mk' E q (DifferentialGeometry.Geometry.Metric.metricSharp (I := I) g q L)) hmv
  have hgradAt : MDifferentiableAt I
      (I.prod 𝓘(ℝ, E))
      (fun q => TotalSpace.mk' E q
        (gradientFun (I := I) g branch q)) y := by
    have hs := gradientFun_smooth (I := I) g hf₀
    exact (hs.contMDiffAt.congr_of_eventuallyEq hgradEq.symm).mdifferentiableAt
      (by simp)
  have hchain := Variation.Covariant.covDerivAlong_restrict_eq_leviCivita
    (I := I) g eta (fun q => gradientFun (I := I) g branch q) 0 heta
      (by simpa only [heta0] using hgradAt)
  have hchain' :
      covDerivAlong (I := I) g eta
          (fun u => gradientFun (I := I) g branch (eta u)) 0 =
        (leviCivitaConnection (I := I) g).toFun
          (fun q => gradientFun (I := I) g branch q) y Y := by
    rw [heta0] at hchain
    exact hchain.trans (congrArg
      (fun Q : TangentSpace I y =>
        (leviCivitaConnection (I := I) g).toFun
          (fun q => gradientFun (I := I) g branch q) y Q) hetaVelocity)
  have hcomm := FirstVariation.commute_ds_dt_intrinsic (I := I) g F hF b
  have hbase : (fun s : ℝ => F 0 s) =ᶠ[nhds b]
      (fun s : ℝ => alpha (A0, s)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hloa.trans hab, hbhi⟩] with s hs
    change alpha (zeta 0, rho s) = alpha (A0, s)
    rw [hzeta0]
    exact congrArg (fun r => alpha (A0, r))
      (by simpa only [id_eq] using hrhoId ⟨hs.1.le, hs.2.le⟩)
  have hfield : (fun s : ℝ =>
      ((mfderiv 𝓘(ℝ, ℝ) I (fun u => F u s) 0 :
        ℝ →L[ℝ] TangentSpace I (F 0 s)) (1 : ℝ))) =ᶠ[nhds b] J := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hloa.trans hab, hbhi⟩] with s hs
    have hrs : rho s = s := by
      simpa only [id_eq] using hrhoId ⟨hs.1.le, hs.2.le⟩
    change ((mfderiv 𝓘(ℝ, ℝ) I
      (fun u => alpha (zeta u, rho s)) 0 : ℝ →L[ℝ]
      TangentSpace I (alpha (zeta 0, rho s))) (1 : ℝ)) = _
    rw [hrs]
    change ((mfderiv 𝓘(ℝ, ℝ) I
      ((fun A : E => alpha (A, s)) ∘ zeta) 0 : ℝ →L[ℝ]
      TangentSpace I (alpha (zeta 0, s))) (1 : ℝ)) = _
    have hAlpha : MDifferentiableAt 𝓘(ℝ, E) I
        (fun A : E => alpha (A, s)) A0 := by
      have hsK : s ∈ K := by
        rw [← hrs]
        exact hrhoK s
      have hp : (A0, s) ∈ V ×ˢ K := ⟨hA0V, hsK⟩
      have hAt := (halpha (A0, s) hp).contMDiffAt
        ((hVopen.prod hKopen).mem_nhds hp)
      exact (hAt.comp A0 (contMDiffAt_id.prodMk contMDiffAt_const))
        |>.mdifferentiableAt (by simp)
    have hAlpha0 : MDifferentiableAt 𝓘(ℝ, E) I
        (fun A : E => alpha (A, s)) (zeta 0) := by
      simpa only [hzeta0] using hAlpha
    have hzcomp := mfderiv_comp 0 hAlpha0
      (hzeta.contMDiffAt.mdifferentiableAt (by simp))
    rw [hzcomp, hzeta0]
    exact congrArg
      (mfderiv 𝓘(ℝ, E) I (fun A : E => alpha (A, s)) A0)
      hzetaVelocity
  have hcomm' : covDerivAlong (I := I) g eta Vterm 0 =
      covDerivAlong (I := I) g (fun s => alpha (A0, s)) J b := by
    have hendVelocity : (fun u : ℝ =>
        ((mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => F u s) b :
          ℝ →L[ℝ] TangentSpace I (F u b)) (1 : ℝ))) = Vterm := by
      funext u
      have heq : (fun s : ℝ => F u s) =ᶠ[nhds b]
          (fun s : ℝ => alpha (zeta u, s)) := by
        filter_upwards [isOpen_Ioo.mem_nhds
          ⟨hloa.trans hab, hbhi⟩] with s hs
        change alpha (zeta u, rho s) = alpha (zeta u, s)
        exact congrArg (fun r => alpha (zeta u, r))
          (by simpa only [id_eq] using hrhoId ⟨hs.1.le, hs.2.le⟩)
      exact congrArg (fun L => L (1 : ℝ))
        (heq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := I))
    change covDerivAlong (I := I) g (fun u => F u b)
        (fun u => ((mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => F u s) b :
          ℝ →L[ℝ] TangentSpace I (F u b)) (1 : ℝ))) 0 = _ at hcomm
    rw [hend, hendVelocity] at hcomm
    have hc := DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.covDerivAlong_congr_curve
      (I := I) g _ _ hbase hfield
    exact hcomm.trans (by simpa using hc)
  have hhess := hessFun_eq_cov_local (I := I) g hUopen hbranch hyU Y Z
  exact hhess.trans (congrArg
    (fun Q : TangentSpace I (alpha (A0, b)) =>
      g.inner (alpha (A0, b)) Q Z)
    (hchain'.symm.trans (hcovGrad.trans hcomm')))

end DifferentialGeometry.Geometry.Comparison.Variation

module

public import DifferentialGeometry.Analysis.Elliptic.Planar.Conductivity.Noncritical
public import DifferentialGeometry.Topology.LevelSet.Disk.CoordinateRange
public import DifferentialGeometry.Topology.LevelSet.Disk.Regular
public import DifferentialGeometry.Topology.LocalHomeomorph.Fiber
public import DifferentialGeometry.Topology.LocalHomeomorph.Real

public section

section

section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace DifferentialGeometry.Analysis

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem isLocalHomeomorphOn_pair_of_conductivity_stream
    {Ω : Set V} (hΩ : IsOpen Ω) {A : V → Matrix (Fin 2) (Fin 2) ℝ} {v s : V → ℝ}
    (hv : ContDiffOn ℝ 1 v Ω) (hs : ContDiffOn ℝ 1 s Ω)
    (hpos : ∀ x ∈ Ω, (A x).PosDef)
    (hstream : ∀ x ∈ Ω, HasFDerivAt s
      (planarFluxForm (fun y => DeGiorgi.matMulE (A y) (DeGiorgi.smoothGradField v y)) x) x)
    (hn : ∀ x ∈ Ω, fderiv ℝ v x ≠ 0) :
    IsLocalHomeomorphOn (fun x => (v x, s x)) Ω := by
  intro x hx
  let L := Complex.orthonormalBasisOneI.repr
  let z := L.symm x
  have hLz : L z = x := L.apply_symm_apply x
  have hzx : Complex.orthonormalBasisOneI.repr z ∈ Ω := by change L z ∈ Ω; rwa [hLz]
  obtain ⟨e, hez, _, _, _, heq⟩ := exists_localInverse_of_conductivity_stream one_ne_zero hΩ
    hv hs hzx (hpos _ hzx) (hstream _ hzx)
    (fun hg => hn _ hzx (DeGiorgi.smoothGradField_eq_zero_iff.mp hg))
  let F := L.symm.toHomeomorph.toOpenPartialHomeomorph.trans
    (e.trans Complex.equivRealProdCLM.toHomeomorph.toOpenPartialHomeomorph)
  have hxF : x ∈ F.source := ⟨mem_univ _, hez, mem_univ _⟩
  refine ⟨F, hxF, ?_⟩
  funext y
  change (v y, s y) = Complex.equivRealProdCLM (e (L.symm y))
  rw [heq]
  change (v y, s y) = Complex.equivRealProdCLM
    ((v (L (L.symm y)) : ℂ) + (s (L (L.symm y)) : ℂ) * Complex.I)
  rw [L.apply_symm_apply]
  apply Prod.ext <;> simp

end DifferentialGeometry.Analysis

namespace DeGiorgi
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Nirenberg.H2Regularity

local notation "V" => EuclideanSpace ℝ (Fin 2)

section General

variable {d : ℕ} [NeZero d]
local notation "Vd" => EuclideanSpace ℝ (Fin d)

theorem IsSolution.contDiffOn_of_continuousOn_ae_eq
    {Ω : Set Vd} (hΩ : IsOpen Ω) {A : EllipticCoeff d Ω} {u v : Vd → ℝ}
    (hu : IsSolution A u) (B : SmoothEllipticBilinearForm d (univ : Set Vd))
    (hAB : EqOn A.a B.a Ω) (hv : ContinuousOn v Ω) (huv : u =ᵐ[volume.restrict Ω] v) :
    ContDiffOn ℝ ∞ v Ω := by
  obtain ⟨w, hw, huw⟩ := hu.exists_contDiffOn_ae_eq hΩ B hAB
  exact hw.congr (Measure.eqOn_open_of_ae_eq (huv.symm.trans huw) hΩ hv hw.continuousOn)

end General

private theorem smooth_stream_of_continuous_representative
    {Ω : Set V} (hΩ : IsOpen Ω) {A : EllipticCoeff 2 Ω} {u v s : V → ℝ}
    (hu : IsSolution A u) (B : SmoothEllipticBilinearForm 2 (univ : Set V))
    (hAB : EqOn A.a B.a Ω) (hv : ContinuousOn v Ω) (huv : u =ᵐ[volume.restrict Ω] v)
    (hstream : ∀ x ∈ Ω, HasFDerivAt s (planarFluxForm
      (fun y => matMulE (A.a y) (smoothGradField v y)) x) x) : ContDiffOn ℝ ∞ s Ω := by
  have hvs := hu.contDiffOn_of_continuousOn_ae_eq hΩ B hAB hv huv
  have hflux := contDiffOn_matMulE_smoothGradField (n := ∞) hΩ
    (fun i j => (B.smooth_a i j).contDiffOn.congr
      (fun x hx => congrFun (congrFun (hAB hx) i) j))
    (by simpa only [ENat.coe_top_add_one] using hvs)
  have hω : ContDiffOn ℝ ∞ (planarFluxForm
      (fun y => matMulE (A.a y) (smoothGradField v y))) Ω :=
    (((contDiff_piLp_apply (p := 2) (i := (1 : Fin 2))).comp_contDiffOn hflux).neg.smul_const
      (EuclideanSpace.proj 0 : V →L[ℝ] ℝ)).add
      (((contDiff_piLp_apply (p := 2) (i := (0 : Fin 2))).comp_contDiffOn hflux).smul_const
        (EuclideanSpace.proj 1 : V →L[ℝ] ℝ))
  apply (contDiffOn_infty_iff_fderiv_of_isOpen hΩ).mpr
  exact ⟨fun x hx => (hstream x hx).differentiableAt.differentiableWithinAt,
    hω.congr (fun x hx => (hstream x hx).fderiv)⟩

theorem IsSolution.isLocalHomeomorph_stream_on_level
    {R : ℝ} (hR : 0 < R) {A : EllipticCoeff 2 (Metric.ball (0 : V) R)} {u v s : V → ℝ}
    (hu : IsSolution A u) (B : SmoothEllipticBilinearForm 2 (univ : Set V))
    (hAB : EqOn A.a B.a (Metric.ball (0 : V) R))
    (hdet : ∀ x ∈ Metric.ball (0 : V) R, (A.a x).det = 1)
    (hc : ContinuousOn v (Metric.closedBall (0 : V) R))
    (huv : u =ᵐ[volume.restrict (Metric.ball (0 : V) R)] v)
    (hbd : ∀ x ∈ Metric.sphere (0 : V) R, v x = x 0)
    (hstream : ∀ x ∈ Metric.ball (0 : V) R,
      HasFDerivAt s (planarFluxForm (fun y => matMulE (A.a y) (smoothGradField v y)) x) x)
    (c : ℝ) :
    IsLocalHomeomorph (fun x : {x : V // x ∈ Metric.ball (0 : V) R ∧ v x = c} => s x) := by
  have hv := hu.contDiffOn_of_continuousOn_ae_eq Metric.isOpen_ball B hAB
    (hc.mono Metric.ball_subset_closedBall) huv
  have hs := smooth_stream_of_continuous_representative Metric.isOpen_ball hu B hAB
    (hc.mono Metric.ball_subset_closedBall) huv hstream
  apply IsLocalHomeomorphOn.snd_fiber Metric.isOpen_ball
    (isLocalHomeomorphOn_pair_of_conductivity_stream Metric.isOpen_ball
      (hv.of_le (by norm_cast)) (hs.of_le (by norm_cast)) ?_ hstream
      (hu.fderiv_ne_zero_of_coordinate_boundary hR B hAB hdet hc huv hbd)) c
  intro x hx
  rw [hAB hx]
  exact B.posDef (mem_univ x)

end DeGiorgi

end

end

end

section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace DeGiorgi
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Nirenberg.H2Regularity
open DifferentialGeometry.Topology

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem IsSolution.injOn_pair_of_coordinate_boundary_stream
    {R : ℝ} (hR : 0 < R) {A : EllipticCoeff 2 (Metric.ball (0 : V) R)} {u v s : V → ℝ}
    (hu : IsSolution A u) (B : SmoothEllipticBilinearForm 2 (univ : Set V))
    (hAB : EqOn A.a B.a (Metric.ball (0 : V) R))
    (hdet : ∀ x ∈ Metric.ball (0 : V) R, (A.a x).det = 1)
    (hc : ContinuousOn v (Metric.closedBall (0 : V) R))
    (huv : u =ᵐ[volume.restrict (Metric.ball (0 : V) R)] v)
    (hbd : ∀ x ∈ Metric.sphere (0 : V) R, v x = x 0)
    (hstream : ∀ x ∈ Metric.ball (0 : V) R,
      HasFDerivAt s (planarFluxForm (fun y => matMulE (A.a y) (smoothGradField v y)) x) x) :
    InjOn (fun x => (v x, s x)) (Metric.ball (0 : V) R) := by
  have hv := hu.contDiffOn_of_continuousOn_ae_eq Metric.isOpen_ball B hAB
    (hc.mono Metric.ball_subset_closedBall) huv
  have hn := hu.fderiv_ne_zero_of_coordinate_boundary hR B hAB hdet hc huv hbd
  have hrange := LevelSet.Disk.mapsTo_Ioo_of_noncritical_coordinate_boundary hc 0 hbd hn
  intro x hx y hy hxy
  have hvxy : v x = v y := congrArg Prod.fst hxy
  have hsxy : s x = s y := congrArg Prod.snd hxy
  let L := {z : V // z ∈ Metric.ball (0 : V) R ∧ v z = v x}
  have hconn := isConnected_level_of_noncritical_disk_coordinate hR hc hbd
    (hv.of_le (by norm_cast)) hn (hrange hx)
  let : PreconnectedSpace L := isPreconnected_iff_preconnectedSpace.mp hconn.isPreconnected
  have hlocal : IsLocalHomeomorph (fun z : L => s z) :=
    hu.isLocalHomeomorph_stream_on_level hR B hAB hdet hc huv hbd hstream (v x)
  have heq : (⟨x, hx, rfl⟩ : L) = ⟨y, hy, hvxy.symm⟩ :=
    hlocal.injective_of_preconnected_real hsxy
  exact congrArg Subtype.val heq

theorem IsSolution.injOn_complex_stream_of_coordinate_boundary
    {R : ℝ} (hR : 0 < R) {A : EllipticCoeff 2 (Metric.ball (0 : V) R)} {u v s : V → ℝ}
    (hu : IsSolution A u) (B : SmoothEllipticBilinearForm 2 (univ : Set V))
    (hAB : EqOn A.a B.a (Metric.ball (0 : V) R))
    (hdet : ∀ x ∈ Metric.ball (0 : V) R, (A.a x).det = 1)
    (hc : ContinuousOn v (Metric.closedBall (0 : V) R))
    (huv : u =ᵐ[volume.restrict (Metric.ball (0 : V) R)] v)
    (hbd : ∀ x ∈ Metric.sphere (0 : V) R, v x = x 0)
    (hstream : ∀ x ∈ Metric.ball (0 : V) R,
      HasFDerivAt s (planarFluxForm (fun y => matMulE (A.a y) (smoothGradField v y)) x) x) :
    InjOn (fun z => (v (Complex.orthonormalBasisOneI.repr z) : ℂ) +
      (s (Complex.orthonormalBasisOneI.repr z) : ℂ) * Complex.I) (Metric.ball (0 : ℂ) R) := by
  have hinj := hu.injOn_pair_of_coordinate_boundary_stream hR B hAB hdet hc huv hbd hstream
  intro z hz w hw hzw
  apply Complex.orthonormalBasisOneI.repr.injective
  apply hinj (by simpa using hz) (by simpa using hw)
  apply Prod.ext
  · have hh := congrArg Complex.re hzw
    simpa using hh
  · have hh := congrArg Complex.im hzw
    simpa using hh

theorem IsSolution.injOn_complex_stream_of_coordinate_trace
    {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {A : EllipticCoeff 2 (Metric.ball (0 : V) R)} {u v s : V → ℝ} (hu : IsSolution A u)
    (B : SmoothEllipticBilinearForm 2 (univ : Set V))
    (hAB : EqOn A.a B.a (Metric.ball (0 : V) R))
    (hdet : ∀ x ∈ Metric.ball (0 : V) R, (A.a x).det = 1)
    (ht : MemH01 (fun x => u x - x 0) (Metric.ball (0 : V) R))
    (hv : ContinuousOn v (Metric.ball (0 : V) r))
    (huv : u =ᵐ[volume.restrict (Metric.ball (0 : V) r)] v)
    (hs : ∀ x ∈ Metric.ball (0 : V) r,
      HasFDerivAt s (planarFluxForm (fun y => matMulE (A.a y) (smoothGradField v y)) x) x) :
    InjOn (fun z => (v (Complex.orthonormalBasisOneI.repr z) : ℂ) +
      (s (Complex.orthonormalBasisOneI.repr z) : ℂ) * Complex.I) (Metric.ball (0 : ℂ) r) := by
  obtain ⟨v₁, s₁, _, _, hc, huv₁, hveq, hseq, hbd, hds⟩ :=
    hu.exists_dirichlet_stream_boundary_extension hr hrR B hAB 0 ht hv huv hs
  have hinj := hu.injOn_complex_stream_of_coordinate_boundary (hr.trans_le hrR) B hAB hdet
    hc huv₁ hbd hds
  intro x hx y hy hxy
  have hxV : Complex.orthonormalBasisOneI.repr x ∈ Metric.ball (0 : V) r := by simpa using hx
  have hyV : Complex.orthonormalBasisOneI.repr y ∈ Metric.ball (0 : V) r := by simpa using hy
  apply hinj (Metric.ball_subset_ball hrR hx) (Metric.ball_subset_ball hrR hy)
  change (v₁ (Complex.orthonormalBasisOneI.repr x) : ℂ) +
    (s₁ (Complex.orthonormalBasisOneI.repr x) : ℂ) * Complex.I =
      (v₁ (Complex.orthonormalBasisOneI.repr y) : ℂ) +
        (s₁ (Complex.orthonormalBasisOneI.repr y) : ℂ) * Complex.I
  rw [hveq hxV, hseq hxV, hveq hyV, hseq hyV]
  exact hxy

end DeGiorgi

end

end

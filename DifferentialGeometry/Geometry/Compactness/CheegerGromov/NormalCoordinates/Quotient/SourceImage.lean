import DifferentialGeometry.Analysis.Calculus.MapConvergence.Image
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Quotient.Topology
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Coordinates
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Convergence

set_option autoImplicit false
noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Nat → Type u}
  [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)] [∀ k, IsManifold I ∞ (M k)]
  [∀ k, T2Space (M k)] [∀ k, SigmaCompactSpace (M k)]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
variable [∀ k, PseudoEMetricSpace (M k)] [∀ k, RiemannianBundle (fun x : M k => TangentSpace I x)]
  [∀ k, IsRiemannianManifold I (M k)] [∀ k, CompleteSpace (M k)]
  [∀ k, IsContinuousRiemannianBundle E (fun x : M k => TangentSpace I x)]

variable
    {ι : Type uE} (g : ∀ k, SmoothRiemannianMetric I (M k))
    (hEnorm : ∀ k (x : M k) (v : TangentSpace I x), ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((g k).inner x v v)))
    (x : ι → ∀ k, M k) {ρ : Real} (hρ : 0 < ρ)
    (c : ∀ i k, IntrinsicBallChart (I := I) (g k) (hEnorm k) (x i k) ρ)
    (near : ι → ι → Bool)
    (hclass : ∀ i j, ∀ᶠ k in atTop,
      (near i j = true → edist (x i k) (x j k) < ENNReal.ofReal (ρ / 4)) ∧
      (near i j = false → ENNReal.ofReal (ρ / 4) ≤ edist (x i k) (x j k)))
    (J : {a : ι × ι // near a.1 a.2 = true} → E → E)
    (hcont : ∀ a, ContinuousOn (J a) (Metric.ball (0 : E) (ρ / 2)))
    (hconv : ∀ a, CheegerGromovCompactness.MapCInfConvergenceOnCompacts (Metric.ball (0 : E) (ρ / 2))
      (fun k => ((c a.1.1 k).toNormalBallChart (g k) (hEnorm k) (x a.1.1 k) hρ).transition
        ((c a.1.2 k).toNormalBallChart (g k) (hEnorm k) (x a.1.2 k) hρ)) (J a))

theorem IntrinsicBallChart.eventually_chart_core_subset_image [Finite ι] :
    let D := IntrinsicBallChart.bufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv
    let U : TopologicalSpace.Opens E := ⟨Metric.ball (0 : E) (ρ / 8), Metric.isOpen_ball⟩
    let chartDomain : Set D.toGlueData.glued → ι → Set E := fun V i =>
      Subtype.val '' ((fun z : U => D.toGlueData.ι i z) ⁻¹' V)
    let coords : (∀ k, D.toGlueData.glued → M k) → ι → ℕ → E → E := fun F i k z =>
      @dite E (z ∈ U) (Classical.propDecidable _) (fun hz =>
        (c i k).hom.symm (F k (D.toGlueData.ι i ⟨z, hz⟩))) (fun _ => 0)
    ∀ C : ChartedSpace E D.toGlueData.glued, letI := C
      (∀ i : ι, ContMDiff (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) ∞
        (fun z : U => D.toGlueData.ι i z)) →
      ∀ (V : TopologicalSpace.Opens D.toGlueData.glued),
      IntrinsicBallChart.transitionGlueCompactCore g hEnorm x hρ c near hclass J hcont hconv ⊆ V →
      ∀ (F : ∀ k, D.toGlueData.glued → M k),
      (∀ᶠ k in atTop, ContMDiffOn (modelWithCornersSelf ℝ E) I ∞ (F k) V) →
      (∀ i, CheegerGromovCompactness.MapCInfConvergenceOnCompacts (chartDomain V i)
        (fun k => coords F i k) id) →
      (∀ i (L : Set E), IsCompact L → L ⊆ chartDomain V i →
        ∀ᶠ k in atTop, ∀ (z : E) (hz : z ∈ U), z ∈ L →
          F k (D.toGlueData.ι i ⟨z, hz⟩) ∈ (c i k).hom.target) →
      ∀ᶠ k in atTop, ∀ i, (c i k).hom '' Metric.closedBall 0 (ρ / 10) ⊆ F k '' V := by
  intro D U chartDomain coords C hchart V hcore F hFsmooth hFconv hFtarget
  classical
  let sU : OpenPartialHomeomorph U E := by
    letI : Nonempty U := ⟨⟨0, Metric.mem_ball_self (by positivity)⟩⟩
    exact U.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  let e : ι → OpenPartialHomeomorph D.toGlueData.glued E := fun i => by
    letI : Nonempty (D.U i) := ⟨⟨0, Metric.mem_ball_self (by positivity)⟩⟩
    let e0 := (D.ι_isOpenEmbedding i).toOpenPartialHomeomorph (D.toGlueData.ι i)
    exact OpenPartialHomeomorph.trans' e0.symm sU rfl
  have he_target (i : ι) : (e i).target = U := by
    dsimp only [e]
    change (sU.target : Set E) = U
    ext x
    simp [sU, U, Metric.mem_ball, dist_eq_norm]
  have he_symm (i : ι) (z : E) (hz : z ∈ (e i).target) :
      (e i).symm z = D.toGlueData.ι i ⟨z, by simpa [he_target i, U] using hz⟩ := by
    have hzU : z ∈ U := by simpa [he_target i] using hz
    dsimp only [e]
    change D.toGlueData.ι i (sU.symm z) =
      D.toGlueData.ι i ⟨z, by simpa [he_target i, U] using hz⟩
    congr 1
    apply Subtype.ext
    let hne : Nonempty U := ⟨⟨0, Metric.mem_ball_self (by positivity)⟩⟩
    exact congrArg Subtype.val
      (@Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv U E _ _ Subtype.val
        U.isOpen.isOpenEmbedding_subtypeVal hne ⟨z, hzU⟩)
  have hdom : ∀ i, chartDomain (V : Set _) i =
      (e i).target ∩ (e i).symm ⁻¹' (V : Set _) := by
    intro i
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hwT : (w : E) ∈ (e i).target := by
        simp [he_target i]
      refine ⟨hwT, ?_⟩
      simpa [he_symm i w hwT] using hw
    · rintro ⟨hzT, hzV⟩
      have hzU : z ∈ U := by simpa [he_target i] using hzT
      refine ⟨⟨z, hzU⟩, ?_, rfl⟩
      have hsymm := he_symm i z hzT
      simpa [hsymm] using hzV
  have hK : IsCompact (Metric.closedBall (0 : E) (ρ / 10)) :=
    isCompact_closedBall _ _
  have hKtarget : ∀ i, Metric.closedBall (0 : E) (ρ / 10) ⊆ (e i).target := by
    intro i z hz
    have hzU : z ∈ U := Metric.closedBall_subset_ball (by linarith) hz
    simpa [he_target i] using hzU
  have hKsource : ∀ i, (e i).symm '' Metric.closedBall (0 : E) (ρ / 10) ⊆ (V : Set _) := by
    intro i x hx
    rcases hx with ⟨z, hz, rfl⟩
    have hzT := hKtarget i hz
    rw [he_symm i z hzT]
    exact hcore (mem_iUnion.mpr ⟨i, ⟨⟨z, hz⟩, rfl⟩⟩)
  have hcoord : ∀ i,
      CheegerGromovCompactness.MapCInfConvergenceOnCompacts
        ((e i).target ∩ (e i).symm ⁻¹' (V : Set _))
        (fun n z => coords F i n z) id := by
    intro i
    simpa [hdom i] using hFconv i
  have hsmooth : ∀ i (L : Set E), IsCompact L →
      L ⊆ (e i).target ∩ (e i).symm ⁻¹' (V : Set _) →
      ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (fun z => coords F i k z) L := by
    intro i L hL hLD
    have hLchart : L ⊆ chartDomain (V : Set _) i := by
      simpa [hdom i] using hLD
    filter_upwards [hFtarget i L hL hLchart, hFsmooth] with k hk hsk
    exact DifferentialGeometry.Topology.Manifold.contDiffOn_of_open_coordinate_map
      U V.isOpen (hchart i) hsk (c i k).hom
      (fun z hz => by simpa [he_target i] using (hLD hz).1)
      (fun z hz => by
        have hzT := (hLD hz).1
        simpa [he_symm i z hzT] using (hLD hz).2)
      (fun z hz => hk z (by simpa [he_target i] using (hLD hz).1) hz)
      (fun z => by dsimp only [coords]; rw [dite_eq_left z.property]; rfl)
  have hA : ∀ i (L : Set E), IsCompact L →
      L ⊆ (e i).target ∩ (e i).symm ⁻¹' (V : Set _) →
      ∀ᶠ k in atTop, EqOn (fun z => (c i k).hom (coords F i k z))
        (fun z => F k ((e i).symm z)) L := by
    intro i L hL hLD
    have hLchart : L ⊆ chartDomain (V : Set _) i := by
      simpa [hdom i] using hLD
    filter_upwards [hFtarget i L hL hLchart] with k hk
    intro z hz
    have hzD := hLD hz
    have hzU : z ∈ U := by simpa [he_target i] using hzD.1
    have hcoords : coords F i k z =
        (c i k).hom.symm (F k ((e i).symm z)) := by
      simp [coords, hzU, he_symm i z hzD.1]
    change (c i k).hom (coords F i k z) = F k ((e i).symm z)
    rw [hcoords]
    have hk' : F k ((e i).symm z) ∈ (c i k).hom.target := by
      simpa [he_symm i z hzD.1] using hk z hzU hz
    exact (c i k).hom.right_inv hk'
  obtain ⟨L, hL, hKL, hLV, hcapture⟩ :=
    IsCompact.eventually_subset_image_of_chart_convergence
      (E := E) (H := H) (Q := D.toGlueData.glued)
      (I := I) (M := M) (ι := ι)
      (e := e) (c := fun i k => (c i k).hom)
      (A := fun i k z => coords F i k z)
      (F := F) (U := (V : Set _)) (K := Metric.closedBall (0 : E) (ρ / 10))
      V.isOpen hK hKtarget hKsource hcoord hsmooth hA
  refine hcapture.mono ?_
  intro k hk i
  exact (hk i).trans (image_mono hLV)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end

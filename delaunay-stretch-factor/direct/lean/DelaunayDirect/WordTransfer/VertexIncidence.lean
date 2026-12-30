import DelaunayDirect.WordTransfer.SectionChord
import DelaunayDirect.WordTransfer.SideState

namespace DelaunayDirect.WordTransfer

open DirectModel Real

noncomputable section

namespace QueryFrame.InOpenChord

variable {F : QueryFrame} {T : Triangle} {P D : Pt} (h : F.InOpenChord T P)

include h

theorem entry :
    (entryAt (F.sectionAngle T)).IsEntry ∧
    (entryAt (F.sectionAngle T)).h = F.Y T.circumdisk.center / T.circumdisk.radius :=
  ⟨entryAt_isEntry h.angle_mem.1 h.angle_mem.2, h.cos_angle⟩

theorem exit :
    (exitAt (F.sectionAngle T)).IsExit ∧
    (exitAt (F.sectionAngle T)).h = F.Y T.circumdisk.center / T.circumdisk.radius :=
  ⟨exitAt_isExit h.angle_mem.1 h.angle_mem.2, h.cos_angle⟩

theorem entry_value (hd : D ∈ T.vertices) (hy : F.Y D = 0) (hx : F.X D < F.X P)
    (C fD : ℝ) :
    F.incidenceValue C T fD fD (entryAt (F.sectionAngle T)) = fD - C * F.X D := by
  rw [incidenceValue, H_entry h.entry.1, h.X_entry hd hy hx]
  simp only [entryAt, sin_pi_sub]
  ring

theorem exit_value (hd : D ∈ T.vertices) (hy : F.Y D = 0) (hx : F.X P < F.X D)
    (C fD : ℝ) :
    F.incidenceValue C T fD fD (exitAt (F.sectionAngle T)) = fD - C * F.X D := by
  rw [incidenceValue, H_exit h.exit.1, h.X_exit hd hy hx]
  simp only [exitAt]
  ring

end QueryFrame.InOpenChord

namespace Consecutive

variable {S : Finset Pt} {D : DelaunayTriangulation S} {T : Triangle}
  {u v : S} {P : Pt} (huv : Consecutive u v)

include huv

theorem inOpenChord (hT : T ∈ D.triangles) (hp : Sbtw ℝ u.val P v.val) (hpT : P ∈ T.region) :
    huv.frame.InOpenChord T P :=
  .of_mem_region (huv.frame.sbtw_iff.mp hp).1 hpT
    (fun hv => huv.notMem hp (D.vertices_subset T hT hv))

theorem incidenceValue_u (hT : T ∈ D.triangles) (hu : u.val ∈ T.region)
    (hp : Sbtw ℝ u.val P v.val) (hpT : P ∈ T.region) (C : ℝ) (f : S → ℝ) :
    huv.frame.incidenceValue C T (f u) (f u) (entryAt (huv.frame.sectionAngle T)) = f u := by
  have h := huv.inOpenChord hT hp hpT
  have hd : huv.frame.u ∈ T.vertices := vertex_of_site_mem_region hT u.property hu
  have hx : huv.frame.X huv.frame.u < huv.frame.X P := by
    rw [huv.frame.X_u]
    exact (huv.frame.sbtw_iff.mp hp).2.1
  rw [h.entry_value hd huv.frame.Y_u hx, huv.frame.X_u, mul_zero, sub_zero]

theorem incidenceValue_v (hT : T ∈ D.triangles) (hv : v.val ∈ T.region)
    (hp : Sbtw ℝ u.val P v.val) (hpT : P ∈ T.region) (C : ℝ) (f : S → ℝ) :
    huv.frame.incidenceValue C T (f v) (f v) (exitAt (huv.frame.sectionAngle T)) =
      f v - C * dist u v := by
  have h := huv.inOpenChord hT hp hpT
  have hd : huv.frame.v ∈ T.vertices := vertex_of_site_mem_region hT v.property hv
  have hx : huv.frame.X P < huv.frame.X huv.frame.v := by
    rw [huv.frame.X_v]
    exact (huv.frame.sbtw_iff.mp hp).2.2
  rw [h.exit_value hd huv.frame.Y_v hx, huv.frame.X_v]
  rfl

end Consecutive

end

end DelaunayDirect.WordTransfer

import DelaunayChains.SignedCriterion.GateStates

noncomputable section

namespace DelaunayChains.SignedCriterion
open Real Side Ladder

def wMinus (O : Disk) : Pt := O.arcPoint upper (-O.arcHalfAngle upper)
def wPlus (O : Disk) : Pt := O.arcPoint upper (O.arcHalfAngle upper)

theorem x_wMinus (O : Disk) : x (wMinus O) = x O.center - O.radius * cos (gamma O) := by
  rw [wMinus, O.x_arcPoint, sin_neg, arcHalfAngle_upper, add_comm (π / 2),
    sin_add_pi_div_two, mul_neg, sub_eq_add_neg]

theorem x_wPlus (O : Disk) : x (wPlus O) = x O.center + O.radius * cos (gamma O) := by
  rw [wPlus, O.x_arcPoint, arcHalfAngle_upper, add_comm (π / 2), sin_add_pi_div_two]

theorem arcPos_ends {O : Disk} (hw : |y O.center| < O.radius) (s : Side) :
    O.arcPos s (wMinus O) = -O.arcHalfAngle s ∧ O.arcPos s (wPlus O) = O.arcHalfAngle s := by
  have hc := (O.arcHalfAngle_spec upper hw).2
  have hx := mul_pos O.radius_pos (cos_pos_of_mem_Ioo (abs_lt.mp ((abs_gamma_lt_iff O).mpr hw)))
  constructor
  · apply O.arcPos_left s (O.arcPoint_mem_circle upper _)
    · rw [← Side.height_eq_zero_iff upper, O.height_arcPoint, cos_neg, hc, add_neg_cancel]
    · rw [← wMinus, x_wMinus]
      exact sub_lt_self _ hx
  · apply O.arcPos_right s (O.arcPoint_mem_circle upper _)
    · rw [← Side.height_eq_zero_iff upper, O.height_arcPoint, hc, add_neg_cancel]
    · rw [← wPlus, x_wPlus]
      exact lt_add_of_pos_right _ hx

namespace Gate
variable (G : Gate) {O : Disk}

def endpoint : Side → Pt
  | upper => G.a
  | lower => G.b

def inRail (O : Disk) (s : Side) : ℝ :=
  O.radius * (O.arcPos s (G.endpoint s) - O.arcPos s (wMinus O))

def outRail (O : Disk) (s : Side) : ℝ :=
  O.radius * (O.arcPos s (wPlus O) - O.arcPos s (G.endpoint s))

theorem inRails (hG : G.OnCircle O) :
    G.inRail O upper = O.radius * (G.theta O + gamma O - G.phi) ∧
    G.inRail O lower = O.radius * (G.theta O - gamma O + G.phi) := by
  have hw := G.center_height_lt hG
  simp only [inRail, endpoint, (arcPos_ends hw upper).1, (arcPos_ends hw lower).1,
    sub_neg_eq_add, (G.positions hG).1, (G.positions hG).2, and_self]

theorem outRails (hG : G.OnCircle O) :
    G.outRail O upper = O.radius * (π - G.theta O + gamma O + G.phi) ∧
    G.outRail O lower = O.radius * (π - G.theta O - gamma O - G.phi) := by
  have total (s : Side) :
      G.inRail O s + G.outRail O s = O.radius * (2 * O.arcHalfAngle s) := by
    obtain ⟨hl, hr⟩ := arcPos_ends (G.center_height_lt hG) s
    rw [inRail, outRail, hl, hr]
    ring
  have hu := total upper
  have hl := total lower
  rw [(G.inRails hG).1, arcHalfAngle_upper] at hu
  rw [(G.inRails hG).2, arcHalfAngle_lower] at hl
  exact ⟨by linarith only [hu], by linarith only [hl]⟩

theorem terminal_rails_pos (hG : G.OnCircle O) (s : Side) :
    0 < G.inRail O s ∧ 0 < G.outRail O s := by
  have h := (signedDomain_iff_positions true _ _ _).mp (G.signedDomain hG true)
  simp only [psi, add_sub_cancel_right, Set.mem_Ioo] at h
  cases s
  · rw [(G.inRails hG).1, (G.outRails hG).1]
    exact ⟨mul_pos O.radius_pos h.1.1, mul_pos O.radius_pos (by linarith only [h.1.2])⟩
  · rw [(G.inRails hG).2, (G.outRails hG).2]
    exact ⟨mul_pos O.radius_pos h.2.1, mul_pos O.radius_pos (by linarith only [h.2.2])⟩

theorem contact_interior (hG : G.OnCircle O) {c : Pt} (hc : c ∈ openSegment ℝ G.a G.b) :
    c ∈ O.openDisk :=
  openSegment_subset_ball_of_ne (Metric.sphere_subset_closedBall hG.1)
    (Metric.sphere_subset_closedBall hG.2) (dist_pos.mp G.length_pos) hc

variable {n : ℕ} (C : DiskChain (n + 1))

theorem wMinus_eq_source : wMinus (C.disk 0) = C.pos .source := by
  have hG : (ofChain C 0).OnCircle (C.disk 0) := ofChain_left C 0
  have hc := (ofChain C 0).contact_interior hG (C.contact_mem 0)
  obtain ⟨hy, hx⟩ := ((C.disk 0).axis_ends upper ((ofChain C 0).center_height_lt hG)
    (C.axis _) hc).2
  have hu : x (C.pos .source) < x (C.contact (0 : Fin (n + 1)).castSucc.succ) := by
    rw [← C.start]
    exact C.contacts (Fin.succ_pos _)
  have hl := ((C.disk 0).arcPos_axis_chord upper C.source_on
    ((C.disk 0).arcPoint_mem_circle upper _) C.source_axis hy (hu.trans hx)).1
  rw [wMinus, ← hl, Disk.arcPoint_arcPos _ _ C.source_on]

theorem wPlus_eq_sink : wPlus (C.disk (Fin.last (n + 1))) = C.pos .sink := by
  let j := Fin.last n
  let O := C.disk (Fin.last (n + 1))
  have hG : (ofChain C j).OnCircle O := ofChain_right C j
  have hc := (ofChain C j).contact_interior hG (C.contact_mem j)
  obtain ⟨hy, hx⟩ := (O.axis_ends upper ((ofChain C j).center_height_lt hG) (C.axis _) hc).1
  have hv : x (C.contact j.castSucc.succ) < x (C.pos .sink) := by
    rw [← C.finish, ← Fin.castSucc_succ]
    exact C.contacts (Fin.castSucc_lt_last _)
  have hr := (O.arcPos_axis_chord upper (O.arcPoint_mem_circle upper _) C.sink_on
    hy C.sink_axis (hx.trans hv)).2
  rw [wPlus, ← hr, Disk.arcPoint_arcPos _ _ C.sink_on]

theorem endpoint_ofChain {m : ℕ} (A : DiskChain m) (j : Fin m) (s : Side) :
    (ofChain A j).endpoint s = A.pos (.gate j s) := by cases s <;> rfl

theorem inRail_ofChain (s : Side) : (ofChain C 0).inRail (C.disk 0) s = C.rail 0 s := by
  have ht : tag (0 : Fin (n + 2)).succ s = .gate 0 s := tag_gate (0 : Fin (n + 1)) s
  rw [inRail, endpoint_ofChain, wMinus_eq_source, DiskChain.rail, ht, Fin.castSucc_zero, tag_zero]

theorem outRail_ofChain (s : Side) :
    (ofChain C (Fin.last n)).outRail (C.disk (Fin.last (n + 1))) s =
      C.rail (Fin.last (n + 1)) s := by
  have ht : tag (Fin.last (n + 1)).castSucc s = .gate (Fin.last n) s := by
    rw [← Fin.succ_last, Fin.castSucc_succ, tag_gate]
  rw [outRail, endpoint_ofChain, wPlus_eq_sink, DiskChain.rail, ht, Fin.succ_last, tag_last]

end Gate
end DelaunayChains.SignedCriterion

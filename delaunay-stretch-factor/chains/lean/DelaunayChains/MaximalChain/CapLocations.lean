module

public import DelaunayChains.MaximalChain.AlignedStrip
public import DelaunayChains.MaximalChain.CapLifts

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side Set

def axisLeft (O : Disk) : Pt := O.arcPoint upper (-O.arcHalfAngle upper)
def axisRight (O : Disk) : Pt := O.arcPoint upper (O.arcHalfAngle upper)

theorem axisLeft_on (O : Disk) : axisLeft O ∈ O.circle := O.arcPoint_mem_circle _ _
theorem axisRight_on (O : Disk) : axisRight O ∈ O.circle := O.arcPoint_mem_circle _ _

theorem axis_ends_of_chord (O : Disk) {u w : Pt} (hu : u ∈ O.circle) (hw : w ∈ O.circle)
    (yu : y u = 0) (yw : y w = 0) (hx : x u < x w) :
    axisLeft O = u ∧ axisRight O = w := by
  obtain ⟨hl, hr⟩ := O.arcPos_axis_chord upper hu hw yu yw hx
  rw [axisLeft, axisRight, ← hl, ← hr, O.arcPoint_arcPos upper hu, O.arcPoint_arcPos upper hw]
  exact ⟨rfl, rfl⟩

variable {n m : ℕ} {p q : Fin (n + 2)}

theorem StripSize.first_lt_last (r : StripSize p q m) (hk : 2 ≤ q.val - p.val) :
    (0 : Fin (m + 1)) < Fin.last m := by
  unfold StripSize at r
  change 0 < m
  omega

namespace InteriorStripMin

variable {C : DiskChain n} {s t : Side} {v : Fin (n + 2) → Pt}
  (h : InteriorStripMin p q C s t v) (hk : 2 ≤ q.val - p.val) (r : StripSize p q m)

theorem aligned_axis_ends (j : Fin m) (i : Fin (m + 1)) (hi : i = j.castSucc ∨ i = j.succ) :
    (y (axisLeft (h.alignedDisk hk r i)) = 0 ∧
      x (axisLeft (h.alignedDisk hk r i)) < x (h.alignedContact hk r j.castSucc.succ)) ∧
    (y (axisRight (h.alignedDisk hk r i)) = 0 ∧
      x (h.alignedContact hk r j.castSucc.succ) < x (axisRight (h.alignedDisk hk r i))) := by
  apply (h.alignedDisk hk r i).axis_ends upper (h.aligned_axis_width hk r i)
    (h.aligned_axis hk r _)
  obtain ⟨hl, hr⟩ := h.aligned_contact_interior hk r j
  rcases hi with rfl | rfl
  · exact hl
  · exact hr

theorem aligned_gateSide_axis (j : Fin m) {z : Pt} (hz : y z = 0) :
    gateSide C (r.gate j) ((h.motion hk).symm z) =
      2 * (x (h.alignedDisk hk r j.succ).center - x (h.alignedDisk hk r j.castSucc).center) *
        (x z - x (h.alignedContact hk r j.castSucc.succ)) := by
  have pull (w : Pt) :
      (h.alignedDisk hk r j.castSucc).powerDiff (h.alignedDisk hk r j.succ) w =
        gateSide C (r.gate j) ((h.motion hk).symm w) := by
    obtain ⟨a, rfl⟩ := (h.motion hk).surjective w
    simp only [alignedDisk, r.disk_castSucc, r.disk_succ, gateSide, Disk.powerDiff_apply,
      Disk.power_map, AffineIsometryEquiv.symm_apply_apply]
  have hc : gateSide C (r.gate j) ((h.motion hk).symm
      (h.alignedContact hk r j.castSucc.succ)) = 0 := by
    rw [alignedContact, AffineIsometryEquiv.symm_apply_apply]
    exact gateSide_zero C (r.gate j) (h.visits.1 _)
  rw [← (h.alignedDisk hk r j.castSucc).powerDiff_sub_of_y_eq (h.alignedDisk hk r j.succ)
    (hz.trans (h.aligned_axis hk r j.castSucc.succ).symm), pull, pull, hc, sub_zero]

theorem aligned_gateSide_ends (j : Fin m) (i : Fin (m + 1)) (hi : i = j.castSucc ∨ i = j.succ) :
    gateSide C (r.gate j) ((h.motion hk).symm (axisLeft (h.alignedDisk hk r i))) < 0 ∧
    0 < gateSide C (r.gate j) ((h.motion hk).symm (axisRight (h.alignedDisk hk r i))) := by
  obtain ⟨⟨yl, xl⟩, yr, xr⟩ := h.aligned_axis_ends hk r j i hi
  have step := mul_pos zero_lt_two (sub_pos.mpr (h.aligned_centers hk r j.castSucc_lt_succ))
  rw [h.aligned_gateSide_axis hk r j yl, h.aligned_gateSide_axis hk r j yr]
  exact ⟨mul_neg_of_pos_of_neg step (sub_neg.mpr xl), mul_pos step (sub_pos.mpr xr)⟩

theorem aligned_left_source :
    axisLeft (h.alignedDisk hk r 0) = h.alignedPos hk r .source := by
  obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last (r.first_lt_last hk).ne
  obtain ⟨yr, xr⟩ := (h.aligned_axis_ends hk r j 0 (Or.inl hj.symm)).2
  have ys := h.aligned_axis hk r 0
  have xs := h.aligned_contacts hk r (Fin.succ_pos j.castSucc)
  simp only [h.aligned_start hk r] at ys xs
  exact (axis_ends_of_chord _ (h.aligned_source_on hk r) (axisRight_on _) ys yr (xs.trans xr)).1

theorem aligned_right_sink :
    axisRight (h.alignedDisk hk r (Fin.last m)) = h.alignedPos hk r .sink := by
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero (r.first_lt_last hk).ne'
  obtain ⟨yl, xl⟩ := (h.aligned_axis_ends hk r j (Fin.last m) (Or.inr hj.symm)).1
  have yt := h.aligned_axis hk r (Fin.last (m + 1))
  have xt := h.aligned_contacts hk r (Fin.strictMono_succ j.castSucc_lt_last)
  simp only [Fin.succ_last, h.aligned_finish hk r] at yt xt
  exact (axis_ends_of_chord _ (axisLeft_on _) (h.aligned_sink_on hk r) yl yt (xl.trans xt)).2

theorem motion_symm_on (i : Fin (m + 1)) {z : Pt} (hz : z ∈ (h.alignedDisk hk r i).circle) :
    (h.motion hk).symm z ∈ (C.disk (r.disk i)).circle := by
  rw [← Disk.mem_circle_map _ (h.motion hk), AffineIsometryEquiv.apply_symm_apply]
  exact hz

theorem aligned_entry_interior (j : Fin m) :
    ∃ θ ∈ Ioo (entryArg C (r.disk j.succ) lower) (entryArg C (r.disk j.succ) upper),
      h.motion hk ((C.disk (r.disk j.succ)).arcPoint upper θ) =
        axisLeft (h.alignedDisk hk r j.succ) := by
  have hs := (h.aligned_gateSide_ends hk r j j.succ (Or.inr rfl)).1
  have hon := h.motion_symm_on hk r j.succ (axisLeft_on _)
  rw [r.disk_succ] at hon ⊢
  obtain ⟨θ, hθ, he⟩ := entry_lift_of_neg C (r.gate j) hon hs
  exact ⟨θ, hθ, (h.motion hk).eq_symm_apply.mp he⟩

theorem aligned_exit_interior (j : Fin m) :
    ∃ θ ∈ Ioo (exitArg C (r.disk j.castSucc) upper) (exitArg C (r.disk j.castSucc) lower),
      h.motion hk ((C.disk (r.disk j.castSucc)).arcPoint upper θ) =
        axisRight (h.alignedDisk hk r j.castSucc) := by
  have hs := (h.aligned_gateSide_ends hk r j j.castSucc (Or.inl rfl)).2
  have hon := h.motion_symm_on hk r j.castSucc (axisRight_on _)
  rw [r.disk_castSucc] at hon ⊢
  obtain ⟨θ, hθ, he⟩ := exit_lift_of_pos C (r.gate j) hon hs
  exact ⟨θ, hθ, (h.motion hk).eq_symm_apply.mp he⟩

theorem aligned_entry_lift (i : Fin (m + 1)) :
    ∃ θ ∈ Icc (entryArg C (r.disk i) lower) (entryArg C (r.disk i) upper),
      h.motion hk ((C.disk (r.disk i)).arcPoint upper θ) = axisLeft (h.alignedDisk hk r i) ∧
      (i = 0 → θ = entryArg C (r.disk i) s) := by
  cases i using Fin.cases with
  | zero =>
    refine ⟨_, entryArg_mem C (r.disk 0) s, ?_, fun _ => rfl⟩
    rw [entry_point, ← r.column_castSucc, Fin.castSucc_zero, r.column_zero,
      h.aligned_left_source hk r]
    rfl
  | succ j =>
    obtain ⟨θ, hθ, he⟩ := h.aligned_entry_interior hk r j
    exact ⟨θ, Ioo_subset_Icc_self hθ, he, fun hi => (Fin.succ_ne_zero j hi).elim⟩

theorem aligned_exit_lift (i : Fin (m + 1)) :
    ∃ θ ∈ Icc (exitArg C (r.disk i) upper) (exitArg C (r.disk i) lower),
      h.motion hk ((C.disk (r.disk i)).arcPoint upper θ) = axisRight (h.alignedDisk hk r i) ∧
      (i = Fin.last m → θ = exitArg C (r.disk i) t) := by
  cases i using Fin.lastCases with
  | last =>
    refine ⟨_, exitArg_mem C (r.disk (Fin.last m)) t, ?_, fun _ => rfl⟩
    rw [exit_point, ← r.column_succ, Fin.succ_last, r.column_last, h.aligned_right_sink hk r]
    rfl
  | cast j =>
    obtain ⟨θ, hθ, he⟩ := h.aligned_exit_interior hk r j
    exact ⟨θ, Ioo_subset_Icc_self hθ, he, fun hi => (Fin.castSucc_ne_last j hi).elim⟩

end InteriorStripMin
end DelaunayChains.MaximalChain

import DelaunayDirect.StripConstruction.BoundaryRanges
import DelaunayDirect.StripConstruction.BoundaryRows

noncomputable section
namespace DelaunayDirect.StripConstruction

open Real Set

variable {p : GroupProfile} {n k : ℕ} {e : BoundaryEntry}

theorem Fan.entry_range (F : Fan n) (he : e ∈ List.ofFn F.entry) :
    e.w ∈ Ioo (-(15 / 10)) 0 := by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
  have hj : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have h := mul_le_mul_of_nonneg_right hj F.u_pos.le
  change -((2 * j.val + 1) * F.u) ∈ _
  constructor
  · linarith only [h, F.n_mul_u, F.hb.2, F.u_pos]
  · exact neg_lt_zero.mpr (mul_pos (by positivity) F.u_pos)

theorem Fan.row_decreasing (F : Fan n) :
    (List.ofFn F.entry).Pairwise (fun a b => b.w < a.w) := by
  rw [List.pairwise_ofFn]
  intro i j hij
  have h : (i.val : ℝ) < j.val := Nat.cast_lt.mpr hij
  exact neg_lt_neg (mul_lt_mul_of_pos_right (by linarith only [h]) F.u_pos)

namespace GroupWord

variable (w : GroupWord p n k)

def firstRegular := (List.ofFn w.firstBlock).flatten

def secondRegular := (List.ofFn w.secondBlock).tail.reverse.flatten ++
  (List.ofFn (w.switchEntry ⟨0, w.hk⟩)).reverse

def exceptionalPairs := (List.ofFn (w.group ⟨0, w.hk⟩).lowEntry).reverse

theorem rightHalf_eq_rows :
    w.rightHalf = List.ofFn w.fan.entry ++ (w.firstRegular ++
      (w.lastEntry :: (w.secondRegular ++ w.exceptionalPairs))) := by
  have hn : List.ofFn w.secondBlock ≠ [] := by
    intro h
    have hl := congrArg List.length h
    rw [List.length_ofFn, List.length_nil] at hl
    exact w.hk.ne' hl
  have h := List.cons_head_tail hn
  rw [List.head_ofFn] at h
  rw [rightHalf, List.append_assoc, ← h, List.reverse_cons, List.flatten_append,
    List.flatten_singleton, secondBlock, ite_eq_left (show Even (0 : ℕ) from ⟨0, rfl⟩),
    lowBlock, secondRegular, List.append_assoc]
  rfl

theorem exceptionalPairs_decreasing :
    w.exceptionalPairs.Pairwise (fun a b => b.w < a.w) := by
  rw [exceptionalPairs, List.pairwise_reverse, List.pairwise_ofFn]
  exact (w.group ⟨0, w.hk⟩).lowEntry_strictMono

theorem lastEntry_range : w.lastEntry.w ∈ Icc (-(198 / 100)) (-(117 / 100)) := by
  rw [w.lastEntry_data.1]
  split <;> constructor <;> linarith only [p.hy.1, p.hy.2, pi_gt_d2, pi_lt_d2]

namespace ArgumentBounds

variable {w : GroupWord p n k} (h : w.ArgumentBounds)

include h

private theorem highBlock_range {i : Fin k} (he : e ∈ w.highBlock i) :
    e.w + π ∈ Ioo (184 / 100) (192 / 100) := by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
  exact h.high i j

private theorem later_lowBlock_range {i : Fin k} (hi : 0 < i.val) (he : e ∈ w.lowBlock i) :
    e.w + π ∈ Ioo (483 / 1000) (195 / 100) := by
  simp only [lowBlock, List.mem_append, List.mem_reverse, List.mem_ofFn] at he
  rcases he with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨lt_trans (by norm_num) (h.switch i j).1, (h.switch i j).2⟩
  · exact ⟨(h.later i hi j).1, (h.later i hi j).2.trans (by norm_num)⟩

theorem firstRegular_range (he : e ∈ w.firstRegular) :
    e.w ∈ Icc (-(195 / 100)) (-(48 / 100)) := by
  obtain ⟨b, hb, he⟩ := List.mem_flatten.mp he
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
  rw [firstBlock] at he
  split at he
  · have hr := h.highBlock_range he
    constructor <;> linarith only [hr.1, hr.2, pi_gt_d2, pi_lt_d2]
  · rename_i hi
    have hi' : 0 < i.val := Nat.pos_of_ne_zero (fun hz => hi (hz ▸ ⟨0, rfl⟩))
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    have hr := h.later_lowBlock_range hi' (List.mem_reverse.mp hd)
    change -π - d.w ∈ _
    constructor <;> linarith only [hr.1, hr.2]

private theorem later_secondBlock_range {i : Fin k} (hi : 0 < i.val)
    (he : e ∈ w.secondBlock i) : e.w ∈ Icc (-(267 / 100)) (-(119 / 100)) := by
  rw [secondBlock] at he
  split at he
  · have hr := h.later_lowBlock_range hi he
    constructor <;> linarith only [hr.1, hr.2, pi_gt_d2, pi_lt_d4]
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    have hr := h.highBlock_range (List.mem_reverse.mp hd)
    change -π - d.w ∈ _
    constructor <;> linarith only [hr.1, hr.2]

theorem secondRegular_range (he : e ∈ w.secondRegular) :
    e.w ∈ Icc (-(267 / 100)) (-(119 / 100)) := by
  rcases List.mem_append.mp he with hb | hs
  · obtain ⟨b, hb, he⟩ := List.mem_flatten.mp hb
    rw [List.mem_reverse] at hb
    cases k with
    | zero => simp at hb
    | succ k =>
      rw [List.ofFn_succ, List.tail_cons, List.mem_ofFn] at hb
      obtain ⟨i, rfl⟩ := hb
      exact h.later_secondBlock_range (Nat.succ_pos i.val) he
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hs)
    have hr := h.switch ⟨0, w.hk⟩ j
    constructor <;> linarith only [hr.1, hr.2, pi_gt_d2, pi_lt_d2]

theorem exceptionalPairs_range (he : e ∈ w.exceptionalPairs) :
    e.w ∈ Icc (-(340 / 100)) (-(244 / 100)) := by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp he)
  constructor <;> linarith only [(h.first j).1, (h.first j).2, pi_gt_d2, pi_lt_d2]

private theorem second_range (he : e ∈ w.secondRegular ++ w.exceptionalPairs) :
    e.w ∈ Icc (-(340 / 100)) (-(119 / 100)) := by
  rcases List.mem_append.mp he with hr | hx
  · exact Icc_subset_Icc (by norm_num) le_rfl (h.secondRegular_range hr)
  · exact Icc_subset_Icc le_rfl (by norm_num) (h.exceptionalPairs_range hx)

private theorem from_last_range (he : e ∈ w.lastEntry :: (w.secondRegular ++ w.exceptionalPairs)) :
    e.w ∈ Icc (-(340 / 100)) (-(117 / 100)) := by
  rcases List.mem_cons.mp he with rfl | hr
  · exact Icc_subset_Icc (by norm_num) le_rfl w.lastEntry_range
  · exact Icc_subset_Icc le_rfl (by norm_num) (h.second_range hr)

private theorem after_fan_range
    (he : e ∈ w.firstRegular ++ (w.lastEntry :: (w.secondRegular ++ w.exceptionalPairs))) :
    e.w ∈ Icc (-(340 / 100)) (-(48 / 100)) := by
  rcases List.mem_append.mp he with hr | ht
  · exact Icc_subset_Icc (by norm_num) le_rfl (h.firstRegular_range hr)
  · exact Icc_subset_Icc le_rfl (by norm_num) (h.from_last_range ht)

theorem rightHalf_range (he : e ∈ w.rightHalf) : e.w ∈ Ico (-(340 / 100)) 0 := by
  rw [w.rightHalf_eq_rows] at he
  rcases List.mem_append.mp he with hf | hr
  · exact ⟨by linarith only [(w.fan.entry_range hf).1], (w.fan.entry_range hf).2⟩
  · exact ⟨(h.after_fan_range hr).1, (h.after_fan_range hr).2.trans_lt (by norm_num)⟩

theorem rightHalf_rise :
    w.rightHalf.Pairwise (fun a b => b.w - a.w ≤ 148 / 100) := by
  rw [w.rightHalf_eq_rows]
  refine List.pairwise_append.mpr ⟨w.fan.row_decreasing.imp (fun hab => by linarith only [hab]),
    ?_, fun a ha b hb => by linarith only [(w.fan.entry_range ha).1, (h.after_fan_range hb).2]⟩
  refine List.pairwise_append.mpr ⟨List.pairwise_of_forall_mem_list ?_,
    List.pairwise_cons.mpr ⟨?_, ?_⟩, ?_⟩
  · intro a ha b hb
    linarith only [(h.firstRegular_range ha).1, (h.firstRegular_range hb).2]
  · intro b hb
    linarith only [w.lastEntry_range.1, (h.second_range hb).2]
  · refine List.pairwise_append.mpr ⟨List.pairwise_of_forall_mem_list ?_,
      w.exceptionalPairs_decreasing.imp (fun hab => by linarith only [hab]), ?_⟩
    · intro a ha b hb
      linarith only [(h.secondRegular_range ha).1, (h.secondRegular_range hb).2]
    · intro a ha b hb
      linarith only [(h.secondRegular_range ha).1, (h.exceptionalPairs_range hb).2]
  · intro a ha b hb
    linarith only [(h.firstRegular_range ha).1, (h.from_last_range hb).2]

theorem mirror_rise :
    (w.rightHalf.reverse.map BoundaryEntry.mirror).Pairwise (fun a b => b.w - a.w ≤ 148 / 100) := by
  rw [List.pairwise_map, List.pairwise_reverse]
  refine h.rightHalf_rise.imp (fun {a b} hab => ?_)
  change -(2 * π) - a.w - (-(2 * π) - b.w) ≤ _
  rwa [sub_sub_sub_cancel_left]

theorem cross_rise {a b : BoundaryEntry} (ha : a ∈ w.rightHalf)
    (hb : b ∈ w.rightHalf.reverse.map BoundaryEntry.mirror) :
    b.w - a.w ≤ 680 / 100 - 2 * π := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hb
  change -(2 * π) - d.w - a.w ≤ _
  linarith only [(h.rightHalf_range ha).1, (h.rightHalf_range (List.mem_reverse.mp hd)).1]

theorem circuit_rise : w.circuit.Pairwise (fun a b => b.w - a.w ≤ 148 / 100) := by
  refine List.pairwise_append.mpr ⟨h.rightHalf_rise, h.mirror_rise, fun a ha b hb => ?_⟩
  exact (h.cross_rise ha hb).trans (by linarith only [pi_gt_three])

theorem circuit_range (he : e ∈ w.circuit) : e.w ∈ Ioo (-(2 * π)) 0 := by
  rcases List.mem_append.mp he with hr | hm
  · exact ⟨by linarith only [(h.rightHalf_range hr).1, pi_gt_three], (h.rightHalf_range hr).2⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
    have hr := h.rightHalf_range (List.mem_reverse.mp hd)
    change -(2 * π) - d.w ∈ _
    constructor <;> linarith only [hr.1, hr.2, pi_gt_three]

end ArgumentBounds
end GroupWord
end DelaunayDirect.StripConstruction

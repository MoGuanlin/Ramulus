import DelaunayDirect.StripConstruction.BoundaryRows

noncomputable section
namespace DelaunayDirect.StripConstruction

open Real Set Filter Topology DirectModel

variable {p : GroupProfile} {n k : ℕ} {e : BoundaryEntry}

namespace GroupProfile

def weightBound (p : GroupProfile) (n : ℕ) : ℝ := (p.secBound + 1) / n

theorem one_div_lt_weightBound (p : GroupProfile) (hn : 0 < (n : ℝ)) :
    1 / (n : ℝ) < p.weightBound n :=
  div_lt_div_of_pos_right (lt_add_of_pos_left _ p.secBound_pos) hn

theorem tendsto_weightBound (p : GroupProfile) : Tendsto p.weightBound atTop (𝓝 0) :=
  tendsto_natCast_atTop_atTop.const_div_atTop (p.secBound + 1)

end GroupProfile

theorem Fan.entry_weight (F : Fan n) (j : Fin n) :
    (F.entry j).ω ∈ Ioo 0 (1 / (n : ℝ)) :=
  ⟨F.u_pos, div_lt_div_of_pos_right (by linarith only [F.hb.2]) F.n_pos⟩

theorem PairSchedule.entry_weights (s : PairSchedule p n) (j : Fin n) :
    (s.highEntry j).ω ∈ Ioo 0 (p.weightBound n) ∧
    (s.lowEntry j).ω ∈ Ioo 0 (p.weightBound n) := by
  have ht : s.t < (s.q j).j := (s.q j).j_mem.1
  have hu : (s.q j).j + s.t < p.weightBound n := by
    rw [GroupProfile.weightBound, add_div]
    exact add_lt_add (s.j_lt_mesh j) s.t_lt_one_div
  have hlt : (s.q j).j - s.t < (s.q j).j + s.t :=
    (sub_lt_self _ s.t_pos).trans (lt_add_of_pos_right _ s.t_pos)
  exact ⟨⟨sub_pos.mpr ht, hlt.trans hu⟩,
    ⟨add_pos (s.t_pos.trans ht) s.t_pos, hu⟩⟩

namespace GroupWord

variable (w : GroupWord p n k)

theorem switchEntry_weight (i : Fin k) (j : Fin n) :
    (w.switchEntry i j).ω ∈ Ioo 0 (1 / (n : ℝ)) :=
  ⟨w.schedule.sw.delta_pos, div_lt_div_of_pos_right
    (p.b_bounds.2.trans (by norm_num)) w.fan.n_pos⟩

theorem lastEntry_weight :
    0 < w.lastEntry.ω ∧ |w.lastEntry.ω - R_b p.b| ≤ 1 / (n : ℝ) ^ 2 := by
  rw [w.lastEntry_data.2]
  have h := SwitchSchedule.endAngle_error p.b w.schedule.sw.hn
  have hr := (return_angles p.b_bounds.1 p.b_le_one).1
  exact ⟨by linarith only [hr, w.schedule.sw.small, (abs_le.mp h).1], h⟩

private theorem highBlock_weight {i : Fin k} (he : e ∈ w.highBlock i) :
    e.ω ∈ Ioo 0 (p.weightBound n) := by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
  exact ((w.group i).entry_weights j).1

private theorem lowBlock_weight {i : Fin k} (he : e ∈ w.lowBlock i) :
    e.ω ∈ Ioo 0 (p.weightBound n) := by
  simp only [lowBlock, List.mem_append, List.mem_reverse, List.mem_ofFn] at he
  rcases he with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact Ioo_subset_Ioo le_rfl (p.one_div_lt_weightBound w.fan.n_pos).le
      (w.switchEntry_weight i j)
  · exact ((w.group i).entry_weights j).2

theorem block_weight {i : Fin k} (he : e ∈ w.firstBlock i ∨ e ∈ w.secondBlock i) :
    e.ω ∈ Ioo 0 (p.weightBound n) := by
  unfold firstBlock secondBlock at he
  split at he
  · exact he.elim w.highBlock_weight w.lowBlock_weight
  · rcases he with hf | hs
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hf
      exact w.lowBlock_weight (e := d) (List.mem_reverse.mp hd)
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hs
      exact w.highBlock_weight (e := d) (List.mem_reverse.mp hd)

theorem rightHalf_weight (he : e ∈ w.rightHalf) :
    e.ω ∈ Ioo 0 (p.weightBound n) ∨ e = w.lastEntry := by
  simp only [rightHalf, List.mem_append, List.mem_cons, List.mem_flatten, List.mem_reverse,
    List.mem_ofFn] at he
  rcases he with (⟨j, rfl⟩ | ⟨_, ⟨i, rfl⟩, h⟩) | h | ⟨_, ⟨i, rfl⟩, h⟩
  · exact Or.inl (Ioo_subset_Ioo le_rfl (p.one_div_lt_weightBound w.fan.n_pos).le
      (w.fan.entry_weight j))
  · exact Or.inl (w.block_weight (Or.inl h))
  · exact Or.inr h
  · exact Or.inl (w.block_weight (Or.inr h))

theorem circuit_weight (he : e ∈ w.circuit) :
    e.ω ∈ Ioo 0 (p.weightBound n) ∨ e = w.lastEntry ∨ e = w.lastEntry.mirror := by
  rcases List.mem_append.mp he with hr | hm
  · exact (w.rightHalf_weight hr).imp_right Or.inl
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
    rcases w.rightHalf_weight (List.mem_reverse.mp hd) with h | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inr rfl)

theorem clockwise_weight (i : ℤ) :
    0 < (w.clockwise i).ω ∧ ((w.clockwise i).ω < p.weightBound n ∨
      |(w.clockwise i).ω - R_b p.b| ≤ 1 / (n : ℝ) ^ 2) := by
  rcases w.circuit_weight (w.circuit.get_mem (w.slot i)) with h | h | h
  · exact ⟨h.1, Or.inl h.2⟩
  all_goals
    have he := congrArg BoundaryEntry.ω h
    change (w.clockwise i).ω = w.lastEntry.ω at he
    rw [he]
    exact ⟨w.lastEntry_weight.1, Or.inr w.lastEntry_weight.2⟩

theorem eventually_weightBounds (hR : R_b p.b < 295 / 10000) :
    ∀ᶠ m : ℕ in atTop, ∀ (l : ℕ) (u : GroupWord p m l) (i : ℤ),
      (u.clockwise i).ω ∈ Ioo 0 (4 / 100) := by
  have ht : Tendsto (fun m : ℕ => 1 / (m : ℝ) ^ 2) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_div_atTop 1
  filter_upwards [p.tendsto_weightBound.eventually_lt_const (show (0 : ℝ) < 4 / 100 by norm_num),
    ht.eventually_lt_const (show (0 : ℝ) < 1 / 100 by norm_num)] with m hb ht' l u i
  obtain ⟨hpos, h⟩ := u.clockwise_weight i
  refine ⟨hpos, ?_⟩
  rcases h with hs | hs
  · exact hs.trans hb
  · linarith only [hR, (abs_le.mp hs).2, ht']

end GroupWord
end DelaunayDirect.StripConstruction

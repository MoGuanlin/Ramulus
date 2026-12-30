import DelaunayDirect.EndRegions.ProfileRoot

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set ProfileRatInterval ProfileRoot

lemma ProfileRatInterval.real_mono {X Y : ProfileRatInterval} (h : X ≤ Y) :
    X.real ≤ Y.real :=
  ⟨Rat.cast_le.mpr h.1, Rat.cast_le.mpr h.2⟩

lemma ProfileRatInterval.real_add (X Y : ProfileRatInterval) :
    (X + Y).real = X.real + Y.real := by
  ext <;> simp [real]

namespace ProfileRowTime

variable {a t : ℝ} {i : ℕ}

def horizon := ball 745365835038760488283879264685304340024525596917 158 1 158

def increments := ball 1 11 536870913 40

def entryBase (i : ℕ) : ProfileRatInterval :=
  if i < 1197 then origin
  else ball 151943408900402960289167223013235649496002554813 157 469762049 186

def cellBase (i : ℕ) : ProfileRatInterval :=
  if i < 1196 then ball 608130447524788331126933463545304971768105905909 159 268435457 39
  else if i = 1196 then ball 152032611881197082781733365886326242942026476477 157 536870915 40
  else ball 152032611881197082781733365886326242942026476477 157 268435457 39

def entry (i : ℕ) := entryBase i + NonemptyInterval.pure ((i : ℚ) / 1024)

def cell (i : ℕ) := cellBase i + NonemptyInterval.pure ((i : ℚ) / 1024)

theorem horizon_mem : (204 : ℝ) / 100 ∈ horizon.real := by
  have h : horizon.fst ≤ 204 / 100 ∧ 204 / 100 ≤ horizon.snd := by decide +kernel
  change (204 : ℝ) / 100 ∈ Icc (horizon.fst : ℝ) (horizon.snd : ℝ)
  simpa only [mem_Icc, Rat.cast_div, Rat.cast_ofNat] using
    And.intro ((Rat.cast_le (K := ℝ)).mpr h.1) ((Rat.cast_le (K := ℝ)).mpr h.2)

theorem increments_subset : Icc (0 : ℝ) (1 / 1024) ⊆ (increments.real : Set ℝ) := by
  have h : increments.fst ≤ 0 ∧ 1 / 1024 ≤ increments.snd := by decide +kernel
  apply Icc_subset_Icc
  · change (increments.fst : ℝ) ≤ 0
    exact_mod_cast h.1
  · change (1 : ℝ) / 1024 ≤ increments.snd
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h.2

theorem entry_round (i : ℕ) :
    origin + NonemptyInterval.pure ((i : ℚ) / 1024) ≤ entry i := by
  have h : origin ≤ entryBase i := by
    unfold entryBase
    split <;> decide +kernel
  exact ⟨add_le_add_left h.1 _, add_le_add_left h.2 _⟩

theorem cell_round (i : ℕ) : entry i + increments ≤ cell i := by
  have h : entryBase i + increments ≤ cellBase i := by
    unfold entryBase cellBase
    split_ifs <;> first | omega | decide +kernel
  rw [entry, add_right_comm]
  exact ⟨add_le_add_left h.1 _, add_le_add_left h.2 _⟩

theorem mem_entry (ha : IsCosineRoot a) (i : ℕ) : profileTime a i ∈ (entry i).real := by
  refine ProfileInterval.widen (real_mono (entry_round i)) ?_
  rw [real_add, profileTime]
  apply ProfileInterval.mem_add (mem_origin ha)
  simp [real]

theorem cell_subset_of_entry (ht : t ∈ (entry i).real) :
    profileCell t ⊆ ((cell i).real : Set ℝ) := by
  rintro x ⟨hl, hu⟩
  have hd := increments_subset (show x - t ∈ Icc (0 : ℝ) (1 / 1024) from
    ⟨sub_nonneg.mpr hl, sub_le_iff_le_add'.mpr hu⟩)
  refine ProfileInterval.widen (real_mono (cell_round i)) ?_
  rw [real_add]
  simpa only [add_sub_cancel] using ProfileInterval.mem_add ht hd

theorem cell_subset (ha : IsCosineRoot a) (i : ℕ) :
    profileCell (profileTime a i) ⊆ ((cell i).real : Set ℝ) :=
  cell_subset_of_entry (mem_entry ha i)

private lemma upper {j : ℕ} {x y : ℚ} (h : i ≤ j) (hx : x + (j : ℚ) / 1024 < y) :
    x + (i : ℚ) / 1024 < y :=
  lt_of_le_of_lt (by gcongr) hx

private lemma lower {j : ℕ} {x y : ℚ} (h : j ≤ i) (hx : x < y + (j : ℚ) / 1024) :
    x < y + (i : ℚ) / 1024 :=
  hx.trans_le (by gcongr)

theorem entry_two (i : ℕ) :
    (i < 1197 ∧ (entry i).snd < 2) ∨ (1197 ≤ i ∧ 2 < (entry i).fst) := by
  rcases lt_or_ge i 1197 with hi | hi
  · refine Or.inl ⟨hi, ?_⟩
    change (entryBase i).snd + (i : ℚ) / 1024 < 2
    apply upper (show i ≤ 1196 by omega)
    unfold entryBase
    split <;> decide +kernel
  · refine Or.inr ⟨hi, ?_⟩
    change 2 < (entryBase i).fst + (i : ℚ) / 1024
    apply lower hi
    unfold entryBase
    split <;> decide +kernel

theorem cell_two (i : ℕ) :
    (i < 1196 ∧ (cell i).snd < 2) ∨
    (i = 1196 ∧ (cell i).fst < 2 ∧ 2 < (cell i).mid) ∨
    (1196 < i ∧ 2 < (cell i).fst) := by
  rcases lt_trichotomy i 1196 with hi | rfl | hi
  · refine Or.inl ⟨hi, ?_⟩
    change (cellBase i).snd + (i : ℚ) / 1024 < 2
    apply upper (show i ≤ 1195 by omega)
    unfold cellBase
    split_ifs <;> decide +kernel
  · exact Or.inr (Or.inl ⟨rfl, by decide +kernel⟩)
  · refine Or.inr (Or.inr ⟨hi, ?_⟩)
    change 2 < (cellBase i).fst + (i : ℚ) / 1024
    apply lower (show 1197 ≤ i by omega)
    unfold cellBase
    split_ifs <;> decide +kernel

theorem loop (i : ℕ) (hi : i ≤ 1238) :
    (i < 1238 ∧ i < 2 * 1024 ∧ (entry i).snd < horizon.fst) ∨
    (i = 1238 ∧ horizon.snd < (entry i).fst) := by
  rcases hi.lt_or_eq with h | rfl
  · refine Or.inl ⟨h, by omega, ?_⟩
    change (entryBase i).snd + (i : ℚ) / 1024 < _
    apply upper (show i ≤ 1237 by omega)
    unfold entryBase
    split <;> decide +kernel
  · exact Or.inr ⟨rfl, by decide +kernel⟩

theorem cell_domain (hi : i < 1238) : 0 < (cell i).fst ∧ (cell i).snd ≤ 3 := by
  change 0 < (cellBase i).fst + (i : ℚ) / 1024 ∧ (cellBase i).snd + (i : ℚ) / 1024 ≤ 3
  refine ⟨lower (Nat.zero_le i) ?_, (upper (show i ≤ 1237 by omega) ?_).le⟩ <;>
    unfold cellBase <;> split_ifs <;> decide +kernel

theorem entry_domain (hi : i < 1238) : 0 < (entry i).fst ∧ (entry i).snd ≤ 3 := by
  have h : entry i ≤ cell i := by
    apply le_trans _ (cell_round i)
    have h₀ : increments.fst ≤ 0 ∧ 0 ≤ increments.snd := by decide +kernel
    exact ⟨add_le_of_nonpos_right h₀.1, le_add_of_nonneg_right h₀.2⟩
  exact ⟨(cell_domain hi).1.trans_le h.1, h.2.trans (cell_domain hi).2⟩

private lemma before (hi : i < 756) : (cell i).snd < halfPi.fst := by
  change (cellBase i).snd + (i : ℚ) / 1024 < _
  apply upper (show i ≤ 755 by omega)
  unfold cellBase
  split_ifs <;> decide +kernel

private lemma after (hi : 756 < i) : halfPi.snd < (cell i).fst := by
  change _ < (cellBase i).fst + (i : ℚ) / 1024
  apply lower (show 757 ≤ i by omega)
  unfold cellBase
  split_ifs <;> decide +kernel

theorem cell_peak (i : ℕ) : π / 2 ∈ (cell i).real ↔ i = 756 := by
  constructor
  · intro h
    rcases lt_trichotomy i 756 with hi | hi | hi
    · exact False.elim ((Rat.cast_lt.mpr (before hi)).not_ge (halfPi_mem.1.trans h.2))
    · exact hi
    · exact False.elim ((Rat.cast_lt.mpr (after hi)).not_ge (h.1.trans halfPi_mem.2))
  · rintro rfl
    exact ProfileInterval.widen (real_mono (by decide +kernel : halfPi ≤ cell 756)) halfPi_mem

theorem entry_no_peak (i : ℕ) : π / 2 ∉ (entry i).real := by
  intro h
  have hi := (cell_peak i).mp (cell_subset_of_entry h ⟨le_rfl, le_add_of_nonneg_right (by norm_num)⟩)
  subst i
  have hu : (entry 756).snd < halfPi.fst := by decide +kernel
  exact (Rat.cast_lt.mpr hu).not_ge (halfPi_mem.1.trans h.2)

theorem profileCell_peak (ha : IsCosineRoot a) (i : ℕ) :
    π / 2 ∈ profileCell (profileTime a i) ↔ i = 756 := by
  refine ⟨fun h => (cell_peak i).mp (cell_subset ha i h), ?_⟩
  rintro rfl
  rw [profileCell_eq]
  have h : (entry 756).snd < halfPi.fst ∧ halfPi.snd < (entry 757).fst := by decide +kernel
  exact ⟨(mem_entry ha 756).2.trans ((Rat.cast_le.mpr h.1.le).trans halfPi_mem.1),
    halfPi_mem.2.trans ((Rat.cast_le.mpr h.2.le).trans (mem_entry ha 757).1)⟩

end ProfileRowTime
end DelaunayDirect.EndRegions

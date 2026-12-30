import DelaunayDirect.MinimalFailure.RecordConverse

namespace DelaunayDirect.MinimalFailure
open DirectModel
open JumpPropagation (Trial)

variable {V : ℝ}

def recordCounts (V : ℝ) : Set ℕ :=
  {k | ∃ (p : List Bool) (d : AngleRecord p), d.Complete V ∧ Fintype.card (Trial p) + 1 = k}

theorem recordCounts_subset (V : ℝ) : recordCounts V ⊆ failingCounts V := by
  rintro k ⟨p, d, h, rfl⟩
  exact ⟨h.word, h.failure, h.face_count⟩

theorem failure_iff_record (hV : 159 / 100 ≤ V) (M : ℕ) :
    (∃ W : PhysWord, ¬ W.PassesAt V ∧ faceCount W.moves ≤ M) ↔
    ∃ (p : List Bool) (d : AngleRecord p), d.Complete V ∧ Fintype.card (Trial p) + 1 ≤ M := by
  constructor
  · rintro ⟨W, hf, bound⟩
    obtain ⟨p, d, h, least⟩ := minimum_record hV W hf
    exact ⟨p, d, h, (least.2 ⟨W, hf, rfl⟩).trans bound⟩
  · rintro ⟨p, d, h, bound⟩
    exact ⟨h.word, h.failure, h.face_count.trans_le bound⟩

theorem one_face_exclusion (hV : 159 / 100 ≤ V) :
    (¬ ∃ W : PhysWord, ¬ W.PassesAt V ∧ faceCount W.moves ≤ 1) ∧
    ¬ ∃ (p : List Bool) (d : AngleRecord p), d.Complete V ∧ Fintype.card (Trial p) + 1 ≤ 1 := by
  rw [failure_iff_record hV, and_self]
  rintro ⟨p, d, h, bound⟩
  have := h.trials
  omega

theorem least_failure_iff_least_record (hV : 159 / 100 ≤ V) (k : ℕ) :
    IsLeast (failingCounts V) k ↔ IsLeast (recordCounts V) k := by
  constructor
  · intro least
    obtain ⟨W, hf, _⟩ := least.1
    obtain ⟨p, d, h, min⟩ := minimum_record hV W hf
    exact ⟨⟨p, d, h, min.unique least⟩, fun _ hi => least.2 (recordCounts_subset V hi)⟩
  · intro least
    refine ⟨recordCounts_subset V least.1, ?_⟩
    rintro i ⟨W, hf, rfl⟩
    obtain ⟨p, d, h, bound⟩ := (failure_iff_record hV _).mp ⟨W, hf, le_rfl⟩
    exact (least.2 ⟨p, d, h, rfl⟩).trans bound

end DelaunayDirect.MinimalFailure

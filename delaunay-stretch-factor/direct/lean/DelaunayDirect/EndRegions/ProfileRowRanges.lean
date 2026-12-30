import DelaunayDirect.EndRegions.ProfileRatRowData

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Set

namespace ProfileRatRow

theorem join_assoc (A B C : ℕ → ProfileRatRow) {m n : ℕ} (hmn : m ≤ n) :
    join (join A B m) C n = join A (join B C n) m := by
  funext i
  by_cases hi : i < m
  · simp only [join, ite_eq_left hi, ite_eq_left (hi.trans_le hmn)]
  · simp only [join, ite_eq_right hi]

def pair (A B : ProfileRatRow) (i : ℕ) (v z : ProfileRatInterval) : ℕ → ProfileRatRow :=
  join (A.single i B.entry.v B.mesh.z) (B.single (i + 1) v z) (i + 1)

theorem Check.pair {A B : ProfileRatRow} {i bits : ℕ} {v z : ProfileRatInterval}
    (ha : A.Check i bits B.entry.v B.mesh.z) (hb : B.Check (i + 1) bits v z) :
    Checks (ProfileRatRow.pair A B i v z) i (i + 2) bits := by
  refine ha.single.join hb.single ?_ ?_ <;> simp [ProfileRatRow.single]

theorem Checks.widths {rows : ℕ → ProfileRatRow} {l u bits : ℕ}
    (h : Checks rows l u bits) (i : ℕ) (hl : l ≤ i) (hu : i < u) :
    (rows (i + 1)).entry.v.real.radius < 1 / 10 ^ 17 :=
  (h i hl hu).width

end ProfileRatRow

variable {a : ℝ} {m n : ℕ} {R S : ℕ → ProfileRowData} {V Y : ℝ → ℝ → ℝ}

theorem IsProfileTableTest.entry_succ (h : IsProfileTableTest a n R)
    (ht : IsProfileTable a n R V Y) {i : ℕ} (hi : i < n) :
    IsProfileEntry (fun c => V c (profileTime a (i + 1))) (fun c => Y c (profileTime a (i + 1)))
      (R (i + 1)).v (R (i + 1)).mesh.z := by
  rw [profileTime_succ]
  exact ((h.step i hi).next_entry (ht.row i hi)).1

theorem IsProfileTableTest.restrict (h : IsProfileTableTest a (m + 1) R)
    (ht : IsProfileTable a n S V Y) (hle : m + 1 ≤ n)
    (he : ∀ i < m + 1, S i = R i) : IsProfileTable a (m + 1) R V Y := by
  have sub : Icc (r0_of a) (profileTime a (m + 1)) ⊆ Icc (r0_of a) (profileTime a n) :=
    Icc_subset_Icc le_rfl ((profileTime_strictMono a).monotone hle)
  have row (i : ℕ) (hi : i < m + 1) : IsProfileRow V Y (profileTime a i) (R i).coeff
      (R i).mesh.z (R i).mesh.zz (R i).mesh.zp (R i).vpp ((R i).pt 6) := by
    rw [← he i hi]
    exact ht.row i (hi.trans_le hle)
  refine ⟨Nat.succ_pos _, ?_, ht.initial, ?_, row, ?_, ?_⟩
  · intro c hc
    have hv := ht.regular c hc
    exact ⟨hv.1, fun r hr => ⟨(hv.2 r (sub hr)).1, (hv.2 r (sub hr)).2.mono sub⟩⟩
  · exact fun c hc r hr => (ht.sensitivity c hc r (sub hr)).mono sub
  · rw [profileTime_succ]
    have hm := Nat.lt_succ_self m
    exact ((h.step m hm).next_entry (row m hm)).1
  · intro i hi
    rw [profileTime_succ]
    exact ((h.step i hi).next_entry (row i hi)).2

namespace ProfileRatRow

variable {A B : ℕ → ProfileRatRow} {bits : ℕ}

theorem TableCheck.restrict_join (h : TableCheck A (m + 1) bits) (ha : IsCosineRoot a)
    (ht : IsProfileTable a n (fun i => (join A B (m + 1) i).real) V Y) (hle : m + 1 ≤ n) :
    IsProfileTable a (m + 1) (fun i => (A i).real) V Y := by
  apply (h.test ha).restrict ht hle
  intro i hi
  simp only [join, ite_eq_left hi]

theorem TableCheck.assemble_join (h : TableCheck (join A B (m + 1)) n bits)
    (prev : TableCheck A (m + 1) bits) (ha : IsCosineRoot a) (hle : m + 1 ≤ n) :
    ∃ V Y, IsProfileTable a n (fun i => (join A B (m + 1) i).real) V Y ∧
      IsProfileTable a (m + 1) (fun i => (A i).real) V Y ∧
      ∀ i, m + 1 ≤ i → i < n →
        IsProfileEntry (fun c => V c (profileTime a (i + 1)))
          (fun c => Y c (profileTime a (i + 1))) (B (i + 1)).real.v (B (i + 1)).real.mesh.z ∧
        dist (V profileRef (profileTime a (i + 1))) (B (i + 1)).real.v.center < 1 / 10 ^ 17 := by
  have tests := h.test ha
  obtain ⟨V, Y, ht⟩ := tests.assemble ha ((Nat.succ_pos m).trans_le hle) h.1
  refine ⟨V, Y, ht, prev.restrict_join ha ht hle, ?_⟩
  intro i hi hu
  have hn : ¬ i + 1 < m + 1 := (hi.trans (Nat.le_succ i)).not_gt
  simpa only [join, ite_eq_right hn] using
    And.intro (tests.entry_succ ht hu) (ht.accurate i hu)

end ProfileRatRow

end DelaunayDirect.EndRegions

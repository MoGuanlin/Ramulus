import DelaunayDirect.EndRegions.ProfileMeshArithmetic

noncomputable section
namespace DelaunayDirect.EndRegions

open Set

variable {n b i j k : ℕ} {X : ℕ → ProfileInterval} {T : ℕ → ℕ → ProfileInterval}
    {H : ProfileInterval}

def profileTree (X : ℕ → ProfileInterval) : ℕ → ℕ → ProfileInterval
  | 0 => X
  | b + 1 => fun i => profileTree X b i ⊔ profileTree X b (i + 2 ^ b)

structure IsProfileTree (n : ℕ) (X : ℕ → ProfileInterval) (T : ℕ → ℕ → ProfileInterval) :
    Prop where
  leaf : ∀ i < n, T 0 i = X i
  step : ∀ b i, i + 2 ^ (b + 1) ≤ n → T b i ⊔ T b (i + 2 ^ b) ≤ T (b + 1) i

lemma isProfileTree_exact (n : ℕ) (X : ℕ → ProfileInterval) :
    IsProfileTree n X (profileTree X) :=
  ⟨fun _ _ => rfl, fun _ _ _ => le_rfl⟩

theorem IsProfileTree.block (ht : IsProfileTree n X T) (hfit : i + 2 ^ b ≤ n)
    (hk : k ∈ Ico i (i + 2 ^ b)) : X k ≤ T b i := by
  induction b generalizing i with
  | zero =>
    simp only [pow_zero, mem_Ico] at hk hfit
    rw [ht.leaf i (by omega), show k = i by omega]
  | succ b ih =>
    refine le_trans ?_ (ht.step b i hfit)
    rw [pow_succ] at hfit hk
    rw [mem_Ico] at hk
    rcases lt_or_ge k (i + 2 ^ b) with hl | hr
    · exact le_sup_of_le_left (ih (by omega) ⟨hk.1, hl⟩)
    · exact le_sup_of_le_right (ih (by omega) ⟨hr, by omega⟩)

lemma profileTree_le (h : ∀ k ∈ Ico i (i + 2 ^ b), X k ≤ H) : profileTree X b i ≤ H := by
  induction b generalizing i with
  | zero => exact h i ⟨le_rfl, by simp⟩
  | succ b ih =>
    rw [profileTree]
    rw [pow_succ] at h
    refine sup_le (ih fun k hk => h k ?_) (ih fun k hk => h k ?_) <;>
      simp only [mem_Ico] at hk ⊢ <;> omega

theorem profileBlocks_cover (hij : i ≤ j) :
    let w := 2 ^ (j - i + 1).log2
    i + w ≤ j + 1 ∧ j + 1 - w + w = j + 1 ∧
      Icc i j = Ico i (i + w) ∪ Ico (j + 1 - w) (j + 1 - w + w) := by
  have hl := Nat.pow_log_le_self 2 (show j - i + 1 ≠ 0 by omega)
  have hu := Nat.lt_pow_succ_log_self Nat.one_lt_two (j - i + 1)
  rw [Nat.pow_succ] at hu
  dsimp only
  rw [Nat.log2_eq_log_two]
  refine ⟨by omega, by omega, ?_⟩
  ext k
  simp only [mem_Icc, mem_union, mem_Ico]
  omega

def profileHull (T : ℕ → ℕ → ProfileInterval) (i j : ℕ) : ProfileInterval :=
  let b := (j - i + 1).log2
  T b i ⊔ T b (j + 1 - 2 ^ b)

theorem IsProfileTree.le_hull (ht : IsProfileTree n X T) (hij : i ≤ j) (hj : j < n)
    (hk : k ∈ Icc i j) : X k ≤ profileHull T i j := by
  obtain ⟨hl, hr, hcover⟩ := profileBlocks_cover hij
  rw [hcover] at hk
  rcases hk with hk | hk
  · exact le_sup_of_le_left (ht.block (hl.trans hj) hk)
  · exact le_sup_of_le_right (ht.block (hr.le.trans hj) hk)

def IsProfileHull (n : ℕ) (X : ℕ → ProfileInterval) (i j : ℕ) (H : ProfileInterval) : Prop :=
  ∃ T, IsProfileTree n X T ∧ profileHull T i j ≤ H

theorem IsProfileHull.row (h : IsProfileHull n X i j H) (hj : j < n) (hk : k ∈ Icc i j) :
    X k ≤ H := by
  obtain ⟨_, ht, hh⟩ := h
  exact (ht.le_hull (hk.1.trans hk.2) hj hk).trans hh

theorem isProfileHull_iff (hij : i ≤ j) (hj : j < n) :
    IsProfileHull n X i j H ↔ ∀ k ∈ Icc i j, X k ≤ H := by
  refine ⟨fun h _ => h.row hj, fun h => ⟨_, isProfileTree_exact n X, ?_⟩⟩
  rw [(profileBlocks_cover hij).2.2] at h
  exact sup_le (profileTree_le fun k hk => h k (Or.inl hk))
    (profileTree_le fun k hk => h k (Or.inr hk))

end DelaunayDirect.EndRegions

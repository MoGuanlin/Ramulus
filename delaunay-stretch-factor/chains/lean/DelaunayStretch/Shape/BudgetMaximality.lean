module

public import DelaunayStretch.Shape.Attainment

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Ladder Side
open scoped Topology

variable {m n r : ℕ}

theorem B_m_pos (hm : 1 ≤ m) : 0 < B_m m :=
  (R_n_pos hm).trans_le (R_n_le_B_m hm)

namespace DiskChain

variable {C : DiskChain n} {marks : Finset (Fin (n + 1))}

structure IsBudgetMaximizer (C : DiskChain n) (m : ℕ) (marks : Finset (Fin (n + 1))) :
    Prop extends admissible : C.Admissible m marks where
  ratio : C.P / C.L = B_m m

theorem exists_budgetMaximizer (hm : 1 ≤ m) :
    ∃ n, ∃ (D : DiskChain n) (kept : Finset (Fin (n + 1))),
      D.IsNormalized ∧ D.IsBudgetMaximizer m kept := by
  obtain ⟨D, kept, hD, ha, hr⟩ := exists_attaining_at_budgetCap hm
    (Nat.sub_add_cancel (budgetCap_pos hm))
  exact ⟨_, D, kept, hD, ha, hr⟩

theorem Admissible.P_sub_nonpos (ha : C.Admissible m marks) :
    C.P - B_m m * C.L ≤ 0 :=
  sub_nonpos.mpr ha.P_le_B_m_mul_L

theorem Admissible.inv_mul_P_sub_nonpos (ha : C.Admissible m marks) :
    (B_m m)⁻¹ * C.P - C.L ≤ 0 :=
  sub_nonpos.mpr ((inv_mul_le_iff₀ (B_m_pos ha.one_le_budget)).mpr ha.P_le_B_m_mul_L)

namespace IsBudgetMaximizer

variable (h : C.IsBudgetMaximizer m marks)
include h

theorem P_eq : C.P = B_m m * C.L :=
  (div_eq_iff C.L_pos.ne').mp h.ratio

theorem P_sub_eq_zero : C.P - B_m m * C.L = 0 :=
  sub_eq_zero.mpr h.P_eq

theorem inv_mul_P_sub_eq_zero : (B_m m)⁻¹ * C.P - C.L = 0 := by
  rw [h.P_eq, inv_mul_cancel_left₀ (B_m_pos h.one_le_budget).ne', sub_self]

variable {D : DiskChain r} {kept : Finset (Fin (r + 1))} (hd : D.Admissible m kept)
include hd

theorem P_sub_le : D.P - B_m m * D.L ≤ C.P - B_m m * C.L :=
  hd.P_sub_nonpos.trans_eq h.P_sub_eq_zero.symm

theorem inv_mul_P_sub_le : (B_m m)⁻¹ * D.P - D.L ≤ (B_m m)⁻¹ * C.P - C.L :=
  hd.inv_mul_P_sub_nonpos.trans_eq h.inv_mul_P_sub_eq_zero.symm

theorem P_sub_P_le : D.P - C.P ≤ B_m m * (D.L - C.L) := by
  rw [mul_sub, ← h.P_eq]
  exact sub_le_sub_right hd.P_le_B_m_mul_L _

theorem competitor_iff :
    D.IsBudgetMaximizer m kept ↔ D.P - C.P = B_m m * (D.L - C.L) := by
  rw [mul_sub, ← h.P_eq, sub_left_inj]
  exact ⟨fun hD => hD.P_eq, fun he => ⟨hd, (div_eq_iff D.L_pos.ne').mpr he⟩⟩

end IsBudgetMaximizer
end DiskChain

namespace Ladder.Symmetry

variable (σ : Symmetry) (marks : Finset (Fin (n + 1)))

def mapMarks : Finset (Fin (n + 1)) :=
  marks.map (Function.Involutive.toPerm σ.index σ.index_index).toEmbedding

@[simp] theorem mem_mapMarks (i : Fin (n + 1)) :
    i ∈ σ.mapMarks marks ↔ σ.index i ∈ marks :=
  Finset.mem_map_equiv

theorem index_mem_mapMarks (i : Fin (n + 1)) :
    σ.index i ∈ σ.mapMarks marks ↔ i ∈ marks := by simp

@[simp] theorem reflect_mapMarks : reflect.mapMarks marks = marks := by
  ext i
  simp

@[simp] theorem card_mapMarks : (σ.mapMarks marks).card = marks.card :=
  Finset.card_map _

@[simp] theorem card_compl_mapMarks : (σ.mapMarks marks)ᶜ.card = marksᶜ.card := by
  rw [Finset.card_compl, σ.card_mapMarks, Finset.card_compl]

end Ladder.Symmetry

namespace DiskChain

variable {C : DiskChain n} {marks : Finset (Fin (n + 1))}

theorem formalChord_symmetry (C : DiskChain n) (σ : Symmetry) (l : Fin (n + 2)) :
    formalChord (C.symmetry σ).pos l =
      (C.symmetryMap σ).linearIsometryEquiv (-formalChord C.pos (σ.index l)) := by
  simp only [formalChord, symmetry_pos, Symmetry.tagPerm_tag, opposite_upper, opposite_lower,
    neg_sub]
  exact ((C.symmetryMap σ).map_vsub _ _).symm

theorem eligible_symmetry_iff (C : DiskChain n) (σ : Symmetry) (i : Fin (n + 1)) :
    (C.symmetry σ).Eligible (σ.index i) ↔ C.Eligible i := by
  rw [eligible_iff_formalChord, eligible_iff_formalChord, C.formalChord_symmetry,
    C.formalChord_symmetry, (C.symmetryMap σ).linearIsometryEquiv.injective.eq_iff, neg_inj]
  cases σ with
  | reflect => rfl
  | reverse =>
    simp only [Symmetry.reverse_index, Fin.rev_ne_iff, Fin.rev_zero, Fin.rev_last,
      Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev]
    rw [and_left_comm, eq_comm]

theorem Admissible.symmetry (ha : C.Admissible m marks) (σ : Symmetry) :
    (C.symmetry σ).Admissible m (σ.mapMarks marks) := by
  refine ⟨fun i hi => ?_, (σ.card_compl_mapMarks marks).trans_le ha.ordinary,
    (σ.card_mapMarks marks).trans_le ha.marked⟩
  have he := ha.eligible _ ((σ.mem_mapMarks marks i).mp hi)
  simpa only [Symmetry.index_index] using (C.eligible_symmetry_iff σ (σ.index i)).mpr he

theorem IsBudgetMaximizer.symmetry (h : C.IsBudgetMaximizer m marks) (σ : Symmetry) :
    (C.symmetry σ).IsBudgetMaximizer m (σ.mapMarks marks) :=
  ⟨h.admissible.symmetry σ, (C.symmetry_ratio σ).trans h.ratio⟩

namespace Motion

variable {T : Type*} [TopologicalSpace T] [Zero T] (M : C.Motion T) {t : T}

theorem chain_formalChord (ha : M.Admissible t) (k : Fin (n + 2)) :
    formalChord (M.chain ha).pos k = (M.axis t).linearIsometryEquiv (formalChord (M.pos t) k) :=
  ((M.axis t).map_vsub (M.pos t (tag k upper)) (M.pos t (tag k lower))).symm

theorem chain_eligible_iff (ha : M.Admissible t) (i : Fin (n + 1)) :
    (M.chain ha).Eligible i ↔ i ≠ 0 ∧ i ≠ Fin.last n ∧
      formalChord (M.pos t) i.castSucc = formalChord (M.pos t) i.succ := by
  rw [eligible_iff_formalChord, M.chain_formalChord, M.chain_formalChord,
    (M.axis t).linearIsometryEquiv.injective.eq_iff]

def PreservesMarks (t : T) (marks : Finset (Fin (n + 1))) : Prop :=
  ∀ i ∈ marks, formalChord (M.pos t) i.castSucc = formalChord (M.pos t) i.succ

theorem chain_admissible_iff (ha : M.Admissible t) (hb : C.Admissible m marks) :
    (M.chain ha).Admissible m marks ↔ M.PreservesMarks t marks := by
  constructor
  · intro hd i hi
    exact ((M.chain_eligible_iff ha i).mp (hd.eligible i hi)).2.2
  · intro hp
    refine ⟨fun i hi => (M.chain_eligible_iff ha i).mpr ?_, hb.ordinary, hb.marked⟩
    have he := hb.eligible i hi
    exact ⟨he.1, he.2.1, hp i hi⟩

variable {M} {i : Fin (n + 1)} {e : Pt ≃ᵃⁱ[ℝ] Pt}

theorem MovesGate.formalChord_eq {k : Fin (n + 2)} (hg : M.MovesGate t k e) :
    formalChord (M.pos t) k = e.linearIsometryEquiv (formalChord C.pos k) := by
  rw [formalChord, hg upper, hg lower]
  exact (e.map_vsub _ _).symm

theorem preservesMarks_of_affine (M : C.Motion T) (hb : C.Admissible m marks)
    (hf : ∀ i ∈ marks, ∃ f g : Pt →ᵃ[ℝ] Pt, f.linear = g.linear ∧
      (∀ s, M.pos t (tag i.castSucc s) = f (C.pos (tag i.castSucc s))) ∧
      (∀ s, M.pos t (tag i.succ s) = g (C.pos (tag i.succ s)))) :
    M.PreservesMarks t marks := by
  have chord (k : Fin (n + 2)) (f : Pt →ᵃ[ℝ] Pt)
      (hk : ∀ s, M.pos t (tag k s) = f (C.pos (tag k s))) :
      formalChord (M.pos t) k = f.linear (formalChord C.pos k) := by
    rw [formalChord, hk upper, hk lower]
    exact (f.linear_apply_vsub _ _).symm
  intro i hi
  obtain ⟨f, g, he, h₁, h₂⟩ := hf i hi
  rw [chord _ f h₁, chord _ g h₂, he, ((C.eligible_iff_formalChord i).mp (hb.eligible i hi)).2.2]

theorem preservesMarks_of_rigid (M : C.Motion T) (hb : C.Admissible m marks)
    (hr : ∀ i ∈ marks, ∃ e, M.RigidAt t i e) : M.PreservesMarks t marks := by
  apply M.preservesMarks_of_affine hb
  intro i hi
  obtain ⟨e, he⟩ := hr i hi
  exact ⟨e.toAffineEquiv.toAffineMap, e.toAffineEquiv.toAffineMap, rfl, he.entrance, he.exit⟩

theorem RigidExcept.preservesMarks (hr : M.RigidExcept t i) (hb : C.Admissible m marks)
    (hi : i ∉ marks) : M.PreservesMarks t marks :=
  M.preservesMarks_of_rigid hb fun j hj => hr j (fun he => hi (he ▸ hj))

variable (M) {l : Filter T} (h : C.IsBudgetMaximizer m marks)
  (ha : ∀ᶠ t in l, M.Admissible t) (hp : ∀ᶠ t in l, M.PreservesMarks t marks)
include h ha hp

theorem isMaxFilter_budget :
    IsMaxFilter (fun t => M.P t - B_m m * M.span t) l 0 ∧
    IsMaxFilter (fun t => (B_m m)⁻¹ * M.P t - M.span t) l 0 := by
  unfold IsMaxFilter
  rw [← eventually_and]
  filter_upwards [ha, hp] with t ht he
  have hd := (M.chain_admissible_iff ht h.admissible).mpr he
  simpa only [M.P_zero, M.span_zero, M.chain_P, M.chain_L] using
    And.intro (h.P_sub_le hd) (h.inv_mul_P_sub_le hd)

theorem isMaxFilter_budget_increment {Δ : T → ℝ}
    (hΔ : (fun t => M.P t - C.P) =ᶠ[l] Δ) (h₀ : Δ 0 = 0) :
    IsMaxFilter (fun t => Δ t - B_m m * M.span t) l 0 ∧
    IsMaxFilter (fun t => (B_m m)⁻¹ * Δ t - M.span t) l 0 := by
  unfold IsMaxFilter
  rw [← eventually_and]
  filter_upwards [ha, hp, hΔ] with t ht he hd
  have hi := h.P_sub_P_le ((M.chain_admissible_iff ht h.admissible).mpr he)
  change M.P t - C.P = Δ t at hd
  rw [M.chain_P, M.chain_L, hd] at hi
  have hk := (inv_mul_le_iff₀ (B_m_pos h.one_le_budget)).mpr hi
  rw [mul_sub] at hi
  simp only [h₀, M.span_zero, mul_zero, zero_sub, sub_le_iff_le_add, neg_add_eq_sub]
  exact ⟨hi, hk⟩

omit ha hp in
theorem isLocalMax_budget (had : ∀ᶠ t in 𝓝 0, M.Admissible t)
    (hmarks : ∀ᶠ t in 𝓝 0, M.PreservesMarks t marks) :
    IsLocalMax (fun t => M.P t - B_m m * M.span t) 0 ∧
    IsLocalMax (fun t => (B_m m)⁻¹ * M.P t - M.span t) 0 :=
  M.isMaxFilter_budget h had hmarks

end Motion
end DiskChain
end DelaunayStretch

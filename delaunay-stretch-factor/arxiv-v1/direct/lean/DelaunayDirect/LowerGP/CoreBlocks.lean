module

public import DelaunayDirect.LowerGP.CoreContact
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

variable {R : ODERootData} {h : ℝ} {K i j : ℕ}

namespace FixedBlocks

variable (F : FixedBlocks R h K)

def vertexCount : ∀ i, i ≤ K → ℕ
  | 0, _ => InitialFan.stop h + 2
  | i + 1, hi =>
    let E := F.state i (Nat.le_of_succ_le hi)
    vertexCount i (Nat.le_of_succ_le hi) + E.run.stop + ContactFan.stop E.path

@[simp] theorem vertexCount_zero : F.vertexCount 0 (Nat.zero_le K) = InitialFan.stop h + 2 := rfl

theorem vertexCount_growth (hi : i < K) :
    F.vertexCount i hi.le + 2 ≤ F.vertexCount (i + 1) hi := by
  let E := F.state i hi.le
  change F.vertexCount i hi.le + 1 + 1 ≤ F.vertexCount i hi.le + E.run.stop + ContactFan.stop E.path
  exact Nat.add_le_add (Nat.add_le_add_left E.entry.nonempty _)
    (ContactFan.one_le_stop E.path E.entry.valid)

theorem vertexCount_mono (hij : i ≤ j) (hj : j ≤ K) :
    F.vertexCount i (hij.trans hj) ≤ F.vertexCount j hj := by
  induction hij with
  | refl => exact le_rfl
  | step hij ih =>
    exact (ih (Nat.le_of_succ_le hj)).trans ((Nat.le_add_right _ 2).trans (F.vertexCount_growth hj))

def indexedPrefix : ∀ i, (hi : i ≤ K) →
    { S : CoreStrip (F.vertexCount i hi) // S.AtEntry (F.state i hi) }
  | 0, _ => ⟨(InitialFan.stopped F.mesh).strip, F.initial_entry⟩
  | i + 1, hi =>
    let H := (indexedPrefix i (Nat.le_of_succ_le hi)).property
    ⟨H.afterBlock (F.transition hi), H.afterBlock_entry (F.transition hi)⟩

def coreStage (i : ℕ) (hi : i ≤ K) : CoreStrip (F.vertexCount i hi) :=
  (F.indexedPrefix i hi).val

theorem coreStage_entry (hi : i ≤ K) : (F.coreStage i hi).AtEntry (F.state i hi) :=
  (F.indexedPrefix i hi).property

@[simp] theorem coreStage_zero :
    F.coreStage 0 (Nat.zero_le K) = (InitialFan.stopped F.mesh).strip := rfl

theorem coreStage_index_A (hi : i ≤ K) :
    (F.coreStage i hi).edge.idx.A.val + 1 = F.vertexCount i hi := by
  cases i with
  | zero => exact congrArg Nat.succ (InitialFan.stopped F.mesh).index_A
  | succ i =>
    exact ((F.coreStage_entry (Nat.le_of_succ_le hi)).afterBlock_indices (F.transition hi)).1

def blockSteps (s : ℝ) (i : ℕ) (hi : i ≤ K) : List (Face Site) :=
  (List.finRange i).flatMap fun j : Fin i => (F.state j (j.isLt.le.trans hi)).steps s

@[simp] theorem blockSteps_zero (s : ℝ) : F.blockSteps s 0 (Nat.zero_le K) = [] := rfl

theorem blockSteps_succ (s : ℝ) (hi : i < K) :
    F.blockSteps s (i + 1) hi = F.blockSteps s i hi.le ++ (F.state i hi.le).steps s := by
  rw [blockSteps, List.finRange_succ_last, List.flatMap_append, List.flatMap_map,
    List.flatMap_singleton]
  rfl

theorem coreStage_paths (hi : i ≤ K) :
    (F.coreStage i hi).assignedUpper =
      (List.range (InitialFan.stop h)).map (InitialFan.upperFace h) ++ F.blockSteps (-1) i hi ∧
    Face.reversePath (F.coreStage i hi).assignedLower = F.blockSteps 1 i hi := by
  induction i with
  | zero =>
    rw [F.blockSteps_zero, F.blockSteps_zero, List.append_nil]
    refine ⟨(InitialFan.stopped F.mesh).upper_eq, ?_⟩
    change Face.reversePath (InitialFan.stopped F.mesh).strip.assignedLower = []
    rw [CoreStrip.assignedLower, (InitialFan.stopped F.mesh).lower_eq]
    rfl
  | succ i ih =>
    have hi' := Nat.le_of_succ_le hi
    obtain ⟨hu, hl⟩ := ih hi'
    obtain ⟨hu', hl'⟩ := (F.coreStage_entry hi').afterBlock_paths (F.transition hi)
    rw [hu, List.append_assoc] at hu'
    rw [hl] at hl'
    rw [F.blockSteps_succ _ hi, F.blockSteps_succ _ hi]
    exact ⟨hu', hl'⟩

end FixedBlocks

namespace Face

def FullStep (h : ℝ) (G : Face Site) (φ : ℝ) : Prop :=
  G.dst.point = G.src.point + displacement h φ ∧ G.dst.label = G.src.label + h

theorem Walk.reversePath {α : Type*} {u v : α} {fs : List (Face α)} (p : Walk u fs v) :
    Walk v (Face.reversePath fs) u := by
  induction p with
  | nil => exact .nil _
  | cons G _ ih =>
    rw [Face.reversePath, List.reverse_cons, List.map_append]
    exact ih.append (.single G.flip)

end Face

namespace BlockBounds.State

variable {b : BlockBounds R} (E : b.State h)

def bearings (s : ℝ) : List ℝ :=
  (E.path.indices s E.run.stop).map E.path.bearing ++
    ContactFan.bearings E.path s (ContactFan.stop E.path)

theorem steps_spec (s : ℝ) : List.Forall₂ (Face.FullStep h) (E.steps s) (E.bearings s) := by
  unfold steps bearings
  refine List.rel_append ?_ ?_
  · rw [List.forall₂_map_right_iff]
    exact (E.path.steps_spec E.entry.valid le_rfl s).imp fun _ _ H => ⟨H.1, H.2.1⟩
  · exact (ContactFan.steps_spec E.path E.entry.valid le_rfl s).imp fun _ _ H => ⟨H.1, H.2.1⟩

end BlockBounds.State

namespace FixedBlocks

variable (F : FixedBlocks R h K)

def blockBearings (s : ℝ) (i : ℕ) (hi : i ≤ K) : List ℝ :=
  (List.finRange i).flatMap fun j : Fin i => (F.state j (j.isLt.le.trans hi)).bearings s

theorem blockSteps_spec (s : ℝ) (hi : i ≤ K) :
    List.Forall₂ (Face.FullStep h) (F.blockSteps s i hi) (F.blockBearings s i hi) := by
  unfold blockSteps blockBearings
  refine List.rel_flatMap (List.forall₂_refl (Rₐ := Eq) (List.finRange i)) ?_
  rintro j _ rfl
  exact (F.state j (j.isLt.le.trans hi)).steps_spec s

theorem coreStage_steps (hi : i ≤ K) :
    List.Forall₂ (Face.FullStep h) (F.coreStage i hi).assignedUpper
      (InitialFan.bearings h (InitialFan.stop h) ++ F.blockBearings (-1) i hi) ∧
    List.Forall₂ (Face.FullStep h) (Face.reversePath (F.coreStage i hi).assignedLower)
      (F.blockBearings 1 i hi) := by
  obtain ⟨hu, hl⟩ := F.coreStage_paths hi
  rw [hu, hl, ← (InitialFan.stopped F.mesh).upper_eq]
  refine ⟨List.rel_append ?_ (F.blockSteps_spec (-1) hi), F.blockSteps_spec 1 hi⟩
  exact (InitialFan.stopped F.mesh).upper_steps.imp fun _ _ H => ⟨H.1, H.2.1⟩

def beforeClosing : CoreStrip (F.vertexCount K le_rfl) := F.coreStage K le_rfl

theorem beforeClosing_entry : F.beforeClosing.AtEntry F.last :=
  F.coreStage_entry le_rfl

theorem beforeClosing_sign (he : Even K) : F.beforeClosing.edge.ν = 1 :=
  F.beforeClosing_entry.sign.trans (F.last_sign_of_even he)

end FixedBlocks

end DelaunayDirect.LowerGP

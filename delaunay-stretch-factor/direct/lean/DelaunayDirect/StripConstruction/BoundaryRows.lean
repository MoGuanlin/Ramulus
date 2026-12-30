import DelaunayDirect.StripConstruction.BoundaryEntries

noncomputable section
namespace DelaunayDirect.StripConstruction

inductive BoundaryPath : Pt → List BoundaryEntry → Pt → Prop
  | nil (a : Pt) : BoundaryPath a [] a
  | cons (e : BoundaryEntry) {l : List BoundaryEntry} {b : Pt} :
      BoundaryPath e.dst l b → BoundaryPath e.src (e :: l) b

namespace BoundaryPath

variable {a b c : Pt} {l r : List BoundaryEntry}

theorem single (e : BoundaryEntry) : BoundaryPath e.src [e] e.dst := .cons e (.nil _)

theorem append (hl : BoundaryPath a l b) (hr : BoundaryPath b r c) :
    BoundaryPath a (l ++ r) c := by
  induction hl with
  | nil => exact hr
  | cons e _ ih => exact .cons e (ih hr)

theorem reverseMap (h : BoundaryPath a l b) (g : Pt → Pt) (f : BoundaryEntry → BoundaryEntry)
    (hs : ∀ e, (f e).src = g e.dst) (hd : ∀ e, (f e).dst = g e.src) :
    BoundaryPath (g b) (l.reverse.map f) (g a) := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton]
    exact ih.append (by rw [← hs, ← hd]; exact single _)

theorem flip (h : BoundaryPath a l b) :
    BoundaryPath (conjPt b) (l.reverse.map BoundaryEntry.flip) (conjPt a) :=
  h.reverseMap _ _ (fun _ => rfl) (fun _ => rfl)

theorem mirror (h : BoundaryPath a l b) :
    BoundaryPath (reflectPt b) (l.reverse.map BoundaryEntry.mirror) (reflectPt a) :=
  h.reverseMap _ _ (fun _ => rfl) (fun _ => rfl)

variable {n : ℕ} (v : Fin (n + 1) → Pt)

theorem blocks (f : Fin n → List BoundaryEntry)
    (h : ∀ i, BoundaryPath (v i.castSucc) (f i) (v i.succ)) :
    BoundaryPath (v 0) (List.ofFn f).flatten (v (Fin.last n)) := by
  induction n with
  | zero => rw [List.ofFn_zero]; exact .nil _
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    exact (h 0).append (ih (fun i => v i.succ) (fun i => f i.succ) (fun i => h i.succ))

theorem backBlocks (f : Fin n → List BoundaryEntry)
    (h : ∀ i, BoundaryPath (v i.succ) (f i) (v i.castSucc)) :
    BoundaryPath (v (Fin.last n)) (List.ofFn f).reverse.flatten (v 0) := by
  induction n with
  | zero => rw [List.ofFn_zero]; exact .nil _
  | succ n ih =>
    rw [List.ofFn_succ, List.reverse_cons, List.flatten_append, List.flatten_singleton]
    exact (ih (fun i => v i.succ) (fun i => f i.succ) (fun i => h i.succ)).append (h 0)

private theorem singletons (l : List BoundaryEntry) :
    (l.map (fun e => [e])).flatten = l := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [ih]

theorem steps (f : Fin n → BoundaryEntry)
    (h : ∀ i, BoundaryPath (v i.castSucc) [f i] (v i.succ)) :
    BoundaryPath (v 0) (List.ofFn f) (v (Fin.last n)) := by
  have ht := blocks v (fun i => [f i]) h
  rwa [List.ofFn_comp' f (fun e => [e]), singletons] at ht

theorem backSteps (f : Fin n → BoundaryEntry)
    (h : ∀ i, BoundaryPath (v i.succ) [f i] (v i.castSucc)) :
    BoundaryPath (v (Fin.last n)) (List.ofFn f).reverse (v 0) := by
  have ht := backBlocks v (fun i => [f i]) h
  rwa [List.ofFn_comp' f (fun e => [e]), ← List.map_reverse, singletons] at ht

end BoundaryPath

theorem Fan.row_path {n : ℕ} (F : Fan n) :
    BoundaryPath (F.P 0) (List.ofFn F.entry) F.initial.A :=
  BoundaryPath.steps (fun i => F.P i.val) F.entry (fun j => .single (F.entry j))

namespace GroupWord

variable {p : GroupProfile} {n k : ℕ} (w : GroupWord p n k)

def highBlock (i : Fin k) := List.ofFn (w.group i).highEntry

def lowBlock (i : Fin k) :=
  (List.ofFn (w.switchEntry i)).reverse ++ (List.ofFn (w.group i).lowEntry).reverse

theorem high_path (i : Fin k) :
    BoundaryPath (w.group i).start.A (w.highBlock i) (w.group i).finish.A :=
  BoundaryPath.steps (fun j => ((w.group i).state j).A) (w.group i).highEntry
    (fun j => .single ((w.group i).highEntry j))

theorem low_path (i : Fin k) :
    BoundaryPath (w.switchState i (Fin.last n)).B (w.lowBlock i) (w.group i).start.B := by
  have h := BoundaryPath.backSteps (fun j => (w.switchState i j).B) (w.switchEntry i)
    (fun j => .single (w.switchEntry i j))
  rw [w.switch_zero, SwitchState.start_B] at h
  exact h.append (BoundaryPath.backSteps (fun j => ((w.group i).state j).B)
    (w.group i).lowEntry (fun j => .single ((w.group i).lowEntry j)))

def firstBlock (i : Fin k) :=
  if Even i.val then w.highBlock i else (w.lowBlock i).reverse.map BoundaryEntry.flip

def secondBlock (i : Fin k) :=
  if Even i.val then w.lowBlock i else (w.highBlock i).reverse.map BoundaryEntry.flip

theorem block_paths (i : Fin k) :
    BoundaryPath (w.firstPoint i.castSucc) (w.firstBlock i) (w.firstPoint i.succ) ∧
    BoundaryPath (w.secondPoint i.succ) (w.secondBlock i) (w.secondPoint i.castSucc) := by
  obtain ⟨hA, hB, _⟩ := w.exchange i
  by_cases hi : Even i.val <;>
    simp only [firstPoint, secondPoint, firstBlock, secondBlock, Fin.val_castSucc, Fin.val_succ,
      Nat.even_add_one, hi, not_true_eq_false, not_false_eq_true, ite_true, ite_false,
      hA, hB, conjPt_conjPt, ← w.group_start i]
  · exact ⟨w.high_path i, w.low_path i⟩
  · exact ⟨(w.low_path i).flip, (w.high_path i).flip⟩

theorem last_path :
    BoundaryPath (w.firstPoint (Fin.last k)) [w.lastEntry] (w.secondPoint (Fin.last k)) := by
  simp only [firstPoint, secondPoint, lastEntry, Fin.val_last]
  split
  · exact .single w.localLast
  · exact .single w.localLast.flip

def rightHalf : List BoundaryEntry :=
  List.ofFn w.fan.entry ++ (List.ofFn w.firstBlock).flatten ++
    (w.lastEntry :: (List.ofFn w.secondBlock).reverse.flatten)

theorem rightHalf_path : BoundaryPath (w.fan.P 0) w.rightHalf Fan.base := by
  have ha := BoundaryPath.blocks w.firstPoint w.firstBlock (fun i => (w.block_paths i).1)
  have hb := BoundaryPath.backBlocks w.secondPoint w.secondBlock (fun i => (w.block_paths i).2)
  have h₀ : Even (0 : ℕ) := ⟨0, rfl⟩
  rw [show w.firstPoint 0 = w.fan.initial.A by
    rw [firstPoint, Fin.val_zero, ite_eq_left h₀, w.boundary_zero]] at ha
  rw [show w.secondPoint 0 = Fan.base by
    rw [secondPoint, Fin.val_zero, ite_eq_left h₀, w.boundary_zero]; rfl] at hb
  exact (w.fan.row_path.append ha).append (w.last_path.append hb)

def circuit : List BoundaryEntry := w.rightHalf ++ w.rightHalf.reverse.map BoundaryEntry.mirror

theorem circuit_closed : BoundaryPath (w.fan.P 0) w.circuit (w.fan.P 0) := by
  have h := w.rightHalf_path.mirror
  rw [Fan.reflect_base, w.fan.reflect_zero] at h
  exact w.rightHalf_path.append h

theorem block_lengths (i : Fin k) :
    (w.firstBlock i).length + (w.secondBlock i).length = 3 * n := by
  unfold firstBlock secondBlock
  split <;> simp [highBlock, lowBlock] <;> omega

theorem rightHalf_length : w.rightHalf.length = n + k * (3 * n) + 1 := by
  simp only [rightHalf, List.length_append, List.length_ofFn, List.length_cons, List.length_flatten,
    List.map_reverse, List.sum_reverse, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  rw [← add_assoc, add_assoc n, ← Finset.sum_add_distrib]
  simp only [w.block_lengths, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem circuit_length : w.circuit.length = 2 * (n + k * (3 * n) + 1) := by
  rw [circuit, List.length_append, List.length_map, List.length_reverse, w.rightHalf_length, two_mul]

theorem circuit_length_pos : 0 < w.circuit.length := by rw [w.circuit_length]; positivity

def slot (i : ℤ) : Fin w.circuit.length :=
  ⟨i.natMod w.circuit.length, Int.natMod_lt w.circuit_length_pos.ne'⟩

def clockwise (i : ℤ) : BoundaryEntry :=
  (w.circuit.get (w.slot i)).translate (i / w.circuit.length)

theorem clockwise_get (i : Fin w.circuit.length) :
    w.clockwise i.val = w.circuit.get i := by
  have hi : (i.val : ℤ) < w.circuit.length := by exact_mod_cast i.isLt
  have hs : w.slot i.val = i := by
    apply Fin.ext
    exact (congrArg Int.toNat (Int.emod_eq_of_lt (Int.natCast_nonneg _) hi)).trans
      (Int.toNat_natCast _)
  rw [clockwise, hs, Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) hi,
    BoundaryEntry.translate_zero]

theorem clockwise_add_mul (i m : ℤ) :
    w.clockwise (i + m * w.circuit.length) = (w.clockwise i).translate m := by
  have hs : w.slot (i + m * w.circuit.length) = w.slot i :=
    Fin.ext (congrArg Int.toNat (Int.add_mul_emod_self_right ..))
  rw [clockwise, hs, Int.add_mul_ediv_right _ _ (Int.natCast_ne_zero.mpr w.circuit_length_pos.ne'),
    BoundaryEntry.translate_add, clockwise]

theorem clockwise_period (i : ℤ) :
    (w.clockwise (i + w.circuit.length)).w = (w.clockwise i).w - 2 * Real.pi ∧
    (w.clockwise (i + w.circuit.length)).ω = (w.clockwise i).ω := by
  have h := w.clockwise_add_mul i 1
  rw [one_mul] at h
  simp only [h, BoundaryEntry.translate, Int.cast_one, one_mul, and_self]

end GroupWord
end DelaunayDirect.StripConstruction

module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryTrianglePath
import Mathlib.Tactic.Choose

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.TrianglePath

open Set DevelopedTriangle

variable {S T : ℂ} {n : ℕ} (P : TrianglePath S T n)

theorem entry_mem_previous_iff (j : Fin n) (k : Fin 3) :
    P.vertex j.succ (P.entryOrder j k) ∈ ⋃ i < j.succ, range (P.vertex i) ↔ k ≠ 2 := by
  constructor
  · intro h
    obtain ⟨i, hi, l, hl⟩ := mem_iUnion₂.mp h
    have hmem := P.development.mem_joiningSide_of_mem_ranges hi
      (z := P.vertex j.succ (P.entryOrder j k))
      ⟨(perm (P.face i)).symm l, hl⟩ ⟨_, rfl⟩
    rw [← P.vertex_entry_pair, Sym2.mem_iff, (P.vertex_injective _).eq_iff,
      (P.vertex_injective _).eq_iff, (P.entryOrder j).injective.eq_iff,
      (P.entryOrder j).injective.eq_iff] at hmem
    omega
  · intro hk
    rw [P.vertex_shared j k hk]
    exact mem_iUnion₂_of_mem j.castSucc_lt_succ (mem_range_self _)

variable {α β : Type*}

def Compatible (v : Fin (n + 1) → Fin 3 → α) : Prop :=
  ∀ j k, k ≠ 2 → v j.succ (P.entryOrder j k) = v j.castSucc (P.exitOrder j k)

variable {P} {v : Fin (n + 1) → Fin 3 → α}

private theorem Compatible.eq_of_vertex_eq_of_le (hv : P.Compatible v)
    {i j : Fin (n + 1)} {k l : Fin 3} (hij : i ≤ j) (he : P.vertex i k = P.vertex j l) :
    v i k = v j l := by
  induction j using Fin.induction generalizing l with
  | zero =>
    obtain rfl := le_antisymm hij (Fin.zero_le i)
    exact congrArg (v 0) (P.vertex_injective 0 he)
  | succ j ih =>
    rcases hij.lt_or_eq with hlt | rfl
    · obtain ⟨r, rfl⟩ := (P.entryOrder j).surjective l
      have hr := (P.entry_mem_previous_iff j r).mp (mem_iUnion₂_of_mem hlt ⟨k, he⟩)
      rw [P.vertex_shared j r hr] at he
      exact (ih (Fin.le_castSucc_iff.mpr hlt) he).trans (hv j r hr).symm
    · exact congrArg (v _) (P.vertex_injective _ he)

theorem Compatible.eq_of_vertex_eq (hv : P.Compatible v)
    {i j : Fin (n + 1)} {k l : Fin 3} (he : P.vertex i k = P.vertex j l) :
    v i k = v j l := by
  rcases le_total i j with hij | hji
  · exact hv.eq_of_vertex_eq_of_le hij he
  · exact (hv.eq_of_vertex_eq_of_le hji he.symm).symm

theorem compatible_iff_existsUnique (P : TrianglePath S T n) (v : Fin (n + 1) → Fin 3 → α) :
    P.Compatible v ↔ ∃! f : P.development.boundary.Vertex → α, ∀ i k, f (P.vertex i k) = v i k := by
  constructor
  · intro hv
    choose i k hi using P.exists_vertex
    refine ⟨fun x => v (i x) (k x), fun _ _ => hv.eq_of_vertex_eq (hi _), ?_⟩
    intro f hf
    funext x
    exact (congrArg f (hi x).symm).trans (hf _ _)
  · rintro ⟨f, hf, _⟩ j k hk
    rw [← hf, ← hf, P.vertex_shared j k hk]

def Compatible.glue (hv : P.Compatible v) : P.development.boundary.Vertex → α :=
  ((P.compatible_iff_existsUnique v).mp hv).exists.choose

@[simp] theorem Compatible.glue_vertex (hv : P.Compatible v) (i : Fin (n + 1)) (k : Fin 3) :
    hv.glue (P.vertex i k) = v i k :=
  ((P.compatible_iff_existsUnique v).mp hv).exists.choose_spec i k

@[simp] theorem Compatible.glue_source (hv : P.Compatible v) :
    hv.glue P.development.boundary.source = v 0 P.start := by
  rw [← P.vertex_start, hv.glue_vertex]

@[simp] theorem Compatible.glue_target (hv : P.Compatible v) :
    hv.glue P.development.boundary.target = v (Fin.last n) P.finish := by
  rw [← P.vertex_finish, hv.glue_vertex]

variable (P)

def EdgeBounds (h : Fin (n + 1) → Fin 3 → ℝ) : Prop :=
  ∀ i k l, k ≠ l → |h i l - h i k| ≤ dist ((P.face i).points k) ((P.face i).points l)

variable {P} {h : Fin (n + 1) → Fin 3 → ℝ}

theorem labels_on_cell {g : P.development.boundary.Vertex → ℝ}
    (hg : ∀ i k, g (P.vertex i k) = h i k / dist S T) (i : Fin (n + 1)) :
    g ∘ P.development.vertexMap i = labels (P.face i) S T (h i) := by
  funext r
  exact (congrArg g (P.vertex_perm i r).symm).trans (hg i _)

theorem sideAdmissible_iff_of_vertex {g : P.development.boundary.Vertex → ℝ}
    (hg : ∀ i k, g (P.vertex i k) = h i k / dist S T) :
    P.development.boundary.SideAdmissible P.development.develop g ↔ P.EdgeBounds h := by
  rw [P.development.sideAdmissible_iff]
  refine forall_congr' fun i => ?_
  rw [labels_on_cell hg i]
  exact normalized_sideBounds_iff (P.face i) P.ne (h i)

end DelaunayDirect.SaturatedPrice.TrianglePath

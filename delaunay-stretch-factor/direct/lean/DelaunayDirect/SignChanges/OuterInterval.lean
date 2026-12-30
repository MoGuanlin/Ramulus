import DelaunayDirect.SignChanges.OuterCover
import DelaunayDirect.SignChanges.TrigInterval

namespace DelaunayDirect.SignChanges

open DirectModel Real Set ExitInterval

noncomputable section

section ExitBounds

variable {M : MatchingRootBounds} {P : ProfileBounds M} {f : ℝ → ℝ}
local notation "T" => r0_of M.a0
local notation "F" => (π - T)

variable {mode : ExitMode} {x : FacePoint} {u : ℝ}

theorem OuterData.exit_eq (hx : OuterData M P mode x u) (hf : IsExitInverse T f) :
    f x.A = x.f :=
  hf.eq_of_equation hx.angle (Ioc_subset_Icc_self hx.exit) hx.equation

def OuterBox.angles (B : OuterBox) : ExitInterval := ⟨B.Alo, B.Ahi⟩

theorem OuterData.exit_bounds {B : OuterBox} {a L U J J₀ : ExitInterval}
    (hx : OuterData M P mode x u) (hB : B.Contains x) (hf : IsExitInverse T f)
    (ha : M.a0 ∈ a.carrier) (hl : T ∈ L.carrier) (hu : F ∈ U.carrier)
    (run : FFor L U B.angles J) (atCut : FFor L U L J₀) :
    x.f ∈ J.carrier ∧ sin x.A ∈ (a.hull (point 1)).carrier ∧
      x.A - x.f ∈ ((B.angles.sub J).inter ((L.sub J₀).hull (a.add a))).carrier ∧
      exitJ x.A x.f ∈ Icc 0 1 := by
  rw [← hx.exit_eq hf]
  have hi : x.A ∈ B.angles.carrier := hB.angle
  have hj := run.mem hf hl hu hx.angle hi
  have ht := atCut.mem hf hl hu (left_mem_Icc.mpr (hx.angle.1.trans hx.angle.2)) hl
  refine ⟨hj, hull_covers ha (mem_point 1) (Icc_subset_uIcc (physical_sine hx.angle)),
    ExitInterval.mem_inter (ExitInterval.mem_sub hi hj) ?_, hf.slope x.A hx.angle⟩
  have h2 : 2 * M.a0 ∈ (a.add a).carrier := by rw [two_mul]; exact ExitInterval.mem_add ha ha
  exact hull_covers (ExitInterval.mem_sub hl ht) h2 (Icc_subset_uIcc (hf.offset_mem hx.angle))

end ExitBounds

variable {p : SinCos}

def OuterBox.orientations (B : OuterBox) : ExitInterval := ⟨B.φlo, B.φhi⟩

theorem OuterCover.start_sc {M : MatchingRootBounds} {P : ProfileBounds M}
    {D : Candidates} {mode : ExitMode} {B : OuterBox} (hp : p.Contains B.orientations.mid)
    (next : OuterCover M P D mode B (sym (B.orientations.sc p).s.mag).carrier) :
    OuterCover M P D mode B univ :=
  .start (s := (B.orientations.sc p).s.mag) (fun _ hz => abs_le_mag (mem_sc hp hz).1) next

end

end DelaunayDirect.SignChanges

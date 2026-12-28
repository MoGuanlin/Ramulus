module

public import DelaunayDirect.LowerGP.EmptyCircle

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Filter

variable {R : ODERootData} {K n : ℕ} {h : ℝ}

namespace RhombusSort

theorem Built.edgeBound_of_mem_faceSides {m k : ℕ} {S : CoreStrip m} {D : RhombusSort S}
    (B : Built h k D) {G : Face D.Vertex} (hg : G ∈ D.faceSides) :
    (D.site G.src).EdgeBound (D.site G.dst) := by
  obtain ⟨A, ha, hs⟩ := Multiset.mem_bind.mp hg
  have hb := (B.ok.1 A (Multiset.mem_coe.mp ha)).2
  simp only [Face.sides, Multiset.mem_add, Multiset.mem_singleton] at hs
  rcases hs with (rfl | rfl) | rfl
  · exact hb.1
  · exact hb.2.1
  · exact hb.2.2

namespace Sorted

variable {w : List ℝ} {he : Even K}

section Labels

variable {m : ℕ} {S : CoreStrip m} {D : RhombusSort S} {F : FixedBlocks R h K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    (H : D.Sorted h (F.boundaryWord he V) w)

def siteLabel (p : D.sitePoints) : ℝ := (D.site (H.vertexEquiv.symm p)).label

@[simp] theorem siteLabel_vertexEquiv (u : D.Vertex) :
    H.siteLabel (H.vertexEquiv u) = (D.site u).label := by
  rw [siteLabel, Equiv.symm_apply_apply]

theorem dist_vertexEquiv (u v : D.Vertex) :
    dist (H.vertexEquiv u) (H.vertexEquiv v) = dist (D.site u).point (D.site v).point := rfl

theorem admissible_siteLabel : Admissible H.legalDelaunay H.siteLabel := by
  intro p q hpq
  obtain ⟨G, hg, heq⟩ := H.sideGraph_adj_iff.mp hpq
  have hb := H.built.edgeBound_of_mem_faceSides hg
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rw [H.siteLabel_vertexEquiv, H.siteLabel_vertexEquiv, H.dist_vertexEquiv]
  · exact hb
  · exact hb.symm

end Labels

section Terminals

variable {F : FixedBlocks R h K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    {hr : F.last.precedingAngle < F.closingAngle} {D : RhombusSort (F.rightHalf he V hr)}
    (H : D.Sorted h (F.boundaryWord he V) w)

def rightTerminal : D.sitePoints := H.vertexEquiv D.rightTerminalIdx

def leftTerminal : D.sitePoints := H.vertexEquiv D.leftTerminalIdx

theorem terminals_ne : H.rightTerminal ≠ H.leftTerminal :=
  H.vertexEquiv.injective.ne (FixedBlocks.rhombus_terminals hr H.built).2.2

theorem rightTerminal_spec :
    (H.rightTerminal : Point) = F.rightTerminal.point ∧
      H.siteLabel H.rightTerminal = F.rightTerminal.label := by
  rw [rightTerminal, H.coe_vertexEquiv, H.siteLabel_vertexEquiv,
    (FixedBlocks.rhombus_terminals hr H.built).1]
  exact ⟨rfl, rfl⟩

theorem leftTerminal_spec :
    (H.leftTerminal : Point) = F.leftTerminal.point ∧
      H.siteLabel H.leftTerminal = F.leftTerminal.label := by
  rw [leftTerminal, H.coe_vertexEquiv, H.siteLabel_vertexEquiv,
    (FixedBlocks.rhombus_terminals hr H.built).2.1]
  exact ⟨rfl, rfl⟩

theorem terminalRatio_eq :
    F.terminalRatio = (H.siteLabel H.rightTerminal - H.siteLabel H.leftTerminal) /
      dist H.rightTerminal H.leftTerminal := by
  rw [H.rightTerminal_spec.2, H.leftTerminal_spec.2, Subtype.dist_eq,
    H.rightTerminal_spec.1, H.leftTerminal_spec.1]
  rfl

end Terminals

variable {F : FixedBlocks R (Dyadic.mesh n) K}
    {V : ClosingFan.Valid (Dyadic.mesh n) (dist F.last.path.P₀.A F.last.path.P₀.B)}
    {hr : F.last.precedingAngle < F.closingAngle} {D : RhombusSort (F.rightHalf he V hr)}
    (H : D.Sorted (Dyadic.mesh n) (F.boundaryWord he V) w)

theorem dyadic_ratio_eq :
    Dyadic.ratio R K n = (H.siteLabel H.rightTerminal - H.siteLabel H.leftTerminal) /
      dist H.rightTerminal H.leftTerminal :=
  (Dyadic.ratio_eq F).trans H.terminalRatio_eq

end Sorted

end RhombusSort

end DelaunayDirect.LowerGP

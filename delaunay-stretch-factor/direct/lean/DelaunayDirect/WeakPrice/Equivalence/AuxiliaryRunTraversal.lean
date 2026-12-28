module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryGraph

@[expose] public section

namespace DelaunayDirect.SaturatedPrice

open SimpleGraph

namespace BoundaryLists

open RunGluing

variable {n : ℕ} (B : BoundaryLists n)

def lowerRunVertex (i : Fin (n + 1)) (x : Fin (B.lowerSteps i + 1)) : B.Vertex :=
  B.lower (index B.lowerSteps i x)

def upperRunVertex (i : Fin (n + 1)) (x : Fin (B.upperSteps i + 1)) : B.Vertex :=
  B.upper (index B.upperSteps i x)

@[simp] theorem lowerRunVertex_zero (i : Fin (n + 1)) :
    B.lowerRunVertex i 0 = B.lowerCut i.castSucc := by
  rw [lowerRunVertex, index_zero, lowerCut]

@[simp] theorem lowerRunVertex_last (i : Fin (n + 1)) :
    B.lowerRunVertex i (Fin.last _) = B.lowerCut i.succ := by
  rw [lowerRunVertex, index_last, lowerCut]

@[simp] theorem upperRunVertex_zero (i : Fin (n + 1)) :
    B.upperRunVertex i 0 = B.upperCut i.castSucc := by
  rw [upperRunVertex, index_zero, upperCut]

@[simp] theorem upperRunVertex_last (i : Fin (n + 1)) :
    B.upperRunVertex i (Fin.last _) = B.upperCut i.succ := by
  rw [upperRunVertex, index_last, upperCut]

def lowerRunEdge (i : Fin (n + 1)) (x : Fin (B.lowerSteps i)) : Sym2 B.Vertex :=
  s(B.lowerRunVertex i x.castSucc, B.lowerRunVertex i x.succ)

def upperRunEdge (i : Fin (n + 1)) (x : Fin (B.upperSteps i)) : Sym2 B.Vertex :=
  s(B.upperRunVertex i x.castSucc, B.upperRunVertex i x.succ)

end BoundaryLists

end DelaunayDirect.SaturatedPrice

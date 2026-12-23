import TorusFiveSlabBudget
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t q h:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a b t} {T:Finset (Fin t)} {i j k l:Fin t}
variable [Fact q.Prime] {P:ℤ}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

theorem Board.Sync.pin (H:F.Sync T d) (big:3≤T.card) (lt:d<a) (odd:2<q)
    (hi:i∈T) (hj:j∈T) (ne:i≠j) (xy:x≠y)
    (A:F.Here i x h P) (B:F.Away i y h P) (C:F.Here j x h P) (D:F.Here j y h P)
    (N:¬F.Moves i x h) (M:F.Moves j y h)
    (sep:∀u v,dig q (q^h) (F.h (j,y,u))≠dig q (q^h) (F.h (j,x,v))) :
    ∀w,F.bit d i 0=F.bit d i w ∧ F.bit d i 0=F.bit d j w:=by
  let s:=x-F.bit d i 0
  let I:=fun l u=>s+F.bit d l u
  have one (w:ZMod q):I j w=x ∨ I j w=y:=(by decide:∀r s t:ZMod 2,s≠t → r=s ∨ r=t) _ _ _ xy
  have S:Sheet F I T:=H.sheet big lt s
  have U:I i 0=x:=sub_add_cancel _ _
  have K (u:ZMod q):F.Here j (I j u) h P:=by
    rcases one u with e|e
    · rwa [e]
    rwa [e]
  have V (w):I i w=x:=S.fixed odd hi hj ne xy A B (K 0) U rfl w
  have G:=S.split odd hi hj ne
  simp only [V] at G
  unfold Board.Moves at N M
  push Not at N
  have Q:=G.calm A (fun w=>K w w) N
  have E:∃w,I j w=x:=by
    by_contra! R
    have L (w):I j w=y:=(one w).resolve_left (R _)
    obtain ⟨v,w,W⟩:=M
    exact W (by simpa only [L] using Q v w)
  obtain ⟨v,X⟩:=E
  intro w
  have W:I j w=x:=(one w).resolve_right (fun L=>sep w v (by simpa only [X,L] using Q w v))
  exact ⟨add_left_cancel (U.trans (V w).symm),add_left_cancel (U.trans W.symm)⟩

#print axioms Board.Sync.pin

end
end Torus.Duplex.Ridge

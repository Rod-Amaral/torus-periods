import TorusFiveSlabRange
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

structure Board.SwitchRow (F:Board 3 a (b+1) t) (j:Fin t) (x y:ZMod 2)
    (P:ZMod (3^b)):Prop where
  left:F.Inside j x P
  right:F.Inside j y P
  far:∀u v,F.stemAt x j u≠F.stemAt y j v
  moves:F.Moves j y b

theorem Board.SwitchRow.force (B:F.SwitchRow j x y P) (xy:x≠y)
    (I:ZMod 3→ZMod 2) (V:I u=y): ∃v,F.stemAt (I u) j u≠F.stemAt (I v) j v:=by
  by_contra! L
  have E (v):I v=y:=by
    by_contra h
    have Q:I v=x:=(by decide:∀r s t:ZMod 2,s≠t→ r≠t→ r=s) _ x y xy h
    have R:=L v
    rw [V,Q] at R
    exact B.far v u R.symm
  obtain ⟨v,w,N⟩:=B.moves
  have R:=(L v).symm.trans (L w)
  rw [E v,E w] at R
  exact N R

theorem Board.Sync.tie2 (H:F.Sync T d) (big:3≤T.card) (lt:d<a)
    (hi:i∈T) (hj:j∈T) (ne:i≠j) (xy:x≠y)
    (A:F.Inside i x P) (B:F.Away i y b P.val) (C:¬F.Moves i x b)
    (R:F.SwitchRow j x y P) (u:ZMod 3) :
    F.bit d i u=F.bit d j u:=by
  by_contra Z
  let s:=x-F.bit d i u
  have U:s+F.bit d i u=x:=sub_add_cancel _ _
  have V:s+F.bit d j u=y:=by
    have V:s=y-F.bit d j u:=by
      by_contra D;exact Z ((switch x y _ _ xy).mp D)
    rw [V,sub_add_cancel]
  have S:=H.sheet big lt s
  have X:∀w,s+F.bit d i w=x:=S.fixed (by decide) hi hj ne xy
    (Board.inside_iff.mp A) B (Board.inside_iff.mp R.right) U V
  have G:=S.split (by decide) hi hj ne
  simp only [X] at G
  have Y (v):F.h (j,s+F.bit d j v,v) ≡ P.val [ZMOD (3^b:ℕ)]:=by
    rcases (by decide:∀a b c:ZMod 2,a≠b→ c=a ∨ c=b) x y (s+F.bit d j v) xy with e|e
    · rw [e];exact Board.inside_iff.mp R.left v
    rw [e];exact Board.inside_iff.mp R.right v
  unfold Board.Moves at C
  push Not at C
  obtain ⟨v,W⟩:=R.force xy (fun v=>s+F.bit d j v) V
  exact W (G.calm (Board.inside_iff.mp A) Y C u v)

#print axioms Board.Sync.tie2

end
end Torus.Duplex.Ridge

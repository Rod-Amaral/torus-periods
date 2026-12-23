import TorusFiveArborOrbitRayWeigh
namespace Torus.Duplex.Ridge.Weighted
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]


structure Change (F:Board q a (b+1) t) (i:Fin t) (x y:ZMod 2)
    (P:ZMod (q^b)):Prop where
  left:F.Here i x b P.val
  right:F.Here i y b P.val
  far:∀u v,tail F x i u≠tail F y i v
  moves:F.Moves i y b

theorem Change.force (B:Change F j x y P) (xy:x≠y)
    (I:ZMod q→ZMod 2) (V:I u=y): ∃v,tail F (I u) j u≠tail F (I v) j v:=by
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

theorem forced (odd:2<q) (H:F.Sync T d) (big:3≤T.card) (lt:d<a)
    (hi:i∈T) (hj:j∈T) (ne:i≠j) (xy:x≠y)
    (A:F.Here i x b P.val) (B:F.Away i y b P.val) (C:¬F.Moves i x b)
    (R:Change F j x y P) (u:ZMod q) :
    F.bit d i u=F.bit d j u:=by
  by_contra Z
  let s:=x-F.bit d i u
  have U:s+F.bit d i u=x:=sub_add_cancel _ _
  have V:s+F.bit d j u=y:=by
    have V:s=y-F.bit d j u:=by
      by_contra D;exact Z ((switch x y _ _ xy).mp D)
    rw [V,sub_add_cancel]
  have S:=H.sheet big lt s
  have X:∀w,s+F.bit d i w=x:=S.fixed odd hi hj ne xy A B R.right U V
  have G:=S.split odd hi hj ne
  simp only [X] at G
  have Y (v):F.h (j,s+F.bit d j v,v) ≡ P.val [ZMOD (q^b:ℕ)]:=by
    rcases (by decide:∀a b c:ZMod 2,a≠b→ c=a ∨ c=b) x y (s+F.bit d j v) xy with e|e
    · rw [e];exact R.left v
    rw [e];exact R.right v
  unfold Board.Moves at C
  push Not at C
  obtain ⟨v,W⟩:=R.force xy (fun v=>s+F.bit d j v) V
  exact W (G.calm A Y C u v)

end
end Torus.Duplex.Ridge.Weighted

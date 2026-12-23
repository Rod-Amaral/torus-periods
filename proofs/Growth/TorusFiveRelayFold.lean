import TorusFiveRelayPair
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a b t} {T:Finset (Fin t)} {i j k:Fin t}
variable [Fact q.Prime]

open Fair (dig baseEq digitEq switch)
variable {I:Fin t → ZMod q → ZMod 2}

theorem SplitPair.lock {f g:ZMod q→ℤ} (h:SplitPair q b f g)
    (e:f u ≡ g u [ZMOD (q^d:ℕ)]) (v w:ZMod q) :
    f v ≡ g w [ZMOD (q^d:ℕ)] := by
  obtain ⟨r,_,pre,n,_⟩:=h
  have B:d≤r:= le_of_not_gt (fun H=>n u (digitEq (Fact.out:q.Prime).pos H e))
  exact baseEq B (pre v w)

theorem Sheet.lock (h:Sheet F I T) (odd:2<q) (hi:i∈T) (hj:j∈T) (ne:i≠j)
    (e:F.h (i,I i u,u) ≡ F.h (j,I j u,u) [ZMOD (q^d:ℕ)]) (v w:ZMod q) :
    F.h (i,I i v,v) ≡ F.h (j,I j w,w) [ZMOD (q^d:ℕ)] :=
  (h.split odd hi hj ne).lock e v w

omit [Fact q.Prime] in
theorem Board.sheet (F:Board q a b t) (T:Finset (Fin t)) (x:ZMod 2) :
    Sheet F (fun _ _=>x) T := by
  intro i j k _ _ _ u v w
  exact vertical x _ _ _

omit [Fact q.Prime] in
theorem Board.Sync.sheet (hs:F.Sync T d) (big:3≤T.card) (lt:d<a) (s:ZMod 2) :
    Sheet F (fun i u=>s+F.bit d i u) T := by
  intro i j k hi hj hk u v w
  exact hs.section big lt (i:= (i,s+F.bit d i u,u)) (j:=(j,s+F.bit d j v,v))
    (k:=(k,s+F.bit d k w,w)) hi hj hk (by simp [Board.tag]) (by simp [Board.tag])

theorem Board.col_inj (F:Board q a b t) (odd:2<q) (x:ZMod 2) (u:ZMod q) :
    Function.Injective (fun i=>F.E (i,x,u)) := by
  intro i j e
  exact by_contra fun ne=>
    (F.sheet univ x).distinct odd (mem_univ i) (mem_univ j) ne u e

theorem Board.Sync.align (hs:F.Sync T d) (odd:2<q) (big:3≤T.card) (lt:d<a)
    (xy:x≠y) (hi:i∈T) (hj:j∈T) (e:F.E (i,x,u)=F.E (j,y,u)) :
    F.bit d i u=F.bit d j u := by
  by_cases ne:i=j
  · rw [ne]
  apply (switch x y _ _ xy).mp
  intro E
  let s:=x-F.bit d i u
  have X:s+F.bit d i u=x:=sub_add_cancel _ _
  have Y:s+F.bit d j u=y:=by unfold s;rw [E,sub_add_cancel]
  apply (hs.sheet big lt s).distinct odd hi hj ne u
  rw [X,Y,e]

#print axioms Board.Sync.align
#print axioms Sheet.lock

end Torus.Duplex.Ridge

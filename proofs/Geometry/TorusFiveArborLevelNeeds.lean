import TorusFiveArborLevelFrame
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

def Needs (p a t b:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (f:ℕ→ZMod p) (U:ZMod p):Prop:=
  Present p (a+1) f U ∧ ¬∀j<b,RoomAt p a (t+1+j) z f U

theorem Needs.up (H:Feasible p (a+2) (n+1) z) (v:Tint p (a+2) (t+1) z f)
    (M:Needs p a t (b+1) (child z i) (f ∘ put i) U)
    (out:Beyond p (a+1) f i U):Needs p (a+1) (t+1) b z f U:=by
  obtain ⟨x,hx,c⟩:=M.1
  obtain ⟨l,li,y,hy,ne⟩:=out
  refine ⟨⟨put i x,put_lt i hx,c⟩,?_⟩
  intro K
  apply M.2
  rintro (_|j) hj
  · exact v.open_at H li hy ne
  rw [show t+1+j.succ=t+1+1+j by omega]
  exact (K j (by omega)).down H.lip i

theorem Frame.initial (E:Frame p A D s b (a+1) (n+1) z) (small:t+b<D)
    (v:Tint p (a+2) t z f) (ne:U≠V) (li:l≠i)
    (fix:∀x<p^(a+1),f (put i x)=U) (alt:∀y<p^(a+1),f (put l y)=V):
    Needs p (a+1) t b z f U:=by
  have P:=Nat.pow_pos (prime p).pos (n:=a+1)
  refine ⟨⟨_,put_lt i P,fix _ P⟩,?_⟩
  intro K
  have G:Separated (a+1) t z i l (V.val-U.val):=by
    intro x hx y hy
    simpa only [fix x hx,alt y hy] using v _ (put_lt i hx) _ (put_lt l hy)
  have N:(((V.val:ℤ)-U.val:ℤ):F)≠0:=by
    simp only [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val]
    exact sub_ne_zero.mpr ne.symm
  obtain ⟨r,R,L⟩:=G.absent_nonzero E.good li N
  exact (E.down i).reject (k:=b) (by omega) (by omega) (G.initial E.good.lip) R L
    (fun j hj=>((K j hj).down E.good.lip i).fill fix)

theorem Frame.dual (E:Frame p A D s b (a+1) (n+1) z) (small:t+b<D)
    (v:Tint p (a+2) t z f) (M:Moves p (a+2) f) (J:First p (a+1) f):
    ∃U V:F,U≠V ∧ Needs p (a+1) t b z f U ∧ Needs p (a+1) t b z f V:=by
  obtain ⟨i,l,ne⟩:=J.shift M
  have li:l≠i:=by rintro rfl;exact ne rfl
  exact ⟨_,_,ne,E.initial small v ne li (J i) (J l),E.initial small v ne.symm li.symm (J l) (J i)⟩

#print axioms Frame.dual

end Depth

end Torus.Pencil.Arbor

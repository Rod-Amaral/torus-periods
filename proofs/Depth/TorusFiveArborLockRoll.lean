import TorusFiveArborLockSix
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t h:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P Q:ZMod (3^b)} {s:ZMod (2^a)} {c:ZMod 3}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section


theorem columnShift {r s z:ℤ} {n:ℕ} (c:ZMod 3)
    (L:Line 3 n (loc u r) (loc v s) (loc w z)):
    Line 3 n (loc (u+c) r) (loc (v+c) s) (loc (w+c) z):=by
  obtain ⟨i,j,m,l,X,A,Y,B⟩:=L
  refine ⟨i,j,m,l,?_,A,?_,B⟩
  · rw [←ZMod.intCast_eq_intCast_iff] at X ⊢
    simpa [loc] using X
  rw [←ZMod.intCast_eq_intCast_iff] at Y ⊢
  simpa [loc] using Y

def Board.roll (F:Board 3 a (b+1) t) (c:ZMod 3):Board 3 a (b+1) t where
  h m:=F.h (m.1,m.2.1,m.2.2+c)
  ok:=by
    let G:=fun m:Ix 3 t=>(m.1,m.2.1,m.2.2+c)
    have J:Function.Injective G:=by
      rintro ⟨i,x,u⟩ ⟨j,y,v⟩ E
      simpa [G] using E
    intro m n p mn mp np A B
    exact F.ok (G m) (G n) (G p) (J.ne mn) (J.ne mp) (J.ne np) A (columnShift c B)

theorem Board.Inside.roll (K:F.Inside i x P) (c:ZMod 3):(F.roll c).Inside i x P:=
  fun u=>K (u+c)

theorem Board.rollMove (F:Board 3 a (b+1) t) (c:ZMod 3):
    (F.roll c).Moves i x b ↔ F.Moves i x b:=by
  constructor
  · rintro ⟨u,v,N⟩
    exact ⟨u+c,v+c,N⟩
  rintro ⟨u,v,N⟩
  exact ⟨u-c,v-c,by simpa [Board.roll] using N⟩

theorem Board.rollRows (F:Board 3 a (b+1) t) (c:ZMod 3) (A:F.Inside i x P):
    (F.roll c).rowsAt x P=F.rowsAt x P:=by
  ext j
  rw [Board.atRows,Board.atRows]
  constructor
  · intro E
    have H:F.rootAt x j (0+c)=P:=E
    have G:F.h (j,x,0+c) ≡ P.val [ZMOD (3^b:ℕ)]:=
      (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa [Board.rootAt] using H)
    exact Board.inside_iff.mpr ((Board.inside_iff.mp A).transfer G (by decide)) _
  intro E
  have G:F.h (j,x,0) ≡ P.val [ZMOD (3^b:ℕ)]:=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa [Board.rootAt] using E)
  exact Board.inside_iff.mpr ((Board.inside_iff.mp A).transfer G (by decide)) (0+c)

end
end Torus.Duplex.Ridge

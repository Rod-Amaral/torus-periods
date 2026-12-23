import TorusFiveArborWeftTwo
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

variable {g:ZMod 3→Fin t}

theorem Board.Inside.still (A:F.Inside i x P) (n:3≤(F.rowsAt x P).card)
    (u v:ZMod 3):F.stemAt x i u=F.stemAt x i v:=by
  by_contra Z
  exact Board.three_still n (Board.atRows.mpr (A 0)) ⟨u,v,Z⟩

theorem Board.Inside.bill (H:F.Inside k y P) (xy:x≠y)
    (n:3≤(F.rowsAt y P).card) (A:F.Inside j x P) (B:F.Inside j y P) (M:F.Moves j x b)
    (sep:∀u v,F.stemAt x j u≠F.stemAt y j v) (w:ZMod 3):
    F.S (k,y,w)∈F.pool y P:=by
  refine mem_filter.mpr ⟨mem_univ _,⟨k,w,rfl⟩,?_⟩
  intro l v V
  have E:=Board.pinRoom (by decide) xy.symm (Board.inside_iff.mp H)
    (Board.inside_iff.mp B) (Board.inside_iff.mp A)
    (Board.three_still n (Board.atRows.mpr (H 0))) M sep V.symm
  simpa [Board.rootAt] using (ZMod.intCast_eq_intCast_iff _ _ _).mpr E

theorem Board.Inside.avoidPicks (H:F.Inside k y P) (xy:x≠y)
    (A:F.Inside i x P)
    (U:F.stemAt y k u=F.stemAt x i u) (N:∀v,F.stemAt x i u≠F.stemAt y i v):
    F.S (k,y,u) ∉ F.restrict3.picks y (fun _=>i):=by
  intro L
  obtain ⟨v,_,V⟩:=mem_image.mp L
  have E:=H.join A U
  have R:F.h (i,x,u) ≡ F.h (k,y,u) [ZMOD (3^(b+1):ℕ)]:=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp E.symm
  have T:¬F.h (i,y,v) ≡ F.h (k,y,u) [ZMOD (3^(b+1):ℕ)]:=fun K=>
    N v (digitEq (by decide:0<3) (Nat.lt_succ_self b) (R.trans K.symm))
  have D:(k,y,u)≠(i,y,v):=by
    intro W
    rw [W] at T
    exact T (Int.ModEq.refl _)
  exact (F.ok (k,y,u) (i,x,u) (i,y,v) (by simp [xy.symm]) D (by simp [xy])
    (Fair.turned V.symm) (Fair.chase R T)).2.2 rfl

#print axioms Board.Inside.bill

end
end Torus.Duplex.Ridge

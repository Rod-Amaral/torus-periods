import TorusFiveArborRealPins
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Genuine
variable {h e : ℕ} {u z l : ℤ}


variable {g:κ→Point} {U:Finset κ} {A B:Point}

theorem pins_step (A:Pins m n k f V) (J:Focus n (m*k) f V P x y)
    (L:Holds m k f (pick n (fun h=>x*h+y) f V) P):
    Pins m n k (extra f P) (plus V):=by
  intro Q B
  by_cases K:Same n P Q
  · have C:Focus n (m*k) f V Q x y:=
      ⟨shrink B,J.2.1.move K,fun R T S=>K.symm.trans (J.2.2 R T S)⟩
    refine ⟨x,y,transfer C B,?_⟩
    rw [inside J.2.1]
    exact L.take
  obtain ⟨t,c,D,F⟩:=A _ (shrink B)
  refine ⟨t,c,transfer D B,?_⟩
  have E:¬Pass n t c P:=fun M=>K (D.2.2 _ J.1 M).symm
  rw [outside E]
  exact skip F P

theorem across_step (hm:0<m) (co:m.Coprime n) (H:Abundant (m*n) k d f V)
    (A:Across m n k f V) (J:Focus n (m*k) f V P x y)
    (L:Holds m k f (pick n (fun h=>x*h+y) f V) P):
    Across m n k (extra f P) (plus V):=by
  intro t c
  by_cases E:Pass m t c P
  · rw [inside E]
    have K:=L.hole _ _ E
    rw [pick_comm] at K
    obtain ⟨Q,T,U⟩:=(A t c).locate K
    exact (T.move (J.2.2 _ (global hm co H T.hole) U)).take
  rw [outside E]
  exact skip (A t c) P

theorem slot (hm:0<m) (co:m.Coprime n) (H:Abundant (m*n) k d f V)
    (A:Across m n k f V) (B:Pins m n k f V) (D:V.card<m*n*k):
    ∃P x y,Focus n (m*k) f V P x y ∧ Holds m k f (pick n (fun h=>x*h+y) f V) P:=by
  rw [mul_assoc] at D
  obtain ⟨c,C⟩:=missing hm D (f:=f) 0
  obtain ⟨P,G⟩:=(A 0 c).find C
  obtain ⟨x,y,J,R⟩:=B _ (global hm co H G.hole)
  obtain ⟨Q,T⟩:=R.find (J.1 x y J.2.1)
  obtain ⟨z,U,V,F,W⟩:=glue (r:=m) (s:=m) (u:=n) (v:=n)
    ((co.mul_right co).mul_left (co.mul_right co)) Q P
  have E:Same n z P:=⟨F,W⟩
  exact ⟨z,x,y,⟨fun _ _ K=>J.1 _ _ (K.move E),J.2.1.move E.symm,
    fun _ K L=>E.trans (J.2.2 _ K L)⟩,T.move ⟨U,V⟩⟩

end Genuine

end Torus.Projection.Energy.Fill

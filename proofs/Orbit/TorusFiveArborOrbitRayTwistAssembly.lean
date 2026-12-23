import TorusFiveArborOrbitRayTwistGarden
namespace Torus.Duplex.Twist
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p:ℕ}

variable {u v w:F} {x y z:B} {e h:Fin c} {l:Fin r} {i j k:Node c r}

variable {s t₁:Site c r} {o:Out c r} {d₀ d₁:Tail}


theorem assembly (W:West c r a) (E:East c r b):
    ∃f:Node c r→Point,Represents (2*17) (2^(a+2)*17^(b+1+1)) f:=by
  have C:Nat.Coprime 2 17:=by decide
  have H:(2*2^(a+2)).Coprime (17*17^(b+1+1)):=
    (C.mul_left (C.pow_left _)).mul_right ((C.mul_left (C.pow_left _)).pow_right _)
  have lift (i:Node c r):=glue H (W.point i) (E.point i)
  refine ⟨fun i=>Classical.choose (lift i),?_⟩
  intro i j k L ij ik jk
  obtain ⟨ia,ib,ic,id⟩:=Classical.choose_spec (lift i)
  obtain ⟨ja,jb,jc,jd⟩:=Classical.choose_spec (lift j)
  obtain ⟨ka,kb,kc,kd⟩:=Classical.choose_spec (lift k)
  obtain ⟨X,Y⟩:=(split H _ _ _).mp L
  have A:=flat (line_congr ia ib ja jb ka kb X)
  have B:=flat (line_congr ic id jc jd kc kd Y)
  exact (game_of W E ij ik jk A B).safe

theorem allocate (H:r+33*c≤17^(b+1)) (I:17*r+32*c≤2^(a+2))
    (J:32*c≤2^(a+1)):Labels (2*17) (2^(a+2)*17^(b+1+1)) (r+17*c):=by
  obtain ⟨W⟩:=west_room I J
  obtain ⟨E⟩:=east_room H
  exact (label_iff (tags (c:=c) (r:=r))
    (by simp [F,B]:Fintype.card (B×F)=2*17)).mpr (assembly W E)

theorem volume (H:t+16*c≤17^(b+1)) (I:17*t≤2^(a+2)+257*c)
    (J:32*c≤2^(a+1)) (T:17*c≤t):
    Labels (2*17) (2^(a+2)*17^(b+1+1)) t:=by
  obtain ⟨r,R⟩:=Nat.exists_eq_add_of_le T
  rw [add_comm] at R
  rw [R]
  exact allocate (by omega) (by omega) J

end Torus.Duplex.Twist

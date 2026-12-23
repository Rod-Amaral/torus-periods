import TorusFiveArborOrbitRayLoomGarden
namespace Torus.Duplex.Loom
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime] [C₀:Scheme q]

variable {u v w:ZMod q} {x y z:B} {e h:Fin c} {l:Fin r} {i j k:Node q c r}

variable {s t₁:Site q c r} {o:Out q c r} {d₀ d₁:Tail q}


theorem assembly (W:West q c r a) (E:East q c r b):
    ∃f:Node q c r→Point,Represents (2*q) (2^(a+2)*q^(b+1+1)) f:=by
  have C:Nat.Coprime 2 q:=(Nat.coprime_primes Nat.prime_two Fact.out).mpr C₀.odd.ne
  have H:(2*2^(a+2)).Coprime (q*q^(b+1+1)):=
    (C.mul_left (C.pow_left _)).mul_right ((C.mul_left (C.pow_left _)).pow_right _)
  have lift (i:Node q c r):=glue H (W.point i) (E.point i)
  refine ⟨fun i=>Classical.choose (lift i),?_⟩
  intro i j k L ij ik jk
  obtain ⟨ia,ib,ic,id⟩:=Classical.choose_spec (lift i)
  obtain ⟨ja,jb,jc,jd⟩:=Classical.choose_spec (lift j)
  obtain ⟨ka,kb,kc,kd⟩:=Classical.choose_spec (lift k)
  obtain ⟨X,Y⟩:=(split H _ _ _).mp L
  have A:=flat (line_congr ia ib ja jb ka kb X)
  have B:=flat (line_congr ic id jc jd kc kd Y)
  exact (game_of W E ij ik jk A B).safe

theorem allocate (H:r+(q+(q-1))*c≤q^(b+1)) (I:q*r+(q+(q-C₀.hot.card))*c≤2^(a+2))
    (J:4*(q*c)≤2^(a+1)):Labels (2*q) (2^(a+2)*q^(b+1+1)) (r+q*c):=by
  obtain ⟨W⟩:=west_room I J
  obtain ⟨E⟩:=east_room H
  exact (label_iff (tags (q:=q) (c:=c) (r:=r))
    (by simp [ZMod.card,B]:Fintype.card (B×ZMod q)=2*q)).mpr (assembly W E)


theorem volume (H:t+(q-1)*c≤q^(b+1))
    (I:q*t+(q+(q-C₀.hot.card))*c≤2^(a+2)+q*(q*c))
    (J:4*(q*c)≤2^(a+1)) (T:q*c≤t):
    Labels (2*q) (2^(a+2)*q^(b+1+1)) t:=by
  obtain ⟨r,R⟩:=Nat.exists_eq_add_of_le T
  rw [add_comm] at R
  rw [R] at H I ⊢
  rw [mul_add] at I
  exact allocate (by rw [add_mul];omega) (by omega) J

end Torus.Duplex.Loom

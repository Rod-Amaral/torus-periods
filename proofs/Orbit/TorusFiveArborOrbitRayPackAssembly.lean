import TorusFiveArborOrbitRayPackGarden
namespace Torus.Duplex.Pack
open Digits Ovals Mix Finset
open Fill (Scheme B C Sync width fixed mark Tail Quiet live tip colour bits low)
open scoped Classical
variable {a b d c r s m n t p q:ℕ} [Fact q.Prime] [C₀:Scheme q]

variable {u v w:ZMod q} {x y z:B} {e h:Bank c} {l:Fin r} {i j k:Node q c r s}



theorem assembly (W:West q c r s a) (E:East q c r s b):
    ∃f:Node q c r s→Point,Represents (2*q) (2^(a+width q)*q^(b+1+1)) f:=by
  have C:Nat.Coprime 2 q:=(Nat.coprime_primes Nat.prime_two Fact.out).mpr C₀.odd.ne
  have H:(2*2^(a+width q)).Coprime (q*q^(b+1+1)):=
    (C.mul_left (C.pow_left _)).mul_right ((C.mul_left (C.pow_left _)).pow_right _)
  have lift (i:Node q c r s):=glue H (W.point i) (E.point i)
  refine ⟨fun i=>Classical.choose (lift i),?_⟩
  intro i j k L ij ik jk
  obtain ⟨ia,ib,ic,id⟩:=Classical.choose_spec (lift i)
  obtain ⟨ja,jb,jc,jd⟩:=Classical.choose_spec (lift j)
  obtain ⟨ka,kb,kc,kd⟩:=Classical.choose_spec (lift k)
  obtain ⟨X,Y⟩:=(split H _ _ _).mp L
  have A:=flat (line_congr ia ib ja jb ka kb X)
  have B:=flat (line_congr ic id jc jd kc kd Y)
  exact (game_of W E ij ik jk A B).safe

theorem allocate (H:r+2*s+q*(2*c)≤q^(b+1)) (I:q*r+s+cost q*c≤2^(a+width q))
    (J:4*(q*(2*c))≤2^a):Labels (2*q) (2^(a+width q)*q^(b+1+1)) (r+s+(q+1)*c):=by
  obtain ⟨W⟩:=west_room I J
  obtain ⟨E⟩:=east_room H
  exact (label_iff (tags (q:=q) (c:=c) (r:=r) (s:=s))
    (by simp [ZMod.card,B]:Fintype.card (B×ZMod q)=2*q)).mpr (assembly W E)

theorem weight (V:2^(width q)≤C₀.hot.card+1):cost q+2*(C₀.hot.card+1-2^(width q))+1=3*q:=by
  have U:C₀.hot.card≤q:=by simpa only [ZMod.card] using card_le_univ C₀.hot
  have :=C₀.odd
  unfold cost
  omega

theorem invoice {g:ℕ} (V:2^(width q)≤C₀.hot.card+1) (H:g=s+(q-1)*c) (E:t=r+s+(q+1)*c):
    q*r+s+cost q*c+((q-1)*g+2*(C₀.hot.card+1-2^(width q))*c)=q*t:=by
  rw [E,H]
  have C:=weight (q:=q) V
  have U:q-1+1=q:=by have :=C₀.odd;omega
  generalize cost q=z at C ⊢
  generalize q-1=f at U ⊢
  generalize C₀.hot.card+1-2^(width q)=k at C ⊢
  rw [←U] at C
  have T:=congrArg (fun w:ℕ=>w*c) C
  rw [←U]
  nlinarith only [T]

theorem volume {g:ℕ} (V:2^(width q)≤C₀.hot.card+1) (H:t+g≤q^(b+1))
    (E:(q-1)*c≤g) (F:g+2*c≤t)
    (I:q*t≤2^(a+width q)+((q-1)*g+2*(C₀.hot.card+1-2^(width q))*c))
    (J:4*(q*(2*c))≤2^a):Labels (2*q) (2^(a+width q)*q^(b+1+1)) t:=by
  let r:=t-(g+2*c)
  let s:=g-(q-1)*c
  have S:g=s+(q-1)*c:=by unfold s;omega
  have Y:(q+1)*c=(q-1)*c+2*c:=by rw [←add_mul];congr 1;have :=C₀.odd;omega
  have Z:t=r+s+(q+1)*c:=by unfold r;omega
  have L:=invoice V S Z
  rw [Z]
  apply allocate _ _ J
  · have R:q*(2*c)=2*((q-1)*c)+2*c:=by
      rw [mul_left_comm,Nat.sub_mul,one_mul]
      have :=Nat.le_mul_of_pos_left c (Fact.out:q.Prime).pos
      omega
    omega
  omega

end Torus.Duplex.Pack

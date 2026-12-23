import TorusFiveArborDenseRead
namespace Torus.Interleave.Denser
open Digits
variable {a p k t j x y z r s n e g v w d h b l : ℕ}
variable {i m o:Group a p}

theorem close (ha:0<a) (big:p≤2^t) (im:i≠m) (io:i≠o) (mo:m≠o)
    (B:OnGrid t i m o) (E:i.1=m.1) (F:i.1=o.1)
    (D:Agree h (Cell a t i) (Cell a t m) (Cell a t o)) (K:2*t≤h+1):False:=by
  have one {m:Group a p} (e:i.1=m.1)
      (d:(2:ℤ)^h∣Cell a t m-Cell a t i):
      (2:ℤ)^(2*t)∣vertical t m-vertical t i:=by
    apply (pow_dvd_pow _ K).trans
    change (2:ℤ)^(h+1)∣(m.1.val+2*Cell a t m)-(i.1.val+2*Cell a t i)
    rw [e,add_sub_add_left_eq_sub,←mul_sub,pow_succ']
    exact mul_dvd_mul_left _ d
  have q:Agree (2*t) (vertical t i) (vertical t m) (vertical t o):=⟨one E D.1,one F D.2⟩
  rcases q.pair with d|d|d
  · exact quad_clash ha big im io mo B d
  · exact quad_clash ha big mo im.symm io.symm B.rotate d
  exact quad_clash ha big io.symm mo.symm im B.rotate.rotate d

theorem packed_end (odd:Nat.Coprime 2 p) (ha:0<a) (big:p≤2^t) (size:2*t≤extent 0 n+1)
    (im:i≠m) (io:i≠o) (mo:m≠o) (B:OnGrid t i m o)
    (L:Flat (↑p) ((p:ℤ)^(n+1)) (packed t n i) (packed t n m) (packed t n o)) : False := by
  have one := agree_start ha big im io mo B L
  have two := agree_start (n:=n) ha big mo im.symm io.symm B.rotate L.rotate
  have three := agree_start (n:=n) ha big io.symm mo.symm im B.rotate.rotate L.rotate.rotate
  have e : i.1=m.1 := by
    by_cases v:i.1=m.1
    · exact v
    by_cases u:m.1=o.1
    · exact (two u).symm
    have d : o.1≠i.1 := fun g => u (three g).symm
    exact (by omega)
  have f := one e
  have hp : 0<p := (Nat.zero_le _).trans_lt i.2.2.isLt
  have L' := strip_digit hp L (by rw [e]) (by rw [f])
  exact close ha big im io mo B e f
    (read_stream (n:=n) odd big im io mo e f B (by simp [Agree]:Agree 0 _ _ _) L') size

theorem combine (C:Nat.Coprime 2 p) (G:Group a p→Point)
    (E:∀{i m o:Group a p},i≠m → i≠o → m≠o → OnGrid t i m o →
      Flat (↑p) ((p:ℤ)^n) (G i) (G m) (G o) → False):
    tau (2^a*p) (2^(2*a-1)*p^n)=2*(2^a*p):=by
  have base := C.mul_right (C.pow_right n)
  have co : Nat.Coprime (2^a*2^(2*a-1)) (p*p^n) := (base.pow_left _).mul_left (base.pow_left _)
  let e := (Fintype.equivFinOfCardEq (α:=Group a p) (n:=2*(2^a*p)) (by simp [Group])).symm
  have take (i:Fin (2*(2^a*p))) := glue co (binary t (e i)) (G (e i))
  choose f H using take
  apply (tau_bound _ _).antisymm
  have P:0<p:=Nat.pos_of_ne_zero (fun L=>by rw [L] at C;norm_num at C)
  apply le_tau (by positivity)
  refine ⟨f,?_⟩
  intro i j k ij ik jk L
  obtain ⟨a₁,a₂,a₃,a₄⟩ := H i
  obtain ⟨b₁,b₂,b₃,b₄⟩ := H j
  obtain ⟨c₁,c₂,c₃,c₄⟩ := H k
  obtain ⟨A,B⟩ := (split co _ _ _).mp L
  apply E (e.injective.ne ij) (e.injective.ne ik) (e.injective.ne jk)
  · obtain ⟨d,l,q,y,U,V,X,Y⟩:=line_congr a₁ a₂ b₁ b₂ c₁ c₂ A
    simp only [Int.natCast_pow,Nat.cast_ofNat] at U V X Y
    exact ⟨d*q,d*y,l*q,l*y,U.symm,V.symm,X.symm,Y.symm,by ring⟩
  obtain ⟨d,l,q,y,U,V,X,Y⟩:=line_congr a₃ a₄ b₃ b₄ c₃ c₄ B
  rw [Int.natCast_pow] at V Y
  exact ⟨d*q,d*y,l*q,l*y,U.symm,V.symm,X.symm,Y.symm,by ring⟩

theorem odd_full (C:Nat.Coprime 2 p) (ha:0<a) (big:p≤2^t) (size:2*t≤extent 0 n+1):
    tau (2^a*p) (2^(2*a-1)*p^(n+1))=2*(2^a*p):=by
  apply combine (t:=t) C (packed t n)
  exact fun im io mo=>packed_end C ha big size im io mo

end Torus.Interleave.Denser

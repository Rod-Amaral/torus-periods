import TorusFiveQuadStream
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n e g v w d h b l : ℕ}
variable {i m o:Group a p}

theorem hybrid_end (cop:Nat.Coprime 6 p) (ha:0<a) (big:p≤2^t)
    (pos:0<n) (size:2*t≤extent (2*n-1) l+1)
    (im:i≠m) (io:i≠o) (mo:m≠o) (B:OnGrid t i m o)
    (L:Flat (↑p) ((p:ℤ)^(l+n)) (before4 t 0 n l i) (before4 t 0 n l m)
      (before4 t 0 n l o)) : False := by
  obtain ⟨g,L'⟩:=prefixed cop big im io mo B (by simp [Agree]) L
  simp only [zero_add] at g L'
  rw [show 2*n=2*n-1+1 by omega] at g
  obtain ⟨e,im'⟩:=even_y g.1
  obtain ⟨f,io'⟩:=even_y g.2
  have cop2:Nat.Coprime 2 p:=Nat.Coprime.of_dvd_left (by decide:2∣6) cop
  have all:=read_stream cop2 big im io mo e f B ⟨im',io'⟩ L'
  have one {m:Group a p} (e:i.1=m.1)
      (d:(2:ℤ)^(extent (2*n-1) l)∣Cell a t m-Cell a t i):
      (2:ℤ)^(2*t)∣vertical t m-vertical t i:=by
    apply (pow_dvd_pow _ size).trans
    change (2:ℤ)^(extent (2*n-1) l+1)∣(m.1.val+2*Cell a t m)-(i.1.val+2*Cell a t i)
    rw [e,add_sub_add_left_eq_sub,←mul_sub,pow_succ']
    exact mul_dvd_mul_left _ d
  have q:Agree (2*t) (vertical t i) (vertical t m) (vertical t o):=⟨one e all.1,one f all.2⟩
  rcases q.pair with d|d|d
  · exact quad_clash ha big im io mo B d
  · exact quad_clash ha big mo im.symm io.symm B.rotate d
  exact quad_clash ha big io.symm mo.symm im B.rotate.rotate d

theorem hybrid_clear (odd:Nat.Coprime 6 p) (ha:0<a) (big:p≤2^t)
    (pos:0<n) (size:2*t≤extent (2*n-1) l+1)
    (im:i≠m) (io:i≠o) (mo:m≠o)
    (B:Line (2^a) (2^(2*a-1)) (binary t i) (binary t m) (binary t o))
    (L:Line p (p^(l+n)) (before4 t 0 n l i) (before4 t 0 n l m) (before4 t 0 n l o)) : False := by
  apply hybrid_end odd ha big pos size im io mo
  · obtain ⟨d,e,l,q,x,y,z,w⟩ := B
    simp only [Int.natCast_pow,Nat.cast_ofNat] at x y z w
    exact ⟨d*l,d*q,e*l,e*q,x.symm,y.symm,z.symm,w.symm,by ring⟩
  obtain ⟨d,e,l,q,x,y,z,w⟩ := L
  rw [Int.natCast_pow] at y w
  exact ⟨d*l,d*q,e*l,e*q,x.symm,y.symm,z.symm,w.symm,by ring⟩

theorem hybrid_cap (cop:Nat.Coprime 6 p) (ha:0<a) (large:p≤2^t)
    (pos:0<n) (size:2*t≤extent (2*n-1) l+1) :
    HasCap (2^a*p) (2^(2*a-1)*p^(l+n)) (2*(2^a*p)) := by
  have odd:Nat.Coprime 2 p:=Nat.Coprime.of_dvd_left (by decide:2∣6) cop
  have base := odd.mul_right (odd.pow_right (l+n))
  have co : Nat.Coprime (2^a*2^(2*a-1)) (p*p^(l+n)) := (base.pow_left _).mul_left (base.pow_left _)
  let e := (Fintype.equivFinOfCardEq (α:=Group a p) (n:=2*(2^a*p)) (by simp [Group])).symm
  have take (i:Fin (2*(2^a*p))) := glue co (binary t (e i)) (before4 t 0 n l (e i))
  choose f H using take
  refine ⟨f,?_⟩
  intro i j k ij ik jk L
  obtain ⟨a₁,a₂,a₃,a₄⟩ := H i
  obtain ⟨b₁,b₂,b₃,b₄⟩ := H j
  obtain ⟨c₁,c₂,c₃,c₄⟩ := H k
  obtain ⟨A,B⟩ := (split co _ _ _).mp L
  exact hybrid_clear cop ha large pos size (e.injective.ne ij) (e.injective.ne ik) (e.injective.ne jk)
    (line_congr a₁ a₂ b₁ b₂ c₁ c₂ A) (line_congr a₃ a₄ b₃ b₄ c₃ c₄ B)

#print axioms hybrid_cap


end Torus.Interleave

import TorusFivePackRun
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n e g v w d h b l : ℕ}

variable {i m o:Group a p}

theorem packed_end (odd:Nat.Coprime 2 p) (ha:0<a) (big:p≤2^t) (size:2*t≤extent 0 n)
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
  have all := read_stream (n:=n) odd big im io mo e f B (by simp [Agree]:Agree 0 _ _ _) L'
  have first := (pow_dvd_pow _ (show 2*t≤extent 0 n from size)).trans all.1
  obtain ⟨x,y⟩ := unpack_bits i.2.1.isLt m.2.1.isLt (i.2.2.isLt.trans_le big)
    (m.2.2.isLt.trans_le big) first
  rw [show (2*t+1)/2=t by omega] at x
  rw [show 2*t/2=t by omega] at y
  have same := (mod_nat.mp y).eq_of_lt_of_lt (i.2.2.isLt.trans_le big) (m.2.2.isLt.trans_le big)
  have lock := guard ha big im io mo B same (t+1) le_rfl (by
    rw [letter,letter,←e,pack_diff]
    exact x)
  exact (Nat.lt_irrefl _) lock.1

theorem packed_clear (odd:Nat.Coprime 2 p) (ha:0<a) (big:p≤2^t) (size:2*t≤extent 0 n)
    (im:i≠m) (io:i≠o) (mo:m≠o)
    (B:Line (2^a) (2^(2*a-1)) (binary t i) (binary t m) (binary t o))
    (L:Line p (p^(n+1)) (packed t n i) (packed t n m) (packed t n o)) : False := by
  apply packed_end odd ha big size im io mo
  · obtain ⟨d,e,l,q,x,y,z,w⟩ := B
    simp only [Int.natCast_pow,Nat.cast_ofNat] at x y z w
    exact ⟨d*l,d*q,e*l,e*q,x.symm,y.symm,z.symm,w.symm,by ring⟩
  obtain ⟨d,e,l,q,x,y,z,w⟩ := L
  rw [Int.natCast_pow] at y w
  exact ⟨d*l,d*q,e*l,e*q,x.symm,y.symm,z.symm,w.symm,by ring⟩

theorem compressed (cop:Nat.Coprime 2 p) (ha:0<a) (large:p≤2^t) (size:2*t≤extent 0 n) :
    HasCap (2^a*p) (2^(2*a-1)*p^(n+1)) (2*(2^a*p)) := by
  have base := cop.mul_right (cop.pow_right (n+1))
  have co : Nat.Coprime (2^a*2^(2*a-1)) (p*p^(n+1)) := (base.pow_left _).mul_left (base.pow_left _)
  let e := (Fintype.equivFinOfCardEq (α:=Group a p) (n:=2*(2^a*p)) (by simp [Group])).symm
  have take (i:Fin (2*(2^a*p))) := glue co (binary t (e i)) (packed t n (e i))
  choose f H using take
  refine ⟨f,?_⟩
  intro i j k ij ik jk L
  obtain ⟨a₁,a₂,a₃,a₄⟩ := H i
  obtain ⟨b₁,b₂,b₃,b₄⟩ := H j
  obtain ⟨c₁,c₂,c₃,c₄⟩ := H k
  obtain ⟨A,B⟩ := (split co _ _ _).mp L
  exact packed_clear cop ha large size (e.injective.ne ij) (e.injective.ne ik) (e.injective.ne jk)
    (line_congr a₁ a₂ b₁ b₂ c₁ c₂ A) (line_congr a₃ a₄ b₃ b₄ c₃ c₄ B)

#print axioms compressed
end Torus.Interleave

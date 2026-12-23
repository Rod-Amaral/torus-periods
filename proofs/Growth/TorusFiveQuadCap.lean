import TorusFiveQuadGain
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n e g v w d h b l : ℕ}
variable {i m o:Group a p}

theorem quad_clash (ha:0<a) (big:p≤2^t) (im:i≠m) (io:i≠o) (mo:m≠o)
    (B:OnGrid t i m o) (dy:(2:ℤ)^(2*t+1)∣vertical t m-vertical t i):False:=by
  obtain ⟨e,first⟩:=even_y dy
  obtain ⟨x,y⟩ := unpack_bits i.2.1.isLt m.2.1.isLt (i.2.2.isLt.trans_le big)
    (m.2.2.isLt.trans_le big) first
  rw [show (2*t+1)/2=t by omega] at x
  rw [show 2*t/2=t by omega] at y
  have same := (mod_nat.mp y).eq_of_lt_of_lt (i.2.2.isLt.trans_le big) (m.2.2.isLt.trans_le big)
  have lock := guard ha big im io mo B same (t+1) le_rfl (by
    rw [letter,letter,←e,pack_diff]
    exact x)
  exact (Nat.lt_irrefl _) lock.1


theorem quad_end (cop:Nat.Coprime 6 p) (ha:0<a) (big:p≤2^t)
    (im:i≠m) (io:i≠o) (mo:m≠o) (B:OnGrid t i m o)
    (L:Flat (↑p) ((p:ℤ)^t) (coded4 t 0 t i) (coded4 t 0 t m) (coded4 t 0 t o)) : False := by
  have g:=gain_all cop big im io mo B (by simp [Agree]) L
  rw [zero_add] at g
  rcases g.pair with d|d|d
  · exact quad_clash ha big im io mo B d
  · exact quad_clash ha big mo im.symm io.symm B.rotate d
  exact quad_clash ha big io.symm mo.symm im B.rotate.rotate d

theorem quad_clear (odd:Nat.Coprime 6 p) (ha:0<a) (big:p≤2^t)
    (im:i≠m) (io:i≠o) (mo:m≠o)
    (B:Line (2^a) (2^(2*a-1)) (binary t i) (binary t m) (binary t o))
    (L:Line p (p^t) (coded4 t 0 t i) (coded4 t 0 t m) (coded4 t 0 t o)) : False := by
  apply quad_end odd ha big im io mo
  · obtain ⟨d,e,l,q,x,y,z,w⟩ := B
    simp only [Int.natCast_pow,Nat.cast_ofNat] at x y z w
    exact ⟨d*l,d*q,e*l,e*q,x.symm,y.symm,z.symm,w.symm,by ring⟩
  obtain ⟨d,e,l,q,x,y,z,w⟩ := L
  rw [Int.natCast_pow] at y w
  exact ⟨d*l,d*q,e*l,e*q,x.symm,y.symm,z.symm,w.symm,by ring⟩

theorem quad_cap (cop:Nat.Coprime 6 p) (ha:0<a) (large:p≤2^t) :
    HasCap (2^a*p) (2^(2*a-1)*p^t) (2*(2^a*p)) := by
  have odd:Nat.Coprime 2 p:=Nat.Coprime.of_dvd_left (by decide:2∣6) cop
  have base := odd.mul_right (odd.pow_right t)
  have co : Nat.Coprime (2^a*2^(2*a-1)) (p*p^t) := (base.pow_left _).mul_left (base.pow_left _)
  let e := (Fintype.equivFinOfCardEq (α:=Group a p) (n:=2*(2^a*p)) (by simp [Group])).symm
  have take (i:Fin (2*(2^a*p))) := glue co (binary t (e i)) (coded4 t 0 t (e i))
  choose f H using take
  refine ⟨f,?_⟩
  intro i j k ij ik jk L
  obtain ⟨a₁,a₂,a₃,a₄⟩ := H i
  obtain ⟨b₁,b₂,b₃,b₄⟩ := H j
  obtain ⟨c₁,c₂,c₃,c₄⟩ := H k
  obtain ⟨A,B⟩ := (split co _ _ _).mp L
  exact quad_clear cop ha large (e.injective.ne ij) (e.injective.ne ik) (e.injective.ne jk)
    (line_congr a₁ a₂ b₁ b₂ c₁ c₂ A) (line_congr a₃ a₄ b₃ b₄ c₃ c₄ B)

#print axioms quad_cap

end Torus.Interleave

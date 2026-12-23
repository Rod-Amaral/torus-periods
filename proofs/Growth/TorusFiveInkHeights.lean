import TorusFiveInkSeparate
namespace Torus.Duplex.Gem
open Digits Mix Ovals Finset
variable {a b d n t u v:ℕ}

open Ridge Extension
variable {p q j k:ℕ}

def Criterion (q p b k:ℕ) : Prop :=
  ∀ a:ℕ,tau (2*q*p) (2^a*q^(b+1)*p)=2*q*(p+1) ↔ k≤2^a

theorem on_powers (hp:p.Prime) (hq:q.Prime) (odd:2<q) (large:12*q+4≤p)
    (level:Nat.clog q (p+1)=b) (test:Criterion q p b k) :
    tau (2*q*p) (2^a*q^j*p)=2*q*(p+1) ↔
      (Nat.clog 2 k≤a ∧ b+1≤j) ∨ (Nat.clog 2 (p+1)≤a ∧ b+2≤j) := by
  have upper:p+1≤q^b:=by rw [←level];exact Nat.le_pow_clog hq.one_lt _
  have g : 2*(p+1)≤q^(b+1):=by
    rw [pow_succ']
    exact Nat.mul_le_mul odd.le upper
  constructor
  · intro h
    obtain ⟨X,Y⟩:=necessary hp hq odd large h
    rw [level] at Y
    rcases Y.eq_or_lt with rfl|e
    · exact Or.inl ⟨(Nat.clog_le_iff_le_pow Nat.prime_two.one_lt).mpr ((test a).mp h),le_rfl⟩
    exact Or.inr ⟨X,e⟩
  · rintro (⟨X,Y⟩|⟨X,Y⟩)
    · rcases Y.eq_or_lt with rfl|e
      · exact (test a).mpr ((Nat.clog_le_iff_le_pow Nat.prime_two.one_lt).mp X)
      have V:= (test a).mpr ((Nat.clog_le_iff_le_pow Nat.prime_two.one_lt).mp X)
      have l:=(necessary hp hq odd large V).1
      obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le' (show 1≤j by omega)
      exact high_q hp hq odd large ((Nat.clog_le_iff_le_pow Nat.prime_two.one_lt).mp l)
        (g.trans (Nat.pow_le_pow_right hq.pos (by omega)))
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le' (show 1≤j by omega)
    exact high_q hp hq odd large ((Nat.clog_le_iff_le_pow Nat.prime_two.one_lt).mp X)
      (g.trans (Nat.pow_le_pow_right hq.pos (by omega)))

theorem heights (hp:p.Prime) (hq:q.Prime) (odd:2<q) (large:12*q+4≤p)
    (level:Nat.clog q (p+1)=b) (test:Criterion q p b k) (hn:0<n) (cn:p.Coprime n) :
    tau (2*q*p) (n*p)=2*q*(p+1) ↔
    2^Nat.clog 2 k*q^(b+1)∣n ∨ 2^Nat.clog 2 (p+1)*q^(b+2)∣n := by
  rw [separate hq odd hp hn cn,divides hq odd hn,divides hq odd hn]
  exact on_powers hp hq odd large level test

def cost (p b:ℕ) := p+1+4*(2*(p+1)-13^b)

theorem at13 (hp:p.Prime) (big:160≤p) (hv:p+1≤13^b) (tight:13^b<p+7) :
    Criterion 13 p b (cost p b) :=
  fun _=>near hp big hv tight

theorem all13 (hp:p.Prime) (big:160≤p) (level:Nat.clog 13 (p+1)=b) (tight:13^b<p+7)
    (hn:0<n) (cn:p.Coprime n) :
    tau (26*p) (n*p)=26*(p+1) ↔
    2^Nat.clog 2 (cost p b)*13^(b+1)∣n ∨ 2^Nat.clog 2 (p+1)*13^(b+2)∣n :=
  heights hp (q:=13) (by decide) (by decide) big level
    (at13 hp big (by rw [←level];exact Nat.le_pow_clog (by decide) _) tight) hn cn

#print axioms heights
#print axioms all13

end Torus.Duplex.Gem

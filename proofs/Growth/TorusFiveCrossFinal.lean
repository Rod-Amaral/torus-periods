import TorusFiveSpinChoice
import TorusFiveCrossCube
namespace Torus.Transversal
open Distribution Finset Strips Stack Chord Mirror.Spin
open scoped Classical
noncomputable section
variable {a b c d k r n p q:ℕ} [Fact p.Prime] [Fact q.Prime] {I:Type} [Fintype I] {f:I→Point} {i j u:I}

local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "C" => ZMod c

local notation "T" => ZMod 3
local notation "Short" => p+2*(3^(k+2)/p)<4*q
variable {F G H:ZMod p→I} {t:ZMod q}

theorem candidate (big:43≤q) (b:q<p) (size:Mirror.Spin.threshold 6≤q)
    (low:3^(k+1)<3*q) (near:p≤3*q) (high:7*3^(k+1)<9*p)
    (cap:tau (3*q*p) (3^(k+2)*(q*p)^2)=2*(3*q*p)) :
    48*q≤16*p+(p-2*q)^3 := by
  have sm:=Nat.prime_three
  have hq:=Tree.prime q
  have hp:=Tree.prime p
  have co:=(Nat.coprime_primes hq sm).mpr (show q≠3 by omega)
  have cp:=(Nat.coprime_primes sm hp).mpr (show 3≠p by omega)
  have qp:=(Nat.coprime_primes hq hp).mpr b.ne
  rw [mul_comm 3 q,show 3^(k+2)*(q*p)^2=q^2*3^(k+2)*p^2 by ring] at cap
  have t:=tau_spec (Nat.mul_pos (Nat.mul_pos hq.pos sm.pos) hp.pos)
    (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hq.pos (n:=2))
      (Nat.pow_pos sm.pos (n:=k+2))) (Nat.pow_pos hp.pos (n:=2)))
  rw [cap] at t
  obtain ⟨f,g⟩:=t
  have d:=(qp.mul_left cp).mul_left ((qp.pow_left 2).mul_left (cp.pow_left (k+2)))
  have H:Stage 3 (k+2) q p f:=⟨sm,big,b,size,
    (co.mul_left (co.pow_left 2)).mul_right ((co.mul_left (co.pow_left 2)).pow_right _),
    d.mul_right (d.pow_right _),⟨Fintype.card_fin _,g⟩⟩
  have s:3^(k+2)<3^2*q:=by rw [pow_succ];omega
  rw [pow_succ] at high
  exact H.triangle (H.short (by omega) near s) near (by omega) (by omega)

theorem triangle_first (b:q<p) (big:43≤q) (sz:Mirror.Spin.threshold 6≤q)
    (high:7*3^Nat.clog 3 p<9*p) (gap:16*p+(p-2*q)^3<48*q) :
    firstFull (3*q*p)=q*(3*q*p)^2 := by
  have hq:=Tree.prime q
  have hp:=Tree.prime p
  have near:p<3*q:=by omega
  have l:1<3*q*p:=Nat.prime_three.one_lt.trans_le
    ((Nat.le_mul_of_pos_right _ hq.pos).trans (Nat.le_mul_of_pos_right _ hp.pos))
  rcases odd_choice Nat.prime_three (by decide) hq b big (by omega) (sz.trans b.le) (by omega)
    with t|⟨_,le,t⟩
  · rw [t];ring
  have x:=full_first l
  obtain ⟨k,E⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.clog_pos Nat.prime_three.one_lt hp.one_lt).ne'
  rw [t,E] at x
  rw [E] at le high
  exact (gap.not_ge (candidate big b sz le near.le high x)).elim

#print axioms triangle_first

end
end Torus.Transversal

import TorusFiveSpinReverse
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}
open Torus.Chord Torus.Stack Torus.Strips Torus.Distribution
variable {c d q j n:ℕ}

theorem enough (hc:1<c) (hq:q.Prime) (big:43≤q) (a:4*c^2≤q) (b:q<p) (low:p<2*(c*q)) :
    firstFull (c*q*p)≤firstFull c*q*(q*p)^2 := by
  have hp:=Tree.prime p
  have g:=reverse hc hq big (by nlinarith:2*c≤q) b
    (by nlinarith [Nat.mul_le_mul_right q a])
  have pos:=Nat.mul_pos (Nat.mul_pos (first_pos c) hq.pos)
    (Nat.pow_pos (Nat.mul_pos hq.pos hp.pos) (n:=2))
  have w:=hc.trans_le ((Nat.le_mul_of_pos_right _ hq.pos).trans
    (Nat.le_mul_of_pos_right _ hp.pos))
  exact (first_least w).2 ⟨pos,g ▸ (tau_isGreatest w pos).1⟩

theorem two : firstFull 2=2 := by
  simpa [Stack.width,Stack.level] using
    (Stack.minimum (a:=1) (l:=[]) (by simp [Ordered]) (by decide)).mpr (by simp [Spaced])

theorem double_low (hq:q.Prime) (b:q<p) (big:43≤q) (sz:threshold 4≤p)
    (low:p<4*q) (hn:0<n) (h:tau (2*q*p) n=2*(2*q*p)) :
    2*q*(q*p)^2 ≤ n := by
  obtain ⟨d,pos,rfl,c⟩:=cost_at Nat.prime_two hq b big hn h
  have t:2∣d:=(mul_dvd_mul_iff_left (by decide:2≠(0:ℕ))).mp c
  apply Nat.mul_le_mul_right
  rcases must_raise Nat.prime_two hq (by omega) b big pos h sz (by omega) with u|u|⟨sm,l⟩
  · have co:=(Nat.coprime_primes Nat.prime_two hq).mpr (show 2<q by omega).ne
    exact Nat.le_of_dvd pos (co.mul_dvd_of_dvd_of_dvd t u)
  · have co:=(Nat.coprime_primes Nat.prime_two (Tree.prime p)).mpr (show 2<p by omega).ne
    exact (Nat.mul_le_mul_left 2 b.le).trans (Nat.le_of_dvd pos (co.mul_dvd_of_dvd_of_dvd t u))
  exact sm.trans (l.trans (Nat.le_of_dvd pos (Nat.ordProj_dvd d 2)))

theorem twice_primes (hq:q.Prime) (b:q<p) (big:43≤q) (sz:threshold 4≤p) :
    firstFull (2*q*p) = if p<4*q then 2*q*(q*p)^2 else 2*(q*p)^2 := by
  have hp:=Tree.prime p
  split
  next low=>
    have e:=enough (by decide:1<2) hq big (by omega) b (by omega)
    rw [two] at e
    have large:1<2*q*p:=(by decide:1<2).trans_le ((Nat.le_mul_of_pos_right _ hq.pos).trans
      (Nat.le_mul_of_pos_right _ hp.pos))
    exact e.antisymm (double_low hq b big sz low (first_pos _) (full_first large))
  next high=>
    have e:=early_pair (by decide:1<2) hq hp big (by omega) (by omega)
    rwa [two] at e

#print axioms double_low
#print axioms twice_primes
end
end Torus.Mirror.Spin

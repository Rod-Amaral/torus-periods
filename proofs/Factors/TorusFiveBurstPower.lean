import TorusFiveBurstLoss
namespace Torus.Distribution
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a b x y : ℕ} {S T:Finset ℕ}




theorem power_bracket (pk:0<k) (low:t^k≤N) :
    ∃ D:ℕ,t≤D ∧ D^k≤N ∧ N<(D+1)^k := by
  let f (z:ℕ):=z^k ≤ N
  let D:=Nat.findGreatest f N
  have sm:t≤N:=(Nat.le_pow pk).trans low
  have g:t≤D:=Nat.le_findGreatest (P:=f) sm low
  refine ⟨D,g,Nat.findGreatest_spec (P:=f) sm low,?_⟩
  by_contra! h
  have e:D+1≤N:=(Nat.le_pow pk).trans h
  exact Nat.findGreatest_is_greatest (P:=f) (show D<D+1 by omega) e h

theorem near_cost (pd:64≤D) (h:N<(D+1)^k) (le:m≤N)
    (u:(firstFull m)^(2*k)≤m^(2*(2*k)+1)) (pk:0<k) :
    2*firstFull m ≤ m^2*D := by
  apply (Nat.pow_le_pow_iff_left (by omega:2*k≠0)).mp
  have b:2^(2*k)*m ≤ D^(2*k) := by
    calc
      _ ≤ 2^(2*k)*(D+1)^k := Nat.mul_le_mul_left _ (le.trans h.le)
      _ = (2^2*(D+1))^k := by rw [pow_mul,mul_pow]
      _ ≤ (D^2)^k := Nat.pow_le_pow_left (by nlinarith) _
      _ = _ := by rw [pow_mul]
  rw [mul_pow,mul_pow,←pow_mul]
  rw [pow_succ] at u
  exact (Nat.mul_le_mul_left _ u).trans (by
    rw [mul_left_comm];exact Nat.mul_le_mul_left _ b)

theorem power_exception (pt:0<t) (pd:64≤D) (dt:t≤D)
    (big:D^(32^t*8)≤N) : t*(nearSquare D N).card≤fee*N := by
  obtain ⟨G,sz,bandsG⟩:=bands pd t
  have hi:D≤D^(32^t):=Nat.le_pow (by positivity)
  have room:G.card*(D^(32^t))^7≤N := by
    rw [pow_mul,pow_succ' _ 7] at big
    rw [sz]
    exact (Nat.mul_le_mul_right _ (dt.trans hi)).trans big
  have pos:0<D:=by omega
  rw [←sz] at pt ⊢
  exact bandsG.loss pd room (lt_of_lt_of_le (by positivity) big) pt

noncomputable def smallFirst (k N:ℕ) :=
  (upto N).filter (fun m=> 1<m ∧ (firstFull m)^k≤m^(2*k+1))

theorem above_square (d:ℕ) :
    ∃ K:ℕ,0<K ∧ ∃ M:ℕ,∀ N:ℕ,M≤N → d*(smallFirst K N).card≤N := by
  have pf:0<fee:=by unfold fee allowance toll;positivity
  let t:=fee*(d+1)
  have pt:0<t:=Nat.mul_pos pf (Nat.succ_pos d)
  let k:=32^t*8
  have pk:0<k:=by unfold k;positivity
  refine ⟨2*k,by omega,(64+t)^k,?_⟩
  intro N h
  obtain ⟨D,pd,g,z⟩:=power_bracket pk h
  have large:64≤D:=by omega
  have v:=power_exception pt large (by omega) g
  have sub:smallFirst (2*k) N⊆nearSquare D N:=by
    intro m hm
    obtain ⟨j,f,u⟩:=mem_filter.mp hm
    exact mem_filter.mpr ⟨j,f,near_cost large z (mem_upto.mp j).2 u pk⟩
  apply Nat.le_of_mul_le_mul_left _ pf
  rw [←mul_assoc]
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ d)) (card_le_card sub)).trans v

#print axioms above_square
end Torus.Distribution

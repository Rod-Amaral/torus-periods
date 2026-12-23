import TorusFiveSurgeSeed
namespace Torus.Distribution.Surge
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z:ℕ} {S T:Finset ℕ}

theorem multiplicity (sy:∀q∈S,q.Prime ∧ q≤Y) (yp:Y≤P) (X k:ℕ) :
    (∑ q∈S,(tray Y P k (S.erase q) (X/q)).card) ≤
      (k+1)*(tray Y P (k+1) S X).card:=by
  let R:=tray Y P (k+1) S X
  have step (q:ℕ) (hq:q∈S):
      (tray Y P k (S.erase q) (X/q)).card≤(R.filter (fun m=>q∣m)).card:=by
    obtain ⟨pq,l⟩:=sy q hq
    rw [←card_image_of_injective _ (fun i j (e:i*q=j*q)=>Nat.eq_of_mul_eq_mul_right pq.pos e)]
    apply card_le_card
    intro x h
    obtain ⟨n,w,rfl⟩:=mem_image.mp h
    exact mem_filter.mpr ⟨extend pq hq l w,dvd_mul_left q n⟩
  apply (sum_le_sum step).trans
  simp_rw [card_filter]
  rw [sum_comm]
  change _ ≤ (k+1)*R.card
  rw [mul_comm (k+1),←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro n hn
  have e:=weight sy yp hn
  rw [score,card_filter] at e
  exact e.le

theorem leaf (threshold:32≤P) (size:4*P^2≤X) (le:X≤scaleTop (t+1)) (Y:ℕ) (S:Finset ℕ) :
    X ≤ 32^(t+2)*(tray Y P 0 S X).card:=by
  let a:=Nat.log 4 X
  have start:4^6≤X:=(Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left threshold 2)).trans size
  have ha:6≤a:=Nat.le_log_of_pow_le (by decide) start
  have base:4^a≤X:=Nat.pow_log_le_self _ (by omega)
  have hi:a≤32^(t+1):=(Nat.pow_le_pow_iff_right (by decide:1<2)).mp
    ((Nat.pow_le_pow_left (by decide:2≤4) a).trans (base.trans le))
  have gap:X<4^a*4:=by simpa only [a,pow_succ] using Nat.lt_pow_succ_log_self (by decide:1<4) X
  have good:P≤2^a:=by
    apply (Nat.pow_le_pow_iff_left (by decide:2≠0)).mp
    rw [←pow_mul,mul_comm a,pow_mul,show 2^2=4 by decide]
    omega
  obtain ⟨U,pr,count⟩:=enough_primes ha
  have inc:U⊆tray Y P 0 S X:=by
    intro p hp
    obtain ⟨prime,lt,l⟩:=pr _ hp
    exact mem_filter.mpr ⟨mem_upto.mpr ⟨prime.pos,l.trans base⟩,1,p,one_mul p |>.symm,prime,
      good.trans_lt lt,by decide,by simp,by simp,by simp⟩
  have w:=count.le.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) (card_le_card inc))
  rw [pow_succ' 32 (t+1),mul_assoc]
  rw [mul_assoc (8:ℕ)] at w
  omega

end Torus.Distribution.Surge

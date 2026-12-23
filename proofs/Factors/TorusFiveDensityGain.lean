import TorusFiveDensitySquare
import Mathlib.Data.Nat.GCD.BigOperators
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}

theorem prime_one (hm:0<m) (hq:q.Prime) (hp:p.Prime) (odd:2<q) (far:12*q+4≤p)
    (dq:q∣m) (dp:p∣m) (sq:¬q^2∣m) (sp:¬p^2∣m) :
    q^Nat.clog q (p+1) ∣ exactFormula m := by
  have co := (Nat.coprime_primes hq hp).mpr (show q≠p by omega)
  obtain ⟨k,eq⟩ := co.mul_dvd_of_dvd_of_dvd dq dp
  have clean : (q*p).Coprime k := by
    rw [Nat.coprime_mul_iff_left,hq.coprime_iff_not_dvd,hp.coprime_iff_not_dvd]
    constructor
    · rintro ⟨l,rfl⟩
      exact sq ⟨p*l,by rw [eq];ring⟩
    rintro ⟨l,rfl⟩
    exact sp ⟨q*l,by rw [eq];ring⟩
  have more := hp.one_lt.trans_le (Nat.le_mul_of_pos_left p hq.pos)
  have g := coprime_period_dvd more (Nat.pos_of_ne_zero (show k≠0 by intro z;rw [eq,z,mul_zero] at hm;omega)) clean
  rw [←eq] at g
  apply dvd_trans _ g
  have v := Linear.formula hq (a:=1) Nat.one_pos hp (Or.inr far)
    (by rw [pow_one];omega)
  rw [pow_one,formula_odd_prime q hq odd,←pow_add] at v
  rw [v]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

theorem independent (T:Finset ℕ) (pr:∀ q∈T,q.Prime) (e:ℕ→ℕ)
    (pay:∀ q∈T,q^(e q)∣m) : (∏ q∈T,q^(e q))∣m := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T h ih =>
    rw [prod_insert h]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (pay _ (mem_insert_self _ _))
        (ih (fun _ v => pr _ (mem_insert_of_mem v)) (fun _ v => pay _ (mem_insert_of_mem v)))
    apply Nat.Coprime.prod_right
    intro w hw
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (pr _ (mem_insert_self _ _))
      (pr _ (mem_insert_of_mem hw))).mpr (by rintro rfl;exact h hw))

theorem prime_gain (pd:1<D) (good:∀ q∈S,q.Prime ∧ D<q)
    (hm:0<m) (clean:NoSquare D m) (hp:p.Prime) (dp:p∣m)
    (high:12*(D+S.sup id)+4≤p) :
    p^(score S m)≤exactFormula m := by
  let T := S.filter (fun q => q∣m)
  have pr : ∀ q∈T,q.Prime := fun _ h => (good _ (mem_filter.mp h).1).1
  have pay : ∀ q∈T,q^Nat.clog q (p+1)∣exactFormula m := by
    intro q h
    obtain ⟨mem,dq⟩ := mem_filter.mp h
    obtain ⟨hq,large⟩ := good _ mem
    have e : q≤S.sup id := le_sup (f:=id) mem
    exact prime_one hm hq hp (by omega) (by omega) dq dp (clean q large) (clean p (by omega))
  have pos := (formula_period m (hp.one_lt.trans_le (Nat.le_of_dvd hm dp))).1.1.1
  apply le_trans _ (Nat.le_of_dvd pos (independent T pr (fun q => Nat.clog q (p+1)) pay))
  change p^T.card≤_
  rw [←prod_const]
  exact prod_le_prod fun q h => (Nat.le_succ p).trans (Nat.le_pow_clog (pr _ h).one_lt (p+1))

#print axioms prime_one
#print axioms prime_gain
end Torus.Distribution

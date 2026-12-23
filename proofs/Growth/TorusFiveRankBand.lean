import TorusFiveRankPowers
namespace Torus.Distribution.Rank
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z U V E L B A R W G:ℕ} {S T:Finset ℕ}

theorem one_span (pd:1<D) (good:∀ p∈S,p.Prime ∧ D<p ∧ p≤D^B) (N:ℕ) :
    mass S N≤(2*B)*N := by
  let L := D^B
  have pl : 0<L := Nat.pow_pos (by omega)
  have pay : (∏ p∈S,p^(L/p)) ∣ L.factorial := by
    apply independent S (fun p h => (good p h).1)
    intro p h
    obtain ⟨hp,_,_⟩ := good p h
    have d := Nat.factorial_dvd_factorial (Nat.mul_div_le L p)
    have g := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr d p
    rw [Nat.factorization_factorial_mul hp] at g
    apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) (Nat.factorial_ne_zero _)).mp
    intro q
    rw [Nat.factorization_pow,smul_apply,smul_eq_mul]
    by_cases eq:p=q
    · subst q;rw [hp.factorization_self,mul_one];omega
    rw [hp.factorization, Finsupp.single_eq_of_ne (Ne.symm eq), mul_zero]
    exact Nat.zero_le _
  have g : mass S L ≤ B*L := by
    apply (Nat.pow_le_pow_iff_right pd).mp
    calc
      _ = ∏ p∈S,D^(L/p) := by rw [mass,Finset.prod_pow_eq_pow_sum]
      _ ≤ ∏ p∈S,p^(L/p) := prod_le_prod fun p h => Nat.pow_le_pow_left (good p h).2.1.le _
      _ ≤ L.factorial := Nat.le_of_dvd (Nat.factorial_pos L) pay
      _ ≤ L^L := Nat.factorial_le_pow L
      _ = _ := by rw [pow_mul]
  have sub : S⊆upto L := fun p h => mem_upto.mpr ⟨(good p h).1.pos,(good p h).2.2⟩
  apply Nat.le_of_mul_le_mul_left _ pl
  apply (scale sub N).trans
  exact (Nat.mul_le_mul_left _ g).trans_eq (by ring)

def band (Y N:ℕ) := (primesUp N).filter (Y<·)
def near (s N:ℕ) := across (primesUp N) (fun q=>band q (q^s))

theorem band_cost (hy:1<Y) (h:N≤Y^B) : Cost (band Y N) (2*B):=by
  intro X
  apply one_span hy
  intro p hp
  obtain ⟨prime,le⟩:=up_iff.mp (mem_filter.mp hp).1
  exact ⟨prime,(mem_filter.mp hp).2,le.trans h⟩

theorem near_cost (le:N≤scaleTop t) (s:ℕ) : Cost (near s N) (2*s*rate t):=by
  have g : Cost (primesUp N) (rate t):=fun X=>upper_mass t X
    (fun _ h=>⟨(up_iff.mp h).1,(up_iff.mp h).2.trans le⟩)
  exact g.across_bound (fun q h=>band_cost (up_iff.mp h).1.one_lt le_rfl)

def fault (s Y N:ℕ) := repeated N ∪ upto (43+s) ∪ band Y N

theorem fault_cost (hy:1<Y) (h:N≤Y^B) : Cost (fault s Y N) ((2+(43+s))+2*B):=by
  have g:Cost (upto (43+s)) (43+s):=by
    intro X
    have e:=sum_le_card_nsmul (upto (43+s)) (fun p=>X/p) X (fun p _=>Nat.div_le_self _ _)
    rwa [size_upto,smul_eq_mul] at e
  exact ((repeated_cost N).add g).add (band_cost hy h)

#print axioms near_cost

end Torus.Distribution.Rank

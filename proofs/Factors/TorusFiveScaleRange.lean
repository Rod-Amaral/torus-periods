import TorusFiveScaleBlocks
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}

theorem one_range (pd:1<D) (good:∀ p∈S,p.Prime ∧ D<p ∧ p≤D^32) (N:ℕ) :
    mass S N≤64*N := by
  let L := D^32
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
  have g : mass S L ≤ 32*L := by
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

def scaleTop (t:ℕ) := 2^(32^t)
def rate (t:ℕ) := 64*t+2

theorem upper_mass (t N:ℕ) (pr:∀ p∈S,p.Prime ∧ p≤scaleTop t) :
    mass S N≤rate t*N := by
  induction t generalizing S with
  | zero =>
    have sub : S⊆upto 2 := fun _ h => mem_upto.mpr ⟨(pr _ h).1.pos,by simpa [scaleTop] using (pr _ h).2⟩
    have c := card_le_card sub
    rw [size_upto] at c
    have w := sum_le_card_nsmul S (fun p => N/p) N (fun p _ => Nat.div_le_self _ _)
    rw [smul_eq_mul] at w
    exact w.trans (Nat.mul_le_mul_right _ c)
  | succ t ih =>
    let P (p:ℕ) := p≤scaleTop t
    have left := ih (S:=S.filter P) (fun _ h => ⟨(pr _ (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
    have big : 1<scaleTop t := Nat.one_lt_pow (by positivity) (by decide)
    have right := one_range (S:=S.filter (fun p => ¬P p)) big (by
      intro p h
      obtain ⟨hp,gt⟩ := mem_filter.mp h
      obtain ⟨prime,le⟩ := pr p hp
      refine ⟨prime,lt_of_not_ge gt,?_⟩
      simpa only [scaleTop,pow_succ 32,pow_mul] using le) N
    unfold mass at left right ⊢
    rw [←sum_filter_add_sum_filter_not S P]
    exact (Nat.add_le_add left right).trans_eq (by unfold rate;ring)

#print axioms upper_mass
end Torus.Distribution

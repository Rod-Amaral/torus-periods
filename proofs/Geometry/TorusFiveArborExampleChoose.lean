import TorusFiveArborExampleValid
namespace Torus
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Chain
open Torus.Pencil Torus.Digits Torus.Tree
variable [Fact p.Prime] {x y l i j:ℕ} {z w:ℕ→ℤ} {s:ZMod p}

namespace Divide
open Torus.Pencil.Arbor.Depth
variable {U V R T X Y:ℤ} {D h c t:ℕ}

namespace Examples
variable {δ:ℤ}

theorem choices (p:ℕ) [Fact p.Prime] (δ:ℤ):Choices p 1 2 3 (graph p δ):=by
  intro x hx
  rw [pow_one] at hx
  have B:x%p=(x+p)%p:=by simp
  have L:x+p<p^2:=by
    rw [pow_two]
    have:=Nat.mul_le_mul_left p (prime p).two_le
    omega
  refine ⟨x+p,L,by rw [pow_one];exact B,?_⟩
  intro y hy xy R
  rw [pow_one] at hy
  have N:(x+p)%p≠y%p:=by rwa [←B,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
  have C:=pos_cases p y
  refine ⟨pos p y-1,by omega,level hy,?_⟩
  intro j J _
  have K:j=0:=by omega
  subst j
  rw [zero_add]
  by_cases T:sq p (x+p)=sq p y
  · rcases flip N T with ⟨X,Y⟩|⟨X,Y⟩
    · simp only [graph,X,Y,ite_true,show ¬4=2 by decide,ite_false,T,sub_zero,
        add_sub_add_left_eq_sub]
      have P:sq p ((x+p)/p)=1:=by
        have G:(1:ℤ)<p:=by exact_mod_cast (prime p).one_lt
        simp [Nat.add_div_right _ (prime p).pos,Nat.div_eq_of_lt hx,sq,
          Int.emod_eq_of_lt (by decide:0≤(1:ℤ)) G]
      rw [P,mul_one]
      intro Q
      have A:(p:ℤ)^3∣(p:ℤ)^2:=by
        simpa only [sub_sub_cancel] using dvd_sub
          (dvd_mul_of_dvd_left (pow_dvd_pow (p:ℤ) (by decide:3≤4)) (sq p (y/p)-δ)) Q
      rw [show (p:ℤ)^3=(p:ℤ)^2*p by ring] at A
      exact (Nat.prime_iff_prime_int.mp (prime p)).not_dvd_one
        (Int.dvd_of_mul_dvd_mul_left (pow_ne_zero 2 (Int.natCast_ne_zero.mpr (prime p).ne_zero))
          (by rwa [mul_one]))
    have P:pos p x=4:=by rw [pos,B];exact X
    exact False.elim (varied hy ((R _ (level (δ:=δ) hx)).lower (by omega)))
  have F:=(different (δ:=δ) T).2
  exact fun Q=>F ((pow_dvd_pow _ (by omega:0+1≤pos p y-1)).trans Q)

#print axioms choices

end Examples

end Divide

end Chain

end Torus

import TorusFiveArborDivideProject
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

open Peaks
theorem Deep.silent (E:Deep p a (a+(b+1)) D z)
    (I:Within p b 0 a z w x):Silent p b D w:=by
  intro i hi d hd s N
  apply sum_eq_zero
  intro l hl
  have K:=mem_range.mp hl
  apply sum_eq_zero
  intro j _
  apply ite_eq_right
  rintro ⟨O,M⟩
  have R:=E _ (I.lt hi) _ (I.lt K) (a+j) (by omega) (by
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,add_sub_add_left_eq_sub,←mul_sub,pow_add]
    exact mul_dvd_mul_left _ O.1)
  rw [I.2 i hi l K,zero_add,add_assoc,pow_add,
    Int.mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero))] at R
  unfold matchAt at M
  have T:=M.dvd_iff.mp
    ((pow_dvd_pow _ (show j+1+d≤j+D by omega)).trans R)
  have V:(p:ℤ)^(j+1)∣s.val*((l:ℤ)-i):=by
    rw [add_comm _ d,pow_add _ d,mul_assoc] at T
    exact Int.dvd_of_mul_dvd_mul_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero)) T
  have A:¬(p:ℤ)∣s.val:=by
    intro W
    apply N
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr W
  exact O.2 ((Nat.prime_iff_prime_int.mp (prime p)).pow_dvd_of_dvd_mul_left _ A V)

theorem tail (H:Feasible p (a+(b+1)) (a+D+h) z)
    (E:Deep p a (a+(b+1)) D z) (X:x<p^a):
    ∃v,Feasible p (b+1) h v ∧ Within p b D a z v x:=by
  rw [show a+D+h=h+D+a by omega] at H
  obtain ⟨w,W,I⟩:=Orders.sectionGraph H X
  obtain ⟨m,v,R⟩:=mute (.inr (by omega)) W (E.silent I)
  have N:m=h:=by have:=R.cost;omega
  subst m
  obtain ⟨u,hu,G⟩:=R.data
  have Z:u=0:=by simpa using hu
  subst u
  simp only [Nat.sub_zero,pow_zero,one_mul,zero_add,add_zero] at G
  refine ⟨v,R.graph,X,?_⟩
  intro i hi j hj
  rw [I.2 i hi j hj,G _ hi _ hj,zero_add,add_comm D a,pow_add,mul_assoc]

#print axioms tail

end Divide

end Chain

end Torus

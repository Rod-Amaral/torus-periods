import TorusFiveArborChainCost
namespace Torus
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Chain
open Torus.Pencil Torus.Digits Torus.Tree
variable [Fact p.Prime] {x y l i j:ℕ} {z w:ℕ→ℤ} {s:ZMod p}

theorem Short.joined (A:Short p a d z) (B:Short p k b w):
    Short p (a+k) (d+b) (join p a d z w):=by
  intro x hx y hy i hi E V
  by_cases eq:x%p^a=y%p^a
  · have ai:a≤ i:=by
      by_contra! h
      exact E.2 ((pow_dvd_pow _ h).trans (mod_nat.mpr eq))
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le ai
    have mul (t:ℕ) (X:ℤ): (p:ℤ)^(a+t) ∣ (p:ℤ)^a*X ↔ (p:ℤ)^t∣X:=by
      rw [pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero))]
    rw [suffix eq] at E
    have lt (u:ℕ) (h:u<p^(a+k)):u/p^a<p^k:=
      (Nat.div_lt_iff_lt_mul (Nat.pow_pos (prime p).pos)).mpr (by rwa [mul_comm,←pow_add])
    apply B _ (lt _ hx) _ (lt _ hy) i (by omega)
      ⟨(mul _ _).mp E.1,mt (mul _ _).mpr E.2⟩
    rw [strip eq,show a+i+(d+b)=a+d+(i+b) by omega,pow_add _ (a+d)] at V
    exact Int.dvd_of_mul_dvd_mul_left (pow_ne_zero _
      (Int.natCast_ne_zero.mpr (prime p).ne_zero)) V
  obtain ⟨j,_,J,U⟩:=far A eq w
  have ji:j≤ i:=by
    by_contra! h
    exact E.2 ((pow_dvd_pow _ h).trans J)
  exact U ((pow_dvd_pow _ (by omega:j+d≤ i+(d+b))).trans V)

def Block (p a n:ℕ):Prop:=
  ∃d,n=a+d+1 ∧ ∃z,Feasible p a n z ∧ Short p a (d+1) z

theorem Block.add (A:Block p a n) (B:Block p k m):Block p (a+k) (n+m):=by
  obtain ⟨d,rfl,z,H,S⟩:=A
  obtain ⟨b,rfl,w,T,U⟩:=B
  refine ⟨d+1+b,by omega,join p a (d+1) z w,?_,?_⟩
  · rw [show a+d+1+(k+b+1)=a+d+1+(k+b)+1 by omega]
    exact prepend H S T (by omega)
  rw [Nat.add_assoc (d+1)]
  exact S.joined U

theorem block_iff : Block p a (a+d+1) ↔
    ∃z, Feasible p a (a+d+1) z ∧ ∃s:ZMod p, ∀x<p^a,load a d s z x=0:=by
  constructor
  · rintro ⟨e,Q,z,H,S⟩
    obtain rfl:d=e:=by omega
    exact ⟨z,H,0,(short_iff _).mp S⟩
  rintro ⟨z,H,r,L⟩
  exact ⟨d,rfl,_,shear H r,(short_iff _).mpr (fun x hx=>by rw [shear_load,L x hx])⟩

#print axioms Block.add
#print axioms block_iff

end Chain

end Torus

import TorusFiveArborExampleSquare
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

def pos (p x:ℕ):ℕ:=if 2*(x%p)≤p then 2 else 4

def graph (p:ℕ) (δ:ℤ) (x:ℕ):ℤ:=
  sq p x+(p:ℤ)^(pos p x)*(sq p (x/p)-(if pos p x=2 then 0 else δ))

omit [Fact p.Prime] in
theorem pos_cases (p x:ℕ):pos p x=2 ∨ pos p x=4:=by
  unfold pos
  split <;>simp

theorem flip (Q:x%p≠y%p) (B:sq p x=sq p y):
    (pos p x=2 ∧ pos p y=4) ∨ (pos p x=4 ∧ pos p y=2):=by
  have:=twins Q B
  unfold pos
  split <;>split <;>omega

omit [Fact p.Prime] in
theorem inside (B:x%p=y%p):
    graph p δ y-graph p δ x=(p:ℤ)^(pos p x)*(sq p (y/p)-sq p (x/p)):=by
  have P:pos p x=pos p y:=by simp [pos,B]
  unfold graph
  rw [P,sq_congr B]
  ring

omit [Fact p.Prime] in
theorem graph_base (p x:ℕ) (δ:ℤ):graph p δ x≡sq p x [ZMOD p]:=by
  unfold graph
  exact low_dvd (dvd_pow_self _ (by have:=pos_cases p x;omega))

theorem graph_lip (p:ℕ) [Fact p.Prime] (δ:ℤ):Lip p (graph p δ):=by
  intro j u v A
  by_cases J:j=0
  · simp [J]
  have B:u%p=v%p:=by
    have Q:=mod_nat.mp ((pow_dvd_pow _ (show 1≤j by omega)).trans A)
    rwa [pow_one] at Q
  rw [inside B]
  by_cases K:j≤2
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by have:=pos_cases p u;omega)) _
  have M:(p:ℤ)^2 ∣ (v:ℤ)-u:=(pow_dvd_pow _ (by omega:2≤j)).trans A
  rw [diff_digit B.symm,pow_two,Int.mul_dvd_mul_iff_left
    (Int.natCast_ne_zero.mpr (prime p).ne_zero),←Int.modEq_iff_dvd,Int.natCast_modEq_iff] at M
  rw [sq_congr M,sub_self,mul_zero]
  exact dvd_zero _

omit [Fact p.Prime] in
theorem level (X:x<p) : DeepAt p 1 2 (pos p x-1) (graph p δ) x:=by
  rw [←lastClass (by simpa using X: x<p^1)]
  intro i _ Q
  rw [pow_one] at Q
  have:=pos_cases p x
  rw [inside Q,show 1+(pos p x-1)=pos p x by omega]
  exact dvd_mul_right _ _

theorem varied (X:x<p) : ¬DeepAt p 1 2 (pos p x) (graph p δ) x:=by
  rw [←lastClass (by simpa using X: x<p^1)]
  intro T
  have B:x%p=(x+p)%p:=by simp
  have L:x+p<p^(1+1):=by
    rw [pow_two]
    have:=Nat.mul_le_mul_left p (prime p).two_le
    omega
  have Q:=T _ L (by rw [pow_one];exact B)
  rw [inside B,add_comm 1,pow_succ,Int.mul_dvd_mul_iff_left
    (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero)),
    Nat.add_div_right _ (prime p).pos,Nat.div_eq_of_lt X] at Q
  have U:¬(p:ℤ)∣1:=(Nat.prime_iff_prime_int.mp (prime p)).not_dvd_one
  have G:(1:ℤ)<p:=by exact_mod_cast (prime p).one_lt
  simp [sq,Int.emod_eq_of_lt (by decide:0≤(1:ℤ)) G,U] at Q

#print axioms graph_lip
#print axioms level
#print axioms varied

end Examples

end Divide

end Chain

end Torus

import TorusFiveArborZipJoint
import TorusFiveFirstLeast
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

namespace Interleave
open Torus.Digits Torus.Compression.Pivot
variable {X Y Z U V:ℤ} {c h r u v w:ℕ} {P Q R:Point}

variable {s f g:ℕ}

abbrev Cell (a p:ℕ):=Fin (2^(a+1))×Fin p

def firstMap (a p h:ℕ) (i:Cell a p):Point:=blue a h i.1.val i.2.val
def secondMap (a p h:ℕ) (i:Cell a p):Point:=red p h i.1.val i.2.val

theorem points (a:ℕ) (O:2<p) (P:p≤2^h):
    ∃f:Cell a p→Point,Cap (2^a*p) (2^(2*a-1)*p^(2*h+2)) f:=by
  have E:=(Nat.coprime_primes Nat.prime_two (prime p)).mpr (show 2≠p by omega)
  have D:=(E.pow_left a).mul_left (E.pow_left (2*a-1))
  have C:=D.mul_right (D.pow_right (2*h+2))
  choose f A B X Y using fun i:Cell a p=>glue C (firstMap a p h i) (secondMap a p h i)
  refine ⟨f,?_⟩
  intro i j k I J K L
  obtain ⟨U,V⟩:=(Torus.split C _ _ _).mp L
  have T:Joint a p h i.1.val j.1.val k.1.val i.2.val j.2.val k.2.val:=
    ⟨i.1.isLt,j.1.isLt,k.1.isLt,i.2.isLt,j.2.isLt,k.2.isLt,
      fun R S=>I (Prod.ext (Fin.ext S) (Fin.ext R)),fun R S=>K (Prod.ext (Fin.ext S) (Fin.ext R)),
      fun R S=>J (Prod.ext (Fin.ext S.symm) (Fin.ext R.symm)),
      line_congr (A i) (B i) (A j) (B j) (A k) (B k) U,
      line_congr (X i) (Y i) (X j) (Y j) (X k) (Y k) V⟩
  exact T.no_line P

theorem full (a:ℕ) (O:2<p) (P:p≤2^h):
    tau (2^a*p) (2^(2*a-1)*p^(2*h+2))=2*(2^a*p):=by
  obtain ⟨f,G⟩:=points a O P
  let e:Fin (2*(2^a*p)) ≃ Cell a p:=
    (Fintype.equivFinOfCardEq (α:=Cell a p) (by simp [pow_succ',mul_assoc])).symm
  apply (tau_bound _ _).antisymm
  exact le_tau (Nat.mul_pos (by positivity) (prime p).pos) ⟨f ∘ e,
    fun i j k A B C=>G _ _ _ (e.injective.ne A) (e.injective.ne B) (e.injective.ne C)⟩

theorem full_set (a:ℕ) (O:2<p) (P:p≤2^h):
    HasSet (2^a*p) (2^(2*a-1)*p^(2*h+2)) (2*(2^a*p)):=by
  have G:1<2^a*p:=lt_of_lt_of_le (by omega:1<p) (Nat.le_mul_of_pos_left _ (by positivity))
  have Z:0<p:=(prime p).pos
  rw [←full a O P]
  exact (tau_isGreatest G (by positivity)).1

theorem first_full (a:ℕ) (O:2<p) (P:p≤2^h):
    Distribution.firstFull (2^a*p)≤2^(2*a-1)*p^(2*h+2):=by
  have G:1<2^a*p:=lt_of_lt_of_le (by omega:1<p) (Nat.le_mul_of_pos_left _ (by positivity))
  have Z:0<p:=(prime p).pos
  exact (Distribution.first_least G).2 ⟨by positivity,full_set a O P⟩

end Interleave

end Torus.Chain.Canopy

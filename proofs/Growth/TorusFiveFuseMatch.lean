import TorusFiveFuseClash
namespace Torus.Pencil.Fuse
open Finset

open Torus.Tree
variable {z:ℕ→ℤ} {p q:ℤ} {a b i j k l u v w r:K} {x y d h:ℕ}

def bucket (z:ℕ→ℤ) (a:K) (p:ℤ) (i j u:K) :=
  univ.filter (fun k:K=>z (addr a i j k) ≡ p+27*u.val [ZMOD 81])
def countAt (z:ℕ→ℤ) (a:K) (p:ℤ) (u:K) := ∑i:K,∑j:K,#(bucket z a p i j u)

structure Double (z:ℕ→ℤ) (a:K) (p:ℤ) (u:K) : Prop where
  ne:u≠0
  many:∀i j,#(bucket z a p i j 0)=2
  one:∀i j,#(bucket z a p i j u)=1

theorem Double.two (D:Double z a p u) : countAt z a p 0=18:=by
  simp only [countAt,D.many,sum_const,tri];rfl
theorem Double.singles (D:Double z a p u) : countAt z a p u=9:=by
  simp only [countAt,D.one,sum_const,tri];rfl

theorem inputs (f:ℕ→ℕ) :
    ∑x∈range 81,f x=∑a:K,∑i:K,∑j:K,∑k:K,f (addr a i j k):=by
  refine (sum_digits 3 3 f).trans ?_
  apply sum_congr rfl
  intro a _
  refine (sum_digits 3 2 (fun y=>f (put a y))).trans ?_
  apply sum_congr rfl
  intro i _
  refine (sum_digits 3 1 (fun y=>f (put a (put i y)))).trans ?_
  apply sum_congr rfl
  intro j _
  refine (sum_digits 3 0 (fun y=>f (put a (put i (put j y))))).trans ?_
  simp [addr,put_zero]

theorem test (a b i j k r:K) (p:ℤ) (z:ℕ→ℤ):
    z (addr b i j k) ≡ p+27*r.val*((addr b i j k:ℤ)-a.val) [ZMOD 81] ↔
    z (addr b i j k) ≡ p+27*(r*(b-a)).val [ZMOD 81]:=by
  have E:(r.val:ℤ)*((addr b i j k:ℤ)-a.val) ≡ (r*(b-a)).val [ZMOD 3]:=by
    rw [show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff]
    simp [low]
  have F:p+27*r.val*((addr b i j k:ℤ)-a.val) ≡ p+27*(r*(b-a)).val [ZMOD 81]:=by
    rw [mul_assoc]
    exact (Int.ModEq.refl p).add (show _ ≡ _ [ZMOD (27:ℤ)*3] from E.mul_left')
  exact ⟨fun h=>h.trans F,fun h=>h.trans F.symm⟩

theorem bill_by (a r:K) (p:ℤ) (z:ℕ→ℤ) :
    bill z a p r=∑b:K,if b=a then 0 else countAt z b p (r*(b-a)):=by
  rw [bill,arrivals,card_filter,inputs]
  apply sum_congr rfl
  intro b _
  by_cases e:b=a
  · subst b;simp [low]
  simp only [low,e,ne_eq,not_false_eq_true,true_and,ite_false,countAt,bucket,card_filter,test]

theorem breakdown {c:K} (ab:a≠b) (ac:a≠c) (bc:b≠c) (z:ℕ→ℤ) (p:ℤ) (r:K):
    bill z a p r=countAt z b p (r*(b-a))+countAt z c p (r*(c-a)):=by
  have H:∀a b c:K,a≠b→a≠c→b≠c→(univ:Finset K)={a,b,c}:=by decide +kernel
  rw [bill_by,H a b c ab ac bc,sum_insert (by simp [ab,ac]), sum_pair bc]
  simp [ab.symm,ac.symm]

#print axioms breakdown

end Torus.Pencil.Fuse

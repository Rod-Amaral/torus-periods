import TorusFiveArborPackAll
import TorusFiveArborPackOverlap
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Packing
open Torus.Branch
variable {F:ι→ℕ} {cols heights:ι→ℤ} {S:Finset ι} {t:ℕ}

def Test (p a b D:ℕ) [Fact p.Prime] (S:Finset ι) (cols heights:ι→ℤ):Prop:=
  if b≤D then Budget p a b (D-b) S cols heights
  else Aligned p D (b-D) (a-(b-D)) S cols heights ∧
       Remaining p D (b-D) (a-(b-D)) S cols heights

theorem test_iff (ha:0<a) (H:b≤a+D):
    Test p a b D S cols heights ↔ ∃W,Same p b S heights W ∧ Labels p a D S cols W:=by
  unfold Test
  split
  · next L=>rw [budget_iff ha,Nat.add_sub_of_le L]
  next L=>rw [overlap_iff,Nat.add_sub_of_le (by omega:D≤b),
    Nat.add_sub_of_le (by omega:b-D≤a)]

theorem recode_iff [Fintype ι] (ha:0<a) (H:b≤a+D) (co:(r*s).Coprime p)
    (G:Cap (r*p^a) (s*p^b) g):
    Recode r s p a b D g ↔ Test p a b D univ (fun i=>(g i).1) (fun i=>(g i).2):=
  ((test_iff ha H).trans (realizeLift H co G)).symm

theorem test_growth (hr:0<r) (co:r.Coprime p) (ha:0<a)
    (K:∀s∈(period r).divisors,∃b,b≤a+D ∧ ∃g:Fin (p^a*tau r s)→Point,
      Cap (r*p^a) (s*p^b) g ∧ Test p a b D univ (fun i=>(g i).1) (fun i=>(g i).2)):
    (exactFormula (r*p^a)).factorization p≤a+D ∧
    ∀k,0<k → (exactFormula (r*p^(a+k))).factorization p≤a+D+heightIndex p k:=by
  apply Bases.period hr co ha
  intro s S
  obtain ⟨b,B,g,G,T⟩:=K s S
  obtain ⟨_,_,C,L⟩:=(recode_iff ha B (divisor_coprime (prime p) co S) G).mpr T
  exact ⟨_,C,L⟩

#print axioms recode_iff
#print axioms test_growth

end Packing

end Torus.Compression

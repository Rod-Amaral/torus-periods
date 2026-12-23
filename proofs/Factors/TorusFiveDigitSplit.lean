import TorusFiveDigitFork
namespace Torus.TwoRows
open Finset
open scoped Classical
variable {p b d h : ℕ} [Fact p.Prime] {I : Type} {f : I → Point} {A B C : Point}
local notation "F" => ZMod p
variable {i j k:I} {u v:ZMod p}

omit [Fact p.Prime] in
theorem pair_diff (g:forked p d f u v) (ij:i≠j) (same:digit p d (f i)=digit p d (f j)) :
    col p (f i)≠col p (f j) := fun h => ij (g.2.2 i j same h)

theorem through_rows (lt:d<b) (pre:common (p^d) f) (g:forked p (p^d) f u v)
    (ij:i≠j) (ik:i≠k) (jk:j≠k) (L:Line p (p^b) (f i) (f j) (f k)) :
    digit p (p^d) (f i)=digit p (p^d) (f j) ∧ digit p (p^d) (f i)=digit p (p^d) (f k) := by
  let y (a:I) := digit p (p^d) (f a)
  let x (a:I) := col p (f a)
  have e : (x j-x i)*(y k-y i)-(y j-y i)*(x k-x i)=0 := by
    by_contra no
    exact (line_test.mpr ⟨d,lt,pre j i,pre k i,no⟩) L
  by_cases a:y i=y j
  · have ne := sub_ne_zero.mpr (pair_diff g ij a).symm
    rw [←a,sub_self,zero_mul,sub_zero] at e
    exact ⟨a,(sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left ne)).symm⟩
  have two : y j=y k := by
    by_contra b
    have c:y i=y k := by
      have hi := g.2.1 i
      have hj := g.2.1 j
      have hk := g.2.1 k
      unfold y at a b ⊢
      grind
    have d1 : x k≠x i := (pair_diff g ik c).symm
    rw [←c,sub_self,mul_zero,zero_sub,neg_eq_zero] at e
    exact (mul_ne_zero (sub_ne_zero.mpr (Ne.symm a)) (sub_ne_zero.mpr d1)) e
  have ne : x j≠x k := pair_diff g jk two
  exfalso
  apply mul_ne_zero (sub_ne_zero.mpr (Ne.symm a)) (sub_ne_zero.mpr ne)
  rw [←two] at e
  linear_combination e

def partCap (p b d:ℕ) (f:I→Point) (u:ZMod p) :=
  Cap p (p^(b-(d+1))) (fun i:{j // digit p (p^d) (f j)=u} => cut (p^(d+1)) (f i))

theorem also_common (base:common (p^d) f) (i j:{k // digit p (p^d) (f k)=u}) :
    (f i).2≡(f j).2 [ZMOD (p^(d+1):ℕ)] := by
  rw [pow_succ,←cast_y (Nat.pow_pos (Tree.prime p).pos) (base i j)]
  exact i.property.trans j.property.symm

theorem restrict_cap (lt:d+1<b) (base:common (p^d) f) (h:Cap p (p^b) f) (w:ZMod p) :
    partCap p b d f w := by
  let G (i:{k // digit p (p^d) (f k)=w}) := f i
  apply (cut_cap (f:=G) lt (also_common base)).mp
  intro i j k ij ik jk L
  exact h i j k (fun e => ij (Subtype.ext e)) (fun e => ik (Subtype.ext e))
    (fun e => jk (Subtype.ext e)) L

#print axioms through_rows
#print axioms restrict_cap
end Torus.TwoRows

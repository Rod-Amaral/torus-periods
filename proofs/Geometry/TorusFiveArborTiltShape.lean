import TorusFiveArborTiltProject
import TorusFiveArborTiltSplitOne
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Energy
variable [Fact p.Prime]
local notation "F" => ZMod p

def Shape (p m k:ℕ) [Fact p.Prime] (f:ι→Point) (V:Finset ι):Prop:=
  ∃v:ZMod p→ℕ,(∑y,v y)=k ∧ ∀y,Bound m (v y) f (row f V y)

theorem Shape.range (hm:0<m) (A:Abundant m k d f V) (J:Shape p m k f V):
    ∃v:F→ℕ,(∑y,v y)=k ∧ ∀y,Bound m (v y) f (row f V y) ∧
      (row f V y).card≤m*v y ∧ m*v y≤(row f V y).card+d:=by
  obtain ⟨v,E,W⟩:=J
  have K:(∑y,m*v y)≤(∑y:F,(row f V y).card)+d:=by
    rw [←mul_sum,E,rows_sum]
    exact A.2
  exact ⟨v,E,fun y=>⟨W y,bound_sum hm (W y),
    deficit _ _ (fun u=>bound_sum hm (W u)) K y⟩⟩

theorem Shape.lift (t c:ℤ) (hm:0<m) (A:Abundant (p*m) k d f V)
    (J:Shape p m k (project p f (fun y=>t*y+c)) (pick p (fun y=>t*y+c) f V)):
    ∃v:F→ℕ,(∑y,v y)=k ∧ ∀y,
      (pick (p*m) (fun u=>t*u+c) f (row f V y)).card≤v y ∧
      (pick p (fun u=>t*u+c) f (row f V y)).card≤m*v y ∧
      m*v y≤(pick p (fun u=>t*u+c) f (row f V y)).card+d:=by
  obtain ⟨v,E,W⟩:=J.range hm (project_abundant hm A t c)
  refine ⟨v,E,fun y=>?_⟩
  have R:row (project p f (fun u=>t*u+c)) (pick p (fun u=>t*u+c) f V) y=
      pick p (fun u=>t*u+c) f (row f V y):=row_pick _ y
  have K:=W y
  rw [R] at K
  have L:=K.1 0 0
  rw [project_pick] at L
  simp only [zero_mul,add_zero,mul_zero] at L
  exact ⟨L,K.2⟩

theorem Shape.block (A:Abundant (p*m) k d f V) (S:Shape p p (m*k) f V)
    (small:d<p):
    ∃w:F→ℕ,(∑y,w y)=m*k ∧ (∀y,Bound p (w y) f (row f V y)) ∧
      ∃c:ℤ,∀y,(pick p (fun u=>0*u+c) f (row f V y)).card=w y:=by
  obtain ⟨w,E,B⟩:=S
  have C (c:F):(pick p (fun u=>0*u+c.val) f V).card≤m*k:=by
    rw [←rows_sum (p:=p) f,←E]
    exact sum_le_sum fun y _=>by rw [row_pick];exact B y 0 c.val
  have U:(∑_c:F,m*k)≤(∑c:F,(pick p (fun u=>0*u+c.val) f V).card)+d:=by
    rw [sum_const,card_univ,ZMod.card,smul_eq_mul,←mul_assoc,lock]
    exact A.2
  obtain ⟨c,K⟩:=full_cell _ _ C U (by rwa [ZMod.card])
  rw [←rows_sum (p:=p) f,←E] at K
  simp only [row_pick] at K
  exact ⟨w,E,B,c.val,fun y=>(sum_eq_sum_iff_of_le (fun z _=>B z 0 c.val)).mp K _ (mem_univ y)⟩

#print axioms Shape.block

end Energy

end Torus.Projection

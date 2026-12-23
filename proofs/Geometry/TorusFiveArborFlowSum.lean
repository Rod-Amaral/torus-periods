import TorusFiveArborFlowOne
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

namespace Flow
variable {x y v₀:ι→ZMod p} {t₀ u₀:ZMod p} {S:Event ι p} {F G:Finset (Event ι p)}

variable [Fintype ι]

theorem total (M:Finset ι) (x:ι→ZMod p):
    ∑v:ι→ZMod p,term M x v =
      if ∀i∈M,x i≠0 then (p:ℤ)^Fintype.card ι * (p-1) else 0:=by
  induction M using Finset.induction_on with
  | empty =>
    simp [term,psi,ZMod.card]
    ring
  | @insert i M I ih =>
    apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr (prime p).ne_zero)
    rw [←average (term (insert i M) x) (axis p i)]
    by_cases U:x i=0
    · simp [one x _ I,U]
    simp only [one x _ I,ite_eq_right U,←mul_sum,ih]
    simp [U]

theorem full (x:ι→ZMod p):
    ∑v:ι→ZMod p, (∏j,psi (v j))*psi (∑j,v j*x j)=
      if ∀i,x i≠0 then (p:ℤ)^Fintype.card ι*(p-1) else 0:=by
  simpa only [term,mem_univ,forall_const] using total univ x

/-- Linear combinations of equations are orthogonal to the constant
function unless the combination itself is constant. -/
def Form (L:(ι→ZMod p)→ZMod p):Prop:=
  ∀x y t,L (move x y t)=L x+t*(L y-L 0)

noncomputable def constant (L:(ι→ZMod p)→ZMod p):Prop:=∀x,L x=L 0

theorem dual {L:(ι→ZMod p)→ZMod p} (H:Form L):
    ∑x,psi (L x)=if constant L then (p:ℤ)^Fintype.card ι*psi (L 0) else 0:=by
  split
  next Q =>
    simp only [Q _]
    simp [ZMod.card]
  next N =>
    unfold constant at N
    push Not at N
    obtain ⟨y,Y⟩:=N
    apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr (prime p).ne_zero)
    rw [←average (fun x=>psi (L x)) y]
    simp only [H _ _ _,vanish _ _ (sub_ne_zero.mpr Y),sum_const_zero,mul_zero]

#print axioms full
#print axioms dual

end Flow

end Repair

end Torus.Compression

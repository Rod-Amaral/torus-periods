import TorusFiveArborFlowScalar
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

variable {M₀:Finset ι}

noncomputable def axis (p:ℕ) [Fact p.Prime] (i:ι):ι→ZMod p:=fun j=>if j=i then 1 else 0

def term (M:Finset ι) (x v:ι→ZMod p):ℤ:=
  (∏j∈M,psi (v j))*psi (∑j∈M,v j*x j)

theorem one (x v:ι→ZMod p) (J:i∉M₀):
    ∑u:ZMod p,term (insert i M₀) x (move v (axis p i) u)=
      if x i=0 then 0 else (p:ℤ)*term M₀ x v:=by
  let c:=∏j∈M₀,psi (v j)
  let t:=∑j∈M₀,v j*x j
  let f:=fun r:ZMod p=>psi r*psi (t+r*x i)
  have T (u:ZMod p):term (insert i M₀) x (move v (axis p i) u)=c*f (v i+u):=by
    let w:=move v (axis p i) u
    have B:w i=v i+u:=by simp [w,move,axis]
    have K (j:ι) (M:j∈M₀):w j=v j:=by
      have N:j≠i:=fun E=>J (E ▸ M)
      simp [w,move,axis,N]
    have L:∏j∈M₀,psi (w j)=c:=prod_congr rfl fun j M=>congrArg psi (K j M)
    have R:∑j∈M₀,w j*x j=t:=sum_congr rfl fun j M=>congrArg (·*x j) (K j M)
    change term (insert i M₀) x w=_
    rw [term,prod_insert J,sum_insert J,L,R,B,add_comm _ t]
    unfold f
    ring
  have E:∑u:ZMod p,f (v i+u)=∑u,f u:=Equiv.sum_comp (Equiv.addLeft (v i)) f
  simp only [T,←mul_sum,E]
  have B:∑u,f u=if x i=0 then 0 else (p:ℤ)*psi t:=scalar t (x i)
  rw [B]
  change _=if x i=0 then 0 else (p:ℤ)*(c*psi t)
  split <;>ring

#print axioms one

end Flow

end Repair

end Torus.Compression

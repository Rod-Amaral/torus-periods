import TorusFiveArborPeaksFull
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

namespace Peaks
open scoped Classical
variable {w v:ℕ→ℤ} {m l₀:ℕ} {g:ℕ→ℕ}

def Packed (p a D:ℕ) [Fact p.Prime] (z:ℕ→ℤ):Prop:=
  ∃u<p^a,(∀x<p,∀y<p,(p:ℤ)^(D+a)∣z (u+p^a*y)-z (u+p^a*x)) ∧
    ∀s:ZMod p,∃x<p,load (a+1) D s z (u+p^a*x)=p^a

theorem packed (odd:2<p) (H:Feasible p (a+1) (2+(D+a)) z)
    (R:Reduction p a (2+(D+a)) D a z m w):
    Packed p a D z:=by
  obtain ⟨u,hu,G⟩:=R.data
  have E:m=2:=by have:=R.cost;omega
  have W:=R.graph
  rw [Nat.sub_self] at G W
  rw [E] at W
  have I:Within p 0 D a z w u:=⟨hu,G⟩
  refine ⟨u,hu,?_,?_⟩
  · rw [show (0:ℕ)+1=1 by rfl,pow_one] at G
    exact fun x hx y hy=>⟨_,G _ hx _ hy⟩
  intro s
  have J:1*(1+0+1)+heightIndex p 1<heightIndex p (1*1+1):=by
    rw [Torus.Chain.onePrice odd]
    have:=odd_index (by decide:1<1*1+1) odd
    omega
  obtain ⟨x,hx,L⟩:=Torus.Chain.price (a:=1) (d:=0) W (by decide:0<1) J s
  have T:=I.lower s 0 hx
  have lt:=I.lt hx
  refine ⟨x,by simpa using hx,le_antisymm (top_limit H.free (by omega) lt _) ?_⟩
  exact (Nat.le_mul_of_pos_right _ L).trans T

theorem endGroup {S:Finset ℕ} (odd:2<p) (H:Feasible p (a+1) (D+1+a+2) z)
    (low:∀j∈S,Weak p a j z) (endpt:D∈S) (le:∀j∈S,j≤D)
    (count:a+S.card=D+1):Packed p a (D+1) z:=by
  rw [add_comm _ 2] at H
  obtain ⟨m,w,Y⟩:=group odd H low endpt le count le_rfl
  exact packed odd H Y

theorem oneEnd (odd:2<p) (H:Feasible p (a+1) (2*(a+1)+1) z)
    (L:Weak p a a z):Packed p a (a+1) z:=by
  rw [show 2*(a+1)+1=a+1+a+2 by omega] at H
  apply endGroup (S:={a}) odd H _ (mem_singleton_self _) _ _ <;>simp [L]

theorem twoEnd (odd:2<p) (H:Feasible p (a+1) (2*(a+1)+2) z)
    (de:d≤a) (A:Weak p a d z) (B:Weak p a (a+1) z):Packed p a (a+2) z:=by
  rw [show 2*(a+1)+2=a+1+1+a+2 by omega] at H
  apply endGroup (S:={d,a+1}) odd H _ _ _ _
  · simp [A,B]
  · simp
  · simp;omega
  simp [show d≠a+1 by omega]

#print axioms oneEnd
#print axioms twoEnd

end Peaks

end Depth

end Torus.Pencil.Arbor

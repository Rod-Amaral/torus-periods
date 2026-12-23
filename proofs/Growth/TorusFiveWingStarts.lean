import TorusFiveWingRouted
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def starts:List Vec:=
  threeOrders 0 777 ++
  sixOrders 0 1 566 ++
  sixOrders 0 11 446 ++
  sixOrders 0 111 333 ++
  sixOrders 0 113 133 ++
  sixOrders 1 11 344 ++
  sixOrders 1 33 113

theorem order_set {a b c:ℕ} (_X:a≤777) (Y:b≤777) (Z:c≤777)
    (H:admissibleTriple (1000000*a+1000*b+c)=true):
    (a,b,c)∈[(0,0,777),(0,1,566),(0,11,446),(0,111,333),(0,113,133),(1,11,344),(1,33,113)]:=by
  simp only [List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false]
  unfold admissibleTriple at H
  split at H <;> first | contradiction | omega

theorem starting {f:K→ℕ} (H:initialTriple f=true) (L:∀u,f u≤777):
    encode f∈starts:=by
  have P:=L 0
  have Q:=L 1
  have R:=L 2
  have D:=order_set (a:=low3 (f 0) (f 1) (f 2)) (b:=mid3 (f 0) (f 1) (f 2))
    (c:=high3 (f 0) (f 1) (f 2)) (by unfold low3;omega)
    (by unfold mid3 low3 high3;omega) (by unfold high3;omega) H
  have W:=ordered (f 0) (f 1) (f 2)
  simp only [List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at D
  simp only [starts,List.mem_append,encode]
  rcases D with ⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B,C⟩ <;> rw [A,B,C] at W
  · have:=repeatedOrders 0 777 (.inl W)
    tauto
  all_goals tauto

theorem starting_at (H:Feasible 3 4 9 z) (E:SameBase (trim z) p) (h:K):
    encode (design (trim z) p h)∈starts:=by
  apply starting (seven H E h).1
  intro u
  have Q:LegalRows (tokens (counts (trim z) h p 2) u) (lines (trim z) h (augment p 2 u) 1):=
    fun i=>registered_for H E h i u
  exact (show ∀a b c:Fin 8,key a b c≤777 by decide +kernel) ⟨_,Q.small 0⟩ ⟨_,Q.small 1⟩ ⟨_,Q.small 2⟩

#print axioms starting_at

end Torus.Pencil.Fuse.Wing

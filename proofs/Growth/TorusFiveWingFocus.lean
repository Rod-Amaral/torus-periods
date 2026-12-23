import TorusFiveWingStarts
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def badge (g x y:ℕ) : ℕ:=
   let a:=min x y
   let b:=max x y
   if g=777 then
     if b=0 then 1 else if b=1 then if a=0 then 2 else 3
     else if b=4 ∧ a=1 then 4 else if b=4 ∧ a=4 then 5 else 0
   else if g=566 then
     if b=0 then 6 else if b=1 ∧ a=0 then 7 else 0
   else if b=0 ∧ (g=33 ∨ g=113) then 8 else if b=0 ∧ g=1 then 9 else 0

def scene (M:Map') (u h:K) :=
   badge (M h u) (beam (populations M) h u 1) (beam (populations M) h u 2)

def focus (f:K→ℕ):Prop :=
   layout f 1 1 ∨ layout f 6 2 ∨ layout f 3 7 ∨ layout f 8 4 ∨ layout f 9 5
instance (f:K→ℕ):Decidable (focus f):=by unfold focus;infer_instance

def mainColumn (L:List Vec):Prop:=∀a∈L,∀b∈starts,∀c∈starts,
    AllowedDesign (trio a b c) → ∃u:K,focus (scene (trio a b c) u)
set_option synthInstance.maxSize 5000
instance (L:List Vec):Decidable (mainColumn L):=by unfold mainColumn;infer_instance
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem main0 : mainColumn (threeOrders 0 777):=by decide +kernel
theorem main1 : mainColumn (sixOrders 0 1 566):=by decide +kernel
theorem main2 : mainColumn (sixOrders 0 11 446):=by decide +kernel
theorem main3 : mainColumn (sixOrders 0 111 333):=by decide +kernel
theorem main4 : mainColumn (sixOrders 0 113 133):=by decide +kernel
theorem main5 : mainColumn (sixOrders 1 11 344):=by decide +kernel
theorem main6 : mainColumn (sixOrders 1 33 113):=by decide +kernel

theorem combined {S T:List Vec} (A:mainColumn S) (B:mainColumn T):mainColumn (S++T):=by
  intro a W
  exact (List.mem_append.mp W).elim (A a) (B a)

theorem location (H:Feasible 3 4 9 z) (E:SameBase (trim z) p):
    ∃u:K,focus (scene (design (trim z) p) u):=by
  have P:mainColumn starts:=combined (combined (combined (combined (combined (combined main0 main1) main2) main3) main4) main5) main6
  have W:=P _ (starting_at H E 0) _ (starting_at H E 1) _ (starting_at H E 2)
  have D (M:Map'):trio (encode (M 0)) (encode (M 1)) (encode (M 2))=M:=by
    funext j
    unfold trio
    rw [decode,decode,decode]
    rcases digits j with rfl|rfl|rfl <;> rfl
  rw [D] at W
  exact W (allowed_design H E)

#print axioms location

end Torus.Pencil.Fuse.Wing

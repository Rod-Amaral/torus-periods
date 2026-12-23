import TorusFiveWingCrash
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def blocks (M:Map') : Prop:=∀j u,M j u=0 ∨ M j u=3

def spike (a:Fin 4) (u:K) := if a.val=u.val then 3 else 0
def stripe (a b c:Fin 4) : Map':=fun j=>if j=0 then spike a else if j=1 then spike b else spike c

theorem block_code (H:blocks M) (W:∀j,M j 0+M j 1+M j 2≤3):
    ∃a b c:Fin 4,M=stripe a b c:=by
  have E (j:K):∃a:Fin 4,M j=spike a:=by
    have B:=W j
    rcases H j 0 with P|P <;> rcases H j 1 with Q|Q <;> rcases H j 2 with R|R <;>
      try omega
    · exact ⟨3,by funext u;rcases digits u with rfl|rfl|rfl;exact P;exact Q;exact R⟩
    · exact ⟨2,by funext u;rcases digits u with rfl|rfl|rfl;exact P;exact Q;exact R⟩
    · exact ⟨1,by funext u;rcases digits u with rfl|rfl|rfl;exact P;exact Q;exact R⟩
    exact ⟨0,by funext u;rcases digits u with rfl|rfl|rfl;exact P;exact Q;exact R⟩
  obtain ⟨a,A⟩:=E 0
  obtain ⟨b,B⟩:=E 1
  obtain ⟨c,C⟩:=E 2
  refine ⟨a,b,c,?_⟩
  funext j
  rcases digits j with rfl|rfl|rfl
  · exact A
  · exact B
  exact C

def pattern (a b c:ℕ) : Prop:=key a b c=9 ∨ key a b c=36
instance (a b c:ℕ):Decidable (pattern a b c):=by unfold pattern;infer_instance

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192
theorem block_test : ∀a b c:Fin 4,let M:=stripe a b c
    thick M→space M 3 3→pattern (span M 0) (span M 1) (span M 2):=by decide +kernel

theorem arrangement (cap:FitsSlots 3 4 4 z) (g:d≤4)
    (H:blocks (arr z h i p d)) (B:hits z h i p (d+2)=9):
    pattern (tag z h i p (d+2) 0) (tag z h i p (d+2) 1) (tag z h i p (d+2) 2):=by
  have W:=full B
  have F:=allowed cap h i p g
  have S:space (arr z h i p d) 3 3:=by
    intro j u L
    have G:=F j u L
    unfold left at G
    omega
  obtain ⟨a,b,c,E⟩:=block_code H (fun j=>(W j).le)
  rw [←col_count,←col_count,←col_count,E]
  rw [E] at W S
  exact block_test a b c W S

#print axioms arrangement

end Torus.Pencil.Fuse.Wing

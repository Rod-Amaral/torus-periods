import TorusFiveArborRows
namespace Torus.Pencil.Fuse.Arbor.BranchRay
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def triple (a b c:K):K→K:=fun j=>if j=0 then a else if j=1 then b else c

def stamp (a b u:K):ℕ:=
  if u=a then (if a=b then 555 else 44) else if u=b then 4 else 0

def ideal (a b:K→K):Map':=fun i=>stamp (a i) (b i)

def board (g:K→K):Map':=fun j u=>if g j=u then 3 else 0

theorem triple_eta (g:K→K):triple (g 0) (g 1) (g 2)=g:=by
  funext i
  rcases Trio.cases3 i with P|P|P <;> subst i <;> simp [triple,show (2:K)≠0 by decide,
      show (2:K)≠1 by decide]

set_option synthInstance.maxSize 5000
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem shape_table : ∀u v w:K,let g:=triple u v w
    (∀j k:K,g j=g k→j=k) ∨ ∃a b:K,
      (∀t:K,childKey (board g) 3 3 t=stamp a b t) ∧ (a=b→∀j,g j=a):=by
  decide +kernel

theorem shape (g:K→K) (N:¬Function.Injective g):
    ∃a b:K,(∀t:K,childKey (board g) 3 3 t=stamp a b t) ∧ (a=b→∀j,g j=a):=by
  have E:=shape_table (g 0) (g 1) (g 2)
  rw [triple_eta] at E
  exact E.resolve_left (fun H=>N (fun {_ _} P=>H _ _ P))

theorem stamp_total : ∀a b u:K,points (stamp a b u)+points (stamp a b (u+1))+
    points (stamp a b (u+2))=9 ∧
    points (stamp a b u)+points (stamp a b (u-1))+
      points (stamp a b (u-2))=9:=by decide +kernel

theorem beam_total (a b:K→K) (i u:K) :
    beam (loadMap (ideal a b)) i u 0+beam (loadMap (ideal a b)) i u 1+
    beam (loadMap (ideal a b)) i u 2=18:=by
  unfold beam loadMap ideal
  rw [add_zero,sub_zero]
  have :=(stamp_total (a (i+1)) (b (i+1)) u).1
  have :=(stamp_total (a (i-1)) (b (i-1)) u).2
  omega
end Torus.Pencil.Fuse.Arbor.BranchRay

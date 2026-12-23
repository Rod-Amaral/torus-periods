import TorusFiveArborBranchRayGridSaved
namespace Torus.Pencil.Fuse.Arbor.BranchRay
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

set_option synthInstance.maxSize 5000
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem fork_table : ∀u v w:K,let g:=triple u v w
    (∃i j:K,g i≠g j)→ ((∀j k:K,g j=g k→j=k) ∨ ∃e:Bool,∃s:K,
      ∀t:K,#(univ.filter fun k=>g k=t)=form (fork e) (t-s)):=by
  decide +kernel

theorem fork_of {g:K→K} (V:Active g) (N:¬Function.Injective g)
    (Q:∀u,M j u=#(univ.filter fun k=>g k=u)):∃e:Bool,Profile M j (fork e):=by
  have E:=fork_table (g 0) (g 1) (g 2)
  rw [triple_eta] at E
  obtain ⟨e,s,U⟩:=(E V).resolve_left (fun H=>N (fun {_ _} P=>H _ _ P))
  exact ⟨e,s,fun t=>(Q t).trans (U t)⟩

theorem second_registered (X:x≤3) (Y:y≤3)
    (V:∀j:K,∃g:K→K,Active g ∧ ¬Function.Injective g ∧ ∀u,M j u=#(univ.filter fun k=>g k=u))
    (W:∀j u,0<M j u→beam M j u 1≤x ∧ beam M j u 2≤y):
    registered (token 9 x y) (childKey M x y)=true:=by
  have K₁ (j:K):∃e:Bool,Profile M j (fork e):=by
    obtain ⟨g,G,N,P⟩:=V j
    exact fork_of G N P
  obtain ⟨a,A⟩:=K₁ 0
  obtain ⟨b,B⟩:=K₁ 1
  obtain ⟨c,C⟩:=K₁ 2
  obtain ⟨u,v,w,rfl⟩:=as_picture A B C
  exact whole_case a b c u v w ⟨x,by omega⟩ ⟨y,by omega⟩ W
end Torus.Pencil.Fuse.Arbor.BranchRay

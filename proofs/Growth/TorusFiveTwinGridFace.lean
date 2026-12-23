import TorusFiveTwinGridGroup
namespace Torus.Weave
open Torus.Sixteen Finset

variable {m:ℕ} {u v w d e f g:U} {B:Plate m} {A:Plate 19} {c:F}
variable (M:Match A B c)

theorem ax_fst (h:Ax X e f) : e.1=1:=(by decide +kernel:∀e f:U,Ax X e f→e.1=1) _ _ h

include M in
theorem Match.choose_faces (h:Ax X e f) (k:Ax d Y g) (b:B.n (u+X)≤B.n u)
    (p:B.best u v) (q:U) :
    ∃P ∈ options (B.row u v X e f) (B.row (u+X) q X e f),Seen A (base c u) (label u v) d g P:=by
  have E:0<A.n (base c u)→0<A.cnt (base c u) (label u v):=by
    rw [M.n,M.cnt]
    intro n
    obtain ⟨i,hi⟩:=(B.pos _).mp (by omega:0<B.n u)
    have H:0<B.cnt u (B.mark i):=(B.on _ _).mpr ⟨i,hi,rfl⟩
    exact (H.trans_le (p _)).trans_le (Nat.le_add_right _ _)
  have a:=M.info u v
  have r:=M.info u (v+e)
  have t:=M.info (u+X) q
  have s:=M.info (u+X) (q+e)
  rw [h.alt.de,same_label _ _ (ax_fst h)] at r s
  rw [show base c (u+X)=base c u by simp [base,X]] at s t
  rcases next_label v u q k with ⟨l,j⟩|⟨l,j⟩
  · rw [l] at t
    rw [j] at s
    exact ⟨_,List.mem_cons_self,⟨a,t,r,s,E⟩⟩
  rw [l] at t
  rw [j] at s
  exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,⟨a,s,r,t,E⟩⟩

theorem mem_sheets {a b k l:Row} {P Q:Face}
    (h:(⟨a,b,k,l⟩:Strip)∈strips m) (p:P∈options a b) (q:Q∈options k l) :
    (P,Q)∈sheets m:=by
  rw [sheets,List.mem_eraseDups]
  exact List.mem_flatMap.mpr ⟨_,h,List.mem_flatMap.mpr ⟨_,p,List.mem_map.mpr ⟨_,q,rfl⟩⟩⟩

def FitsSide (A:Plate 19) (u d e:U) (m:ℕ) :=
  ∃P Q:Face, (P,Q)∈sheets m ∧ (∃p,Seen A u p d e P) ∧ (∃q,Seen A (u+Y) q d e Q)

include M in
theorem Match.realize (L:Short B) (lo:5≤m) (h:Ax X e f) (k:Ax d Y g)
    (b:B.n (u+X)≤B.n u) (z:B.n (u+f)≤B.n (u+e)) (big:m≤2*A.n (base c u))
    (up:A.n (base c u)≤8) : FitsSide A (base c u) d g m:=by
  rw [M.n] at big up
  obtain ⟨p,hp⟩:=B.pick u
  obtain ⟨q,hq⟩:=B.pick (u+X)
  obtain ⟨r,hr⟩:=B.pick (u+e)
  obtain ⟨s,hs⟩:=B.pick (u+f)
  have S:=B.select L lo h b z big up hp hq hr hs
  obtain ⟨P,l,a⟩:=M.choose_faces h k b hp q
  obtain ⟨Q,t,i⟩:=M.choose_faces h k (show B.n (u+e+X)≤B.n (u+e) by rwa [h.alt.de]) hr s
  rw [h.alt.de] at t
  have e1:=ax_fst h
  rw [show base c (u+e)=base c u+Y by simp [base,Y,e1]] at i
  exact ⟨P,Q,mem_sheets S l t,⟨_,a⟩,⟨_,i⟩⟩

#print axioms Match.realize

end Torus.Weave

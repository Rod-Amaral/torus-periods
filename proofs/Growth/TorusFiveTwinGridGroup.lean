import TorusFiveTwinGridMatch
namespace Torus.Weave
open Torus.Sixteen Finset

variable {m:ℕ} {u v w d e f:U} {B:Plate m} {A:Plate 19} {c:F}
variable (M:Match A B c)

include M in
theorem Match.info (u v:U) :
    Info A (base c u) (label u v) (group (B.cnt u v) (B.cnt u (v+X))):=by
  constructor
  · exact (M.cnt u v).symm
  · intro p
    have q:0<B.cnt u v ∧ 0<B.cnt u (v+X):=of_decide_eq_true p
    obtain ⟨i,hi,mi⟩:=(B.on _ _).mp q.1
    obtain ⟨j,hj,mj⟩:=(B.on _ _).mp q.2
    have a:=(A.mem _ _ _).mp ((M.cell i u v).mpr (.inl ((B.mem _ _ _).mpr ⟨hi,mi⟩)))
    have b:=(A.mem _ _ _).mp ((M.cell j u v).mpr (.inr ((B.mem _ _ _).mpr ⟨hj,mj⟩)))
    refine ⟨A.bit (M.map j)-A.bit (M.map i),?_,M.map i,M.map j,a.1,b.1,a.2,b.2,
      (add_sub_cancel _ _).symm⟩
    rw [Prod.snd_sub,M.bit,M.bit,mj,mi,Prod.snd_add,add_sub_cancel_left]
  · intro p i j hi hj
    have q:¬ (0<B.cnt u v ∧ 0<B.cnt u (v+X)):=of_decide_eq_false p
    obtain ⟨i,rfl⟩:=M.onto i (congrArg Prod.snd ((A.mem _ _ _).mp hi).1)
    obtain ⟨j,rfl⟩:=M.onto j (congrArg Prod.snd ((A.mem _ _ _).mp hj).1)
    rw [M.bit,M.bit]
    have pos {t:Fin m} {l:U} (h:t∈B.cell u l) : 0<B.cnt u l:=card_pos.mpr ⟨t,h⟩
    rcases (M.cell _ _ _).mp hi with g|g <;> rcases (M.cell _ _ _).mp hj with k|k
    · rw [((B.mem _ _ _).mp g).2,((B.mem _ _ _).mp k).2]
    · exact False.elim (q ⟨pos g,pos k⟩)
    · exact False.elim (q ⟨pos k,pos g⟩)
    rw [((B.mem _ _ _).mp g).2,((B.mem _ _ _).mp k).2]

theorem same_label (v u:U) (he:e.1=1) : label u (v+e)=label u v+Y:=
  (by decide +kernel:∀v u e:U,e.1=1→label u (v+e)=label u v+Y) v u e he
theorem next_label (v u w:U) (h:Ax d Y e) :
    (label (u+X) w=label u v+d ∧ label (u+X) w+Y=label u v+e) ∨
    (label (u+X) w=label u v+e ∧ label (u+X) w+Y=label u v+d):=by
  have E:label (u+X) w=label u v+d ∨ label (u+X) w=label u v+e:=by
    rcases h.any (label u v) (label (u+X) w) with eq|eq|eq|eq
    · have l:=congrArg Prod.snd eq
      simp [label,X] at l
    · exact .inl eq
    · have l:=congrArg Prod.snd eq
      simp [label,X,Y] at l
    exact .inr eq
  rcases E with eq|eq
  · exact .inl ⟨eq,by rw [eq,h.de]⟩
  exact .inr ⟨eq,by rw [eq,h.last.df]⟩

#print axioms Match.info

end Torus.Weave

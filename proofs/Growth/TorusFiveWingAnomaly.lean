import TorusFiveWingNoSix
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

structure Unpaired (z:ℕ→ℤ) (h i:K) (p:ℤ):Prop where
  row : hits z h i p 2=9
  mate : hits z h (i+1) p 2=9
  other : hits z h (i-1) p 2=0
  special : tag z h (i-1) p 1 1=9 ∨ tag z h (i-1) p 1 2=9
  away : ∀g:K,g≠h → ∀j:K,hits z g j p 2=9
  matchA : hits z h i p 3=9
  matchB : hits z h (i+1) p 3=9

theorem packed_bulk (H:∀j:K,hits z h j p d=9):bulk z h p d=27:=by
  simp [bulk,H,ZMod.card]

theorem Unpaired.exception (H:Unpaired z h i p):
    9≤strip z h p 1 1 ∨ 9≤strip z h p 1 2:=by
  have E (u:K):tag z h (i-1) p 1 u≤strip z h p 1 u:=
    single_le_sum (f:=fun a=>tag z h a p 1 u) (fun _ _=>Nat.zero_le _) (mem_univ (i-1))
  have A:=H.special
  have B:=E 1
  have C:=E 2
  omega

theorem Unpaired.together (H:Unpaired z h i p) (cap:FitsSlots 3 4 4 z):
    farther z h p 2 1≤9 ∧ farther z h p 2 2≤9 ∧
    ∃u:K,tag z h i p 3 u=9 ∧ tag z h (i+1) p 3 u=9:=by
  have D:tag z h (i-1) p 2 0=0:=missing (d:=0) H.other _
  rw [zero_tag] at D
  obtain ⟨_,A,B,_⟩:=Group.trio h
  have P:=packed_bulk (H.away _ A.symm)
  have Q:=packed_bulk (H.away _ B.symm)
  have T:=H.special
  refine twins cap H.matchA H.matchB D (inherit_blocks cap H.row ?_)
    (inherit_blocks cap H.mate ?_) (by omega)
  · rw [split_cost,split_cost]
    simp only [nearer,show -(1:K)=2 by decide,show -(2:K)=1 by decide,Nat.zero_add]
    omega
  rw [split_cost,split_cost]
  simp only [nearer,(by decide:∀i:K,i+1+1=i-1) i,Nat.zero_add]
  omega

theorem Unpaired.large (H:Unpaired z h i p) (cap:FitsSlots 3 4 4 z):
    bulk z (h+1) p 3=27 ∧ bulk z (h-1) p 3=27:=by
  obtain ⟨X,Y,_⟩:=H.together cap
  simp only [farther,show -(1:K)=2 by decide,show -(2:K)=1 by decide] at X Y
  obtain ⟨_,A,B,_⟩:=Group.trio h
  have P:=H.away _ A.symm
  have Q:=H.away _ B.symm
  have S:=H.exception
  have U:=limited_at cap P (by omega) (by omega) (by
    simp only [farther,add_sub_cancel_right,show -(1:K)=2 by decide,show -(2:K)=1 by decide]
    omega)
  have V:=limited_at cap Q (by omega) (by omega) (by
    simp only [farther,sub_add_cancel]
    omega)
  have M (g:K) (T:(∀j:K,hits z g j p 3=9) ∨ ∀j:K,hits z g j p 3=6 ∧
      0<outside z g j p 1 1 ∧ 0<outside z g j p 1 2):18≤bulk z g p 3:=by
    rcases T with T|T
    · rw [packed_bulk T];decide
    simp [bulk,fun j=>(T j).1,ZMod.card]
  have F:=M _ U
  have G:=M _ V
  have I:18≤bulk z h p 3:=by
    rw [bulk,sum3 _ i,H.matchA,H.matchB];omega
  have N:18≤bulk z h p 2:=by
    rw [bulk,sum3 _ i,H.row,H.mate];omega
  have E:=packed_bulk P
  have J:=packed_bulk Q
  constructor
  · rcases U with U|U
    · exact packed_bulk U
    exfalso
    apply no_six cap P U <;>
      simp only [zero_far,show (2:ℕ)+1=3 by decide,add_sub_cancel_right,(by decide:∀h:K,h+1+1=h-1) h] <;> omega
  rcases V with V|V
  · exact packed_bulk V
  exfalso
  apply no_six cap Q V <;>
    simp only [zero_far,show (2:ℕ)+1=3 by decide,sub_add_cancel,(by decide:∀h:K,h-1-1=h+1) h] <;> omega

theorem Unpaired.impossible (H:Unpaired z h i p) (cap:FitsSlots 3 4 4 z):False:=by
  obtain ⟨_,_,u,A,B⟩:=H.together cap
  obtain ⟨J,L⟩:=H.large cap
  have E (g:K):bulk z g (augment p 3 u) 3=bulk z g p 3:=
    sum_congr rfl fun v _=>hits_eq z g v 3 (keep p 1 u).symm
  have C:farther z h p 2 0=54:=by rw [zero_far];exact congrArg₂ (·+·) J L
  apply crash (h:=h) (i:=i) (p:=augment p 3 u) cap A _ (.inl rfl) B
  · rw [at_digit z h (i+1) p 2 u 0,C,beam]
    simp only [counts,sub_zero,add_sub_cancel_right,show (2:ℕ)+1=3 by decide]
    omega
  · rw [E,E,J,L]
  rw [at_digit z h i p 2 u 0,C,beam]
  simp only [counts,add_zero,show (2:ℕ)+1=3 by decide]
  omega

#print axioms Unpaired.large
#print axioms Unpaired.impossible

end Torus.Pencil.Fuse.Wing

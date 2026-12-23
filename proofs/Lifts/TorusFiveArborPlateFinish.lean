import TorusFiveArborPlateThree
namespace Torus.Compression.Pivot.Majority.Rays.Fan
open Finset Torus.PrimeBudget
open scoped Classical

variable {ι:Type} {p n m t d a b h k : ℕ} {F G:ι→ℤ} {E:Finset ι}
variable {u v w:ι}

namespace Plate
open Torus.Tree
variable {i j l x y:ι} {S T U V:Finset ι} {α β γ μ ν ξ:ZMod 3} {f:ι→Point}

open Torus.Compression.SectionLine
variable {d:Option (ZMod 3)} {r:ZMod 3} {L:ℕ}

theorem Peak.resolve (P:Peak E f i) (J:j∈box E f i) (K:w∈box E f i) (N:j≠w):
    ∃d:Option (ZMod 3),LocalPair (first f d) (tag f d) j w:=
  ((mem_box.mp J).2.rev.join (mem_box.mp K).2).pair (fun L=>N (P.unique J K L))

theorem Peak.noTriple (P:Peak E f i) (J:j∈box E f i) (K:w∈box E f i) (L:l∈box E f i)
    (Q:w≠l) (A:LocalPair (first f d) (tag f d) j w)
    (B:LocalPair (first f d) (tag f d) j l):False:=by
  have T:=P.localPair K L Q (A.tag.symm.trans B.tag)
  obtain ⟨u,U⟩:=card_pos.mp (P.positive d)
  obtain ⟨U₁,U₂⟩:=mem_other.mp U
  rw [box_eq d] at J K L
  exact triangle (projected P.cap d i) (mem_group.mp J).1 (mem_group.mp K).1 (mem_group.mp L).1
    A B T U₁ (fun V=>U₂ (V.symm.trans (mem_group.mp J).2))

theorem Peak.impossible (P:Peak E f i):False:=by
  obtain ⟨u,v,w,U,V,W,D,N,R⟩:=two_lt_card_iff.mp (by rw [P.three];decide:2<(box E f i).card)
  obtain ⟨a,A⟩:=P.resolve U V D
  obtain ⟨b,B⟩:=P.resolve U W N
  obtain ⟨c,C⟩:=P.resolve V W R
  have ab:a≠b:=by intro H;subst b;exact P.noTriple U V W R A B
  have ac:a≠c:=by intro H;subst c;exact P.noTriple V U W N A.rev C
  have bc:b≠c:=by intro H;subst c;exact P.noTriple W U V D B.rev C.rev
  let S:Finset (Option (ZMod 3)):={a,b,c}
  have T:S.card=3:=by simp [S,ab,ac,bc]
  have Q (d:Option (ZMod 3)):crossCount E f i d+(if d∈S then 2 else 0)≤6:=by
    split
    next H=>
      simp only [S,mem_insert,mem_singleton] at H
      rcases H with rfl|rfl|rfl
      · have:=P.low U V A;omega
      · have:=P.low U W B;omega
      · have:=P.low V W C;omega
    exact P.six d
  have Y:=sum_le_sum (s:=univ) (fun d _=>Q d)
  rw [sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,T,smul_eq_mul,
    sum_const,card_univ,show Fintype.card (Option (ZMod 3))=4 by decide,smul_eq_mul] at Y
  have:=P.size
  have:=rooms E f i
  have:=P.three
  omega

theorem upper (C:Cap 27 27 f) (E:Finset ι):E.card≤21:=by
  by_contra! L
  obtain ⟨i,I,M⟩:=exists_max_image E (fun j=>(box E f j).card) (card_pos.mp (by omega))
  exact Peak.impossible ⟨C,L,I,M⟩

theorem square_bound:tau 27 27≤21:=by
  obtain ⟨f,C⟩:=tau_spec (by decide:0<27) (by decide:0<27)
  simpa only [card_univ,Fintype.card_fin] using upper C univ

end Plate

end Torus.Compression.Pivot.Majority.Rays.Fan

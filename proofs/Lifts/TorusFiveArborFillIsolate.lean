import TorusFiveArborFillSlopes
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


theorem isolate (hm:0<m) (H:Room m d) (C:V.card≤d) (f:ι→Point) (P:Point):
    ∃t c:ℤ,Pass m t c P ∧ ∀i∈V,Pass m t c (f i) → Same m P (f i) :=by
  let L:=fun i=> (range (d+1)).filter fun t:ℕ=>
    Pass m (t:ℤ) (P.1-(t:ℤ)*P.2) (f i) ∧ ¬Same m P (f i)
  have K (i): (L i).card≤1:=by
    apply card_le_one.mpr
    intro x X y Y
    obtain ⟨J,A,N⟩:=mem_filter.mp X
    obtain ⟨U,B,_⟩:=mem_filter.mp Y
    rcases lt_trichotomy x y with S|S|S
    · exact False.elim (N (collide hm H S (Nat.lt_succ_iff.mp (mem_range.mp U)) A B))
    · exact S
    exact False.elim (N (collide hm H S (Nat.lt_succ_iff.mp (mem_range.mp J)) B A))
  have M:(V.biUnion L).card < (range (d+1)).card:=by
    have B:=(card_biUnion_le (s:=V) (t:=L)).trans (sum_le_sum (fun i _=>K i))
    simp only [sum_const,smul_eq_mul,mul_one] at B
    rw [card_range]
    omega
  obtain ⟨t,T,N⟩:=exists_mem_notMem_of_card_lt_card M
  refine ⟨t,P.1-(t:ℤ)*P.2,by simp [Pass],?_⟩
  intro i I A
  by_contra D
  exact N (mem_biUnion.mpr ⟨i,I,mem_filter.mpr ⟨T,A,D⟩⟩)

variable {g:κ→Point} {U:Finset κ}

theorem Supplied.short_iff (S:Supplied m k f V g U) :
    (pick m (fun y=>t*y+c) f V).card<k ↔ ∃i∈U,Pass m t c (g i) :=by
  have K:=S t c
  rw [show (pick m (fun y=>t*y+c) f V).card<k ↔
      0<(pick m (fun y=>t*y+c) g U).card by omega,card_pos]
  exact ⟨fun ⟨i,I⟩=>⟨i,(mem_filter.mp I).1,(mem_filter.mp I).2⟩,
    fun ⟨i,I,A⟩=>⟨i,mem_filter.mpr ⟨I,A⟩⟩⟩

theorem Supplied.locate (S:Supplied m k f V g U)
    (hm:0<m) (R:Room m d) (L:U.card≤d) (J:Hole m k f V P) :
    ∃i∈U,Same m P (g i):=by
  obtain ⟨t,c,A,B⟩:=isolate hm R L g P
  obtain ⟨i,I,X⟩:=S.short_iff.mp (J _ _ A)
  exact ⟨i,I,B i I X⟩

theorem Supplied.member (S:Supplied m k f V g U) {i:κ} (I:i∈U):
    Hole m k f V (g i) :=
  fun _ _ A=>S.short_iff.mpr ⟨i,I,A⟩

theorem Supplied.isolated (S:Supplied m k f V g U)
    (hm:0<m) (R:Room m d) (L:U.card≤d) (P:Point):
    ∃t c:ℤ,Pass m t c P ∧ ∀Q,Hole m k f V Q → Pass m t c Q → Same m P Q :=by
  obtain ⟨t,c,A,B⟩:=isolate hm R L g P
  refine ⟨t,c,A,?_⟩
  intro Q H X
  obtain ⟨i,I,Y⟩:=S.locate hm R L H
  exact (B i I (X.move Y)).trans Y.symm

end Torus.Projection.Energy.Fill

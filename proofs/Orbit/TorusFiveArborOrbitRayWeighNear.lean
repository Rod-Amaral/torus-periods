import TorusFiveArborOrbitRayWeighCut
namespace Torus.Duplex.Ridge.Weighted
open Digits Ovals Finset Extension Near Tall Palette Torus.High
variable {a b d m n k p q t j r l:ℕ}
variable {x y h g z K M N:ℕ}


theorem ordered (O:17≤q) (G:2^(a+1)<q*q^b):
    cutoff q a b≤ceilingCut q a b:=by
  let C:=cutoff q a b
  have H:C*(2*q-1)≤2^(a+1)+(q-1)*q^b:=Nat.div_mul_le_self _ _
  have B:q*q^b+(q-1)*q^b=q^b*(2*q-1):=by
    rw [←add_mul,mul_comm];congr 1;omega
  have Z:C≤q^b:=Nat.le_of_mul_le_mul_right (by omega: C*(2*q-1)≤q^b*(2*q-1))
    (show 0<2*q-1 by omega)
  rw [ceilingCut,Nat.le_div_iff_mul_le (by omega:0<2*q+1)]
  change C*(2*q+1)≤_
  rw [show 2*q+1=2*q-1+2 by omega,mul_add C,
    show q+1=q-1+2 by omega,add_mul (q-1)]
  omega

theorem rounded (F:SeamData q p a b)
    (H:ceilingCut q a b/2=cutoff q a b/2):
    exactFormula (2*q*p)=Palette.transition q p a b:=by
  unfold Palette.transition
  split_ifs with h
  · exact F.can h
  have U:=lt_of_not_ge (mt F.low_iff.mp h)
  obtain ⟨k,E⟩:=F.prime.odd_of_ne_two (by have :=F.size;omega)
  rw [above F (by omega),Palette.ceiling]
  ring

theorem threshold (Q:17≤q) (G:2^(a+1)<q*q^b):
    ∃r:ℕ,cutoff q a b≤r ∧ r≤ceilingCut q a b ∧
    ∀p:ℕ,SeamData q p a b→exactFormula (2*q*p)=
      if p+1≤r then Palette.ceiling q p a b else 2*Palette.ceiling q p a b:=by
  classical
  let S:Finset ℕ:=(Finset.range (ceilingCut q a b+1)).filter fun n=>
    n≤cutoff q a b ∨ Labels (2*q) (2^(a+1)*q^(b+1)) n
  have M:cutoff q a b∈S:=mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (ordered Q G)),.inl le_rfl⟩
  let A:=S.max' ⟨_,M⟩
  obtain ⟨B,C⟩:=mem_filter.mp (S.max'_mem ⟨_,M⟩)
  refine ⟨A,S.le_max' _ M,Nat.le_of_lt_succ (mem_range.mp B),?_⟩
  intro p F
  split_ifs with H
  · rcases C with E|E
    · exact F.before (H.trans E)
    exact F.selection.mpr (E.mono H)
  by_cases L:ceilingCut q a b<p+1
  · exact above F L
  apply F.bounds.resolve_left
  intro Y
  exact H (S.le_max' _ (mem_filter.mpr
    ⟨mem_range.mpr (by omega),.inr (F.selection.mp Y)⟩))

end Torus.Duplex.Ridge.Weighted

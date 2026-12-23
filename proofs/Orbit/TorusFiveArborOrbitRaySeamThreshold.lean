import TorusFiveArborOrbitRaySeamCut
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

variable {u v w s x y z:ℕ}

open Torus.High
variable {D A K B N:ℕ}


theorem SeamData.no_missing (F:SeamData q p a b)
    (H:∀r:ℕ,cutoff q a b < r+1 → r+1≤cutoffHigh q a b → ¬r.Prime):
    exactFormula (2*q*p)=transition q p a b:=by
  unfold transition
  split_ifs with h
  · exact F.can h
  have U:=lt_of_not_ge (mt F.low_iff.mp h)
  have V:cutoffHigh q a b<p+1:=lt_of_not_ge fun r=>H p U r F.prime
  rw [F.after V,ceiling]
  ring

theorem SeamData.rounded (F:SeamData q p a b)
    (H:cutoffHigh q a b/2=cutoff q a b/2):
    exactFormula (2*q*p)=transition q p a b:=by
  unfold transition
  split_ifs with h
  · exact F.can h
  have U:=lt_of_not_ge (mt F.low_iff.mp h)
  obtain ⟨k,E⟩:=F.prime.odd_of_ne_two (by have :=F.size;omega)
  rw [F.after (by omega),ceiling]
  ring

theorem SeamData.threshold (q a b:ℕ) (Q:17≤q):
    ∃r:ℕ,cutoff q a b≤r ∧ r≤cutoffHigh q a b ∧
    ∀p:ℕ,SeamData q p a b→exactFormula (2*q*p)=
      if p+1≤r then ceiling q p a b else 2*ceiling q p a b:=by
  let S:Finset ℕ:=(range (cutoffHigh q a b+1)).filter fun n=>
    n≤cutoff q a b ∨ Labels (2*q) (2^(a+1)*q^(b+1)) n
  have M:cutoff q a b∈S:=mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (cutoff_order Q)),.inl le_rfl⟩
  let A:=S.max' ⟨_,M⟩
  obtain ⟨B,C⟩:=mem_filter.mp (S.max'_mem ⟨_,M⟩)
  refine ⟨A,S.le_max' _ M,Nat.le_of_lt_succ (mem_range.mp B),?_⟩
  intro p F
  split_ifs with H
  · rcases C with E|E
    · exact F.before (H.trans E)
    exact F.selection.mpr (E.mono H)
  by_cases L:cutoffHigh q a b<p+1
  · exact F.after L
  apply F.bounds.resolve_left
  intro Y
  exact H (S.le_max' _ (mem_filter.mpr
    ⟨mem_range.mpr (by omega),.inr (F.selection.mp Y)⟩))

end Torus.Duplex.Ridge.Palette

import TorusFiveNeedleChords
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

variable {i j k:I} {u v:ZMod q} {L M : Option (ZMod p) × ZMod p}

def atLabel (f:I→Point) (i:I) (t:Option P) := (t,offset t (f i))

omit [Fact q.Prime] in
theorem hit_at (f:I→Point) (i:I) (t:Option P) : i∈ray f univ (atLabel f i t) :=
  mem_filter.mpr ⟨mem_univ _,rfl⟩

omit [Fact q.Prime] [Fintype I] in
theorem at_eq {V:Finset I} (a:i∈ray f V L) : atLabel f i L.1=L :=
  Prod.ext rfl (mem_filter.mp a).2

omit [Fact q.Prime] [Fintype I] in
theorem hit_once (i j:I) (ne:xy p (f j)≠xy p (f i)) :
    ∑ t:Option P, (if offset t (f j)=offset t (f i) then 1 else 0 : ℕ)=1 := by
  refine le_antisymm (by simpa [ne] using per_pair (p:=p) f i j) ?_
  obtain ⟨L,il,jl⟩ := meet (p:=p) (f:=f) (mem_insert_self i ({j}:Finset I))
    (show j∈({i,j}:Finset I) by simp)
  have e : offset L.1 (f j)=offset L.1 (f i) := (mem_filter.mp jl).2.trans (mem_filter.mp il).2.symm
  simp only [sum_boole,Nat.cast_id]
  exact card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,e⟩⟩

omit [Fact q.Prime] in
theorem mass_at (f:I→Point) (i:I) (p:ℕ) [Fact p.Prime] :
    ∑ t:Option (ZMod p), (ray f univ (atLabel f i t)).card = Fintype.card I+p*copies p f i := by
  have count (j:I) : (∑ t:Option (ZMod p),
      if offset t (f j)=offset t (f i) then 1 else 0 : ℕ) =
      1+p*(if xy p (f j)=xy p (f i) then 1 else 0) := by
    by_cases ne : xy p (f j)=xy p (f i)
    · simp [ne,offset_eq ne,ZMod.card,add_comm]
    rw [hit_once i j ne,ite_eq_right ne,mul_zero,add_zero]
  change (∑ t:Option (ZMod p), (univ.filter fun j => offset t (f j)=offset t (f i)).card) = _
  simp only [card_filter]
  rw [sum_comm]
  simp only [count,sum_add_distrib,←mul_sum,sum_const,card_univ,smul_eq_mul,mul_one,
    sum_boole,Nat.cast_id,copies]

noncomputable def foreignRow (f:I→Point) (u:Q) :=
  univ.filter fun k => low q (f k)≠u

theorem Board.foreign_total (h:Board q p f) (i:I) {V:Finset I}
    (sub:V⊆foreignRow f (low q (f i))) :
    ∑ t:Option P, (ray f V (atLabel f i t)).card = V.card := by
  change (∑ t:Option P, (V.filter fun j => offset t (f j)=offset t (f i)).card) = _
  simp only [card_filter]
  rw [sum_comm]
  have e (j) (hj:j∈V) := hit_once (p:=p) (f:=f) i j
    (fun eq => (mem_filter.mp (sub hj)).2 (h.fixed eq))
  rw [sum_congr rfl e]
  simp

omit [Fact q.Prime] in
theorem away_sum (f:I→Point) (u:Q) (L:Option P × P) :
    (ray f (stripe f u) L).card+(ray f (foreignRow f u) L).card=(ray f univ L).card := by
  have e := card_filter_add_card_filter_not (s:=ray f univ L) (fun j => low q (f j)=u)
  simpa only [ray,stripe,foreignRow,filter_filter,and_comm] using e

#print axioms mass_at
#print axioms Board.foreign_total
end Torus.Bridge

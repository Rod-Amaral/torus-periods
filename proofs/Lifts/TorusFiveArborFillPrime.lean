import TorusFiveArborFillZoom
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


def Repairable (m d:ℕ) :=
  ∀(α:Type) (k:ℕ) (f:α→Point) (V:Finset α),
    Abundant m k d f V → V.card<m*k → ∃P,Hole m k f V P

theorem one (d:ℕ) : Repairable 1 d:=by
  intro α k f V _ H
  rw [one_mul] at H
  exact ⟨(0,0),fun _ _ _=>(card_filter_le _ _).trans_lt H⟩

variable [Fact p.Prime]

theorem row_hole {v:ZMod p→ℕ} (H:∑y,v y=k)
    (B:∀y,Bound m (v y) f (row f V y)) {y:ZMod p}
    (K:Hole m (v y) f (row f V y) P) : Hole m k f V P:=by
  intro t c Q
  rw [←rows_sum (p:=p) f,←H]
  apply sum_lt_sum
  · intro l _
    rw [row_pick]
    exact B _ _ _
  refine ⟨y,mem_univ _,?_⟩
  rw [row_pick]
  exact K _ _ Q

theorem prime (D:d*d<p) (a:ℕ):Repairable (p^a) d:=by
  induction a with
  | zero=>rw [pow_zero];exact one d
  | succ a ih=>
    intro α k f V H L
    have hp:0<p:=(Fact.out (p:=p.Prime)).pos
    obtain ⟨v,E,W⟩:=(shapePower D H).range (Nat.pow_pos hp) H
    have R:∃y:ZMod p,(row f V y).card<p^(a+1)*v y:=by
      by_contra! R
      have K:=(sum_le_sum (s:=univ) (fun y _=>R y))
      rw [←mul_sum,E,rows_sum] at K
      exact L.not_ge K
    obtain ⟨y,J⟩:=R
    have A:Abundant (p^(a+1)) (v y) d f (row f V y):=⟨(W y).1,(W y).2.2⟩
    have C:∀i∈row f V y,(f i).2 ≡ y.val [ZMOD p]:=by
      intro i hi
      rw [←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,ZMod.natCast_zmod_val]
      exact (mem_filter.mp hi).2
    rw [pow_succ',mul_assoc] at J
    obtain ⟨x,X⟩:=missing (f:=f) hp J 0
    simp only [zero_mul,zero_add] at X
    obtain ⟨P,G⟩:=ih _ _ _ _ (zoom_abundant A C x) X
    refine ⟨rise p x y.val P,row_hole E (fun y=>(W y).1) (y:=y) ?_⟩
    rw [pow_succ']
    exact lift C G

end Torus.Projection.Energy.Fill

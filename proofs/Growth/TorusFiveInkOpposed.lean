import TorusFiveInkBands
import TorusFiveInkThirteen
import TorusFiveInkCases13
namespace Torus.Mirror.Spin.Ink
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {f g h : ZMod p→ZMod p}
open Torus.Chord Torus.TwoRows
variable {c j:ℕ} {U V':ZMod p→Point}

def Judged (c:ℕ) (f g:F→F) : Prop :=
  ∀{A B:F→Fin c},ClosedColors f g A B→ClosedColors g f B A→
    ∃i:Fin c,∀x∈regular f g,A x=i ∧ B x=i

theorem all_prefixes (hc:c.Prime) (size:Judged c f g)
    (r:Clear c k f g U V') (s:Clear c k g f V' U) (j:ℕ) :
    constantThrough f g U V' (c^j) := by
  let _:NeZero c:=⟨hc.ne_zero⟩
  induction j with
  | zero=>simp [constantThrough,Int.modEq_one]
  | succ j ih=>
    obtain ⟨i,u⟩:=size (r.close hc ih) (s.close hc ih.symm)
    intro t ht x hx
    have d:digit c (c^j) (U x)=digit c (c^j) (U t):=
      (Fintype.equivFinOfCardEq (ZMod.card c)).injective
        ((u x hx).1.trans (u t ht).1.symm)
    have w:digit c (c^j) (V' x)=digit c (c^j) (U t):=
      (Fintype.equivFinOfCardEq (ZMod.card c)).injective
        ((u x hx).2.trans (u t ht).1.symm)
    rw [pow_succ]
    exact ⟨(cast_y (Nat.pow_pos hc.pos) (ih t ht x hx).1).mp d,
      (cast_y (Nat.pow_pos hc.pos) (ih t ht x hx).2).mp w⟩

theorem coincide (hc:c.Prime) (hp:8<p) (size:Judged c f g)
    (hf:Arc (Parabola.graph f)) (hg:Arc (Parabola.graph g))
    (r:Clear c k f g U V') (s:Clear c k g f V' U) : f=g := by
  by_contra ne
  obtain ⟨D,a⟩:=chart (by omega) hf hg
  have sz:=a.size ne
  obtain ⟨v,hv⟩:=card_pos.mp (by omega:0<(regular f g).card)
  have nz:=(a.regular v).mpr (mem_regular.mp hv)
  obtain ⟨t,ht,x,hx,n,d⟩:=through (by omega) (by omega:3*p<4*(regular f g).card) nz
  have w:=r.free t x v n (a.transfer t x v d)
  have u:=(all_prefixes hc size r s k t ht x hx).1
  exact (lt_irrefl k) (slope_step hc (r.fixed _ _) w u).1


section
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
variable {f g:ZMod 13→ZMod 13} {U V':ZMod 13→Point}

theorem opposed (hf:Arc (Parabola.graph f)) (hg:Arc (Parabola.graph g))
    (r:Clear 2 k f g U V') (s:Clear 2 k g f V' U) :
    f=g ∨ Nonempty (View f g 12 0) := by
  by_cases ne:f=g
  · exact Or.inl ne
  have bad : ¬Judged 2 f g := fun z => ne (coincide Nat.prime_two (by decide) z hf hg r s)
  right
  by_cases e:∃ z, f z=g z
  · obtain ⟨a,b,h,l,t,⟨V⟩⟩:=viewpoint (by decide) hf hg e
    by_cases w:a≠12 ∨ b≠0
    · exact (bad (fun g h' => V.constant (verified13 _ _ h l t (V.separate ne) w) g h')).elim
    push Not at w
    obtain ⟨rfl,rfl⟩:=w
    exact ⟨V⟩
  push Not at e
  have E:regular f g=univ:=filter_true_of_mem (fun z _=>e z)
  exfalso
  apply bad
  intro A B g h'
  apply Meld.threshold_rule (by decide) hf hg ne g h'
  rw [E,card_univ,ZMod.card];decide

#print axioms opposed
end
end
end Torus.Mirror.Spin.Ink

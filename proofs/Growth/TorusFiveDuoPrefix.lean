import TorusFiveDuoColors
namespace Torus.Mirror.Spin.Duo
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}
open Torus.Chord Torus.TwoRows
variable {c j:ℕ} {U V':ZMod p→Point}

structure Sufficient (c p:ℕ) [Fact p.Prime] : Prop where
  size : 8<p
  colors : ∀{f g:ZMod p→ZMod p} {A B:ZMod p→Fin c},
    Arc (Parabola.graph f)→Arc (Parabola.graph g)→f≠g→
    ClosedColors f g A B→ClosedColors g f B A→
    ∃i:Fin c,∀x∈regular f g,A x=i ∧ B x=i

theorem sufficient (hp:89≤p) : Sufficient 2 p:=⟨by omega,two_colors hp⟩

theorem all_prefixes (hc:c.Prime) (size:Sufficient c p)
    (hf:Arc (Parabola.graph f)) (hg:Arc (Parabola.graph g)) (ne:f≠g)
    (r:Clear c k f g U V') (s:Clear c k g f V' U) (j:ℕ) :
    constantThrough f g U V' (c^j) := by
  let _:NeZero c:=⟨hc.ne_zero⟩
  induction j with
  | zero=>simp [constantThrough,Int.modEq_one]
  | succ j ih=>
    obtain ⟨i,u⟩:=size.colors hf hg ne (r.close hc ih) (s.close hc ih.symm)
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

theorem coincide (hc:c.Prime) (size:Sufficient c p)
    (hf:Arc (Parabola.graph f)) (hg:Arc (Parabola.graph g))
    (r:Clear c k f g U V') (s:Clear c k g f V' U) : f=g := by
  by_contra ne
  have hp:=size.size
  obtain ⟨D,a⟩:=chart (by omega) hf hg
  have sz:=a.size ne
  obtain ⟨v,hv⟩:=card_pos.mp (by omega:0<(regular f g).card)
  have nz:=(a.regular v).mpr (mem_regular.mp hv)
  obtain ⟨t,ht,x,hx,n,d⟩:=through (by omega) (by omega:3*p<4*(regular f g).card) nz
  have w:=r.free t x v n (a.transfer t x v d)
  have u:=(all_prefixes hc size hf hg ne r s k t ht x hx).1
  exact (lt_irrefl k) (slope_step hc (r.fixed _ _) w u).1

theorem color_needed (hc:c.Prime) (size:Sufficient c p)
    (hf:Arc (Parabola.graph f)) (hg:Arc (Parabola.graph g))
    (r:Clear c k f g U V') (s:Clear c k g f V' U) : p≤c^k := by
  obtain rfl:=coincide hc size hf hg r s
  let _:NeZero (c^k):=⟨pow_ne_zero _ hc.ne_zero⟩
  have inj:Function.Injective (fun t:F=>((U t).2:ZMod (c^k))) := by
    intro t x e
    by_contra n
    have d:=r.free t x t n (by simp [det])
    have u:=(ZMod.intCast_eq_intCast_iff _ _ _).mp e.symm
    exact (lt_irrefl k) (slope_step hc (r.fixed _ _) d u).1
  have j:=Fintype.card_le_of_injective _ inj
  rwa [ZMod.card,ZMod.card] at j

#print axioms coincide
#print axioms color_needed
end
end Torus.Mirror.Spin.Duo

import TorusFiveArborWeftFamily
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+2) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {Q:ZMod (3^(b+1))} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

theorem Board.parentPair (xy:x≠y) (A:F.Here i x b P.val) (B:F.Here i y b P.val):
    0<(F.funds x P).card:=by
  refine card_pos.mpr ⟨F.S (i,x,0),mem_filter.mpr ⟨mem_univ _,⟨i,0,rfl⟩,?_⟩⟩
  intro j v V
  apply (Board.upH _ _ _).mpr
  by_contra Z
  have ne:i≠j:=fun e=>Z (e ▸ A v)
  have E:=(B 0).trans (A 0).symm
  have N:¬F.h (j,x,v) ≡ F.h (i,x,0) [ZMOD (3^b:ℕ)]:=fun e=>Z (e.trans (A _))
  exact (F.ok (i,x,0) (i,y,0) (j,x,v) (by simp [xy]) (by simp [ne]) (by simp [ne])
    (Fair.turned V.symm) (Fair.chase E N)).1 rfl

theorem Board.unsteady (F:Board 3 a (b+2) t) (xy:x≠y) (G:Q∈Board.parts P)
    (Z:¬F.intact x Q):
    5*((F.families x P).card+(F.families y P).card)≤54+(F.funds x P).card+(F.funds y P).card:=by
  have Y:=F.capFamily y P
  by_cases L:2≤(F.families x P).card
  · unfold Board.intact at Z
    push Not at Z
    obtain ⟨i,I,M⟩:=Z
    have H:i∈F.families x P:=mem_filter.mpr ⟨mem_univ _,by rw [Board.atRows.mp I];exact (mem_filter.mp G).2⟩
    have A:=Board.familyHere L H
    have W:F.Moves i x b:=by
      by_contra N
      apply M
      intro u
      rw [←Board.atRows.mp I]
      apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
      exact advance ((A u).trans (A 0).symm) (by exact Classical.byContradiction (fun g=>N ⟨u,0,g⟩))
    have R:(F.families x P).card≤2:=by
      by_contra! h
      exact F.crowd (by omega) h (fun _ K=>Board.familyHere L K) H W
    by_cases D:3≤(F.families y P).card
    · have C:=F.crossing (by decide) (by omega) xy A W D
        (fun _ K=>Board.familyHere (by omega:2≤(F.families y P).card) K)
      have:=Board.parentPair (P:=P) xy A C
      omega
    omega
  omega

#print axioms Board.unsteady

end
end Torus.Duplex.Ridge

import TorusFiveArborMosaicDepth
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t h:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P Q:ZMod (3^b)} {s:ZMod (2^a)} {c:ZMod 3}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section


def Board.Claim (F:Board 3 a (b+1) t) (x:ZMod 2) (P:ZMod (3^b)) (s:ZMod (2^a)):Prop:=
  ∃d≤a,∃r:ℤ,(r:ZMod (2^a))=s ∧
    (∃i u,F.h (i,x,u) ≡ r [ZMOD (2^d:ℕ)]) ∧
    ∀i u,F.h (i,x,u) ≡ r [ZMOD (2^d:ℕ)] → F.rootAt x i u=P

def Board.plots (F:Board 3 a (b+1) t) (x:ZMod 2) (P:ZMod (3^b)):Finset (ZMod (2^a)):=
  univ.filter (fun s=>F.Claim x P s ∨ ∃i,F.S (i,x,0)=s ∧ F.rootAt x i 0=P)

theorem Board.Claim.atHeight (C:F.Claim x P s) (S:F.S (i,x,u)=s):F.rootAt x i u=P:=by
  obtain ⟨d,D,r,R,_,all⟩:=C
  exact all i u (baseEq D ((ZMod.intCast_eq_intCast_iff _ _ _).mp (S.trans R.symm)))

theorem Board.Claim.agree (C:F.Claim x P s) (D:F.Claim x Q s):P=Q:=by
  obtain ⟨d,hd,r,R,⟨i,u,U⟩,A⟩:=C
  obtain ⟨e,he,z,Z,⟨j,v,V⟩,B⟩:=D
  have E:r ≡ z [ZMOD (2^a:ℕ)]:=(ZMod.intCast_eq_intCast_iff _ _ _).mp (R.trans Z.symm)
  rcases le_total d e with h|h
  · exact (A j v ((baseEq h V).trans (baseEq hd E.symm))).symm.trans (B j v V)
  exact (A i u U).symm.trans (B i u ((baseEq h U).trans (baseEq he E)))

theorem Board.plots_total (F:Board 3 a (b+1) t) (xy:x≠y):
    ∑P,(F.plots x P).card≤2^a:=by
  have E:(↑(univ:Finset (ZMod (3^b))):Set (ZMod (3^b))).PairwiseDisjoint (F.plots x):=by
    intro P _ Q _ ne
    apply disjoint_left.mpr
    intro s U V
    apply ne
    rcases (mem_filter.mp U).2 with C|⟨i,G,I⟩ <;> rcases (mem_filter.mp V).2 with D|⟨j,H,J⟩
    · exact C.agree D
    · exact (C.atHeight H).symm.trans J
    · exact I.symm.trans (D.atHeight G)
    have e:i=j:=F.bin_inj xy 0 (G.trans H.symm)
    subst j
    exact I.symm.trans J
  have L:=card_le_univ (univ.biUnion (F.plots x))
  rwa [card_biUnion E,ZMod.card] at L

theorem Board.plotsBill (F:Board 3 a (b+1) t) (x:ZMod 2) (P:ZMod (3^b)):
    F.billable x P ⊆ F.plots x P:=by
  intro s U
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases mem_union.mp U with U|U
  · obtain ⟨⟨i,u,rfl⟩,H⟩:=(mem_filter.mp U).2
    exact .inl ⟨a,le_rfl,_,rfl,⟨i,u,Int.ModEq.refl _⟩,
      fun j v e=>H j v ((ZMod.intCast_eq_intCast_iff _ _ _).mpr e)⟩
  obtain ⟨i,I,G⟩:=mem_image.mp U
  exact .inr ⟨i,G,Board.atRows.mp I⟩

theorem Board.plotBase (F:Board 3 a (b+1) t) (xy:x≠y) (P:ZMod (3^b)):
    (F.rowsAt x P).card≤(F.plots x P).card:=
  (F.baseline xy P).trans (card_le_card (F.plotsBill x P))

theorem Board.plotPool (F:Board 3 a (b+1) t) (x:ZMod 2) (P:ZMod (3^b)):
    (F.pool x P).card≤(F.plots x P).card:=
  (F.poolBill x P).trans (card_le_card (F.plotsBill x P))

end
end Torus.Duplex.Ridge

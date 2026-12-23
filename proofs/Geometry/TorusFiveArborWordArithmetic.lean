import TorusFiveArborWordWitness
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b c k t q h r m n d:ℕ} [Fact p.Prime]
variable {A B C:Finset (Word p k)} {x y z v:Word p k} {i j:Fin k} {α β γ:ZMod p}

def Rounded (p k a b c:ℕ):Prop:=
  ∃d<k,(a-1)/p^d+(b-1)/p^d+(c-1)/p^d+2≤p^(k-d)

theorem fit_iff (A:0<a) (B:0<b) (C:0<c):
    Fit p k a b c ↔ Rounded p k a b c:=by
  constructor
  · intro H
    by_contra K
    have R:room p k (a-1) (b-1) (c-1):=by
      intro d D
      rcases D.lt_or_eq with L|rfl
      · exact le_of_not_gt (fun M=>K ⟨d,L,Nat.succ_le_of_lt M⟩)
      simp
    obtain ⟨x,y,z,X,Y,Z,U⟩:=R.witness
    exact H x (mem_start.mpr (by omega)) y (mem_start.mpr (by omega))
      z (mem_start.mpr (by omega)) U
  rintro ⟨d,D,P⟩ x X y Y z Z E
  have K (a:ℕ) (u:Word p k) (U:u∈start p k a):number u/p^d≤(a-1)/p^d:=by
    have:=mem_start.mp U
    exact Nat.div_le_div_right (by omega)
  have L:=Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (K _ _ X) (K _ _ Y)) (K _ _ Z)) 1
  have U:=((necessary E) d D.le).trans L
  exact (Nat.not_succ_le_self _ (P.trans U))

theorem sharp (A:0<a) (B:0<b) (C:0<c) (X:a≤p^k) (Y:b≤p^k) (Z:c≤p^k):
    (∃U V W:Finset (Word p k),U.card=a ∧ V.card=b ∧ W.card=c ∧ Avoid U V W) ↔
      Rounded p k a b c:=by
  rw [←fit_iff A B C]
  constructor
  · rintro ⟨U,V,W,rfl,rfl,rfl,H⟩
    exact H.initial
  exact fun H=>⟨_,_,_,size X,size Y,size Z,H⟩

theorem not_four :¬Rounded 3 2 4 4 4:=by
  rintro ⟨d,D,T⟩
  interval_cases d <;>norm_num at T

#print axioms fit_iff
#print axioms sharp

end Torus.Compression.Sums

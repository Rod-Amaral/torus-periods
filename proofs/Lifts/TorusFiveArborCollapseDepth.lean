import TorusFiveArborCollapsePower
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Crossing
variable {u v w g h:ℤ→ℤ} {α β γ:ℤ} {i j l:ι} {S T:Finset ι} {q e:ℕ}

open Genuine

namespace Collapse

open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.PrimeBudget
variable {h j₀ k₀:ℕ}

def dropY (p:ℕ) (f:ι→Point) (i:ι):Point:=((f i).1,(f i).2/p)

theorem reduce_cap (H:Cap m (p*n) (fun i:V=>f i)) (W:Near.Constant p f V):
    Cap m n (fun i:V=>dropY p f i):=by
  intro i j k A B C L
  obtain ⟨s,t,u,v,X,Y,Z,D⟩:=L
  apply H _ _ _ A B C
  refine ⟨s,t,u,p*v,X,?_,Z,?_⟩
  · rw [Near.difference (p:=p) (u:=(f j).2) (v:=(f i).2) (W j j.2 i i.2),
      mul_left_comm s,Nat.cast_mul]
    exact Y.mul_left'
  rw [Near.difference (p:=p) (u:=(f k).2) (v:=(f i).2) (W k k.2 i i.2),
    mul_left_comm t,Nat.cast_mul]
  exact D.mul_left'

theorem drop_pass (E:Near.digit p f i=Near.digit p f j) (Q:Pass m t c (f j)):
    Pass m (t*p) (c+t*((f i).2%p)) (dropY p f j):=by
  have K:(f i).2%p=(f j).2%p:=(ZMod.intCast_eq_intCast_iff _ _ p).mp E
  rw [Pass,dropY,K]
  dsimp only
  rw [show t*p*((f j).2/p)+(c+t*((f j).2%p))=t*(f j).2+c by
    linear_combination t*(Int.emod_add_mul_ediv (f j).2 (p:ℤ))]
  exact Q

theorem any_cut (hp:p.Prime) (ha:2≤a) (D:d<edge p a)
    (J:p^a*2≤V.card+d) (I:i∈V) (K:j∈V) (N:i≠j)
    (hn:0<n) (H:Cap (p^a) n (fun i:V=>f i))
    (P:Pass (p^a) t c (f i)) (Q:Pass (p^a) t c (f j))
    (R:(p:ℤ)^b∣(f j).2-(f i).2):
    ∃r:ℕ,0<r ∧ n=p^b*r ∧ V.card≤tau (p^a) r:=by
  induction b generalizing f n t c with
  | zero=>
    let e:Fin V.card≃V:=(Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm
    refine ⟨n,hn,by simp,le_tau (Nat.pow_pos hp.pos) ⟨fun i=>f (e i),?_⟩⟩
    exact fun _ _ _ A B C=>H _ _ _ (e.injective.ne A) (e.injective.ne B) (e.injective.ne C)
  | succ b ih=>
    have E:Near.digit p f i=Near.digit p f j:=(ZMod.intCast_eq_intCast_iff _ _ _).mpr
      (Int.modEq_iff_dvd.mpr ((dvd_pow_self _ (Nat.succ_ne_zero b)).trans R))
    obtain ⟨v,rfl⟩:=(factor hp ha D hn H J I K N E P Q).1
    have A:Bound (p^a) 2 f V:=by
      intro x y
      apply le_trans _ (Near.fromCap (Nat.pow_pos hp.pos) H x y)
      rw [pick]
      simp only [card_filter]
      rw [←sum_attach]
      rfl
    have G:=equal_all hp ha D A J I K N E P Q
    have W:Near.Constant p f V:=fun _ U _ T=>(G _ U).symm.trans (G _ T)
    rw [Near.difference (p:=p) (u:=(f j).2) (v:=(f i).2) E.symm,pow_succ',
      mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hp.ne_zero)] at R
    obtain ⟨r,Y,T,B⟩:=ih (Nat.pos_of_ne_zero (by intro Z;rw [Z,mul_zero] at hn;omega))
      (reduce_cap H W) (drop_pass (p:=p) rfl P) (drop_pass E Q) R
    exact ⟨r,Y,by rw [pow_succ',mul_assoc,T],B⟩

end Collapse


end Crossing

end Torus.Projection.Energy.Fill

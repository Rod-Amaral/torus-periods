import TorusFiveArborGainTie
import TorusFiveArborGainCatalog
namespace Torus.Pencil.Trio.Gain
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

variable {L:Label z}

theorem spending (H:Slim b z) (E:color z i j=frequent L i) (nr:r≠0)
    (side:d=b ∨ s≠0) (lt:d≤b) (nt:d≠0) (ne:(d,s)≠(1,r)):
    3+gap 2 1 r z (put i j.val)+gap 2 d s z (put i j.val)≤waste 3 2 b z (put i j.val):=by
  obtain ⟨k,nb,Y⟩:=unit_gap L H.good (H.vary i) E (by decide:0<3^0)
  rw [put_zero,Nat.zero_add,Nat.zero_add] at Y
  have sub:({(0,k),(1,r),(d,s)}:Finset (ℕ×T))⊆Allowed 3 (b+1):=by
    simp only [insert_subset_iff,singleton_subset_iff,allowed_iff]
    exact ⟨⟨by omega,.inl nb⟩,⟨by omega,.inl nr⟩,by omega,side.symm.imp_right (by omega)⟩
  have w:=waste_part (a:=2) (z:=z) (x:=put i j.val) sub
  rw [sum_insert (by simp [Ne.symm nt]),sum_insert (by rw [mem_singleton];exact Ne.symm ne),
    sum_singleton] at w
  dsimp only at w
  norm_num at Y
  omega

theorem firstBill (H:Slim b z) (E:color z i j=frequent L i) :
    3+gap 2 1 (1:T) z (put i j.val)+gap 2 1 (2:T) z (put i j.val)≤waste 3 2 b z (put i j.val):=
  spending H E (by decide) (.inr (by decide)) (le_trans (by decide) H.deep) (by decide) (by decide)

theorem compareOne (H:Slim b z) (L:Label z) (N:r≠0) (op:0<core (frequent L) (single L) i r)
    (t:T):ray (frequent L) (single L) t (single L t) r ≤
      core (frequent L) (single L) i r + gap 2 1 r z (put i (L.A i).val):=by
  have Q:=direct L H.good H.flat (j:=L.A i) (i:=i) N op
  have G:=le_gap (put_lt t (val_lt (L.C t))) (fixed_low H.good.lip H.flat 1
    _ (put_lt i (val_lt (L.A i))) _ (put_lt t (val_lt (L.C t)))) r
  rw [Q,load_step H.good.lip,L.cross H.good.lip H.flat] at G
  exact le_trans (Nat.le_add_right _ _) G

theorem normal (H:Slim b z) (L:Label z) (P:excess (frequent L) (single L) i j k):False:=by
  have W:=firstBill (L:=L) (j:=L.A i) (i:=i) H rfl
  have X:=H.bound _ (put_lt i (val_lt (L.A i)))
  have B:=compareOne H L (by decide: (1:T)≠0) P.1.1 j
  have D:=compareOne H L (by decide: (2:T)≠0) P.1.2 k
  have:=P.2
  omega

theorem richTop (H:Slim b z) (P:rich (frequent L) (single L) i)
    (E:color z i j=frequent L i):5≤waste 3 2 b z (put i j.val):=by
  have X:=deep_one_gap L H.good H.flat E (by decide:(1:T)≠0) P.1.1 P.2.1
  have Y:=deep_one_gap L H.good H.flat E (by decide:(2:T)≠0) P.1.2 P.2.2
  have W:=firstBill H E
  omega

theorem pairTop (H:Slim b z) (P:pair (frequent L) (single L) i):
    ∃l j:T,(l=i ∨ l=i+1) ∧ color z l j=frequent L l ∧ 5≤waste 3 2 b z (put l j.val):=by
  obtain ⟨D,hd,le,l,j,r,f,e,side,g⟩:=deep_gap L H.good H.flat P H.deep
  refine ⟨l,j,f,e,?_⟩
  have B:openRay (frequent L) (single L) l ∧
      (bigger (frequent L) (single L) l 1 ∨ bigger (frequent L) (single L) l 2):=by
    rcases f with rfl|rfl
    · exact ⟨P.2.2.1,P.2.2.2.2.1⟩
    exact ⟨P.2.2.2.1,P.2.2.2.2.2⟩
  rcases B with ⟨t,v|v⟩
  · have U:=deep_one_gap L H.good H.flat e (by decide:(1:T)≠0) t.1 v
    have W:=spending H e (by decide:(1:T)≠0) side le (by omega) (by simp [show D≠1 by omega])
    omega
  have U:=deep_one_gap L H.good H.flat e (by decide:(2:T)≠0) t.2 v
  have W:=spending H e (by decide:(2:T)≠0) side le (by omega) (by simp [show D≠1 by omega])
  omega

#print axioms normal
#print axioms richTop
#print axioms pairTop

end Torus.Pencil.Trio.Gain

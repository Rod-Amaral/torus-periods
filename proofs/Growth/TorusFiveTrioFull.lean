import TorusFiveTrioBreak
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}

theorem deep_one_gap (H:Label z) (h:Feasible 3 2 (b+3) z) (flat:¬Active (root 3 z))
    (e:color z i j=frequent H i) (nr:r≠0)
    (pos:0<core (frequent H) (single H) i r)
    (bc:bigger (frequent H) (single H) i r) :
    1≤gap 2 1 r z (put i j.val) := by
  obtain ⟨l,w⟩:=bc
  unfold core at pos w
  have g:=direct (i:=i) (j:=j) H h flat nr (by rwa [e])
  rw [e] at g
  have a:(3:ℤ)^1 ∣ z (put l (H.C l).val)-z (put i j.val):=by
    rw [pow_one,←Int.modEq_iff_dvd,show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff _ _ 3,residue h.lip,residue h.lip]
    exact Classical.byContradiction (fun u=>flat ⟨i,l,u⟩)
  have f:=le_gap (put_lt l (val_lt _)) a r
  rw [load_step h.lip,H.cross h.lip flat] at f
  change _+_≤load 2 1 r z (put i j.val)+gap 2 1 r z (put i j.val) at f
  rw [g] at f
  change _<ray _ _ l (color z l (H.C l)) r at w
  omega

theorem deep_pay (H:Label z) (h:Feasible 3 2 (b+3) z)
    (act:Active (root 3 (child z i))) (e:color z i j=frequent H i) (nr:r≠0)
    {d:ℕ} (side:d=b ∨ s≠0) (lt:d≤b) (nt:d≠0) (ne:(d,s)≠(1,r))
    (g:1≤gap 2 1 r z (put i j.val)) (f:1≤gap 2 d s z (put i j.val)) :
    Shortfall 3 1 b 5 z := by
  obtain ⟨k,nb,Y⟩:=unit_gap H h act e (by decide:0<3^0)
  rw [put_zero,Nat.zero_add,Nat.zero_add] at Y
  have sub:({(0,k),(1,r),(d,s)}:Finset (ℕ×T))⊆Allowed 3 (b+1):=by
    simp only [insert_subset_iff,singleton_subset_iff,allowed_iff]
    exact ⟨⟨by omega,.inl nb⟩,⟨by omega,.inl nr⟩,by omega,side.symm.imp_right (by omega)⟩
  have w:=waste_part (a:=2) (z:=z) (x:=put i j.val) sub
  rw [sum_insert (by simp [Ne.symm nt]),sum_insert (by rw [mem_singleton];exact Ne.symm ne),
    sum_singleton] at w
  dsimp only at w
  refine ⟨_,put_lt i (val_lt j),?_⟩
  change 5*3^1≤3*waste 3 2 b z (put i j.val)
  omega

theorem deep_profile (hb:2≤b) (h:Feasible 3 2 (b+3) z) (flat:¬Active (root 3 z))
    (act:∀i:T,Active (root 3 (child z i))) : Shortfall 3 1 b 5 z := by
  obtain ⟨H⟩:=label_exists h act
  rcases (H.result h flat).2 with ⟨i,u,v,w⟩|⟨i,p⟩
  · have e:color z i (H.A i)=frequent H i:=rfl
    exact deep_pay H h (act i) e (r:=1) (s:=2) (d:=1)
      (by decide) (.inr (by decide)) (by omega) (by decide) (by decide)
      (deep_one_gap H h flat e (by decide) u.1 v) (deep_one_gap H h flat e (by decide) u.2 w)
  obtain ⟨D,hd,le,l,j,r,f,e,side,g⟩:=deep_gap H h flat p hb
  have b:openRay (frequent H) (single H) l ∧
      (bigger (frequent H) (single H) l 1 ∨ bigger (frequent H) (single H) l 2) := by
    rcases f with rfl|rfl
    · exact ⟨p.2.2.1,p.2.2.2.2.1⟩
    exact ⟨p.2.2.2.1,p.2.2.2.2.2⟩
  rcases b with ⟨d,v|v⟩
  · exact deep_pay H h (act l) e (r:=1) (by decide) side le (by omega)
      (by simp [show D≠1 by omega]) (deep_one_gap H h flat e (by decide) d.1 v) g
  exact deep_pay H h (act l) e (r:=2) (by decide) side le (by omega)
    (by simp [show D≠1 by omega]) (deep_one_gap H h flat e (by decide) d.2 v) g

#print axioms deep_profile
end Torus.Pencil.Trio

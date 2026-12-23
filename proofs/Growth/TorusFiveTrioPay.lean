import TorusFiveTrioGap
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem twin (H:Label z) (e:color z i j=frequent H i) :
    ∃l:T,l≠j ∧ color z i l=color z i j := by
  by_cases f:j=H.A i
  · subst j;exact ⟨H.B i,H.diff i,H.same i⟩
  exact ⟨H.A i,Ne.symm f,e.symm⟩

theorem unit_gap (H:Label z) (h:Feasible 3 (a+2) (n+1) z)
    (act:Active (root 3 (child z i))) (e:color z i j=frequent H i) (hx:x<3^a) :
    ∃ s:T,s≠0 ∧ 3^(a+1)≤gap (a+2) 0 s z (put i (put j x)) := by
  obtain ⟨l,d,w⟩:=twin H e
  obtain ⟨s,v⟩:=(h.restrict i).slot act d w
  have t:=(v x hx).branch h
  exact ⟨s,t.1,t.gap⟩

theorem one_gap (H:Label z) (h:Feasible 3 2 5 z) (flat:¬Active (root 3 z))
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

theorem pay (H:Label z) (h:Feasible 3 2 5 z)
    (act:Active (root 3 (child z i))) (e:color z i j=frequent H i) (nr:r≠0)
    {d:ℕ} (side:d=2 ∨ s≠0) (lt:d≤2) (nt:d≠0) (ne:(d,s)≠(1,r))
    (g:1≤gap 2 1 r z (put i j.val)) (f:1≤gap 2 d s z (put i j.val)) :
    Shortfall 3 1 2 5 z := by
  obtain ⟨b,nb,Y⟩:=unit_gap H h act e (by decide:0<3^0)
  rw [put_zero,Nat.zero_add,Nat.zero_add] at Y
  have sub:({(0,b),(1,r),(d,s)}:Finset (ℕ×T))⊆Allowed 3 (2+1):=by
    simp only [insert_subset_iff,singleton_subset_iff,allowed_iff]
    exact ⟨⟨by decide,.inl nb⟩,⟨by decide,.inl nr⟩,by omega,side.symm.imp_right (by omega)⟩
  have w:=waste_part (a:=2) (z:=z) (x:=put i j.val) sub
  rw [sum_insert (by simp [Ne.symm nt]),sum_insert (by rw [mem_singleton];exact Ne.symm ne),
    sum_singleton] at w
  dsimp only at w
  refine ⟨_,put_lt i (val_lt j),?_⟩
  change 5*3^1≤3*waste 3 2 2 z (put i j.val)
  omega

#print axioms pay

end Torus.Pencil.Trio

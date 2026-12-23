import TorusFiveCodeLast
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem late_witness (hz:Lip 3 z) (nr:r≠0) (v:load 1 2 r (child z i) j.val≠0) :
    ∃t:T,t≠j ∧ (3:ℤ)^3∣z (put i t.val)-z (put i j.val) ∧
      ¬(3:ℤ)^4∣z (put i t.val)-z (put i j.val) := by
  have E:cross 0 2 r (child z i) j 0≠0:=by
    rw [←put_zero j,load_step (Lip.sub hz i)] at v
    simpa [load,wt] using v
  obtain ⟨t,_,e⟩:=exists_ne_zero_of_sum_ne_zero E
  rw [pow_zero,sum_range_one] at e
  split at e
  next w=>
    have h:=match_fixed nr w.1 w.2
    refine ⟨t,w.1,?_⟩
    rw [dy hz,Nat.cast_ofNat,pow_succ' (3:ℤ) 3,pow_succ' (3:ℤ) 2,mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0),
      mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)]
    simpa [put_zero] using h
  contradiction

theorem Sisters.impossible (h:Sisters z i l) : False := by
  let U:=z (put i (0:T).val)
  have f:∀t:T,(3:ℤ)^2∣z (put i t.val)-U:=by
    intro t
    rw [show z (put i t.val)-U=3^2*(bud z i t.val-bud z i (0:T).val) from h.row 0 t]
    exact dvd_mul_right _ _
  obtain ⟨X⟩:=h.stencil f
  obtain ⟨Y⟩:=h.symm.stencil (U:=U) (h.share 0)
  obtain ⟨e,r,nr,q,v⟩:=h.switch X Y
  have g:=h.locked X Y e
  have u:=(see_zero (X.shared X.A) (X.shared X.C)).not.mpr (Ne.symm X.diff)
  have p:=h.filled X.ne (h.ready X) (d:=2) le_rfl (by decide) (.inr nr)
  have w:=(show (3:ℤ)^2∣z (put i X.C.val)-z (put i X.A.val) by
    simpa using dvd_sub (X.shared X.C) (X.shared X.A))
  have L:=le_gap (put_lt i (val_lt X.C)) w r
  norm_num at L
  rw [p,load_step h.valid.lip,load_step h.valid.lip,q] at L
  obtain ⟨t,ne,a,b⟩:=late_witness (i:=i) (j:=X.A) h.valid.lip nr (by omega)
  have V:=mem_univ t
  rw [three X.A X.B X.C X.ne.symm X.ac X.bc] at V
  simp only [mem_insert,mem_singleton] at V
  rcases V with rfl|rfl|rfl
  · contradiction
  · exact b g
  exact u a

theorem funded.flat_all (B:funded z) (h:Feasible 3 3 7 z) (flat:¬Active (root 3 z)) (i:T) :
    ¬Active (root 3 (child z i)) := by
  intro act
  obtain ⟨j,t,tj,e⟩:=(h.restrict i).duplicate (by decide)
  exact Sisters.impossible (i:=j) (l:=t) ⟨h.restrict i,act,tj,e,
    B.pressure h flat act tj e,B.pressure h flat act tj.symm e.symm⟩

#print axioms funded.flat_all

end Torus.Pencil.Trio

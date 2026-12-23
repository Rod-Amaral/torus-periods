import TorusFiveDepthPair
import TorusFiveDepthAlone
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem see_pair : ∀u v w s:T,s≠0→
    (∀r:T,r≠0→(w=u+r*s ↔ w=v+r*s))→u=v := by decide

theorem Sisters.locked {U:ℤ} (h:Sisters n z i l) (X:Stencil z i U) (Y:Stencil z l U)
    (e:Y.singleD=X.pairD) : (3:ℤ)^4 ∣ z (put i X.B.val)-z (put i X.A.val) := by
  have E:=(see_zero (X.shared X.A) (Y.shared Y.C)).mpr e
  have F:=(see_zero (X.shared X.A) (X.shared X.B)).mpr X.same
  let V:=z (put i X.A.val)
  have f:(3:ℤ)^3∣z (put i X.A.val)-V:=by simp [V]
  apply (see_zero f F).mpr
  apply see_pair _ _ (readAt z 3 V l Y.C) (l-i) (sub_ne_zero.mpr h.ne)
  intro r nr
  rw [←seen F E r,←seen f E r]
  have L:=le_gap (put_lt i (val_lt X.A)) (dvd_sub_comm.mp F) r
  norm_num at L
  rw [h.filled X.ne.symm (h.ready X).symm (by decide) (by omega) (.inr nr),
    load_step h.valid.lip,load_step h.valid.lip,h.last X Y X.A r e.symm,
    h.last X Y X.B r (X.same.trans e.symm)] at L
  have R:=le_gap (put_lt i (val_lt X.B)) F r
  norm_num at R
  rw [h.filled X.ne (h.ready X) (by decide) (by omega) (.inr nr),
    load_step h.valid.lip,load_step h.valid.lip,h.last X Y X.A r e.symm,
    h.last X Y X.B r (X.same.trans e.symm)] at R
  split_ifs at L R <;> first | omega | simp_all

theorem Sisters.impossible (h:Sisters n z i l) : False := by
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
  have p:=h.filled X.ne (h.ready X) (d:=2) le_rfl (by omega) (.inr nr)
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

theorem funded.flat_all (B:funded n z) (h:Feasible 3 3 (n+7) z) (flat:¬Active (root 3 z)) (live:Live z) (i:T) :
    ¬Active (root 3 (child z i)) := by
  intro act
  obtain ⟨j,t,tj,e⟩:=(h.restrict i).duplicate (by decide)
  exact Sisters.impossible (n:=n) (i:=j) (l:=t) ⟨h.restrict i,act,tj,e,
    B.pressure h flat live act tj e,B.pressure h flat live act tj.symm e.symm⟩

#print axioms funded.flat_all

end Torus.Pencil.Trio.Deeper

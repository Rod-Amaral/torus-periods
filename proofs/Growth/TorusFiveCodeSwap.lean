import TorusFiveCodeStencil
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem switch_test : ∀a b c d t:T,a≠b→c≠d→t≠0→
    (∀r:T,r≠0→
      scanD c d (a+r*t)=scanD a b (c+r*(-t)) ∧
      (scanD c d (a+r*t)≠0→scanD c d (b+r*t)≤scanD c d (a+r*t) ∧
        scanD a b (d+r*(-t))≤scanD c d (a+r*t))) →
    d=a ∧ ∃r:T,r≠0 ∧ scanD c d (a+r*t)=0 ∧ 0<scanD c d (b+r*t) := by decide

theorem scan_bound : ∀a b x:T,a≠b→scanD a b x≤2 := by decide

variable {U:ℤ} (h:Sisters z i l)
include h

theorem Sisters.switch (X:Stencil z i U) (Y:Stencil z l U) :
    Y.singleD=X.pairD ∧ ∃r:T,r≠0 ∧ cross 1 2 r z i X.A.val=0 ∧
      0<cross 1 2 r z i X.C.val := by
  have E:=switch_test X.pairD X.singleD Y.pairD Y.singleD (l-i)
    X.diff Y.diff (sub_ne_zero.mpr h.ne)
  rw [neg_sub] at E
  have D:Lip 3 z:=h.valid.lip
  have sw:Y.singleD=X.pairD ∧ ∃r:T,r≠0 ∧ scanD Y.pairD Y.singleD (X.pairD+r*(l-i))=0 ∧
      0<scanD Y.pairD Y.singleD (X.singleD+r*(l-i)):=by
    apply E
    intro r nr
    have q:=h.filled X.ne (h.ready X) (d:=2) le_rfl (by decide) (.inr nr)
    have q':=h.symm.filled Y.ne (h.symm.ready Y) (d:=2) le_rfl (by decide) (.inr nr)
    have g:=(h.share X.A Y.A)
    have u:=le_gap (put_lt i (val_lt X.A)) (dvd_sub_comm.mp g) r
    have v:=le_gap (put_lt l (val_lt Y.A)) g r
    norm_num at u v
    rw [q',load_step D,load_step D] at u
    rw [q,load_step D,load_step D] at v
    have a:=scan_bound _ _ (X.pairD+r*(l-i)) Y.diff
    have b:=scan_bound _ _ (Y.pairD+r*(i-l)) X.diff
    change scanD Y.pairD Y.singleD (readAt z 2 U i X.A+r*(l-i))≤2 at a
    change scanD X.pairD X.singleD (readAt z 2 U l Y.A+r*(i-l))≤2 at b
    rw [←h.cross2 X Y] at a
    rw [←h.symm.cross2 Y X] at b
    have p:(3:ℤ)^2 ∣ z (put i X.C.val)-z (put i X.A.val):=by
      simpa using dvd_sub (X.shared X.C) (X.shared X.A)
    have w:=CapDown (i:=i) (j:=X.A) (l:=i) (t:=X.C) h.valid (.inr nr) q p
    have m:=CapDown (i:=i) (j:=X.A) (l:=l) (t:=Y.C) h.valid (.inr nr) q (h.share X.A Y.C)
    refine ⟨?_,?_⟩
    · have R:cross 1 2 r z i X.A.val=cross 1 2 r z l Y.A.val:=by omega
      rw [h.cross2 X Y,h.symm.cross2 Y X] at R
      exact R
    rw [h.cross2 X Y,h.cross2 X Y] at w
    rw [h.cross2 X Y,h.symm.cross2 Y X] at m
    exact fun e=>⟨w e,m e⟩
  obtain ⟨e,r,nr,g,t⟩:=sw
  refine ⟨e,r,nr,?_⟩
  rw [h.cross2 X Y,h.cross2 X Y]
  exact ⟨g,t⟩

#print axioms Sisters.switch

end Torus.Pencil.Trio

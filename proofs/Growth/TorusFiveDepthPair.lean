import TorusFiveDepthBase
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}

structure Sisters (n:ℕ) (z:ℕ→ℤ) (i l:T) : Prop where
  valid:Feasible 3 2 (n+6) z
  active:Active (root 3 z)
  ne:l≠i
  eq:root 3 z l=root 3 z i
  left:pressed n z i
  right:pressed n z l

variable (h:Sisters n z i l)
include h

theorem Sisters.symm : Sisters n z l i :=⟨h.valid,h.active,h.ne.symm,h.eq.symm,h.right,h.left⟩

theorem Sisters.quiet : Quiet 3 1 (child z i) :=
  no_second h.valid.lip h.valid.free h.active i

theorem Sisters.low (j t:T) : (3:ℤ)∣z (put l t.val)-z (put i j.val) := by
  rw [←Int.modEq_iff_dvd,show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff,
    residue h.valid.lip,residue h.valid.lip]
  exact h.eq.symm

theorem Sisters.between (hd:0<d) (j r:T) :
    cross 1 d r z i j.val = ∑t:T,if matchAt 3 d 0 r ((put l t.val:ℤ)-put i j.val)
        (z (put l t.val)-z (put i j.val)) then 1 else 0 := by
  rw [cross,sum_eq_single_of_mem l (mem_univ _)]
  · rw [sum_digits 3 0]
    simp only [pow_zero,sum_range_one,put_zero,h.ne,ne_eq,not_false_eq_true,true_and]
  intro s _ sl
  apply sum_eq_zero
  intro y _
  apply ite_eq_right
  rintro ⟨si,w⟩
  have g:root 3 z s=root 3 z i:=by
    rw [←residue h.valid.lip s y,←residue h.valid.lip i j.val,ZMod.intCast_eq_intCast_iff]
    have v:=Int.modEq_iff_dvd.mp w
    have e:=(dvd_pow_self (3:ℤ) hd.ne').trans ((pow_dvd_pow _ (by omega:d≤0+1+d)).trans v)
    exact Int.modEq_iff_dvd.mpr (dvd_sub_comm.mp ((dvd_sub_right
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ hd.ne') _) _)).mp e))
  have C (k:T):root 3 z k=root 3 z i:=by
    have m:=mem_univ k
    rw [three s l i sl si h.ne] at m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact g
    · exact h.eq
    rfl
  obtain ⟨a,b,c⟩:=h.active
  exact c ((C a).trans (C b).symm)

theorem Sisters.sum (j:T) :
    cross 1 1 1 z i j.val + cross 1 1 2 z i j.val≤3 := by
  rw [h.between (by decide),h.between (by decide),←sum_add_distrib]
  have s:∑_:T,(1:ℕ)=3:=by simp [ZMod.card]
  refine le_trans ?_ s.le
  apply sum_le_sum
  intro t _
  have g:(3:ℤ)^1∣z (put l t.val)-z (put i j.val):=by rw [pow_one];exact h.low j t
  simp only [hit_digit g]
  split <;> split <;> try decide
  next v w =>
    have:=mul_right_cancel₀ (sub_ne_zero.mpr h.ne) (v.symm.trans w)
    exact False.elim ((by decide:(1:T)≠2) this)

theorem Sisters.grows : ¬Quiet 3 1 (bud z i) := by
  intro q
  unfold bud at q
  obtain ⟨x,hx,d,hd,le,r,nr,g⟩:=late_one (h.valid.restrict i) h.quiet q
  obtain ⟨j,rfl⟩:∃j:T,x=j.val:=⟨↑x,(ZMod.val_natCast_of_lt hx).symm⟩
  have E:=h.left _ hx d hd le r (.inr nr)
  rw [load_step h.valid.lip,load_step h.valid.lip,shift_load (Lip.sub h.valid.lip i) h.quiet 0 1 hx,
    shift_load (Lip.sub h.valid.lip i) h.quiet 0 2 hx,q _ hx 1 (by decide),q _ hx 2 (by decide)] at E
  have L:=gap_branch h.valid.lip i 1 d j.val r
  have:=h.sum j
  norm_num at L
  omega

theorem Sisters.blank (nr:r≠0) (hx:x<3^1) : cross 1 1 r z i x=0:=by
  by_contra v
  apply h.grows
  apply quiet_level (h.valid.restrict i) h.quiet nr
  intro y hy
  have e:=h.quiet.deep (Lip.sub h.valid.lip i) hx hy (k:=0) (by simp)
  have f:=load_any (d:=1) h.valid.free (put_lt i hy) nr
  rw [load_step h.valid.lip,←identical_cross h.valid.lip e] at f
  norm_num at f ⊢
  omega

theorem Sisters.split : Active (root 3 (bud z i)) := by
  by_contra v
  exact h.grows (all_quiet ((h.valid.restrict i).cut h.quiet).lip v (fun _=>zero_quiet 3 _))

theorem Sisters.share (j t:T) : (3:ℤ)^2 ∣ z (put l t.val)-z (put i j.val) := by
  have v:(3:ℤ)^1 ∣ z (put l t.val)-z (put i j.val):=by rw [pow_one];exact h.low j t
  let A:=readAt z 1 (z (put i j.val)) l t
  have f:A=0:=by
    by_contra g
    let r:=A/(l-i)
    have nr:r≠0:=div_ne_zero g (sub_ne_zero.mpr h.ne)
    have b:=h.blank nr (val_lt j)
    rw [h.between (by decide)] at b
    have e:=(sum_eq_zero_iff_of_nonneg (fun _ _=>Nat.zero_le _)).mp b t (mem_univ t)
    rw [ite_eq_left ((hit_digit v r).mpr (div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne)).symm)] at e
    contradiction
  have g:=(hit_digit v 0).mpr (by rw [zero_mul];exact f)
  rw [matchAt,show 0+1+1=2 by decide] at g
  simp only [ZMod.val_zero,Nat.cast_zero,mul_zero,zero_mul] at g
  simpa using Int.modEq_iff_dvd.mp g.symm

theorem Sisters.bud_ok : Feasible 3 1 (n+4) (bud z i) := (h.valid.restrict i).cut h.quiet

theorem Sisters.row (j t:T) :
    z (put i t.val)-z (put i j.val)=3^2*(bud z i t.val-bud z i j.val) := by
  rw [dy h.valid.lip,cut_diff (Lip.sub h.valid.lip i) h.quiet (val_lt j) (val_lt t)]
  unfold bud
  push_cast
  ring

theorem Sisters.link {U:ℤ} (j t:T) :
    readAt z 2 U i t-readAt z 2 U i j = root 3 (bud z i) t - root 3 (bud z i) j := by
  rw [readAt,readAt,show z (put i t.val)-U=
    z (put i j.val)-U+3^2*(bud z i t.val-bud z i j.val) by linear_combination h.row j t,
    Int.add_mul_ediv_left _ _ (by decide:(3:ℤ)^2≠0),Int.cast_add,Int.cast_sub,
    ←residue h.bud_ok.lip t 0,←residue h.bud_ok.lip j 0,put_zero,put_zero]
  ring

theorem Sisters.filled {j t:T} (tj:t≠j) (same:root 3 (bud z i) t=root 3 (bud z i) j)
    (hd:2≤d) (le:d≤n+3) (nr:d=n+3 ∨ r≠0) : gap 2 d r z (put i j.val)=0:=by
  obtain ⟨s,w⟩:=h.bud_ok.slot h.split tj same
  have g:=w 0 (by decide)
  have f:=g.2.1
  norm_num [put_zero,bud] at f
  have E:load 2 1 s z (put i j.val)=0:=by
    rw [load_step h.valid.lip,h.blank g.1 (val_lt j),
      shift_load (Lip.sub h.valid.lip i) h.quiet 0 s (val_lt j),f,mul_zero,zero_add]
  have L:=h.left _ (val_lt j) d hd le r nr
  have a:=load_any (d:=1) (r:=(1:T)) h.valid.free (put_lt i (val_lt j)) (by decide)
  have b:=load_any (d:=1) (r:=(2:T)) h.valid.free (put_lt i (val_lt j)) (by decide)
  norm_num at a b
  rcases (by decide:∀r:T,r≠0→ r=1 ∨ r=2) s g.1 with rfl|rfl <;> omega

variable {U:ℤ}
theorem Sisters.stencil (B:∀j:T,(3:ℤ)^2∣z (put i j.val)-U) : Nonempty (Stencil z i U) := by
  obtain ⟨a,b,ba,e⟩:=h.bud_ok.duplicate (by decide)
  obtain ⟨c,ca,cb,w⟩:=unused ba
  have g:root 3 (bud z i) a≠root 3 (bud z i) c:=by
    intro v
    have L (k:T):root 3 (bud z i) k=root 3 (bud z i) a:=by
      by_cases m:k=c
      · rw [m,v]
      rcases w k m with rfl|rfl
      · rfl
      exact e
    obtain ⟨x,y,d⟩:=h.split
    exact d ((L x).trans (L y).symm)
  exact ⟨a,b,c,ba,ca.symm,cb.symm,B,sub_eq_zero.mp ((h.link a b).trans (sub_eq_zero.mpr e)),
    sub_ne_zero.mp (fun v=>g (sub_eq_zero.mp ((h.link c a).symm.trans v)))⟩

theorem Sisters.cross2 (X:Stencil z i U) (Y:Stencil z l U) (j r:T) :
    cross 1 2 r z i j.val=scanD Y.pairD Y.singleD (readAt z 2 U i j + r*(l-i)) := by
  rw [h.between (by decide),three Y.A Y.B Y.C Y.ne.symm Y.ac Y.bc,
    sum_insert (by simp [Y.ne.symm,Y.ac]),sum_insert (by simp [Y.bc]),sum_singleton]
  simp only [seen (X.shared j) (Y.shared Y.A),seen (X.shared j) (Y.shared Y.B),
    seen (X.shared j) (Y.shared Y.C),Y.same,scanD,Stencil.pairD,Stencil.singleD,oneIf,add_assoc]
  rfl

theorem Sisters.ready (X:Stencil z i U) :
    root 3 (bud z i) X.B=root 3 (bud z i) X.A :=
  sub_eq_zero.mp ((h.link X.A X.B).symm.trans (sub_eq_zero.mpr X.same))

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
    have q:=h.filled X.ne (h.ready X) (d:=2) le_rfl (by omega) (.inr nr)
    have q':=h.symm.filled Y.ne (h.symm.ready Y) (d:=2) le_rfl (by omega) (.inr nr)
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

theorem Sisters.last (X:Stencil z i U) (Y:Stencil z l U) (j r:T)
    (v:readAt z 2 U i j=Y.singleD) :
    cross 1 3 r z i j.val=
    if matchAt 3 3 0 r ((put l Y.C.val:ℤ)-put i j.val) (z (put l Y.C.val)-z (put i j.val))
      then 1 else 0 := by
  rw [h.between (by decide),sum_eq_single_of_mem Y.C (mem_univ _)]
  intro t _ tc
  apply ite_eq_right
  intro w
  have u:=(see_zero (X.shared j) (Y.shared t)).mp (see_base w)
  have f:=mem_univ t
  rw [three Y.A Y.B Y.C Y.ne.symm Y.ac Y.bc] at f
  simp only [mem_insert,mem_singleton] at f
  rcases f with rfl|rfl|rfl
  · exact Y.diff (u.trans v)
  · exact Y.diff (Y.same.symm.trans (u.trans v))
  contradiction

#print axioms Sisters.switch

end Torus.Pencil.Trio.Deeper

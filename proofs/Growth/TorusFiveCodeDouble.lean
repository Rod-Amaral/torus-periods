import TorusFiveCodeLive
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable (h:Sisters z i l)
include h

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

theorem Sisters.bud_ok : Feasible 3 1 4 (bud z i) := (h.valid.restrict i).cut h.quiet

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
    (hd:2≤d) (le:d≤3) (nr:d=3 ∨ r≠0) : gap 2 d r z (put i j.val)=0:=by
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

#print axioms Sisters.filled

end Torus.Pencil.Trio
